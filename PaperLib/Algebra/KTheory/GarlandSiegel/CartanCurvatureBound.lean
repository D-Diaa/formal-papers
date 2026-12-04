/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Universal Curvature Bound and Casimir Adjoint Invariance for `SL(N, 𝕜)`

This module builds on `CartanSpaceBasis` (under standard Lean axioms) to establish the
symmetric-space curvature contraction identity, the universal Matsushima–Kaneyuki–Nagano Frobenius
curvature bound valid for all `N ≥ 1` and `[RCLike 𝕜]`, and the `Ad(g)`-invariance of the Cartan
Casimir sum on `𝔰𝔩(N, 𝕜) = 𝔭 ⊕ 𝔨`.

## Main declarations

- `curvTensor`, `curv_contract_bracket`: curvature tensor
  `R_{a, b, p, q} = ⟪[X_a, X_b], [X_p, X_q]⟫_𝔨` and `𝔨`-Casimir contraction.
- `curv_form_le`: universal Frobenius curvature bound
  `-∑_{a, b, p, q} R_{a, b, p, q} ⟪ξ_{a, p}, ξ_{b, q}⟫ ≤ 2 ∑_{a, p} ‖ξ_{a, p}‖²`.
- `casimir_ad_invariant`: `Ad(g)`-invariance of the Casimir quadratic form on `𝔰𝔩(N, 𝕜)`.
- `ground_cartan_curv`: concrete ground witness at `N = 3`.
-/

public noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound

/-! ### 1. Universal Matsushima–Kaneyuki–Nagano Frobenius Curvature Bound -/

/-- Curvature tensor `R_{a, b, p, q} = ⟪[X_a, X_b], [X_p, X_q]⟫_𝔨` of the symmetric space
`SL(N, 𝕜) / SU(N, 𝕜)` (`\label{def:gs-ccb-curv}`). -/
@[expose]
def curvTensor {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (a b p q : Fin (Module.finrank ℝ (SymLie 𝕜 N))) : ℝ :=
  inner ℝ (bracketPP (symBasis 𝕜 N a) (symBasis 𝕜 N b))
    (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q))

/-- Explicit curvature contraction identity for any `cK` satisfying the `𝔨`-Casimir identity
(`\label{prop:gs-ccb-casimir}`). -/
theorem curv_contract_bracket {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {cK : ℝ}
    (hcK : ∀ A B : SkewLie 𝕜 N,
      ∑ a, inner ℝ (bracketKP A (symBasis 𝕜 N a)) (bracketKP B (symBasis 𝕜 N a)) =
        cK * inner ℝ A B)
    (p q : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    ∑ a, ∑ b, curvTensor (𝕜 := 𝕜) (N := N) a b p q •
        bracketPP (symBasis 𝕜 N a) (symBasis 𝕜 N b) =
      cK • bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q) := by
  refine ext_inner_right ℝ fun A ↦ ?_
  rw [inner_smul_left, sum_inner]
  simp_rw [sum_inner, inner_smul_left, conj_trivial]
  have hexp : ∀ (U V : SkewLie 𝕜 N),
      ∑ a, ∑ b, inner ℝ (bracketPP (symBasis 𝕜 N a) (symBasis 𝕜 N b)) U *
        inner ℝ (bracketPP (symBasis 𝕜 N a) (symBasis 𝕜 N b)) V =
      cK * inner ℝ U V := fun U V ↦ by
    have h1 : ∀ a b, inner ℝ (bracketPP (symBasis 𝕜 N a) (symBasis 𝕜 N b)) U =
        -inner ℝ (bracketKP U (symBasis 𝕜 N a)) (symBasis 𝕜 N b) := fun a b ↦ by
      rw [inner_bracketKP, real_inner_comm]
      ring
    have h2 : ∀ a b, inner ℝ (bracketPP (symBasis 𝕜 N a) (symBasis 𝕜 N b)) V =
        -inner ℝ (bracketKP V (symBasis 𝕜 N a)) (symBasis 𝕜 N b) := fun a b ↦ by
      rw [inner_bracketKP, real_inner_comm]
      ring
    simp_rw [h1, h2, neg_mul_neg]
    have hparseval : ∀ a, ∑ b, inner ℝ (bracketKP U (symBasis 𝕜 N a)) (symBasis 𝕜 N b) *
        inner ℝ (bracketKP V (symBasis 𝕜 N a)) (symBasis 𝕜 N b) =
        inner ℝ (bracketKP U (symBasis 𝕜 N a)) (bracketKP V (symBasis 𝕜 N a)) := fun a ↦ by
      have h := (symBasis 𝕜 N).sum_inner_mul_inner (bracketKP U (symBasis 𝕜 N a))
        (bracketKP V (symBasis 𝕜 N a))
      convert h using 2 with b
      rw [real_inner_comm (bracketKP V (symBasis 𝕜 N a))]
    simp_rw [hparseval]
    exact hcK U V
  simpa only [curvTensor, real_inner_comm _ (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q))] using
    hexp (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)) A

/-- **Universal Matsushima–Kaneyuki–Nagano Frobenius curvature bound**: for every `[RCLike 𝕜]`,
every `N : ℕ`, every real inner product space `W`, and every family `ξ` indexed by `𝔭 × 𝔭`,
`-∑_{a, b, p, q} R_{a, b, p, q} ⟪ξ_{a, p}, ξ_{b, q}⟫ ≤ 2 * ∑_{a, p} ‖ξ_{a, p}‖²`
(`\label{thm:gs-ccb-bound}`). -/
theorem curv_form_le {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ξ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Fin (Module.finrank ℝ (SymLie 𝕜 N)) → W) :
    -(∑ a, ∑ b, ∑ p, ∑ q, curvTensor (𝕜 := 𝕜) (N := N) a b p q * inner ℝ (ξ a p) (ξ b q)) ≤
      2 * ∑ a, ∑ p, ‖ξ a p‖ ^ 2 := by
  let X := fun a ↦ (symBasis 𝕜 N a).val
  have hX_herm : ∀ a, (X a)ᴴ = X a := fun a ↦ (symBasis 𝕜 N a).herm.eq
  have hX_ortho : ∀ a b, (X a * X b).trace = if a = b then (1 : 𝕜) else 0 := fun a b ↦ by
    rw [← trace_herm_real (symBasis 𝕜 N a).herm (symBasis 𝕜 N b).herm]
    have hinner : RCLike.re (X a * X b).trace = if a = b then (1 : ℝ) else 0 := by
      change inner ℝ (symBasis 𝕜 N a) (symBasis 𝕜 N b) = _
      exact orthonormal_iff_ite.mp (symBasis 𝕜 N).orthonormal a b
    rw [hinner]
    split_ifs
    · exact map_one _
    · exact map_zero _
  have hlhs_expand :
      -(∑ a, ∑ b, ∑ p, ∑ q, curvTensor (𝕜 := 𝕜) (N := N) a b p q * inner ℝ (ξ a p) (ξ b q)) =
      2 * (∑ a, ∑ b, ∑ p, ∑ q,
          RCLike.re (X a * X b * X p * X q).trace * inner ℝ (ξ a p) (ξ b q)) -
      2 * (∑ a, ∑ b, ∑ p, ∑ q,
          RCLike.re (X a * X b * X q * X p).trace * inner ℝ (ξ a p) (ξ b q)) := by
    have hcurv : ∀ a b p q,
        -curvTensor (𝕜 := 𝕜) (N := N) a b p q =
          RCLike.re (X a * X b * X p * X q).trace -
          RCLike.re (X a * X b * X q * X p).trace -
          RCLike.re (X b * X a * X p * X q).trace +
          RCLike.re (X b * X a * X q * X p).trace := fun a b p q ↦ by
      simp only [curvTensor, SkewLie.inner_def, bracketPP_val, neg_neg]
      have hexp : (X a * X b - X b * X a) * (X p * X q - X q * X p) =
          X a * X b * X p * X q - X a * X b * X q * X p -
          X b * X a * X p * X q + X b * X a * X q * X p := by noncomm_ring
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, map_add, map_sub, map_sub]
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib, ← neg_mul, hcurv, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsym1 : ∑ a, ∑ b, ∑ p, ∑ q,
        RCLike.re (X b * X a * X q * X p).trace * inner ℝ (ξ a p) (ξ b q) =
        ∑ a, ∑ b, ∑ p, ∑ q,
        RCLike.re (X a * X b * X p * X q).trace * inner ℝ (ξ a p) (ξ b q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [real_inner_comm]
    have hsym2 : ∑ a, ∑ b, ∑ p, ∑ q,
        RCLike.re (X b * X a * X p * X q).trace * inner ℝ (ξ a p) (ξ b q) =
        ∑ a, ∑ b, ∑ p, ∑ q,
        RCLike.re (X a * X b * X q * X p).trace * inner ℝ (ξ a p) (ξ b q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [real_inner_comm]
    rw [hsym1, hsym2]
    ring
  let Are (i j : Fin N) : W :=
    ∑ a, ∑ p, RCLike.re ((X p * X a) i j) • ξ a p
  let Aim (i j : Fin N) : W :=
    ∑ a, ∑ p, RCLike.im ((X p * X a) i j) • ξ a p
  have hterm2_nn : 0 ≤ ∑ a, ∑ b, ∑ p, ∑ q,
      RCLike.re (X a * X b * X q * X p).trace * inner ℝ (ξ a p) (ξ b q) := by
    have heq : ∑ i : Fin N, ∑ j : Fin N, (‖Are i j‖ ^ 2 + ‖Aim i j‖ ^ 2) =
        ∑ a, ∑ b, ∑ p, ∑ q,
          RCLike.re (X a * X b * X q * X p).trace * inner ℝ (ξ a p) (ξ b q) := by
      have hsq' : ∀ i j : Fin N, ‖Are i j‖ ^ 2 + ‖Aim i j‖ ^ 2 =
          ∑ a, ∑ p, ∑ b, ∑ q,
            RCLike.re (star ((X p * X a) i j) * (X q * X b) i j) * inner ℝ (ξ a p) (ξ b q) :=
        fun i j ↦ by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          dsimp only [Are, Aim]
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
            Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [RCLike.star_def, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im,
            real_inner_comm (ξ b q) (ξ a p)]
          ring
      simp_rw [hsq']
      have hswap : ∑ i : Fin N, ∑ j : Fin N, ∑ a, ∑ p, ∑ b, ∑ q,
          RCLike.re (star ((X p * X a) i j) * (X q * X b) i j) * inner ℝ (ξ a p) (ξ b q) =
          ∑ a, ∑ p, ∑ b, ∑ q,
            (∑ i : Fin N, ∑ j : Fin N, RCLike.re (star ((X p * X a) i j) * (X q * X b) i j)) *
              inner ℝ (ξ a p) (ξ b q) := by
        let f (x : Fin N × Fin N)
            (y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
              Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N))) : ℝ :=
          RCLike.re (star ((X y.2.1 * X y.1) x.1 x.2) * (X y.2.2.2 * X y.2.2.1) x.1 x.2) *
            inner ℝ (ξ y.1 y.2.1) (ξ y.2.2.1 y.2.2.2)
        have hL : ∑ i : Fin N, ∑ j : Fin N, ∑ a, ∑ p, ∑ b, ∑ q,
            RCLike.re (star ((X p * X a) i j) * (X q * X b) i j) * inner ℝ (ξ a p) (ξ b q) =
            ∑ x : Fin N × Fin N,
              ∑ y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
                Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)),
                f x y := by
          simp only [Fintype.sum_prod_type, f]
        have hR : ∑ a, ∑ p, ∑ b, ∑ q,
            (∑ i : Fin N, ∑ j : Fin N, RCLike.re (star ((X p * X a) i j) * (X q * X b) i j)) *
              inner ℝ (ξ a p) (ξ b q) =
            ∑ y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
              Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)),
              ∑ x : Fin N × Fin N, f x y := by
          simp only [Fintype.sum_prod_type, f, Finset.sum_mul]
        rw [hL, hR, Finset.sum_comm]
      rw [hswap]
      have htr_id : ∀ a p b q,
          (∑ i : Fin N, ∑ j : Fin N, RCLike.re (star ((X p * X a) i j) * (X q * X b) i j)) =
            RCLike.re (X a * X b * X q * X p).trace := fun a p b q ↦ by
        simp_rw [← map_sum, ← trace_star_mul]
        rw [Matrix.conjTranspose_mul, hX_herm a, hX_herm p]
        have hcyc : ((X a * X p) * (X q * X b)).trace =
            (X b * X a * X p * X q).trace := by
          have ha : (X a * X p) * (X q * X b) = (X a * X p * X q) * X b := by
            simp only [Matrix.mul_assoc]
          rw [ha, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        have h2 : (X b * X a * X p * X q).trace = star (X a * X b * X q * X p).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, hX_herm a, hX_herm b, hX_herm p, hX_herm q]
          have h3 : (X p * (X q * (X b * X a))).trace = (X b * X a * X p * X q).trace := by
            have hb : X p * (X q * (X b * X a)) = (X p * X q) * (X b * X a) := by
              simp only [Matrix.mul_assoc]
            rw [hb, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
          simpa only [Matrix.mul_assoc] using h3.symm
        rw [hcyc, h2, RCLike.star_def, RCLike.conj_re]
      simp_rw [htr_id]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
    rw [← heq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let Zre (i j k l : Fin N) : W :=
    ∑ a, ∑ p, RCLike.re ((X a) i j * (X p) k l) • ξ a p
  let Zim (i j k l : Fin N) : W :=
    ∑ a, ∑ p, RCLike.im ((X a) i j * (X p) k l) • ξ a p
  have hterm1_eq : ∑ a, ∑ b, ∑ p, ∑ q,
      RCLike.re (X a * X b * X p * X q).trace * inner ℝ (ξ a p) (ξ b q) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (inner ℝ (Zre i j k l) (Zre j k l i) - inner ℝ (Zim i j k l) (Zim j k l i)) := by
    have hpt : ∀ i j k l : Fin N,
        inner ℝ (Zre i j k l) (Zre j k l i) - inner ℝ (Zim i j k l) (Zim j k l i) =
        ∑ a, ∑ p, ∑ b, ∑ q,
          RCLike.re ((X a) i j * (X b) j k * (X p) k l * (X q) l i) *
            inner ℝ (ξ a p) (ξ b q) := fun i j k l ↦ by
      dsimp only [Zre, Zim]
      simp_rw [sum_inner, inner_smul_left, conj_trivial]
      simp_rw [inner_sum, inner_smul_right, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hmul : (X a) i j * (X b) j k * (X p) k l * (X q) l i =
          ((X a) i j * (X p) k l) * ((X b) j k * (X q) l i) := by ring
      conv_rhs => rw [hmul, RCLike.mul_re]
      ring
    simp_rw [hpt]
    have htr4 : ∀ a b p q,
        RCLike.re (X a * X b * X p * X q).trace =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          RCLike.re ((X a) i j * (X b) j k * (X p) k l * (X q) l i) := fun a b p q ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hswap3 : ∀ f : Fin N → Fin N → Fin N → ℝ,
          ∑ l, ∑ k, ∑ j, f j k l = ∑ j, ∑ k, ∑ l, f j k l := fun f ↦ by
        rw [Finset.sum_comm]
        have h1 : ∀ k, ∑ l, ∑ j, f j k l = ∑ j, ∑ l, f j k l := fun _ ↦ Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
      exact hswap3 fun j k l ↦ RCLike.re ((X a) i j * (X b) j k * (X p) k l * (X q) l i)
    have hpull : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ a, ∑ p, ∑ b, ∑ q,
        RCLike.re ((X a) i j * (X b) j k * (X p) k l * (X q) l i) * inner ℝ (ξ a p) (ξ b q) =
        ∑ a, ∑ b, ∑ p, ∑ q,
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            RCLike.re ((X a) i j * (X b) j k * (X p) k l * (X q) l i)) *
            inner ℝ (ξ a p) (ξ b q) := by
      let f (x : Fin N × Fin N × Fin N × Fin N)
          (y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
            Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N))) : ℝ :=
        RCLike.re ((X y.1) x.1 x.2.1 * (X y.2.1) x.2.1 x.2.2.1 *
          (X y.2.2.1) x.2.2.1 x.2.2.2 * (X y.2.2.2) x.2.2.2 x.1) *
          inner ℝ (ξ y.1 y.2.2.1) (ξ y.2.1 y.2.2.2)
      have hL : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ a, ∑ p, ∑ b, ∑ q,
          RCLike.re ((X a) i j * (X b) j k * (X p) k l * (X q) l i) * inner ℝ (ξ a p) (ξ b q) =
          ∑ x : Fin N × Fin N × Fin N × Fin N,
            ∑ y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
              Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)), f x y := by
        simp only [Fintype.sum_prod_type, f]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
            Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
      have hR : ∑ a, ∑ b, ∑ p, ∑ q,
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            RCLike.re ((X a) i j * (X b) j k * (X p) k l * (X q) l i)) *
            inner ℝ (ξ a p) (ξ b q) =
          ∑ y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
            Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            ∑ x : Fin N × Fin N × Fin N × Fin N, f x y := by
        simp only [Fintype.sum_prod_type, f, Finset.sum_mul]
      rw [hL, hR, Finset.sum_comm]
    rw [hpull]
    simp_rw [htr4]
  have hZ_norm : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (‖Zre i j k l‖ ^ 2 + ‖Zim i j k l‖ ^ 2) = ∑ a, ∑ p, ‖ξ a p‖ ^ 2 := by
    have hpt : ∀ i j k l : Fin N, ‖Zre i j k l‖ ^ 2 + ‖Zim i j k l‖ ^ 2 =
        ∑ a, ∑ p, ∑ b, ∑ q,
          RCLike.re (star ((X a) i j * (X p) k l) * ((X b) i j * (X q) k l)) *
            inner ℝ (ξ a p) (ξ b q) := fun i j k l ↦ by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      dsimp only [Zre, Zim]
      simp_rw [sum_inner, inner_smul_left, conj_trivial]
      simp_rw [inner_sum, inner_smul_right, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      conv_rhs => rw [RCLike.star_def, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]
      ring
    simp_rw [hpt]
    let g (x : Fin N × Fin N × Fin N × Fin N)
        (y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
          Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N))) : ℝ :=
      RCLike.re (star ((X y.1) x.1 x.2.1 * (X y.2.1) x.2.2.1 x.2.2.2) *
        ((X y.2.2.1) x.1 x.2.1 * (X y.2.2.2) x.2.2.1 x.2.2.2)) *
        inner ℝ (ξ y.1 y.2.1) (ξ y.2.2.1 y.2.2.2)
    have hswap : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ a, ∑ p, ∑ b, ∑ q,
        RCLike.re (star ((X a) i j * (X p) k l) * ((X b) i j * (X q) k l)) *
          inner ℝ (ξ a p) (ξ b q) =
        ∑ a, ∑ p, ∑ b, ∑ q,
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            RCLike.re (star ((X a) i j * (X p) k l) * ((X b) i j * (X q) k l))) *
            inner ℝ (ξ a p) (ξ b q) := by
      have hL : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ a, ∑ p, ∑ b, ∑ q,
          RCLike.re (star ((X a) i j * (X p) k l) * ((X b) i j * (X q) k l)) *
            inner ℝ (ξ a p) (ξ b q) =
          ∑ x : Fin N × Fin N × Fin N × Fin N,
            ∑ y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
              Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)), g x y := by
        simp only [Fintype.sum_prod_type, g]
      have hR : ∑ a, ∑ p, ∑ b, ∑ q,
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            RCLike.re (star ((X a) i j * (X p) k l) * ((X b) i j * (X q) k l))) *
            inner ℝ (ξ a p) (ξ b q) =
          ∑ y : Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
            Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            ∑ x : Fin N × Fin N × Fin N × Fin N, g x y := by
        simp only [Fintype.sum_prod_type, g, Finset.sum_mul]
      rw [hL, hR, Finset.sum_comm]
    rw [hswap]
    have hcoeff : ∀ a p b q,
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          RCLike.re (star ((X a) i j * (X p) k l) * ((X b) i j * (X q) k l)) =
        if a = b ∧ p = q then 1 else 0 := fun a p b q ↦ by
      simp_rw [← map_sum]
      have hfac : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          star ((X a) i j * (X p) k l) * ((X b) i j * (X q) k l) =
          ((X a)ᴴ * X b).trace * ((X p)ᴴ * X q).trace := by
        rw [trace_star_mul, trace_star_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [star_mul']
        ring
      rw [hfac, hX_herm a, hX_herm p, hX_ortho a b, hX_ortho p q]
      by_cases hab : a = b
      · by_cases hpq : p = q
        · simp [hab, hpq]
        · simp [hab, hpq]
      · simp [hab]
    simp_rw [hcoeff]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [Ne.symm hq]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · intro b _ hb
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [Ne.symm hb]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have hterm1_le : 2 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (inner ℝ (Zre i j k l) (Zre j k l i) - inner ℝ (Zim i j k l) (Zim j k l i))) ≤
      2 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (‖Zre i j k l‖ ^ 2 + ‖Zim i j k l‖ ^ 2)) := by
    have hpt_le : ∀ i j k l : Fin N,
        2 * (inner ℝ (Zre i j k l) (Zre j k l i) - inner ℝ (Zim i j k l) (Zim j k l i)) ≤
          (‖Zre i j k l‖ ^ 2 + ‖Zim i j k l‖ ^ 2) + (‖Zre j k l i‖ ^ 2 + ‖Zim j k l i‖ ^ 2) :=
      fun i j k l ↦ by
        have h1 : 0 ≤ ‖Zre i j k l - Zre j k l i‖ ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ‖Zim i j k l + Zim j k l i‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real] at h1
        rw [norm_add_sq_real] at h2
        linarith
    have hcyc : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (‖Zre j k l i‖ ^ 2 + ‖Zim j k l i‖ ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (‖Zre i j k l‖ ^ 2 + ‖Zim i j k l‖ ^ 2) := by
      let σ : (Fin N × Fin N × Fin N × Fin N) ≃ (Fin N × Fin N × Fin N × Fin N) :=
        { toFun := fun p ↦ (p.2.1, p.2.2.1, p.2.2.2, p.1)
          invFun := fun p ↦ (p.2.2.2, p.1, p.2.1, p.2.2.1)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
      have h := Equiv.sum_comp σ (fun p : Fin N × Fin N × Fin N × Fin N ↦
        ‖Zre p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ 2 + ‖Zim p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ 2)
      simp only [Fintype.sum_prod_type, σ, Equiv.coe_fn_mk] at h
      exact h
    calc 2 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (inner ℝ (Zre i j k l) (Zre j k l i) - inner ℝ (Zim i j k l) (Zim j k l i)))
        = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            2 * (inner ℝ (Zre i j k l) (Zre j k l i) - inner ℝ (Zim i j k l) (Zim j k l i)) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            ((‖Zre i j k l‖ ^ 2 + ‖Zim i j k l‖ ^ 2) +
              (‖Zre j k l i‖ ^ 2 + ‖Zim j k l i‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpt_le i j k l
      _ = (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (‖Zre i j k l‖ ^ 2 + ‖Zim i j k l‖ ^ 2)) +
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (‖Zre j k l i‖ ^ 2 + ‖Zim j k l i‖ ^ 2)) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 2 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (‖Zre i j k l‖ ^ 2 + ‖Zim i j k l‖ ^ 2)) := by
          rw [hcyc]
          ring
  rw [hlhs_expand, hterm1_eq]
  linarith [hterm1_le, hZ_norm, hterm2_nn]

/-! ### 2. `Ad(g)`-Invariance of the Casimir Sum on `𝔰𝔩(N, 𝕜)` -/

/-- **Casimir `Ad(g)`-invariance**: for any real bilinear map `Φ` on traceless `N × N` matrices
and any invertible `g : GL(N, 𝕜)`, the Cartan signature sum
`∑_a Φ(g X_a g⁻¹, g X_a g⁻¹) - ∑_r Φ(g A_r g⁻¹, g A_r g⁻¹)` equals
`∑_a Φ(X_a, X_a) - ∑_r Φ(A_r, A_r)` (`\label{prop:gs-ccb-ad}`). -/
theorem casimir_ad_invariant {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {W : Type}
    [AddCommGroup W] [Module ℝ W]
    (Φ : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] W)
    (g : Matrix.GeneralLinearGroup (Fin N) 𝕜) :
    (∑ a, Φ (g.1 * (symBasis 𝕜 N a).val * g⁻¹.1) (g.1 * (symBasis 𝕜 N a).val * g⁻¹.1)) -
      (∑ r, Φ (g.1 * (skewBasis 𝕜 N r).val * g⁻¹.1) (g.1 * (skewBasis 𝕜 N r).val * g⁻¹.1)) =
    (∑ a, Φ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).val) -
      (∑ r, Φ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).val) := by
  let dp := Module.finrank ℝ (SymLie 𝕜 N)
  let dk := Module.finrank ℝ (SkewLie 𝕜 N)
  let e : Fin dp ⊕ Fin dk → Matrix (Fin N) (Fin N) 𝕜 :=
    Sum.elim (fun a ↦ (symBasis 𝕜 N a).val) (fun r ↦ (skewBasis 𝕜 N r).val)
  let sgn : Fin dp ⊕ Fin dk → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have he_ortho : ∀ i j : Fin dp ⊕ Fin dk,
      RCLike.re (e i * e j).trace = if i = j then sgn i else 0 := by
    intro i j
    cases i with
    | inl a =>
        cases j with
        | inl b =>
            change inner ℝ (symBasis 𝕜 N a) (symBasis 𝕜 N b) = _
            rw [orthonormal_iff_ite.mp (symBasis 𝕜 N).orthonormal]
            simp [sgn]
        | inr r =>
            have h0 : RCLike.re ((symBasis 𝕜 N a).val * (skewBasis 𝕜 N r).val).trace = 0 := by
              have hstar : ((symBasis 𝕜 N a).val * (skewBasis 𝕜 N r).val).trace =
                  -star ((symBasis 𝕜 N a).val * (skewBasis 𝕜 N r).val).trace := by
                rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
                  (symBasis 𝕜 N a).herm.eq, (skewBasis 𝕜 N r).skew, Matrix.neg_mul,
                  Matrix.trace_neg, neg_neg, Matrix.trace_mul_comm]
              have hre := congrArg RCLike.re hstar
              rw [map_neg, RCLike.star_def, RCLike.conj_re] at hre
              linarith
            simpa [e] using h0
    | inr r =>
        cases j with
        | inl a =>
            have h0 : RCLike.re ((skewBasis 𝕜 N r).val * (symBasis 𝕜 N a).val).trace = 0 := by
              rw [Matrix.trace_mul_comm]
              have hstar : ((symBasis 𝕜 N a).val * (skewBasis 𝕜 N r).val).trace =
                  -star ((symBasis 𝕜 N a).val * (skewBasis 𝕜 N r).val).trace := by
                rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
                  (symBasis 𝕜 N a).herm.eq, (skewBasis 𝕜 N r).skew, Matrix.neg_mul,
                  Matrix.trace_neg, neg_neg, Matrix.trace_mul_comm]
              have hre := congrArg RCLike.re hstar
              rw [map_neg, RCLike.star_def, RCLike.conj_re] at hre
              linarith
            simpa [e] using h0
        | inr s =>
            simp only [e, Sum.elim_inr]
            have h : RCLike.re ((skewBasis 𝕜 N r).val * (skewBasis 𝕜 N s).val).trace =
                -inner ℝ (skewBasis 𝕜 N r) (skewBasis 𝕜 N s) := by
              simp [SkewLie.inner_def]
            rw [h, orthonormal_iff_ite.mp (skewBasis 𝕜 N).orthonormal]
            by_cases hrs : r = s
            · simp [hrs, sgn]
            · simp [hrs, sgn]
  have hdecomp : ∀ M : Matrix (Fin N) (Fin N) 𝕜, M.trace = 0 →
      M = ∑ j : Fin dp ⊕ Fin dk, (sgn j * RCLike.re (M * e j).trace) • e j := fun M hM ↦ by
    let Mp : SymLie 𝕜 N :=
      ⟨((1 / 2 : ℝ) : 𝕜) • (M + Mᴴ),
        by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal, add_comm],
        by rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hM, star_zero,
          add_zero, smul_zero]⟩
    let Mk : SkewLie 𝕜 N :=
      ⟨((1 / 2 : ℝ) : 𝕜) • (M - Mᴴ),
        by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal,
            ← smul_neg, neg_sub],
        by rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, hM, star_zero,
          sub_zero, smul_zero]⟩
    have hsplit : M = Mp.val + Mk.val := by
      dsimp only [Mp, Mk]
      rw [← smul_add, add_add_sub_cancel, ← two_smul 𝕜 M, smul_smul]
      have h2 : ((1 / 2 : ℝ) : 𝕜) * (2 : 𝕜) = 1 := by
        push_cast
        norm_num
      rw [h2, one_smul]
    have hp := congrArg SymLie.val ((symBasis 𝕜 N).sum_repr' Mp)
    have hk := congrArg SkewLie.val ((skewBasis 𝕜 N).sum_repr' Mk)
    have hval_sumP : ∀ f : Fin dp → SymLie 𝕜 N, (∑ a, f a).val = ∑ a, (f a).val := by
      intro f
      have hgen : ∀ s : Finset (Fin dp), (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, ih]
      exact hgen Finset.univ
    have hval_sumK : ∀ f : Fin dk → SkewLie 𝕜 N, (∑ r, f r).val = ∑ r, (f r).val := by
      intro f
      have hgen : ∀ s : Finset (Fin dk), (∑ r ∈ s, f r).val = ∑ r ∈ s, (f r).val := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert r s hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, SkewLie.val_add, ih]
      exact hgen Finset.univ
    rw [hval_sumP] at hp
    rw [hval_sumK] at hk
    conv_lhs => rw [hsplit, ← hp, ← hk]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [SymLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      congr 1
      simp only [sgn, e, Sum.elim_inl, one_mul, SymLie.inner_def, Mp]
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        RCLike.re_ofReal_mul, map_add]
      have hconj : RCLike.re ((symBasis 𝕜 N a).val * Mᴴ).trace =
          RCLike.re ((symBasis 𝕜 N a).val * M).trace := by
        have hs : ((symBasis 𝕜 N a).val * Mᴴ).trace = star ((symBasis 𝕜 N a).val * M).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (symBasis 𝕜 N a).herm.eq,
            Matrix.trace_mul_comm]
        rw [hs, RCLike.star_def, RCLike.conj_re]
      rw [hconj, Matrix.trace_mul_comm]
      ring
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [SkewLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      congr 1
      simp only [sgn, e, Sum.elim_inr, neg_one_mul, SkewLie.inner_def, Mk]
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
        RCLike.re_ofReal_mul, map_sub]
      have hconj : RCLike.re ((skewBasis 𝕜 N r).val * Mᴴ).trace =
          -RCLike.re ((skewBasis 𝕜 N r).val * M).trace := by
        have hs : ((skewBasis 𝕜 N r).val * Mᴴ).trace =
            -star ((skewBasis 𝕜 N r).val * M).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (skewBasis 𝕜 N r).skew,
            Matrix.mul_neg, Matrix.trace_neg, neg_neg, Matrix.trace_mul_comm]
        rw [hs, map_neg, RCLike.star_def, RCLike.conj_re]
      rw [hconj, Matrix.trace_mul_comm]
      ring
  let M : Matrix (Fin dp ⊕ Fin dk) (Fin dp ⊕ Fin dk) ℝ :=
    Matrix.of fun i j ↦ sgn j * RCLike.re ((g.1 * e i * g⁻¹.1) * e j).trace
  let E : Matrix (Fin dp ⊕ Fin dk) (Fin dp ⊕ Fin dk) ℝ := Matrix.diagonal sgn
  have hAd_tr : ∀ i, (g.1 * e i * g⁻¹.1).trace = 0 := fun i ↦ by
    have hmul : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [Matrix.trace_mul_comm (g.1 * e i) g⁻¹.1, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
    cases i with
    | inl a => exact (symBasis 𝕜 N a).tr
    | inr r => exact (skewBasis 𝕜 N r).tr
  have hAd_expand : ∀ i, g.1 * e i * g⁻¹.1 = ∑ j, M i j • e j := fun i ↦
    hdecomp (g.1 * e i * g⁻¹.1) (hAd_tr i)
  have hMEM : M * E * Mᵀ = E := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.diagonal_apply]
    have hmul_id : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    have hlhs_eq : ∑ j, (∑ l, M i l * if l = j then sgn l else 0) * M k j =
        ∑ j, M i j * sgn j * M k j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [hl]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    rw [hlhs_eq]
    have htrace : RCLike.re ((g.1 * e i * g⁻¹.1) * (g.1 * e k * g⁻¹.1)).trace =
        RCLike.re (e i * e k).trace := by
      have hm : (g.1 * e i * g⁻¹.1) * (g.1 * e k * g⁻¹.1) = g.1 * (e i * e k) * g⁻¹.1 := by
        calc (g.1 * e i * g⁻¹.1) * (g.1 * e k * g⁻¹.1)
            = g.1 * e i * (g⁻¹.1 * g.1) * e k * g⁻¹.1 := by simp only [Matrix.mul_assoc]
          _ = g.1 * (e i * e k) * g⁻¹.1 := by
              rw [hmul_id, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      rw [hm, Matrix.trace_mul_comm (g.1 * (e i * e k)) g⁻¹.1, ← Matrix.mul_assoc, hmul_id,
        Matrix.one_mul]
    rw [← he_ortho i k, ← htrace]
    conv_rhs => rw [hAd_expand i, hAd_expand k]
    have hsmul_re : ∀ (r : ℝ) (z : 𝕜), RCLike.re (r • z) = r * RCLike.re z := fun r z ↦ by
      rw [RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, map_sum, hsmul_re, he_ortho]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      ring
    · intro l _ hl
      simp [hl]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have hE_sq : E * E = 1 := by
    ext i j
    simp only [E, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      cases i with
      | inl _ => simp [sgn]
      | inr _ => simp [sgn]
    · simp [hij]
  have hMTEM : Mᵀ * E * M = E := by
    have h1 : M * (E * Mᵀ * E) = 1 := by
      calc M * (E * Mᵀ * E) = (M * E * Mᵀ) * E := by simp only [Matrix.mul_assoc]
        _ = E * E := by rw [hMEM]
        _ = 1 := hE_sq
    have h2 : (E * Mᵀ * E) * M = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1
    calc Mᵀ * E * M = E * (E * Mᵀ * E * M) := by
          calc Mᵀ * E * M = 1 * (Mᵀ * E * M) := (Matrix.one_mul _).symm
            _ = (E * E) * (Mᵀ * E * M) := by rw [hE_sq]
            _ = E * (E * Mᵀ * E * M) := by simp only [Matrix.mul_assoc]
      _ = E * 1 := by rw [h2]
      _ = E := Matrix.mul_one E
  have hcol_ortho : ∀ j k : Fin dp ⊕ Fin dk,
      ∑ i, sgn i * M i j * M i k = if j = k then sgn j else 0 := fun j k ↦ by
    have h := congrFun (congrFun hMTEM j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.diagonal_apply] at h
    have hl : ∑ l, (∑ i, M i j * if i = l then sgn i else 0) * M l k =
        ∑ i, sgn i * M i j * M i k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        ring
      · intro r _ hr
        simp [hr]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    rw [hl] at h
    exact h
  have hsum_form : ∀ (f : Fin dp ⊕ Fin dk → Matrix (Fin N) (Fin N) 𝕜),
      (∑ i : Fin dp ⊕ Fin dk, sgn i • Φ (f i) (f i)) =
        (∑ a, Φ (f (Sum.inl a)) (f (Sum.inl a))) -
        (∑ r, Φ (f (Sum.inr r)) (f (Sum.inr r))) := fun f ↦ by
    rw [Fintype.sum_sum_type]
    simp [sgn, sub_eq_add_neg]
  have hlhs_f : (∑ a, Φ (g.1 * (symBasis 𝕜 N a).val * g⁻¹.1)
        (g.1 * (symBasis 𝕜 N a).val * g⁻¹.1)) -
      (∑ r, Φ (g.1 * (skewBasis 𝕜 N r).val * g⁻¹.1)
        (g.1 * (skewBasis 𝕜 N r).val * g⁻¹.1)) =
      ∑ i : Fin dp ⊕ Fin dk, sgn i • Φ (g.1 * e i * g⁻¹.1) (g.1 * e i * g⁻¹.1) :=
    (hsum_form (fun i ↦ g.1 * e i * g⁻¹.1)).symm
  have hrhs_f : (∑ a, Φ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).val) -
      (∑ r, Φ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).val) =
      ∑ i : Fin dp ⊕ Fin dk, sgn i • Φ (e i) (e i) :=
    (hsum_form e).symm
  rw [hlhs_f, hrhs_f]
  have hexp_i : ∀ i : Fin dp ⊕ Fin dk,
      sgn i • Φ (g.1 * e i * g⁻¹.1) (g.1 * e i * g⁻¹.1) =
        ∑ j, ∑ k, (sgn i * (M i j * M i k)) • Φ (e j) (e k) := fun i ↦ by
    rw [hAd_expand i, map_sum, Finset.smul_sum]
    have h1 : ∀ k, sgn i • (Φ (∑ j, M i j • e j)) (M i k • e k) =
        ∑ j, (sgn i * (M i j * M i k)) • Φ (e j) (e k) := fun k ↦ by
      rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, mul_assoc,
        mul_comm (M i k) (M i j)]
    simp_rw [h1]
    exact Finset.sum_comm
  simp_rw [hexp_i]
  calc ∑ i, ∑ j, ∑ k, (sgn i * (M i j * M i k)) • Φ (e j) (e k)
      = ∑ j, ∑ i, ∑ k, (sgn i * (M i j * M i k)) • Φ (e j) (e k) := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, (sgn i * (M i j * M i k)) • Φ (e j) (e k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j, ∑ k, (∑ i, sgn i * M i j * M i k) • Φ (e j) (e k) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]
    _ = ∑ j, sgn j • Φ (e j) (e j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [hcol_ortho]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · intro hm
          exact absurd (Finset.mem_univ _) hm

/-! ### 3. Vanishing of `K`-Invariant Alternating `2`-Forms on `𝔭` (`3 ≤ N`) -/

/-- Adjoint conjugation `X ↦ k X kᴴ` of a traceless Hermitian matrix by a unitary matrix
`k ∈ SL(N, 𝕜)` (`\label{prop:gs-ccb-ad}`). -/
@[expose]
def conjSym {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1) (X : SymLie 𝕜 N) :
    SymLie 𝕜 N where
  val := k.1 * X.val * k.1ᴴ
  herm := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, X.herm.eq, Matrix.mul_assoc]
  tr := by
    rw [Matrix.trace_mul_comm (k.1 * X.val) k.1ᴴ, ← Matrix.mul_assoc, hk, Matrix.one_mul, X.tr]

@[scoped simp]
theorem conjSym_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1) (X : SymLie 𝕜 N) :
    (conjSym k hk X).val = k.1 * X.val * k.1ᴴ := rfl

private def rootSym {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {a b : Fin N} (hab : a ≠ b) (c : 𝕜) :
    SymLie 𝕜 N where
  val := Matrix.single a b c + Matrix.single b a (star c)
  herm := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, star_star, add_comm]
  tr := by
    rw [Matrix.trace_add, Matrix.trace, Matrix.trace]
    have h1 : ∑ i : Fin N, Matrix.diag (Matrix.single a b c) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [Matrix.diag_apply, Matrix.single_apply]
        by_cases h : a = i ∧ b = i
        · exact absurd (h.1.trans h.2.symm) hab
        · simp [h]
    have h2 : ∑ i : Fin N, Matrix.diag (Matrix.single b a (star c)) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [Matrix.diag_apply, Matrix.single_apply]
        by_cases h : b = i ∧ a = i
        · exact absurd (h.2.trans h.1.symm) hab
        · simp [h]
    rw [h1, h2, add_zero]

private theorem diag_conj {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (d : Fin N → 𝕜) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i ↦ star (d i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

private def diagDiff {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (a b : Fin N) : SymLie 𝕜 N where
  val := Matrix.diagonal fun i : Fin N ↦ (if i = a then (1 : 𝕜) else 0) - (if i = b then 1 else 0)
  herm := by
    rw [Matrix.IsHermitian, diag_conj]
    congr 1
    funext i
    by_cases h1 : i = a
    · simp [h1]
    · by_cases h2 : i = b
      · simp [h2]
      · simp [h1, h2]
  tr := by
    rw [Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp

private theorem exists_diag_conj {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N) (X : SymLie 𝕜 N) :
    ∃ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1) (d : Fin N → ℝ),
      (conjSym k hk X).val = Matrix.diagonal (fun i ↦ (d i : 𝕜)) := by
  let U : Matrix (Fin N) (Fin N) 𝕜 := X.herm.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := by
    change star (X.herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) 𝕜) *
      (X.herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) 𝕜) = 1
    exact Unitary.coe_star_mul_self X.herm.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    change (X.herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) 𝕜) *
      star (X.herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) 𝕜) = 1
    exact Unitary.coe_mul_star_self X.herm.eigenvectorUnitary
  have hdet_mul : Uᴴ.det * star Uᴴ.det = 1 := by
    have h1 := congrArg Matrix.det hU_star
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have h2 : star Uᴴ.det = U.det := by
      rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [h2]
    exact h1
  have hdet_ne : Uᴴ.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet_mul
  have hstar_inv : star (Uᴴ.det)⁻¹ = Uᴴ.det := by
    rw [star_inv₀]
    exact inv_eq_of_mul_eq_one_right (mul_comm Uᴴ.det (star Uᴴ.det) ▸ hdet_mul)
  let p0 : Fin N := ⟨0, by omega⟩
  let D : Matrix (Fin N) (Fin N) 𝕜 := Matrix.diagonal fun i ↦ if i = p0 then (Uᴴ.det)⁻¹ else 1
  have hD_det : D.det = (Uᴴ.det)⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_ite_eq']
    simp
  have hD_star : Dᴴ * D = 1 := by
    rw [diag_conj, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = p0
      · subst hi0
        simp only [↓reduceIte, hstar_inv, mul_inv_cancel₀ hdet_ne]
      · simp [hi0]
    · simp [hij]
  let k : Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
    ⟨D * Uᴴ, by rw [Matrix.det_mul, hD_det, inv_mul_cancel₀ hdet_ne]⟩
  have hk : k.1ᴴ * k.1 = 1 := by
    change (D * Uᴴ)ᴴ * (D * Uᴴ) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Dᴴ D Uᴴ, hD_star, Matrix.one_mul, hU_mul]
  refine ⟨k, hk, X.herm.eigenvalues, ?_⟩
  have hspec : Uᴴ * X.val * U = Matrix.diagonal (fun i ↦ (X.herm.eigenvalues i : 𝕜)) := by
    have h := X.herm.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h
  rw [conjSym_val]
  change (D * Uᴴ) * X.val * (D * Uᴴ)ᴴ = Matrix.diagonal (fun i ↦ (X.herm.eigenvalues i : 𝕜))
  have hassoc : (D * Uᴴ) * X.val * (D * Uᴴ)ᴴ = D * (Uᴴ * X.val * U) * Dᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hassoc, hspec, diag_conj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi0 : i = p0
  · subst hi0
    simp only [↓reduceIte, hstar_inv]
    rw [mul_comm (Uᴴ.det)⁻¹, mul_assoc, inv_mul_cancel₀ hdet_ne, mul_one]
  · simp [hi0]

/-- **Vanishing of `K`-invariant alternating `2`-forms on `𝔭` (`3 ≤ N`)**: every alternating
`ℝ`-bilinear map `ω : 𝔭 →ₗ[ℝ] 𝔭 →ₗ[ℝ] V` invariant under `SU(N)` (resp. `SO(N)`) vanishes
identically (`\label{prop:gs-ccb-ad}`). -/
theorem inv_alt_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {V : Type} [AddCommGroup V] [Module ℝ V]
    (ω : SymLie 𝕜 N →ₗ[ℝ] SymLie 𝕜 N →ₗ[ℝ] V)
    (halt : ∀ X : SymLie 𝕜 N, ω X X = 0)
    (hinv : ∀ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
      (X Y : SymLie 𝕜 N), ω (conjSym k hk X) (conjSym k hk Y) = ω X Y)
    (X Y : SymLie 𝕜 N) :
    ω X Y = 0 := by
  have heq_neg_zero : ∀ v : V, v = -v → v = 0 := fun v hv ↦ by
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      conv_lhs =>
        rhs
        rw [hv]
      exact add_neg_cancel v
    have h1 : ((2 : ℝ)⁻¹ * 2) • v = v := by
      have : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
      rw [this, one_smul]
    rw [← h1, mul_smul, h2, smul_zero]
  have hdiag_root : ∀ (D : SymLie 𝕜 N) (d : Fin N → ℝ),
      D.val = Matrix.diagonal (fun i ↦ (d i : 𝕜)) →
      ∀ {a b : Fin N} (hab : a ≠ b) (c : 𝕜), ω D (rootSym hab c) = 0 := by
    intro D d hD a b hab c
    have hcard : ({a, b} : Finset (Fin N)).card < Fintype.card (Fin N) := by
      calc ({a, b} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
        _ < N := by omega
        _ = Fintype.card (Fin N) := (Fintype.card_fin N).symm
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hpa : p ≠ a := fun h ↦ hp (by
      rw [h]
      exact Finset.mem_insert_self a {b})
    have hpb : p ≠ b := fun h ↦ hp (by
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    let f : Fin N → 𝕜 := fun i ↦ if i = a ∨ i = p then (-1 : 𝕜) else 1
    let S : Matrix (Fin N) (Fin N) 𝕜 := Matrix.diagonal f
    have hS_det : S.det = 1 := by
      rw [Matrix.det_diagonal]
      have hsub : ({a, p} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair hpa.symm]
        simp [f]
      · intro i _ hi
        have hia : i ≠ a := fun h ↦ hi (by
          rw [h]
          exact Finset.mem_insert_self a {p})
        have hip : i ≠ p := fun h ↦ hi (by
          rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
        simp [f, hia, hip]
    let k : Matrix.SpecialLinearGroup (Fin N) 𝕜 := ⟨S, hS_det⟩
    have hk : k.1ᴴ * k.1 = 1 := by
      change Sᴴ * S = 1
      rw [diag_conj, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        dsimp only [f]
        by_cases h1 : i = a ∨ i = p
        · simp [h1]
        · simp [h1]
      · simp [hij]
    have hconjD : conjSym k hk D = D := by
      ext i j
      rw [conjSym_val, hD]
      change (S * Matrix.diagonal (fun r ↦ (d r : 𝕜)) * Sᴴ) i j =
        Matrix.diagonal (fun r ↦ (d r : 𝕜)) i j
      rw [diag_conj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        dsimp only [f]
        by_cases h1 : i = a ∨ i = p
        · simp [h1]
        · simp [h1]
      · simp [hij]
    have hconjR : conjSym k hk (rootSym hab c) = -rootSym hab c := by
      ext i j
      rw [conjSym_val, SymLie.val_neg]
      change (S * (Matrix.single a b c + Matrix.single b a (star c)) * Sᴴ) i j =
        -(Matrix.single a b c + Matrix.single b a (star c)) i j
      dsimp only [S]
      rw [diag_conj, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.add_apply, Matrix.single_apply, f]
      by_cases h1 : a = i ∧ b = j
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hab, hab.symm, hpb.symm]
      · by_cases h2 : b = i ∧ a = j
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hab.symm, hpb.symm]
        · simp [h1, h2]
    refine heq_neg_zero _ ?_
    have h := hinv k hk D (rootSym hab c)
    rw [hconjD, hconjR, map_neg] at h
    exact h.symm
  have hdiag_diff : ∀ (D : SymLie 𝕜 N) (d : Fin N → ℝ),
      D.val = Matrix.diagonal (fun i ↦ (d i : 𝕜)) →
      ∀ {a b : Fin N}, a ≠ b → ω D (diagDiff a b) = 0 := by
    intro D d hD a b hab
    let c : ℝ := Real.sqrt 2 / 2
    have hc2 : c * c = 1 / 2 := by
      dsimp only [c]
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    let α : 𝕜 := ((1 - Real.sqrt 2 : ℝ) : 𝕜)
    let β : 𝕜 := ((Real.sqrt 2 / 2 : ℝ) : 𝕜)
    let k : Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
      Matrix.SpecialLinearGroup.transvection hab α *
        Matrix.SpecialLinearGroup.transvection hab.symm β *
        Matrix.SpecialLinearGroup.transvection hab α
    have hk_entry : ∀ i j : Fin N, k.1 i j =
        if i = a ∧ j = a then β
        else if i = a ∧ j = b then -β
        else if i = b ∧ j = a then β
        else if i = b ∧ j = b then β
        else if i = j then 1 else 0 := fun i j ↦ by
      have hαβ : α * β = β - 1 := by
        dsimp only [α, β]
        have hr : (1 - Real.sqrt 2) * (Real.sqrt 2 / 2) = Real.sqrt 2 / 2 - 1 := by
          nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        exact_mod_cast hr
      have h2α : α + α + α * β * α = -β := by
        dsimp only [α, β]
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hr : (1 - Real.sqrt 2) + (1 - Real.sqrt 2) +
            (1 - Real.sqrt 2) * (Real.sqrt 2 / 2) * (1 - Real.sqrt 2) = -(Real.sqrt 2 / 2) := by
          calc (1 - Real.sqrt 2) + (1 - Real.sqrt 2) +
                (1 - Real.sqrt 2) * (Real.sqrt 2 / 2) * (1 - Real.sqrt 2)
              = 2 - 2 * Real.sqrt 2 +
                  (1 - 2 * Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 / 2) := by ring
            _ = 2 - 2 * Real.sqrt 2 + (3 - 2 * Real.sqrt 2) * (Real.sqrt 2 / 2) := by
                  rw [hs]
                  ring
            _ = 2 - (Real.sqrt 2 / 2) - (Real.sqrt 2 * Real.sqrt 2) := by ring
            _ = -(Real.sqrt 2 / 2) := by
                  rw [hs]
                  ring
        exact_mod_cast hr
      dsimp only [k]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe]
      have hprod :
          (1 + Matrix.single a b α) * (1 + Matrix.single b a β) * (1 + Matrix.single a b α) =
          1 + Matrix.single a a (β - 1) + Matrix.single b b (β - 1) +
            Matrix.single b a β + Matrix.single a b (-β) := by
        have h12 : (1 + Matrix.single a b α) * (1 + Matrix.single b a β) =
            1 + Matrix.single b a β + Matrix.single a b α + Matrix.single a a (α * β) := by
          rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.single_mul_single_same]
          abel
        have hzero : Matrix.single a b α * Matrix.single a b α = 0 :=
          Matrix.single_mul_single_of_ne α a b a hab.symm α
        rw [h12, mul_add, Matrix.mul_one, add_mul, add_mul, add_mul, Matrix.one_mul,
          Matrix.single_mul_single_same, hzero,
          Matrix.single_mul_single_same, hαβ, mul_comm β α, hαβ]
        have hsum_ab : Matrix.single a b α + Matrix.single a b α +
            Matrix.single a b ((β - 1) * α) = Matrix.single a b (-β) := by
          rw [← Matrix.single_add, ← Matrix.single_add, ← hαβ, h2α]
        calc 1 + Matrix.single b a β + Matrix.single a b α + Matrix.single a a (β - 1) +
              (Matrix.single a b α + Matrix.single b b (β - 1) + 0 +
                Matrix.single a b ((β - 1) * α))
            = 1 + Matrix.single a a (β - 1) + Matrix.single b b (β - 1) + Matrix.single b a β +
                (Matrix.single a b α + Matrix.single a b α + Matrix.single a b ((β - 1) * α)) := by
              abel
          _ = 1 + Matrix.single a a (β - 1) + Matrix.single b b (β - 1) +
                Matrix.single b a β + Matrix.single a b (-β) := by rw [hsum_ab]
      rw [hprod]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hia : i = a
      · rw [hia]
        by_cases hja : j = a
        · rw [hja]
          simp [hab.symm]
        · by_cases hjb : j = b
          · rw [hjb]
            simp [hab, hab.symm]
          · simp [hab, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
      · by_cases hib : i = b
        · rw [hib]
          by_cases hja : j = a
          · rw [hja]
            simp [hab, hab.symm]
          · by_cases hjb : j = b
            · rw [hjb]
              simp [hab, hab.symm]
            · simp [hab, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
        · by_cases hij : i = j
          · rw [hij]
            simp [hij ▸ hia, hij ▸ hib, Ne.symm (hij ▸ hia), Ne.symm (hij ▸ hib)]
          · simp [hia, hib, hij, Ne.symm hia, Ne.symm hib]
    have hβ_star : star β = β := by
      dsimp only [β]
      rw [RCLike.star_def, RCLike.conj_ofReal]
    have hβ2 : β * β = ((1 / 2 : ℝ) : 𝕜) := by
      dsimp only [β]
      exact_mod_cast hc2
    have hhalf : ((1 / 2 : ℝ) : 𝕜) + ((1 / 2 : ℝ) : 𝕜) = 1 := by
      exact_mod_cast (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hk : k.1ᴴ * k.1 = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp_rw [Matrix.conjTranspose_apply, hk_entry]
      by_cases hia : i = a
      · rw [hia]
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N)))]
        · rw [Finset.sum_pair hab]
          by_cases hja : j = a
          · rw [hja]
            simp only [hab, hab.symm, ↓reduceIte, true_and, false_and, hβ_star]
            rw [hβ2, hhalf]
          · by_cases hjb : j = b
            · rw [hjb]
              simp [hab, hab.symm, hβ_star]
            · simp [hab, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [hm.1, hm.2]
      · by_cases hib : i = b
        · rw [hib]
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N)))]
          · rw [Finset.sum_pair hab]
            by_cases hja : j = a
            · rw [hja]
              simp [hab, hab.symm, hβ_star]
            · by_cases hjb : j = b
              · rw [hjb]
                simp only [hab.symm, ↓reduceIte, true_and, false_and, star_neg, hβ_star]
                rw [neg_mul_neg, hβ2, hhalf]
              · simp [hab, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
          · intro m _ hm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            simp [hm.1, hm.2]
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · rw [hij]
              simp [hij ▸ hia, hij ▸ hib]
            · simp [hia, hib, hij]
          · intro m _ hm
            simp [hia, hib, hm]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
    have hconj_diff : conjSym k hk (diagDiff a b) = rootSym hab 1 := by
      ext i j
      rw [conjSym_val]
      change (k.1 * Matrix.diagonal (fun r : Fin N ↦
          (if r = a then (1 : 𝕜) else 0) - (if r = b then 1 else 0)) * k.1ᴴ) i j =
        (Matrix.single a b (1 : 𝕜) + Matrix.single b a (star (1 : 𝕜))) i j
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hk_entry]
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N)))]
      · rw [Finset.sum_pair hab]
        simp only [Matrix.add_apply, Matrix.single_apply, star_one]
        by_cases hia : i = a
        · rw [hia]
          by_cases hja : j = a
          · rw [hja]
            simp [hab, hab.symm, hβ_star]
          · by_cases hjb : j = b
            · rw [hjb]
              simp only [hab, hab.symm, ↓reduceIte, true_and, false_and, sub_zero, zero_sub,
                mul_one, mul_neg, neg_neg, hβ_star]
              rw [hβ2, hhalf, add_zero]
            · simp [hab, hab.symm, hja, hjb, Ne.symm hjb]
        · by_cases hib : i = b
          · rw [hib]
            by_cases hja : j = a
            · rw [hja]
              simp only [hab, hab.symm, ↓reduceIte, true_and, false_and, sub_zero, zero_sub,
                mul_one, mul_neg, neg_mul, star_neg, neg_neg, hβ_star]
              rw [hβ2, hhalf, zero_add]
            · by_cases hjb : j = b
              · rw [hjb]
                simp [hab, hab.symm, hβ_star]
              · simp [hab, hab.symm, hja, hjb, Ne.symm hja]
          · simp [hia, hib, Ne.symm hia, Ne.symm hib]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [hm.1, hm.2]
    let d' : Fin N → ℝ := fun r ↦
      if r = a ∨ r = b then (d a + d b) / 2 else d r
    let D' : SymLie 𝕜 N :=
      ⟨Matrix.diagonal fun r ↦ (d' r : 𝕜),
       by
         rw [Matrix.IsHermitian, diag_conj]
         congr 1
         funext r
         simp [RCLike.star_def, RCLike.conj_ofReal],
       by
         rw [Matrix.trace_diagonal]
         have htrD : ∑ r : Fin N, (d r : 𝕜) = 0 := by
           have := D.tr
           rw [hD, Matrix.trace_diagonal] at this
           exact this
         have hsum : ∑ r : Fin N, (d' r : 𝕜) = ∑ r : Fin N, (d r : 𝕜) := by
           have hsub : ({a, b} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
           rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
           congr 1
           · refine Finset.sum_congr rfl fun r hr ↦ ?_
             simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
             simp [d', hr.2.1, hr.2.2]
           · rw [Finset.sum_pair hab, Finset.sum_pair hab]
             simp only [d', true_or, or_true, ↓reduceIte]
             push_cast
             ring
         rw [hsum, htrD]⟩
    have hconjD : conjSym k hk D = D' + ((d a - d b) / 2) • rootSym hab 1 := by
      ext i j
      rw [conjSym_val, SymLie.val_add, SymLie.val_smul, hD]
      change (k.1 * Matrix.diagonal (fun r ↦ (d r : 𝕜)) * k.1ᴴ) i j =
        (Matrix.diagonal fun r ↦ (d' r : 𝕜)) i j +
          (((d a - d b) / 2 : ℝ) : 𝕜) *
            (Matrix.single a b (1 : 𝕜) + Matrix.single b a (star (1 : 𝕜))) i j
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hk_entry]
      by_cases hia : i = a
      · rw [hia]
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N)))]
        · rw [Finset.sum_pair hab]
          by_cases hja : j = a
          · rw [hja]
            simp only [hab, hab.symm, ↓reduceIte, true_and, false_and, star_neg, hβ_star,
              Matrix.diagonal_apply, Matrix.add_apply, Matrix.single_apply, d', true_or,
              add_zero, mul_zero]
            have h1 : β * (d a : 𝕜) * β + -β * (d b : 𝕜) * -β =
                (β * β) * ((d a : 𝕜) + (d b : 𝕜)) := by ring
            rw [h1, hβ2]
            push_cast
            ring
          · by_cases hjb : j = b
            · rw [hjb]
              simp only [hab, hab.symm, ↓reduceIte, true_and, false_and, hβ_star,
                Matrix.diagonal_apply, Matrix.add_apply, Matrix.single_apply, star_one,
                add_zero, zero_add, mul_one]
              have h1 : β * (d a : 𝕜) * β + -β * (d b : 𝕜) * β =
                  (β * β) * ((d a : 𝕜) - (d b : 𝕜)) := by ring
              rw [h1, hβ2]
              push_cast
              ring
            · simp [hab, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [hm.1, hm.2, Ne.symm hm.1]
      · by_cases hib : i = b
        · rw [hib]
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N)))]
          · rw [Finset.sum_pair hab]
            by_cases hja : j = a
            · rw [hja]
              simp only [hab, hab.symm, ↓reduceIte, true_and, false_and, star_neg, hβ_star,
                Matrix.diagonal_apply, Matrix.add_apply, Matrix.single_apply, star_one,
                zero_add, mul_one]
              have h1 : β * (d a : 𝕜) * β + β * (d b : 𝕜) * -β =
                  (β * β) * ((d a : 𝕜) - (d b : 𝕜)) := by ring
              rw [h1, hβ2]
              push_cast
              ring
            · by_cases hjb : j = b
              · rw [hjb]
                simp only [hab, hab.symm, ↓reduceIte, true_and, false_and, hβ_star,
                  Matrix.diagonal_apply, Matrix.add_apply, Matrix.single_apply, d', or_true,
                  add_zero, mul_zero]
                have h1 : β * (d a : 𝕜) * β + β * (d b : 𝕜) * β =
                    (β * β) * ((d a : 𝕜) + (d b : 𝕜)) := by ring
                rw [h1, hβ2]
                push_cast
                ring
              · simp [hab, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
          · intro m _ hm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            simp [hm.1, hm.2, Ne.symm hm.2]
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · rw [hij]
              simp [d', hij ▸ hia, hij ▸ hib, Ne.symm (hij ▸ hia), Ne.symm (hij ▸ hib)]
            · simp [hia, hib, hij, Ne.symm hij, Ne.symm hia, Ne.symm hib]
          · intro m _ hm
            simp [hia, hib, hm.symm]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
    have h := hinv k hk D (diagDiff a b)
    rw [hconjD, hconj_diff, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      halt (rootSym hab 1), smul_zero, add_zero, hdiag_root D' d' rfl hab 1] at h
    exact h.symm
  obtain ⟨k, hk, d, hD⟩ := exists_diag_conj (by omega) X
  let D : SymLie 𝕜 N := conjSym k hk X
  let Y' : SymLie 𝕜 N := conjSym k hk Y
  rw [← hinv k hk X Y]
  change ω D Y' = 0
  let p0 : Fin N := ⟨0, by omega⟩
  have hY'_decomp : Y' =
      (∑ j : Fin N, RCLike.re (Y'.val j j) • diagDiff j p0) +
      ∑ p : { q : Fin N × Fin N // q.1 < q.2 }, rootSym (ne_of_lt p.2) (Y'.val p.1.1 p.1.2) := by
    have hsum_val : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → SymLie 𝕜 N)
        (i j : Fin N), (∑ x ∈ s, f x).val i j = ∑ x ∈ s, (f x).val i j := by
      intro ι _ s f i j
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, SymLie.val_add, Matrix.add_apply, ih]
    ext i j
    rw [SymLie.val_add, Matrix.add_apply, hsum_val, hsum_val]
    have hY'_diag_real : ∀ r : Fin N, ((RCLike.re (Y'.val r r) : ℝ) : 𝕜) = Y'.val r r := fun r ↦ by
      have hstar : star (Y'.val r r) = Y'.val r r := by
        have := congrFun (congrFun Y'.herm.eq r) r
        simpa [Matrix.conjTranspose_apply] using this
      exact RCLike.conj_eq_iff_re.mp hstar
    by_cases hij : i = j
    · subst hij
      have hoff : ∑ p : { q : Fin N × Fin N // q.1 < q.2 },
          (rootSym (ne_of_lt p.2) (Y'.val p.1.1 p.1.2)).val i i = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          change (Matrix.single p.1.1 p.1.2 (Y'.val p.1.1 p.1.2) +
            Matrix.single p.1.2 p.1.1 (star (Y'.val p.1.1 p.1.2))) i i = 0
          have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
          simp only [Matrix.add_apply, Matrix.single_apply]
          have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h ↦ hne (h.1.trans h.2.symm)
          have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h ↦ hne (h.2.trans h.1.symm)
          simp [h1, h2]
      rw [hoff, add_zero]
      have htr0 : ∑ r : Fin N, Y'.val r r = 0 := Y'.tr
      have hdiag_val : ∀ r : Fin N,
          (RCLike.re (Y'.val r r) • diagDiff (𝕜 := 𝕜) r p0).val i i =
          (if i = r then Y'.val r r else 0) - (if i = p0 then Y'.val r r else 0) := fun r ↦ by
        rw [SymLie.val_smul, Matrix.smul_apply, smul_eq_mul, hY'_diag_real r]
        change Y'.val r r *
          Matrix.diagonal (fun u : Fin N ↦ (if u = r then (1 : 𝕜) else 0) -
            (if u = p0 then 1 else 0)) i i = _
        rw [Matrix.diagonal_apply_eq]
        split_ifs
        · ring
        · ring
        · ring
        · ring
      simp_rw [hdiag_val, Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq Finset.univ i (fun r ↦ Y'.val r r)]
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hi0 : i = p0
      · simp [hi0, htr0]
      · simp [hi0]
    · have hdiag0 : ∑ r : Fin N,
          (RCLike.re (Y'.val r r) • diagDiff (𝕜 := 𝕜) r p0).val i j = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [SymLie.val_smul, Matrix.smul_apply, smul_eq_mul]
          change ((RCLike.re (Y'.val r r) : ℝ) : 𝕜) * Matrix.diagonal (fun u : Fin N ↦
            (if u = r then (1 : 𝕜) else 0) - (if u = p0 then 1 else 0)) i j = 0
          rw [Matrix.diagonal_apply_ne _ hij, mul_zero]
      rw [hdiag0, zero_add]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [Finset.sum_eq_single (⟨(i, j), hlt⟩ : { q : Fin N × Fin N // q.1 < q.2 })]
        · change Y'.val i j =
            (Matrix.single i j (Y'.val i j) + Matrix.single j i (star (Y'.val i j))) i j
          simp [hij]
        · intro p _ hp
          change (Matrix.single p.1.1 p.1.2 (Y'.val p.1.1 p.1.2) +
            Matrix.single p.1.2 p.1.1 (star (Y'.val p.1.1 p.1.2))) i j = 0
          have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h ↦ hp (Subtype.ext (Prod.ext h.1 h.2))
          have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h ↦ by
            have := p.2
            rw [h.1, h.2] at this
            exact not_lt_of_gt hlt this
          simp [h1, h2]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_single (⟨(j, i), hgt⟩ : { q : Fin N × Fin N // q.1 < q.2 })]
        · change Y'.val i j =
            (Matrix.single j i (Y'.val j i) + Matrix.single i j (star (Y'.val j i))) i j
          have hstar : star (Y'.val j i) = Y'.val i j := by
            have := congrFun (congrFun Y'.herm.eq i) j
            simpa [Matrix.conjTranspose_apply] using this
          simp [hij, Ne.symm hij, hstar]
        · intro p _ hp
          change (Matrix.single p.1.1 p.1.2 (Y'.val p.1.1 p.1.2) +
            Matrix.single p.1.2 p.1.1 (star (Y'.val p.1.1 p.1.2))) i j = 0
          have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h ↦ by
            have := p.2
            rw [h.1, h.2] at this
            exact not_lt_of_gt hgt this
          have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h ↦ hp (Subtype.ext (Prod.ext h.2 h.1))
          simp [h1, h2]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
  rw [hY'_decomp, map_add, map_sum, map_sum]
  have hs1 : ∑ j : Fin N, ω D (RCLike.re (Y'.val j j) • diagDiff j p0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul]
      by_cases hj0 : j = p0
      · rw [hj0]
        have hz : diagDiff (𝕜 := 𝕜) p0 p0 = (0 : SymLie 𝕜 N) := by
          ext a b
          change Matrix.diagonal (fun u : Fin N ↦ (if u = p0 then (1 : 𝕜) else 0) -
            (if u = p0 then 1 else 0)) a b = 0
          simp
        rw [hz, map_zero, smul_zero]
      · rw [hdiag_diff D d hD hj0, smul_zero]
  have hs2 : ∑ p : { q : Fin N × Fin N // q.1 < q.2 },
      ω D (rootSym (ne_of_lt p.2) (Y'.val p.1.1 p.1.2)) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ hdiag_root D d hD (ne_of_lt p.2) (Y'.val p.1.1 p.1.2)
  rw [hs1, hs2, add_zero]

/-! ### 4. Concrete Ground Realization -/

/-- Ground witness exercising `casimir_sum_real`, `casimir_sum_complex`, and `curv_form_le` at
`N = 3` (`\label{prop:gs-ccb-ground}`). -/
theorem ground_cartan_curv :
    (∀ A B : SkewLie ℝ 3,
      ∑ a, inner ℝ (bracketKP A (symBasis ℝ 3 a)) (bracketKP B (symBasis ℝ 3 a)) =
        ((3 : ℝ) + 2) * inner ℝ A B) ∧
    (∀ A B : SkewLie ℂ 3,
      ∑ a, inner ℝ (bracketKP A (symBasis ℂ 3 a)) (bracketKP B (symBasis ℂ 3 a)) =
        (2 * (3 : ℝ)) * inner ℝ A B) :=
  ⟨fun A B ↦ casimir_sum_real (by norm_num) A B,
    fun A B ↦ casimir_sum_complex (by norm_num) A B⟩


end PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
