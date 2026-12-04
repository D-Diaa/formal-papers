/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe

import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Covariant Epstein-Zeta Exhaustion on the Archimedean Positive-Definite Cone

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`SiegelVoronoiFinite`, `ArchimedeanProductSiegel`, and `ProjectiveHaarBox`, the smooth
`SL_N(𝓞 F₀)`-invariant Epstein-zeta exhaustion `epsteinZeta` and smooth compactly-supported
cutoffs `epsteinCutoff R` on `ArchPosCone F₀ N`:

1. **Covariant Quadratic Form `epsteinQuad`**: defines `S_v(P) = ∑_w v_wᴴ P_w⁻¹ v_w` on nonzero
   integral vectors `v ∈ (Fin N → 𝓞 F₀) \ {0}`, proves strict positivity, `SL_N(𝓞 F₀)`-covariance
   `S_v(γ • P) = S_{γ⁻¹ v}(P)`, and the Cartan-frame derivative bound
   `|d(S_v)(q • I₀)[q V qᴴ]| ≤ ‖V‖ * S_v(q • I₀)`.
2. **`C¹` Epstein-Zeta Potential `epsteinZeta`**: proves uniform local summability and `C¹`
   regularity via `hasFDerivAt_tsum_of_isPreconnected` for exponent `D = N * [F₀ : ℚ] + 1`,
   `SL_N(𝓞 F₀)`-invariance, and the uniform logarithmic Cartan-frame gradient bound
   `|d(log Ψ)(q • I₀)[q V qᴴ]| ≤ D * ‖V‖`.
3. **Compactly-Supported Cutoff Family `epsteinCutoff R`**: defines
   `χ_R(P) = 1 - Real.smoothTransition (Real.log (Ψ P) / R - 1)`, proves `C¹` regularity,
   `SL_N(𝓞 F₀)`-invariance, `0 ≤ χ_R ≤ 1`, `χ_R → 1`, uniform `O(1/R)` Cartan-frame gradient
   bound, and compact support on `C.fundDom` via `cusp_archMat_eq_diag_mul_ratMat` and
   `compact_slBox`.

`\\label{sec:br-ez-main}`.
-/

public noncomputable section

open Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped BigOperators ComplexOrder ContDiff ENNReal InnerProductSpace Matrix MatrixGroups
  Matrix.Norms.L2Operator MatrixOrder NNReal NumberField
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.EpsteinZeta

/-! ### 1. Covariant Quadratic Form `epsteinQuad` & Lattice Summability -/

/-- Epstein exponent `D = N * [F₀ : ℚ] + 1` ensuring absolute convergence and `C¹` termwise
differentiability (`\label{def:br-ez-quad}`). -/
@[expose]
def epsteinExp (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) : ℕ :=
  N * Module.finrank ℚ F₀ + 1

section EpsteinQuad

variable {F₀ : Type} [Field F₀] {N : ℕ}

/-- Real-place embedding of an integral vector `v : Fin N → 𝓞 F₀` (`\label{def:br-ez-quad}`). -/
@[expose]
def realVec (w : RealPlace F₀) (v : Fin N → 𝓞 F₀) : Fin N → ℝ :=
  fun i ↦ realFieldHom w (algebraMap (𝓞 F₀) F₀ (v i))

/-- Vanishing of `realVec` on the zero vector (`\label{def:br-ez-quad}`). -/
@[simp]
theorem realVec_zero (w : RealPlace F₀) :
    realVec w (0 : Fin N → 𝓞 F₀) = 0 := by
  funext _
  change realFieldHom w (algebraMap (𝓞 F₀) F₀ 0) = 0
  rw [map_zero, map_zero]

/-- Complex-place embedding of an integral vector `v : Fin N → 𝓞 F₀`
(`\label{def:br-ez-quad}`). -/
@[expose]
def cpxVec (w : ComplexPlace F₀) (v : Fin N → 𝓞 F₀) : Fin N → ℂ :=
  fun i ↦ cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (v i))

/-- Vanishing of `cpxVec` on the zero vector (`\label{def:br-ez-quad}`). -/
@[simp]
theorem cpxVec_zero (w : ComplexPlace F₀) :
    cpxVec w (0 : Fin N → 𝓞 F₀) = 0 := by
  funext _
  change cpxFieldHom w (algebraMap (𝓞 F₀) F₀ 0) = 0
  rw [map_zero, map_zero]

variable [NumberField F₀]

/-- Ambient covariant quadratic form `S_v(P) = ∑_{w real} v_wᵀ (P_w)⁻¹ v_w +
2 ∑_{w cpx} Re(v_wᴴ (P_w)⁻¹ v_w)` on `ArchHermSpace F₀ N` using `Ring.inverse`
(`\label{def:br-ez-quad}`). -/
@[expose]
def epsteinQuadAmb (v : Fin N → 𝓞 F₀) (P : ArchHermSpace F₀ N) : ℝ :=
  (∑ w : RealPlace F₀, realVec w v ⬝ᵥ (Ring.inverse (P.1 w).1 *ᵥ realVec w v)) +
    2 * ∑ w : ComplexPlace F₀,
      Complex.re (star (cpxVec w v) ⬝ᵥ (Ring.inverse (P.2 w).1 *ᵥ cpxVec w v))

private theorem posDef_isUnit {𝕜 : Type*} [RCLike 𝕜] {M : Matrix (Fin N) (Fin N) 𝕜}
    (hM : M.PosDef) : IsUnit M := by
  obtain ⟨r, hr_pos, hdet⟩ := posDef_det_eq_algebraMap_pos hM
  have hne : M.det ≠ 0 := by
    rw [hdet]
    exact (map_ne_zero_iff (algebraMap ℝ 𝕜) (algebraMap ℝ 𝕜).injective).mpr hr_pos.ne'
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)

private theorem posDef_ringInverse_eq_inv {𝕜 : Type*} [RCLike 𝕜] {M : Matrix (Fin N) (Fin N) 𝕜}
    (hM : M.PosDef) : Ring.inverse M = M⁻¹ := by
  have hu : IsUnit M := posDef_isUnit hM
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
  calc Ring.inverse M = Ring.inverse M * 1 := (Matrix.mul_one _).symm
    _ = Ring.inverse M * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hdet]
    _ = (Ring.inverse M * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = M⁻¹ := by rw [Ring.inverse_mul_cancel _ hu, Matrix.one_mul]

private theorem realVec_mulVec (w : RealPlace F₀)
    (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (v : Fin N → 𝓞 F₀) :
    realVec w (γ.1 *ᵥ v) = ((archEmbed F₀ N γ).1 w).1 *ᵥ realVec w v := by
  funext i
  simp only [realVec, mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

private theorem cpxVec_mulVec (w : ComplexPlace F₀)
    (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (v : Fin N → 𝓞 F₀) :
    cpxVec w (γ.1 *ᵥ v) = ((archEmbed F₀ N γ).2 w).1 *ᵥ cpxVec w v := by
  funext i
  simp only [cpxVec, mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

private theorem ringInverse_conj_sl {𝕜 : Type*} [RCLike 𝕜]
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.PosDef) :
    Ring.inverse (g.1 * M * g.1ᴴ) = (g⁻¹).1ᴴ * Ring.inverse M * (g⁻¹).1 := by
  have hMu : IsUnit M := posDef_isUnit hM
  have hg1 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hg1' : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hg2 : g.1ᴴ * (g⁻¹).1ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hg1', Matrix.conjTranspose_one]
  have hprod : (g.1 * M * g.1ᴴ) * ((g⁻¹).1ᴴ * Ring.inverse M * (g⁻¹).1) = 1 := by
    calc g.1 * M * g.1ᴴ * ((g⁻¹).1ᴴ * Ring.inverse M * (g⁻¹).1)
        = g.1 * M * (g.1ᴴ * (g⁻¹).1ᴴ) * Ring.inverse M * (g⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = g.1 * (M * Ring.inverse M) * (g⁻¹).1 := by
            rw [hg2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = g.1 * (g⁻¹).1 := by rw [Ring.mul_inverse_cancel _ hMu, Matrix.mul_one]
      _ = 1 := hg1
  have hu : IsUnit (g.1 * M * g.1ᴴ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have h1 := congrArg Matrix.det hprod
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1)
  calc Ring.inverse (g.1 * M * g.1ᴴ)
      = Ring.inverse (g.1 * M * g.1ᴴ) * 1 := (Matrix.mul_one _).symm
    _ = Ring.inverse (g.1 * M * g.1ᴴ) *
          ((g.1 * M * g.1ᴴ) * ((g⁻¹).1ᴴ * Ring.inverse M * (g⁻¹).1)) := by
          rw [hprod]
    _ = (Ring.inverse (g.1 * M * g.1ᴴ) * (g.1 * M * g.1ᴴ)) *
          ((g⁻¹).1ᴴ * Ring.inverse M * (g⁻¹).1) := by
          simp only [Matrix.mul_assoc]
    _ = (g⁻¹).1ᴴ * Ring.inverse M * (g⁻¹).1 := by
          rw [Ring.inverse_mul_cancel _ hu, Matrix.one_mul]

/-- Exact covariance `S_v(q • P) = ∑_w (q_w⁻¹ v_w)ᴴ P_w⁻¹ (q_w⁻¹ v_w)` for `P = q • I₀`
(`\label{lem:br-ez-cov}`). -/
theorem epsteinQuadAmb_archConeAct_basepoint (v : Fin N → 𝓞 F₀) (q : ArchProd F₀ N) :
    epsteinQuadAmb v (archConeAct q (archConeBasepoint F₀ N)).1 =
      (∑ w : RealPlace F₀, ∑ i : Fin N, ‖((q.1 w)⁻¹.1 *ᵥ realVec w v) i‖ ^ 2) +
      2 * ∑ w : ComplexPlace F₀, ∑ i : Fin N, ‖((q.2 w)⁻¹.1 *ᵥ cpxVec w v) i‖ ^ 2 := by
  unfold epsteinQuadAmb
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    let qR : Matrix (Fin N) (Fin N) ℝ := (q.1 w)⁻¹.1
    have hinv : Ring.inverse ((archConeAct q (archConeBasepoint F₀ N)).1.1 w).1 = qRᴴ * qR := by
      have hact : ((archConeAct q (archConeBasepoint F₀ N)).1.1 w).1 =
          (q.1 w).1 * (1 : Matrix (Fin N) (Fin N) ℝ) * (q.1 w).1ᴴ := rfl
      rw [hact, ringInverse_conj_sl (q.1 w) (Matrix.PosDef.one (n := Fin N) (R := ℝ)),
        Ring.inverse_one, Matrix.mul_one]
    rw [hinv, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  · congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    let qC : Matrix (Fin N) (Fin N) ℂ := (q.2 w)⁻¹.1
    have hinv : Ring.inverse ((archConeAct q (archConeBasepoint F₀ N)).1.2 w).1 = qCᴴ * qC := by
      have hact : ((archConeAct q (archConeBasepoint F₀ N)).1.2 w).1 =
          (q.2 w).1 * (1 : Matrix (Fin N) (Fin N) ℂ) * (q.2 w).1ᴴ := rfl
      rw [hact, ringInverse_conj_sl (q.2 w) (Matrix.PosDef.one (n := Fin N) (R := ℂ)),
        Ring.inverse_one, Matrix.mul_one]
    rw [hinv, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
      dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, Complex.star_def]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact `SL_N(𝓞 F₀)`-covariance `S_v(γ • P) = S_{γ⁻¹ v}(P)` (`\label{prop:br-ez-cov}`). -/
theorem epsteinQuadAmb_archEmbed (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (v : Fin N → 𝓞 F₀) (P : ArchPosCone F₀ N) :
    epsteinQuadAmb v (archConeAct (archEmbed F₀ N γ) P).1 =
      epsteinQuadAmb ((γ⁻¹).1 *ᵥ v) P.1 := by
  unfold epsteinQuadAmb
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    let gR : Matrix (Fin N) (Fin N) ℝ := ((archEmbed F₀ N γ).1 w)⁻¹.1
    have hinv : Ring.inverse ((archConeAct (archEmbed F₀ N γ) P).1.1 w).1 =
        gRᴴ * Ring.inverse (P.1.1 w).1 * gR := by
      have hact : ((archConeAct (archEmbed F₀ N γ) P).1.1 w).1 =
          ((archEmbed F₀ N γ).1 w).1 * (P.1.1 w).1 * ((archEmbed F₀ N γ).1 w).1ᴴ := rfl
      rw [hact]; exact ringInverse_conj_sl ((archEmbed F₀ N γ).1 w) (P.2.1 w)
    rw [hinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp only [star_trivial]
    have hvec : gR *ᵥ realVec w v = realVec w ((γ⁻¹).1 *ᵥ v) := by
      have hinv_e : ((archEmbed F₀ N γ).1 w)⁻¹ = (archEmbed F₀ N γ⁻¹).1 w := by
        have := congrArg (fun g : ArchProd F₀ N ↦ g.1 w) (map_inv (archEmbed F₀ N) γ)
        exact this.symm
      dsimp only [gR]; rw [hinv_e, realVec_mulVec]
    rw [hvec]
  · congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    let gC : Matrix (Fin N) (Fin N) ℂ := ((archEmbed F₀ N γ).2 w)⁻¹.1
    have hinv : Ring.inverse ((archConeAct (archEmbed F₀ N γ) P).1.2 w).1 =
        gCᴴ * Ring.inverse (P.1.2 w).1 * gC := by
      have hact : ((archConeAct (archEmbed F₀ N γ) P).1.2 w).1 =
          ((archEmbed F₀ N γ).2 w).1 * (P.1.2 w).1 * ((archEmbed F₀ N γ).2 w).1ᴴ := rfl
      rw [hact]; exact ringInverse_conj_sl ((archEmbed F₀ N γ).2 w) (P.2.2 w)
    rw [hinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    have hvec : gC *ᵥ cpxVec w v = cpxVec w ((γ⁻¹).1 *ᵥ v) := by
      have hinv_e : ((archEmbed F₀ N γ).2 w)⁻¹ = (archEmbed F₀ N γ⁻¹).2 w := by
        have := congrArg (fun g : ArchProd F₀ N ↦ g.2 w) (map_inv (archEmbed F₀ N) γ)
        exact this.symm
      dsimp only [gC]; rw [hinv_e, cpxVec_mulVec]
    rw [hvec]

/-- Euclidean norm squared of a nonzero vector embedded at all complex embeddings equals
`∑_{w real} ‖realVec w v‖² + 2 ∑_{w cpx} ‖cpxVec w v‖²` (`\label{lem:br-ez-norm}`). -/
private theorem sum_emb_normSq_eq (v : Fin N → 𝓞 F₀) :
    (∑ w : RealPlace F₀, ∑ i : Fin N, ‖realVec w v i‖ ^ 2) +
      2 * ∑ w : ComplexPlace F₀, ∑ i : Fin N, ‖cpxVec w v i‖ ^ 2 =
    ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2 := by
  classical
  have hcard : ∀ i : Fin N,
      (∑ w : RealPlace F₀, ‖realVec w v i‖ ^ 2) +
        2 * ∑ w : ComplexPlace F₀, ‖cpxVec w v i‖ ^ 2 =
      ∑ σ : F₀ →+* ℂ, ‖σ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2 := fun i ↦ by
    let x : F₀ := algebraMap (𝓞 F₀) F₀ (v i)
    have hfib : ∑ σ : F₀ →+* ℂ, ‖σ x‖ ^ 2 =
        ∑ p : InfinitePlace F₀,
          ∑ σ ∈ Finset.univ.filter fun σ : F₀ →+* ℂ ↦ InfinitePlace.mk σ = p, ‖σ x‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    have hterm : ∀ p : InfinitePlace F₀,
        ∑ σ ∈ Finset.univ.filter fun σ : F₀ →+* ℂ ↦ InfinitePlace.mk σ = p, ‖σ x‖ ^ 2 =
          (if p.IsReal then (1 : ℝ) else 2) * (p x) ^ 2 := fun p ↦ by
      have hconst : ∀ σ ∈ Finset.univ.filter fun σ : F₀ →+* ℂ ↦ InfinitePlace.mk σ = p,
          ‖σ x‖ ^ 2 = (p x) ^ 2 := fun σ hσ ↦ by
        rw [← (Finset.mem_filter.mp hσ).2]; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      let σ₀ := InfinitePlace.embedding p
      have hmk0 : InfinitePlace.mk σ₀ = p := InfinitePlace.mk_embedding p
      have hcc : ∀ σ : F₀ →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) = σ :=
        fun σ ↦ RingHom.ext fun z ↦ Complex.conj_conj (σ z)
      by_cases hR : p.IsReal
      · simp only [hR, ↓reduceIte]
        have hset : (Finset.univ.filter fun σ : F₀ →+* ℂ ↦ InfinitePlace.mk σ = p) = {σ₀} := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [← hmk0, InfinitePlace.mk_eq_iff]
          have hreal : ComplexEmbedding.IsReal σ₀ := InfinitePlace.isReal_iff.mp hR
          constructor
          · rintro (rfl | h)
            · rfl
            · have hc := congrArg ComplexEmbedding.conjugate h
              rw [hcc, ComplexEmbedding.isReal_iff.mp hreal] at hc; exact hc
          · rintro rfl; exact Or.inl rfl
        rw [hset, Finset.card_singleton]; norm_num
      · simp only [hR, ↓reduceIte]
        have hne : σ₀ ≠ ComplexEmbedding.conjugate σ₀ := fun heq ↦ by
          have hreal : ComplexEmbedding.IsReal σ₀ := ComplexEmbedding.isReal_iff.mpr heq.symm
          exact hR (InfinitePlace.isReal_iff.mpr hreal)
        have hset : (Finset.univ.filter fun σ : F₀ →+* ℂ ↦ InfinitePlace.mk σ = p) =
            {σ₀, ComplexEmbedding.conjugate σ₀} := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rw [← hmk0, InfinitePlace.mk_eq_iff]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (by rw [← h, hcc])
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (hcc σ₀)
        rw [hset, Finset.card_pair hne]; norm_num
    rw [hfib]; simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : InfinitePlace F₀ ↦ p.IsReal)]
    congr 1
    · refine Finset.sum_bij (fun w _ ↦ w.1)
        (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ by simp only [w.2, ↓reduceIte, one_mul, realVec, realFieldHom_norm, x])
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun w _ ↦ w.1)
        (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          InfinitePlace.not_isReal_iff_isComplex.mpr w.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, InfinitePlace.not_isReal_iff_isComplex.mp (Finset.mem_filter.mp hp).2⟩,
          Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ by
          have hnr : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
          simp only [hnr, ↓reduceIte, cpxVec, cpxFieldHom_norm, x])
  rw [Finset.sum_comm (s := Finset.univ (α := RealPlace F₀)),
    Finset.sum_comm (s := Finset.univ (α := ComplexPlace F₀)),
    Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_comm (s := Finset.univ (α := F₀ →+* ℂ))]
  exact Finset.sum_congr rfl fun i _ ↦ hcard i

end EpsteinQuad

private theorem lattice_norm_lower_bound (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ∃ c₀ > 0, ∀ v : Fin N → 𝓞 F₀,
      c₀ * ∑ i : Fin N, ∑ b : Free.ChooseBasisIndex ℤ (𝓞 F₀),
        (((NumberField.integralBasis F₀).repr (algebraMap (𝓞 F₀) F₀ (v i)) b : ℝ) ^ 2) ≤
      ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2 := by
  classical
  let ι := Free.ChooseBasisIndex ℤ (𝓞 F₀)
  let B := NumberField.canonicalEmbedding.latticeBasis F₀
  let L : (ι → ℝ) →ₗ[ℝ] ((F₀ →+* ℂ) → ℂ) :=
    { toFun := fun a σ ↦ ∑ b : ι, (a b : ℂ) * B b σ
      map_add' := fun a₁ a₂ ↦ funext fun σ ↦ by
        simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ funext fun σ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.ofReal_mul, mul_assoc]
        rw [← Finset.mul_sum, Complex.real_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : ∑ b : ι, (a b : ℂ) • B b = 0 := by
      ext σ; simpa [L, Finset.sum_apply] using congrFun ha σ
    have hli := B.linearIndependent
    have hcoeff : ∀ b : ι, (a b : ℂ) = 0 := fun b ↦
      Fintype.linearIndependent_iff.mp hli (fun b ↦ (a b : ℂ)) h0 b
    funext b; exact Complex.ofReal_eq_zero.mp (hcoeff b)
  let f : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∑ σ : F₀ →+* ℂ, ‖L x.ofLp σ‖ ^ 2
  have hf_cont : Continuous f := by
    unfold f L
    fun_prop
  by_cases hι : Nonempty ι
  · let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := by
      let b₀ : ι := Classical.arbitrary ι
      refine ⟨EuclideanSpace.single b₀ 1, ?_⟩
      simp [S]
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
      hS_ne hf_cont.continuousOn
    have hf_pos : 0 < f x₀ := by
      have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀S
      have hLx_ne : L x₀.ofLp ≠ 0 := fun h ↦
        hx₀_ne (WithLp.ofLp_injective 2 (hL_inj (h.trans (map_zero L).symm)))
      obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, L x₀.ofLp σ₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hLx_ne (funext hall)
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hσ₀))
        (Finset.single_le_sum (f := fun σ ↦ ‖L x₀.ofLp σ‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ σ₀))
    refine ⟨f x₀, hf_pos, fun v ↦ ?_⟩
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let a : ι → ℝ := fun b ↦
      ((NumberField.integralBasis F₀).repr (algebraMap (𝓞 F₀) F₀ (v i)) b : ℝ)
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 a
    have hLa : ∀ σ : F₀ →+* ℂ, L a σ = σ (algebraMap (𝓞 F₀) F₀ (v i)) := fun σ ↦ by
      have hrep := NumberField.canonicalEmbedding.integralBasis_repr_apply F₀
        (algebraMap (𝓞 F₀) F₀ (v i))
      have hsum := congrFun (B.sum_repr (NumberField.canonicalEmbedding F₀
        (algebraMap (𝓞 F₀) F₀ (v i)))) σ
      rw [Finset.sum_apply] at hsum
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, a]
      congr 1
      dsimp only [B]; rw [hrep b, Complex.ofReal_ratCast]
    have hx_sq : ∑ b : ι, (a b) ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hx_sq]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu : (‖x‖⁻¹ • x) ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hxn.ne']
      have hmin : f x₀ ≤ f (‖x‖⁻¹ • x) := hx₀_min hu
      have hhom : f (‖x‖⁻¹ • x) = (‖x‖ ^ 2)⁻¹ * f x := by
        unfold f
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have h1 : L (‖x‖⁻¹ • x).ofLp σ = (‖x‖⁻¹ : ℝ) • L x.ofLp σ := by
          have := congrFun (L.map_smul ‖x‖⁻¹ x.ofLp) σ; exact this
        rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), mul_pow, inv_pow]
      rw [hhom] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
      rw [mul_assoc, mul_comm (f x), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 hxn.ne'), one_mul] at hmul
      refine hmul.trans_eq (Finset.sum_congr rfl fun σ _ ↦ ?_)
      rw [hLa σ]
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hE : IsEmpty ι := not_nonempty_iff.mp hι
    simp only [Fintype.sum_empty, Finset.sum_const_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem summable_lattice_pow {M : ℕ} :
    Summable (fun z : { z : Fin M → ℤ // z ≠ 0 } ↦
      ((∑ j : Fin M, (z.1 j : ℝ) ^ 2) ^ (-(M + 1 : ℝ)))) := by
  classical
  let shell (k : ℕ) : Finset (Fin M → ℤ) :=
    Fintype.piFinset fun _ : Fin M ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hcard : ∀ k : ℕ, (shell k).card = (2 * k + 1) ^ M := fun k ↦ by
    simp only [shell, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; omega
  have hshell_sum : ∀ k : ℕ, 1 ≤ k →
      ∑ z ∈ (shell k).filter (fun z ↦ ∃ j, (z j).natAbs = k),
          ((∑ j : Fin M, (z j : ℝ) ^ 2) ^ (-(M + 1 : ℝ))) ≤
        (3 : ℝ) ^ M * ((k : ℝ) ^ 2)⁻¹ := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ z : Fin M → ℤ, (∃ j, (z j).natAbs = k) →
        (∑ j : Fin M, (z j : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) ≤ ((k : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) := by
      rintro z ⟨j₀, hj₀⟩
      have hge : (k : ℝ) ^ 2 ≤ ∑ j : Fin M, (z j : ℝ) ^ 2 := by
        have hsq_z : ((z j₀).natAbs : ℝ) ^ 2 = (z j₀ : ℝ) ^ 2 := by
          rw [← sq_abs (z j₀ : ℝ), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have h1 : (k : ℝ) ^ 2 = (z j₀ : ℝ) ^ 2 := by rw [← hj₀]; exact hsq_z
        rw [h1]
        exact Finset.single_le_sum (f := fun j : Fin M ↦ (z j : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hk_pos) hge (neg_nonpos.mpr (by positivity))
    calc ∑ z ∈ (shell k).filter (fun z ↦ ∃ j, (z j).natAbs = k),
            (∑ j : Fin M, (z j : ℝ) ^ 2) ^ (-(M + 1 : ℝ))
        ≤ ∑ _z ∈ (shell k).filter (fun z ↦ ∃ j, (z j).natAbs = k),
            ((k : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) :=
            Finset.sum_le_sum fun z hz ↦ hterm z (Finset.mem_filter.mp hz).2
      _ ≤ ∑ _z ∈ shell k, ((k : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              Real.rpow_nonneg (sq_nonneg _) _
      _ = ((2 * k + 1 : ℕ) : ℝ) ^ M * ((k : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard k, Nat.cast_pow]
      _ ≤ (3 * (k : ℝ)) ^ M * ((k : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ M)
              (Real.rpow_nonneg (sq_nonneg _) _)
            have : (2 * k + 1 : ℕ) ≤ 3 * k := by omega
            exact_mod_cast this
      _ = (3 : ℝ) ^ M * ((k : ℝ) ^ M * ((k : ℝ) ^ (2 * (M + 1)))⁻¹) := by
            rw [mul_pow, mul_assoc]
            congr 2
            have hexp : ((2 : ℕ) : ℝ) * -((M : ℝ) + 1) = -((2 * (M + 1) : ℕ) : ℝ) := by
              push_cast; ring
            rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le, hexp,
              Real.rpow_neg hk_pos.le, Real.rpow_natCast]
      _ ≤ (3 : ℝ) ^ M * ((k : ℝ) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpow : (k : ℝ) ^ 2 * (k : ℝ) ^ M ≤ (k : ℝ) ^ (2 * (M + 1)) := by
              rw [← pow_add]
              exact pow_le_pow_right₀ (by exact_mod_cast hk : (1 : ℝ) ≤ k) (by omega)
            rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hk_pos _)]
            have h1 := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (sq_nonneg (k : ℝ)))
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hk_pos.ne'), one_mul] at h1
            linarith
  have hbound : ∀ s : Finset { z : Fin M → ℤ // z ≠ 0 },
      ∑ z ∈ s, ((∑ j : Fin M, (z.1 j : ℝ) ^ 2) ^ (-(M + 1 : ℝ))) ≤
        (3 : ℝ) ^ M * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ := fun s ↦ by
    have hsum2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    let K : ℕ := s.sup fun z ↦ Finset.univ.sup fun j : Fin M ↦ (z.1 j).natAbs
    have hmem : ∀ z ∈ s, ∃ k ∈ Finset.Icc 1 K,
        z.1 ∈ (shell k).filter fun w ↦ ∃ j, (w j).natAbs = k := by
      intro z hz
      let kz : ℕ := Finset.univ.sup fun j : Fin M ↦ (z.1 j).natAbs
      have hne0 : ∃ j : Fin M, z.1 j ≠ 0 := by
        by_contra hall; push Not at hall; exact z.2 (funext hall)
      obtain ⟨j₁, hj₁⟩ := hne0
      have hkz_pos : 1 ≤ kz := by
        have h1 : 1 ≤ (z.1 j₁).natAbs := Int.natAbs_pos.mpr hj₁
        exact h1.trans (Finset.le_sup (f := fun j : Fin M ↦ (z.1 j).natAbs) (Finset.mem_univ j₁))
      have hkz_le : kz ≤ K := Finset.le_sup (f := fun z : { z : Fin M → ℤ // z ≠ 0 } ↦
        Finset.univ.sup fun j : Fin M ↦ (z.1 j).natAbs) hz
      have hex_max : ∃ j : Fin M, (z.1 j).natAbs = kz := by
        have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨j₁, Finset.mem_univ j₁⟩
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun j ↦ (z.1 j).natAbs
        exact ⟨j, hj.symm⟩
      refine ⟨kz, Finset.mem_Icc.mpr ⟨hkz_pos, hkz_le⟩, Finset.mem_filter.mpr ⟨?_, hex_max⟩⟩
      rw [Fintype.mem_piFinset]
      intro j
      have hle : (z.1 j).natAbs ≤ kz := Finset.le_sup (f := fun j : Fin M ↦ (z.1 j).natAbs)
        (Finset.mem_univ j)
      rw [Finset.mem_Icc]
      have hab : |(z.1 j : ℤ)| ≤ (kz : ℤ) := by
        have : ((z.1 j).natAbs : ℤ) ≤ (kz : ℤ) := Int.ofNat_le.mpr hle
        simpa [Int.natCast_natAbs] using this
      exact abs_le.mp hab
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ)
        (fun k ↦ (shell k).filter fun w ↦ ∃ j, (w j).natAbs = k) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨hw₁s, j₁, hj₁⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨hw₂s, j₂, hj₂⟩ := Finset.mem_filter.mp hw₂
      have h12 : k₁ ≤ k₂ := by
        have hmem2 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw₂s) j₁)
        have hab : |(w j₁ : ℤ)| ≤ (k₂ : ℤ) := abs_le.mpr hmem2
        rw [← Int.natCast_natAbs, hj₁] at hab; exact_mod_cast hab
      have h21 : k₂ ≤ k₁ := by
        have hmem1 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw₁s) j₂)
        have hab : |(w j₂ : ℤ)| ≤ (k₁ : ℤ) := abs_le.mpr hmem1
        rw [← Int.natCast_natAbs, hj₂] at hab; exact_mod_cast hab
      exact hne (le_antisymm h12 h21)
    calc ∑ z ∈ s, (∑ j : Fin M, (z.1 j : ℝ) ^ 2) ^ (-(M + 1 : ℝ))
        = ∑ w ∈ s.image Subtype.val, (∑ j : Fin M, (w j : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) :=
            (Finset.sum_image (f := fun w : Fin M → ℤ ↦
              (∑ j : Fin M, (w j : ℝ) ^ 2) ^ (-(M + 1 : ℝ)))
              fun _ _ _ _ h ↦ Subtype.ext h).symm
      _ ≤ ∑ w ∈ (Finset.Icc 1 K).biUnion (fun k ↦ (shell k).filter fun w ↦ ∃ j, (w j).natAbs = k),
            (∑ j : Fin M, (w j : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
            intro w hw
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
            obtain ⟨k, hk, hwk⟩ := hmem z hz
            exact Finset.mem_biUnion.mpr ⟨k, hk, hwk⟩
      _ = ∑ k ∈ Finset.Icc 1 K, ∑ w ∈ (shell k).filter (fun w ↦ ∃ j, (w j).natAbs = k),
            (∑ j : Fin M, (w j : ℝ) ^ 2) ^ (-(M + 1 : ℝ)) :=
            Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (3 : ℝ) ^ M * ((k : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun k hk ↦ hshell_sum k (Finset.mem_Icc.mp hk).1
      _ = (3 : ℝ) ^ M * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 : ℝ) ^ M * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (hsum2.sum_le_tsum _ fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)) (by positivity)
  exact summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    hbound

/-- Summability of `(∑_σ ‖σ(v)‖₂²)^{-D}` over nonzero integral vectors `v ∈ (Fin N → 𝓞 F₀) \ {0}`
(`\label{lem:br-ez-sum}`). -/
theorem summable_emb_normSq_inv (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    Summable (fun v : { v : Fin N → 𝓞 F₀ // v ≠ 0 } ↦
      (∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2) ^
        (-(epsteinExp F₀ N : ℝ))) := by
  classical
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := lattice_norm_lower_bound F₀ N
  let ι := Free.ChooseBasisIndex ℤ (𝓞 F₀)
  have hcard : Fintype.card (Fin N × ι) = N * Module.finrank ℚ F₀ := by
    rw [Fintype.card_prod, Fintype.card_fin,
      ← Module.finrank_eq_card_basis (NumberField.integralBasis F₀)]
  let eIdx : Fin N × ι ≃ Fin (N * Module.finrank ℚ F₀) := Fintype.equivOfCardEq (by simp [hcard])
  let toZ (v : Fin N → 𝓞 F₀) : Fin (N * Module.finrank ℚ F₀) → ℤ := fun k ↦
    (NumberField.RingOfIntegers.basis F₀).repr (v (eIdx.symm k).1) (eIdx.symm k).2
  have htoZ_eq : ∀ (v : Fin N → 𝓞 F₀) (i : Fin N) (b : ι),
      ((NumberField.integralBasis F₀).repr (algebraMap (𝓞 F₀) F₀ (v i)) b : ℝ) =
        (toZ v (eIdx (i, b)) : ℝ) := fun v i b ↦ by
    dsimp only [toZ]
    rw [Equiv.symm_apply_apply]
    have hsum : algebraMap (𝓞 F₀) F₀ (v i) =
        ∑ c : ι, ((NumberField.RingOfIntegers.basis F₀).repr (v i) c : ℚ) •
          NumberField.integralBasis F₀ c := by
      conv_lhs => rw [← (NumberField.RingOfIntegers.basis F₀).sum_repr (v i)]
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [zsmul_eq_mul, map_mul, map_intCast, NumberField.integralBasis_apply, Algebra.smul_def,
        map_intCast]
    have hq : (NumberField.integralBasis F₀).repr (algebraMap (𝓞 F₀) F₀ (v i)) b =
        ((NumberField.RingOfIntegers.basis F₀).repr (v i) b : ℚ) := by
      have hrepr_eq : (NumberField.integralBasis F₀).repr (algebraMap (𝓞 F₀) F₀ (v i)) =
          Finsupp.equivFunOnFinite.symm
            (fun c ↦ ((NumberField.RingOfIntegers.basis F₀).repr (v i) c : ℚ)) := by
        apply (NumberField.integralBasis F₀).repr.symm.injective
        have h1 := Finsupp.sum_fintype
          (Finsupp.equivFunOnFinite.symm
            (fun c ↦ ((NumberField.RingOfIntegers.basis F₀).repr (v i) c : ℚ)))
          (fun c r ↦ r • NumberField.integralBasis F₀ c) (fun _ ↦ zero_smul ℚ _)
        rw [LinearEquiv.symm_apply_apply, hsum, Basis.repr_symm_apply,
          Finsupp.linearCombination_apply, h1]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      exact congrArg (fun f ↦ f b) hrepr_eq
    rw [hq]; norm_cast
  have htoZ_inj : Function.Injective toZ := fun v₁ v₂ h ↦ by
    funext i
    apply (NumberField.RingOfIntegers.basis F₀).repr.injective
    refine Finsupp.ext fun b ↦ ?_
    have h1 := congrFun h (eIdx (i, b))
    dsimp only [toZ] at h1
    rwa [Equiv.symm_apply_apply] at h1
  have htoZ_ne : ∀ v : { v : Fin N → 𝓞 F₀ // v ≠ 0 }, toZ v.1 ≠ 0 := fun v h0 ↦
    v.2 (htoZ_inj (h0.trans (funext fun k ↦ by simp [toZ])))
  let emb : { v : Fin N → 𝓞 F₀ // v ≠ 0 } → { z : Fin (N * Module.finrank ℚ F₀) → ℤ // z ≠ 0 } :=
    fun v ↦ ⟨toZ v.1, htoZ_ne v⟩
  have hemb_inj : Function.Injective emb := fun v₁ v₂ h ↦
    Subtype.ext (htoZ_inj (congrArg Subtype.val h))
  have hexp : -(epsteinExp F₀ N : ℝ) = -((N * Module.finrank ℚ F₀ : ℕ) + 1 : ℝ) := by
    unfold epsteinExp; push_cast; ring
  have hsum_Z : Summable (fun v : { v : Fin N → 𝓞 F₀ // v ≠ 0 } ↦
      c₀ ^ (-(epsteinExp F₀ N : ℝ)) *
        (∑ k : Fin (N * Module.finrank ℚ F₀), (toZ v.1 k : ℝ) ^ 2) ^
          (-(epsteinExp F₀ N : ℝ))) := by
    simp_rw [hexp]
    exact (Summable.comp_injective (summable_lattice_pow (M := N * Module.finrank ℚ F₀))
      hemb_inj).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    (fun v ↦ ?_) hsum_Z
  have hsq_eq : ∑ i : Fin N, ∑ b : ι,
        ((NumberField.integralBasis F₀).repr (algebraMap (𝓞 F₀) F₀ (v.1 i)) b : ℝ) ^ 2 =
      ∑ k : Fin (N * Module.finrank ℚ F₀), (toZ v.1 k : ℝ) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eIdx _ _ fun p ↦ ?_
    rw [htoZ_eq v.1 p.1 p.2]
  have hpos_z : 0 < ∑ k : Fin (N * Module.finrank ℚ F₀), (toZ v.1 k : ℝ) ^ 2 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, toZ v.1 k₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact htoZ_ne v (funext hall)
    have hk_pos : 0 < (toZ v.1 k₀ : ℝ) ^ 2 :=
      (sq_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk₀))).trans_eq (sq_abs _)
    exact lt_of_lt_of_le hk_pos
      (Finset.single_le_sum (f := fun k ↦ (toZ v.1 k : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
  have hge := hc₀ v.1
  rw [hsq_eq] at hge
  have hpow := Real.rpow_le_rpow_of_nonpos (z := -(epsteinExp F₀ N : ℝ))
    (mul_pos hc₀_pos hpos_z) hge (neg_nonpos.mpr (Nat.cast_nonneg _))
  rw [Real.mul_rpow hc₀_pos.le hpos_z.le] at hpow
  exact hpow

/-! ### 2. `C¹` Epstein-Zeta Potential & Uniform Logarithmic Cartan-Frame Gradient -/

section EpsteinZetaPotential

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Epstein-zeta potential `Ψ(P) = ∑'_{v ≠ 0} (S_v(P))^{-D}` on `ArchHermSpace F₀ N`
(`\label{def:br-ez-zeta}`). -/
@[expose]
def epsteinZeta (P : ArchHermSpace F₀ N) : ℝ :=
  ∑' v : { v : Fin N → 𝓞 F₀ // v ≠ 0 },
    (epsteinQuadAmb v.1 P) ^ (-(epsteinExp F₀ N : ℝ))

private theorem mat_quad_bound {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) (u : Fin N → 𝕜) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ ‖A‖ * ∑ i : Fin N, ‖u i‖ ^ 2 := by
  let xu : EuclideanSpace 𝕜 (Fin N) := WithLp.toLp 2 u
  have hsq : ∑ i : Fin N, ‖u i‖ ^ 2 = ‖xu‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
  rw [hsq]
  have hinner : star u ⬝ᵥ (A *ᵥ u) = inner 𝕜 xu (Matrix.toEuclideanCLM (𝕜 := 𝕜) A xu) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hinner]
  calc ‖inner 𝕜 xu (Matrix.toEuclideanCLM (𝕜 := 𝕜) A xu)‖
      ≤ ‖xu‖ * ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A xu‖ := norm_inner_le_norm _ _
    _ ≤ ‖xu‖ * (‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖ * ‖xu‖) :=
          mul_le_mul_of_nonneg_left
            ((Matrix.toEuclideanCLM (𝕜 := 𝕜) A).le_opNorm xu) (norm_nonneg _)
    _ = ‖A‖ * ‖xu‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

private theorem posDef_quad_lower_real {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hpd : A.PosDef) :
    ∃ c > 0, ∀ u : Fin N → ℝ, c * ∑ i : Fin N, ‖u i‖ ^ 2 ≤ u ⬝ᵥ (A *ᵥ u) := by
  by_cases hN0 : N = 0
  · subst hN0; exact ⟨1, one_pos, fun u ↦ by simp⟩
  · have _ : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
    let f : EuclideanSpace ℝ (Fin N) → ℝ := fun u ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
    have hf_c : Continuous f := by
      change Continuous fun u : EuclideanSpace ℝ (Fin N) ↦
        ∑ i : Fin N, u.ofLp i * ∑ j : Fin N, A i j * u.ofLp j
      fun_prop
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hN0⟩ 1, by simp⟩
      hf_c.continuousOn
    have hpos : 0 < f u₀ := by
      have hne : u₀.ofLp ≠ 0 := fun h ↦ by
        have : u₀ = 0 := WithLp.ofLp_injective 2 h; simp [this] at hu₀S
      simpa [f] using hpd.dotProduct_mulVec_pos hne
    refine ⟨f u₀, hpos, fun u ↦ ?_⟩
    let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u
    have hsq : ∑ i : Fin N, ‖u i‖ ^ 2 = ‖x‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
    rw [hsq]
    by_cases hx0 : x = 0
    · have hu0 : u = 0 := congrArg WithLp.ofLp hx0
      rw [hx0, hu0, norm_zero, zero_pow two_ne_zero, mul_zero]; simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hmin : f u₀ ≤ f (‖x‖⁻¹ • x) := hu₀_min (show ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 by
        simp [norm_smul, inv_mul_cancel₀ hxn.ne'])
      have hhom : f (‖x‖⁻¹ • x) = (‖x‖ ^ 2)⁻¹ * f x := by
        change (‖x‖⁻¹ • x.ofLp) ⬝ᵥ (A *ᵥ (‖x‖⁻¹ • x.ofLp)) =
          (‖x‖ ^ 2)⁻¹ * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hhom] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
      rw [mul_assoc, mul_comm (f x), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 hxn.ne'), one_mul] at hmul
      exact hmul

private theorem posDef_quad_lower_cpx {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hpd : A.PosDef) :
    ∃ c > 0, ∀ u : Fin N → ℂ, c * ∑ i : Fin N, ‖u i‖ ^ 2 ≤ Complex.re (star u ⬝ᵥ (A *ᵥ u)) := by
  by_cases hN0 : N = 0
  · subst hN0; exact ⟨1, one_pos, fun u ↦ by simp⟩
  · have _ : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
    let f : EuclideanSpace ℂ (Fin N) → ℝ := fun u ↦ Complex.re (star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp))
    have hf_c : Continuous f := by
      change Continuous fun u : EuclideanSpace ℂ (Fin N) ↦
        Complex.re (∑ i : Fin N, star (u.ofLp i) * ∑ j : Fin N, A i j * u.ofLp j)
      fun_prop
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin N)) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hN0⟩ 1, by simp⟩
      hf_c.continuousOn
    have hpos : 0 < f u₀ := by
      have hne : u₀.ofLp ≠ 0 := fun h ↦ by
        have : u₀ = 0 := WithLp.ofLp_injective 2 h; simp [this] at hu₀S
      exact (Complex.lt_def.mp (hpd.dotProduct_mulVec_pos hne)).1
    refine ⟨f u₀, hpos, fun u ↦ ?_⟩
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 u
    have hsq : ∑ i : Fin N, ‖u i‖ ^ 2 = ‖x‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
    rw [hsq]
    by_cases hx0 : x = 0
    · have hu0 : u = 0 := congrArg WithLp.ofLp hx0
      rw [hx0, hu0, norm_zero, zero_pow two_ne_zero, mul_zero]; simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hmin : f u₀ ≤ f (((‖x‖⁻¹ : ℝ) : ℂ) • x) :=
        hu₀_min (show ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere 0 1 by
          simp [norm_smul, inv_mul_cancel₀ hxn.ne'])
      have hhom : f (((‖x‖⁻¹ : ℝ) : ℂ) • x) = (‖x‖ ^ 2)⁻¹ * f x := by
        change Complex.re (star (((‖x‖⁻¹ : ℝ) : ℂ) • x.ofLp) ⬝ᵥ
            (A *ᵥ (((‖x‖⁻¹ : ℝ) : ℂ) • x.ofLp))) =
          (‖x‖ ^ 2)⁻¹ * Complex.re (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
          Complex.re_ofReal_mul]
        ring
      rw [hhom] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
      rw [mul_assoc, mul_comm (f x), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 hxn.ne'), one_mul] at hmul
      exact hmul

/-- Lower bound on `epsteinQuadAmb v P` uniformly on a ball around `P₀ ∈ archPosConeOpens F₀ N`
(`\label{lem:br-ez-local}`). -/
private theorem epsteinQuadAmb_local_lower_upper (P₀ : ArchPosCone F₀ N) :
    ∃ (r c_lo C_hi : ℝ), 0 < r ∧ 0 < c_lo ∧ 0 < C_hi ∧
      Metric.ball P₀.1 r ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∧
      ∀ x ∈ Metric.ball P₀.1 r,
        (∀ w : RealPlace F₀, ‖Ring.inverse (x.1 w).1‖ ≤ C_hi) ∧
        (∀ w : ComplexPlace F₀, ‖Ring.inverse (x.2 w).1‖ ≤ C_hi) ∧
        ∀ v : Fin N → 𝓞 F₀,
          c_lo * (∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2) ≤
            epsteinQuadAmb v x := by
  classical
  have hopen := (archPosConeOpens F₀ N).isOpen
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen P₀.1 P₀.2
  -- Continuous inverse on the cone gives uniform lower and upper bounds near `P₀`
  have hcont_invR : ∀ w : RealPlace F₀,
      ContinuousAt (fun x : ArchHermSpace F₀ N ↦ Ring.inverse (x.1 w).1) P₀.1 := fun w ↦ by
    have hinv : ContinuousAt Ring.inverse (P₀.1.1 w).1 := by
      simpa only [IsUnit.unit_spec] using
        (hasFDerivAt_ringInverse (𝕜 := ℝ) (posDef_isUnit (P₀.2.1 w)).unit).continuousAt
    exact ContinuousAt.comp (f := fun x : ArchHermSpace F₀ N ↦ (x.1 w).1) hinv
      ((CartanCoframe.selfAdjointValL ℝ N).comp
        (CartanCoframe.realPlaceProj w)).continuous.continuousAt
  have hcont_invC : ∀ w : ComplexPlace F₀,
      ContinuousAt (fun x : ArchHermSpace F₀ N ↦ Ring.inverse (x.2 w).1) P₀.1 := fun w ↦ by
    have hinv : ContinuousAt Ring.inverse (P₀.1.2 w).1 := by
      simpa only [IsUnit.unit_spec] using
        (hasFDerivAt_ringInverse (𝕜 := ℂ) (posDef_isUnit (P₀.2.2 w)).unit).continuousAt
    exact ContinuousAt.comp (f := fun x : ArchHermSpace F₀ N ↦ (x.2 w).1) hinv
      ((CartanCoframe.selfAdjointValL ℂ N).comp
        (CartanCoframe.cpxPlaceProj w)).continuous.continuousAt
  -- Positive-definite lower bound at `P₀`
  have hminR : ∀ w : RealPlace F₀, ∃ c > 0, ∀ u : Fin N → ℝ,
      c * ∑ i : Fin N, ‖u i‖ ^ 2 ≤ u ⬝ᵥ (Ring.inverse (P₀.1.1 w).1 *ᵥ u) := fun w ↦
    posDef_quad_lower_real (by rw [posDef_ringInverse_eq_inv (P₀.2.1 w)]; exact (P₀.2.1 w).inv)
  have hminC : ∀ w : ComplexPlace F₀, ∃ c > 0, ∀ u : Fin N → ℂ,
      c * ∑ i : Fin N, ‖u i‖ ^ 2 ≤
        Complex.re (star u ⬝ᵥ (Ring.inverse (P₀.1.2 w).1 *ᵥ u)) := fun w ↦
    posDef_quad_lower_cpx (by rw [posDef_ringInverse_eq_inv (P₀.2.2 w)]; exact (P₀.2.2 w).inv)
  choose cR hcR_pos hcR using hminR
  choose cC hcC_pos hcC using hminC
  let minR : ℝ := if hR : (Finset.univ : Finset (RealPlace F₀)).Nonempty then
    Finset.univ.inf' hR cR else 1
  let minC : ℝ := if hC : (Finset.univ : Finset (ComplexPlace F₀)).Nonempty then
    Finset.univ.inf' hC cC else 1
  have hminR_pos : 0 < minR := by
    dsimp only [minR]; split_ifs with hR
    · rw [Finset.lt_inf'_iff]; exact fun w _ ↦ hcR_pos w
    · exact one_pos
  have hminC_pos : 0 < minC := by
    dsimp only [minC]; split_ifs with hC
    · rw [Finset.lt_inf'_iff]; exact fun w _ ↦ hcC_pos w
    · exact one_pos
  let c₀ : ℝ := min minR minC
  have hc₀_pos : 0 < c₀ := lt_min hminR_pos hminC_pos
  have hle_cR : ∀ w : RealPlace F₀, c₀ ≤ cR w := fun w ↦ by
    refine (min_le_left _ _).trans ?_
    have hne : (Finset.univ : Finset (RealPlace F₀)).Nonempty := ⟨w, Finset.mem_univ w⟩
    simp only [minR, hne, ↓reduceDIte]
    exact Finset.inf'_le cR (Finset.mem_univ w)
  have hle_cC : ∀ w : ComplexPlace F₀, c₀ ≤ cC w := fun w ↦ by
    refine (min_le_right _ _).trans ?_
    have hne : (Finset.univ : Finset (ComplexPlace F₀)).Nonempty := ⟨w, Finset.mem_univ w⟩
    simp only [minC, hne, ↓reduceDIte]
    exact Finset.inf'_le cC (Finset.mem_univ w)
  -- Shrink ball so `‖Ring.inverse x_w - Ring.inverse P₀_w‖ ≤ c₀ / 2` at every place
  have hballR : ∀ w : RealPlace F₀, ∃ rR > 0, ∀ x ∈ Metric.ball P₀.1 rR,
      ‖Ring.inverse (x.1 w).1 - Ring.inverse (P₀.1.1 w).1‖ ≤ c₀ / 2 := fun w ↦ by
    obtain ⟨rR, hrR_pos, hrR⟩ :=
      Metric.continuousAt_iff.mp (hcont_invR w) (c₀ / 2) (half_pos hc₀_pos)
    exact ⟨rR, hrR_pos, fun x hx ↦ by rw [← dist_eq_norm]; exact (hrR hx).le⟩
  have hballC : ∀ w : ComplexPlace F₀, ∃ rC > 0, ∀ x ∈ Metric.ball P₀.1 rC,
      ‖Ring.inverse (x.2 w).1 - Ring.inverse (P₀.1.2 w).1‖ ≤ c₀ / 2 := fun w ↦ by
    obtain ⟨rC, hrC_pos, hrC⟩ :=
      Metric.continuousAt_iff.mp (hcont_invC w) (c₀ / 2) (half_pos hc₀_pos)
    exact ⟨rC, hrC_pos, fun x hx ↦ by rw [← dist_eq_norm]; exact (hrC hx).le⟩
  choose rR hrR_pos hrR using hballR
  choose rC hrC_pos hrC using hballC
  let rMinR : ℝ := if hR : (Finset.univ : Finset (RealPlace F₀)).Nonempty then
    Finset.univ.inf' hR rR else 1
  let rMinC : ℝ := if hC : (Finset.univ : Finset (ComplexPlace F₀)).Nonempty then
    Finset.univ.inf' hC rC else 1
  have hrMinR_pos : 0 < rMinR := by
    dsimp only [rMinR]; split_ifs with hR
    · rw [Finset.lt_inf'_iff]; exact fun w _ ↦ hrR_pos w
    · exact one_pos
  have hrMinC_pos : 0 < rMinC := by
    dsimp only [rMinC]; split_ifs with hC
    · rw [Finset.lt_inf'_iff]; exact fun w _ ↦ hrC_pos w
    · exact one_pos
  let r : ℝ := min r₁ (min rMinR rMinC)
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hrMinR_pos hrMinC_pos)
  let C_hi : ℝ := (∑ w : RealPlace F₀, ‖Ring.inverse (P₀.1.1 w).1‖) +
    (∑ w : ComplexPlace F₀, ‖Ring.inverse (P₀.1.2 w).1‖) + c₀ / 2 + 1
  have hChi_pos : 0 < C_hi := by
    have h1 : 0 ≤ ∑ w : RealPlace F₀, ‖Ring.inverse (P₀.1.1 w).1‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∑ w : ComplexPlace F₀, ‖Ring.inverse (P₀.1.2 w).1‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C_hi]; linarith
  refine ⟨r, c₀ / 2, C_hi, hr_pos, half_pos hc₀_pos, hChi_pos,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub, fun x hx ↦ ?_⟩
  have hxR : ∀ w : RealPlace F₀,
      ‖Ring.inverse (x.1 w).1 - Ring.inverse (P₀.1.1 w).1‖ ≤ c₀ / 2 := fun w ↦ by
    apply hrR w
    have hle : r ≤ rR w := (min_le_right _ _).trans ((min_le_left _ _).trans (by
      have hne : (Finset.univ : Finset (RealPlace F₀)).Nonempty := ⟨w, Finset.mem_univ w⟩
      simp only [rMinR, hne, ↓reduceDIte]; exact Finset.inf'_le rR (Finset.mem_univ w)))
    exact Metric.ball_subset_ball hle hx
  have hxC : ∀ w : ComplexPlace F₀,
      ‖Ring.inverse (x.2 w).1 - Ring.inverse (P₀.1.2 w).1‖ ≤ c₀ / 2 := fun w ↦ by
    apply hrC w
    have hle : r ≤ rC w := (min_le_right _ _).trans ((min_le_right _ _).trans (by
      have hne : (Finset.univ : Finset (ComplexPlace F₀)).Nonempty := ⟨w, Finset.mem_univ w⟩
      simp only [rMinC, hne, ↓reduceDIte]; exact Finset.inf'_le rC (Finset.mem_univ w)))
    exact Metric.ball_subset_ball hle hx
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun v ↦ ?_⟩
  · have htri : ‖Ring.inverse (x.1 w).1‖ ≤ ‖Ring.inverse (x.1 w).1 - Ring.inverse (P₀.1.1 w).1‖ +
        ‖Ring.inverse (P₀.1.1 w).1‖ := by
      have := norm_add_le
        (Ring.inverse (x.1 w).1 - Ring.inverse (P₀.1.1 w).1) (Ring.inverse (P₀.1.1 w).1)
      simpa using this
    have hsum : ‖Ring.inverse (P₀.1.1 w).1‖ ≤ ∑ w' : RealPlace F₀, ‖Ring.inverse (P₀.1.1 w').1‖ :=
      Finset.single_le_sum (f := fun w' : RealPlace F₀ ↦ ‖Ring.inverse (P₀.1.1 w').1‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ w)
    have h2 : 0 ≤ ∑ w' : ComplexPlace F₀, ‖Ring.inverse (P₀.1.2 w').1‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C_hi]; linarith [hxR w]
  · have htri : ‖Ring.inverse (x.2 w).1‖ ≤ ‖Ring.inverse (x.2 w).1 - Ring.inverse (P₀.1.2 w).1‖ +
        ‖Ring.inverse (P₀.1.2 w).1‖ := by
      have := norm_add_le
        (Ring.inverse (x.2 w).1 - Ring.inverse (P₀.1.2 w).1) (Ring.inverse (P₀.1.2 w).1)
      simpa using this
    have hsum : ‖Ring.inverse (P₀.1.2 w).1‖ ≤
        ∑ w' : ComplexPlace F₀, ‖Ring.inverse (P₀.1.2 w').1‖ :=
      Finset.single_le_sum (f := fun w' : ComplexPlace F₀ ↦ ‖Ring.inverse (P₀.1.2 w').1‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ w)
    have h1 : 0 ≤ ∑ w' : RealPlace F₀, ‖Ring.inverse (P₀.1.1 w').1‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C_hi]; linarith [hxC w]
  · rw [← sum_emb_normSq_eq v, mul_add, Finset.mul_sum, mul_left_comm, Finset.mul_sum]
    unfold epsteinQuadAmb
    refine add_le_add (Finset.sum_le_sum fun w _ ↦ ?_)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (by norm_num))
    · have hdiff : realVec w v ⬝ᵥ (Ring.inverse (x.1 w).1 *ᵥ realVec w v) -
          realVec w v ⬝ᵥ (Ring.inverse (P₀.1.1 w).1 *ᵥ realVec w v) =
          realVec w v ⬝ᵥ ((Ring.inverse (x.1 w).1 - Ring.inverse (P₀.1.1 w).1) *ᵥ realVec w v) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      have hbd := mat_quad_bound (Ring.inverse (x.1 w).1 - Ring.inverse (P₀.1.1 w).1) (realVec w v)
      rw [star_trivial, Real.norm_eq_abs, ← hdiff] at hbd
      have hpert : |realVec w v ⬝ᵥ (Ring.inverse (x.1 w).1 *ᵥ realVec w v) -
            realVec w v ⬝ᵥ (Ring.inverse (P₀.1.1 w).1 *ᵥ realVec w v)| ≤
          (c₀ / 2) * ∑ i : Fin N, ‖realVec w v i‖ ^ 2 :=
        hbd.trans (mul_le_mul_of_nonneg_right (hxR w) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hlow : c₀ * ∑ i : Fin N, ‖realVec w v i‖ ^ 2 ≤
          realVec w v ⬝ᵥ (Ring.inverse (P₀.1.1 w).1 *ᵥ realVec w v) :=
        (mul_le_mul_of_nonneg_right (hle_cR w) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (hcR w (realVec w v))
      linarith [(abs_le.mp hpert).1]
    · have hdiff : Complex.re (star (cpxVec w v) ⬝ᵥ (Ring.inverse (x.2 w).1 *ᵥ cpxVec w v)) -
          Complex.re (star (cpxVec w v) ⬝ᵥ (Ring.inverse (P₀.1.2 w).1 *ᵥ cpxVec w v)) =
          Complex.re (star (cpxVec w v) ⬝ᵥ
            ((Ring.inverse (x.2 w).1 - Ring.inverse (P₀.1.2 w).1) *ᵥ cpxVec w v)) := by
        rw [← Complex.sub_re, Matrix.sub_mulVec, dotProduct_sub]
      have hbd := (Complex.abs_re_le_norm _).trans
        (mat_quad_bound (Ring.inverse (x.2 w).1 - Ring.inverse (P₀.1.2 w).1) (cpxVec w v))
      rw [← hdiff] at hbd
      have hpert : |Complex.re (star (cpxVec w v) ⬝ᵥ (Ring.inverse (x.2 w).1 *ᵥ cpxVec w v)) -
            Complex.re (star (cpxVec w v) ⬝ᵥ (Ring.inverse (P₀.1.2 w).1 *ᵥ cpxVec w v))| ≤
          (c₀ / 2) * ∑ i : Fin N, ‖cpxVec w v i‖ ^ 2 :=
        hbd.trans (mul_le_mul_of_nonneg_right (hxC w) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hlow : c₀ * ∑ i : Fin N, ‖cpxVec w v i‖ ^ 2 ≤
          Complex.re (star (cpxVec w v) ⬝ᵥ (Ring.inverse (P₀.1.2 w).1 *ᵥ cpxVec w v)) :=
        (mul_le_mul_of_nonneg_right (hle_cC w) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (hcC w (cpxVec w v))
      linarith [(abs_le.mp hpert).1]

/-- Strict positivity of `epsteinQuadAmb v P` for `v ≠ 0` and `P : ArchPosCone F₀ N`
(`\label{lem:br-ez-pos}`). -/
theorem epsteinQuadAmb_pos {v : Fin N → 𝓞 F₀} (hv : v ≠ 0) (P : ArchPosCone F₀ N) :
    0 < epsteinQuadAmb v P.1 := by
  obtain ⟨r, c_lo, _, hr_pos, hclo_pos, _, _, hbd⟩ := epsteinQuadAmb_local_lower_upper P
  have hlow := (hbd P.1 (Metric.mem_ball_self hr_pos)).2.2 v
  have hne : ∃ i : Fin N, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  let σ₀ : F₀ →+* ℂ := Classical.arbitrary (F₀ →+* ℂ)
  have hσ_ne : σ₀ (algebraMap (𝓞 F₀) F₀ (v i₀)) ≠ 0 :=
    (map_ne_zero_iff σ₀ σ₀.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hi₀)
  have hpos : 0 < ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hσ_ne))
      ((Finset.single_le_sum (f := fun i : Fin N ↦ ‖σ₀ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans
        (Finset.single_le_sum (f := fun σ : F₀ →+* ℂ ↦
            ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ σ₀)))
  exact lt_of_lt_of_le (mul_pos hclo_pos hpos) hlow

private def realQuadBil (v : Fin N → 𝓞 F₀) (w : RealPlace F₀) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ →L[ℝ]
      ArchHermSpace F₀ N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ LinearMap.toContinuousLinearMap
            { toFun := fun V ↦ -(realVec w v ⬝ᵥ ((A * (V.1 w).1 * B) *ᵥ realVec w v))
              map_add' := fun V₁ V₂ ↦ by
                have hadd : ((V₁ + V₂).1 w).1 = (V₁.1 w).1 + (V₂.1 w).1 := rfl
                rw [hadd, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add,
                  neg_add]
              map_smul' := fun r V ↦ by
                have hsm : ((r • V).1 w).1 = r • (V.1 w).1 := rfl
                rw [hsm, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
                  smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_neg] }
          map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.ext fun V ↦ by
            simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk]
            rw [Matrix.mul_add, Matrix.add_mulVec, dotProduct_add, neg_add]
          map_smul' := fun r B ↦ ContinuousLinearMap.ext fun V ↦ by
            simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply, smul_eq_mul]
            rw [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_neg] }
      map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun B ↦ ContinuousLinearMap.ext fun V ↦ by
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add, neg_add]
      map_smul' := fun r A ↦ ContinuousLinearMap.ext fun B ↦ ContinuousLinearMap.ext fun V ↦ by
        simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply, smul_eq_mul]
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          mul_neg] }

private def cpxQuadBil (v : Fin N → 𝓞 F₀) (w : ComplexPlace F₀) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ →L[ℝ]
      ArchHermSpace F₀ N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ LinearMap.toContinuousLinearMap
            { toFun := fun V ↦ -(Complex.re (star (cpxVec w v) ⬝ᵥ
                  ((A * (V.2 w).1 * B) *ᵥ cpxVec w v)))
              map_add' := fun V₁ V₂ ↦ by
                have hadd : ((V₁ + V₂).2 w).1 = (V₁.2 w).1 + (V₂.2 w).1 := rfl
                rw [hadd, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add,
                  Complex.add_re, neg_add]
              map_smul' := fun r V ↦ by
                have hsm : ((r • V).2 w).1 = (r : ℂ) • (V.2 w).1 := by
                  ext i j; simp [Complex.real_smul]
                rw [hsm, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
                  smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, mul_neg] }
          map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.ext fun V ↦ by
            simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk]
            rw [Matrix.mul_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re, neg_add]
          map_smul' := fun r B ↦ ContinuousLinearMap.ext fun V ↦ by
            simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply, smul_eq_mul]
            have hsc : (r : ℝ) • B = (r : ℂ) • B := by ext i j; simp [Complex.real_smul]
            rw [hsc, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
              Complex.re_ofReal_mul, mul_neg] }
      map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun B ↦ ContinuousLinearMap.ext fun V ↦ by
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
          neg_add]
      map_smul' := fun r A ↦ ContinuousLinearMap.ext fun B ↦ ContinuousLinearMap.ext fun V ↦ by
        simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply, smul_eq_mul]
        have hsc : (r : ℝ) • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
        rw [hsc, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, Complex.re_ofReal_mul, mul_neg] }

/-- Explicit Fréchet derivative of `epsteinQuadAmb v` on `archPosConeOpens F₀ N`
(`\label{lem:br-ez-fderiv}`). -/
private def epsteinQuadDeriv (v : Fin N → 𝓞 F₀) (x : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N →L[ℝ] ℝ :=
  (∑ w : RealPlace F₀, realQuadBil v w (Ring.inverse (x.1 w).1) (Ring.inverse (x.1 w).1)) +
  (2 : ℝ) • ∑ w : ComplexPlace F₀,
    cpxQuadBil v w (Ring.inverse (x.2 w).1) (Ring.inverse (x.2 w).1)

private theorem hasFDerivAt_epsteinQuadAmb (v : Fin N → 𝓞 F₀) (P : ArchPosCone F₀ N) :
    HasFDerivAt (epsteinQuadAmb v) (epsteinQuadDeriv v P.1) P.1 := by
  have hR : ∀ w : RealPlace F₀,
      HasFDerivAt (fun x : ArchHermSpace F₀ N ↦
          realVec w v ⬝ᵥ (Ring.inverse (x.1 w).1 *ᵥ realVec w v))
        (realQuadBil v w (Ring.inverse (P.1.1 w).1) (Ring.inverse (P.1.1 w).1)) P.1 := fun w ↦ by
    let proj : ArchHermSpace F₀ N →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
      (Submodule.subtypeL _).comp
        ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℝ _ _))
    let evalQ : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ realVec w v ⬝ᵥ (A *ᵥ realVec w v)
        map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }
    have hu := posDef_isUnit (P.2.1 w)
    have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
    have hcomp := (evalQ.hasFDerivAt.comp _ (hinv.comp P.1 proj.hasFDerivAt))
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
    have hu_inv : (↑hu.unit⁻¹ : Matrix (Fin N) (Fin N) ℝ) = Ring.inverse (P.1.1 w).1 :=
      (Ring.inverse_of_isUnit hu).symm
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, map_neg, hu_inv, evalQ, proj, realQuadBil,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype]
  have hC : ∀ w : ComplexPlace F₀,
      HasFDerivAt (fun x : ArchHermSpace F₀ N ↦
          Complex.re (star (cpxVec w v) ⬝ᵥ (Ring.inverse (x.2 w).1 *ᵥ cpxVec w v)))
        (cpxQuadBil v w (Ring.inverse (P.1.2 w).1) (Ring.inverse (P.1.2 w).1)) P.1 := fun w ↦ by
    let proj : ArchHermSpace F₀ N →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
      (Submodule.subtypeL _).comp
        ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.snd ℝ _ _))
    let evalQ : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Complex.re (star (cpxVec w v) ⬝ᵥ (A *ᵥ cpxVec w v))
        map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
        map_smul' := fun r A ↦ by
          have hsc : (r : ℝ) • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
          rw [hsc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl }
    have hu := posDef_isUnit (P.2.2 w)
    have hinv := (hasFDerivAt_ringInverse (𝕜 := ℂ) hu.unit).restrictScalars ℝ
    have hcomp := (evalQ.hasFDerivAt.comp _ (hinv.comp P.1 proj.hasFDerivAt))
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
    have hu_inv : (↑hu.unit⁻¹ : Matrix (Fin N) (Fin N) ℂ) = Ring.inverse (P.1.2 w).1 :=
      (Ring.inverse_of_isUnit hu).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      neg_apply, ContinuousLinearMap.mulLeftRight_apply, map_neg, hu_inv,
      evalQ, proj, cpxQuadBil, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype]
  unfold epsteinQuadAmb epsteinQuadDeriv
  exact (HasFDerivAt.fun_sum fun w _ ↦ hR w).add
    ((HasFDerivAt.fun_sum fun w _ ↦ hC w).const_smul (2 : ℝ))

/-- Exact Cartan-frame derivative bound `|d(S_v)(q • I₀)[archHermAct q V]| ≤ ‖V‖ * S_v(q • I₀)`
(`\label{lem:br-ez-frame-deriv}`). -/
private theorem abs_epsteinQuadDeriv_archHermAct_le (v : Fin N → 𝓞 F₀)
    (q : ArchProd F₀ N) (V : ArchHermSpace F₀ N) :
    |epsteinQuadDeriv v (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q V)| ≤
      ‖V‖ * epsteinQuadAmb v (archConeAct q (archConeBasepoint F₀ N)).1 := by
  rw [epsteinQuadAmb_archConeAct_basepoint v q, mul_add, Finset.mul_sum, mul_left_comm,
    Finset.mul_sum]
  unfold epsteinQuadDeriv
  simp only [add_apply, _root_.smul_apply, sum_apply, realQuadBil, cpxQuadBil,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [abs_neg]
    let qR : Matrix (Fin N) (Fin N) ℝ := (q.1 w)⁻¹.1
    have hinv : Ring.inverse ((archConeAct q (archConeBasepoint F₀ N)).1.1 w).1 = qRᴴ * qR := by
      have hact : ((archConeAct q (archConeBasepoint F₀ N)).1.1 w).1 =
          (q.1 w).1 * (1 : Matrix (Fin N) (Fin N) ℝ) * (q.1 w).1ᴴ := rfl
      rw [hact, ringInverse_conj_sl (q.1 w) (Matrix.PosDef.one (n := Fin N) (R := ℝ)),
        Ring.inverse_one, Matrix.mul_one]
    have hsimp : Ring.inverse ((archConeAct q (archConeBasepoint F₀ N)).1.1 w).1 *
          ((archHermAct q V).1 w).1 *
          Ring.inverse ((archConeAct q (archConeBasepoint F₀ N)).1.1 w).1 =
        qRᴴ * (V.1 w).1 * qR := by
      rw [hinv]
      have hVact : ((archHermAct q V).1 w).1 = (q.1 w).1 * (V.1 w).1 * (q.1 w).1ᴴ := rfl
      rw [hVact]
      have hg1 : qR * (q.1 w).1 = 1 := congrArg Subtype.val (inv_mul_cancel (q.1 w))
      have hg2 : (q.1 w).1ᴴ * qRᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hg1, Matrix.conjTranspose_one]
      calc qRᴴ * qR * ((q.1 w).1 * (V.1 w).1 * (q.1 w).1ᴴ) * (qRᴴ * qR)
          = qRᴴ * ((qR * (q.1 w).1) * (V.1 w).1 * ((q.1 w).1ᴴ * qRᴴ)) * qR := by
              simp only [Matrix.mul_assoc]
        _ = qRᴴ * (V.1 w).1 * qR := by rw [hg1, hg2, Matrix.one_mul, Matrix.mul_one]
    rw [hsimp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_conjTranspose]
    simp only [star_trivial]
    have hbd := mat_quad_bound (V.1 w).1 (qR *ᵥ realVec w v)
    rw [star_trivial, Real.norm_eq_abs] at hbd
    have hVn : ‖(V.1 w).1‖ ≤ ‖V‖ := (norm_le_pi_norm V.1 w).trans (norm_fst_le V)
    exact hbd.trans (mul_le_mul_of_nonneg_right hVn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)) (by norm_num)
    rw [abs_neg]
    let qC : Matrix (Fin N) (Fin N) ℂ := (q.2 w)⁻¹.1
    have hinv : Ring.inverse ((archConeAct q (archConeBasepoint F₀ N)).1.2 w).1 = qCᴴ * qC := by
      have hact : ((archConeAct q (archConeBasepoint F₀ N)).1.2 w).1 =
          (q.2 w).1 * (1 : Matrix (Fin N) (Fin N) ℂ) * (q.2 w).1ᴴ := rfl
      rw [hact, ringInverse_conj_sl (q.2 w) (Matrix.PosDef.one (n := Fin N) (R := ℂ)),
        Ring.inverse_one, Matrix.mul_one]
    have hsimp : Ring.inverse ((archConeAct q (archConeBasepoint F₀ N)).1.2 w).1 *
          ((archHermAct q V).2 w).1 *
          Ring.inverse ((archConeAct q (archConeBasepoint F₀ N)).1.2 w).1 =
        qCᴴ * (V.2 w).1 * qC := by
      rw [hinv]
      have hVact : ((archHermAct q V).2 w).1 = (q.2 w).1 * (V.2 w).1 * (q.2 w).1ᴴ := rfl
      rw [hVact]
      have hg1 : qC * (q.2 w).1 = 1 := congrArg Subtype.val (inv_mul_cancel (q.2 w))
      have hg2 : (q.2 w).1ᴴ * qCᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hg1, Matrix.conjTranspose_one]
      calc qCᴴ * qC * ((q.2 w).1 * (V.2 w).1 * (q.2 w).1ᴴ) * (qCᴴ * qC)
          = qCᴴ * ((qC * (q.2 w).1) * (V.2 w).1 * ((q.2 w).1ᴴ * qCᴴ)) * qC := by
              simp only [Matrix.mul_assoc]
        _ = qCᴴ * (V.2 w).1 * qC := by rw [hg1, hg2, Matrix.one_mul, Matrix.mul_one]
    rw [hsimp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
    have hbd := (Complex.abs_re_le_norm _).trans (mat_quad_bound (V.2 w).1 (qC *ᵥ cpxVec w v))
    have hVn : ‖(V.2 w).1‖ ≤ ‖V‖ := (norm_le_pi_norm V.2 w).trans (norm_snd_le V)
    exact hbd.trans (mul_le_mul_of_nonneg_right hVn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Summability, positivity, and `SL_N(𝓞 F₀)`-invariance of `epsteinZeta`
(`\label{prop:br-ez-zeta}`). -/
theorem epsteinZeta_summable (P : ArchPosCone F₀ N) :
    Summable (fun v : { v : Fin N → 𝓞 F₀ // v ≠ 0 } ↦
      (epsteinQuadAmb v.1 P.1) ^ (-(epsteinExp F₀ N : ℝ))) := by
  obtain ⟨r, c_lo, _, hr_pos, hclo_pos, _, _, hbd⟩ := epsteinQuadAmb_local_lower_upper P
  have hsum := (summable_emb_normSq_inv F₀ N).mul_left (c_lo ^ (-(epsteinExp F₀ N : ℝ)))
  refine Summable.of_nonneg_of_le (fun v ↦ Real.rpow_nonneg (epsteinQuadAmb_pos v.2 P).le _)
    (fun v ↦ ?_) hsum
  have hlow := (hbd P.1 (Metric.mem_ball_self hr_pos)).2.2 v.1
  have hpos_v : 0 < ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, v.1 i ≠ 0 := by by_contra h; push Not at h; exact v.2 (funext h)
    let σ₀ : F₀ →+* ℂ := Classical.arbitrary _
    have hne : σ₀ (algebraMap (𝓞 F₀) F₀ (v.1 i₀)) ≠ 0 :=
      (map_ne_zero_iff σ₀ σ₀.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hi₀)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hne))
      ((Finset.single_le_sum (f := fun i : Fin N ↦ ‖σ₀ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans
        (Finset.single_le_sum (f := fun σ : F₀ →+* ℂ ↦
            ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ σ₀)))
  have hpow := Real.rpow_le_rpow_of_nonpos (z := -(epsteinExp F₀ N : ℝ))
    (mul_pos hclo_pos hpos_v) hlow (neg_nonpos.mpr (Nat.cast_nonneg _))
  rwa [Real.mul_rpow hclo_pos.le hpos_v.le] at hpow

theorem epsteinZeta_pos (hN : 1 ≤ N) (P : ArchPosCone F₀ N) : 0 < epsteinZeta P.1 := by
  let v₀ : { v : Fin N → 𝓞 F₀ // v ≠ 0 } :=
    ⟨Pi.single ⟨0, hN⟩ (1 : 𝓞 F₀), fun h ↦ by
      have := congrFun h ⟨0, hN⟩; simp at this⟩
  have hterm : 0 < (epsteinQuadAmb v₀.1 P.1) ^ (-(epsteinExp F₀ N : ℝ)) :=
    Real.rpow_pos_of_pos (epsteinQuadAmb_pos v₀.2 P) _
  exact lt_of_lt_of_le hterm
    ((epsteinZeta_summable P).le_tsum v₀ fun v _ ↦ Real.rpow_nonneg (epsteinQuadAmb_pos v.2 P).le _)

theorem epsteinZeta_sl_inv (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (P : ArchPosCone F₀ N) :
    epsteinZeta (archConeAct (archEmbed F₀ N γ) P).1 = epsteinZeta P.1 := by
  unfold epsteinZeta
  let g : Matrix (Fin N) (Fin N) (𝓞 F₀) := γ.1
  let gi : Matrix (Fin N) (Fin N) (𝓞 F₀) := (γ⁻¹).1
  have hg1 : g * gi = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have hg2 : gi * g = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  let e : { v : Fin N → 𝓞 F₀ // v ≠ 0 } ≃ { v : Fin N → 𝓞 F₀ // v ≠ 0 } :=
    { toFun := fun v ↦ ⟨gi *ᵥ v.1, fun h0 ↦ v.2 (by
        have := congrArg (g *ᵥ ·) h0
        rwa [Matrix.mulVec_mulVec, hg1, Matrix.one_mulVec, Matrix.mulVec_zero] at this)⟩
      invFun := fun v ↦ ⟨g *ᵥ v.1, fun h0 ↦ v.2 (by
        have := congrArg (gi *ᵥ ·) h0
        rwa [Matrix.mulVec_mulVec, hg2, Matrix.one_mulVec, Matrix.mulVec_zero] at this)⟩
      left_inv := fun v ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mulVec_mulVec, hg1, Matrix.one_mulVec])
      right_inv := fun v ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mulVec_mulVec, hg2, Matrix.one_mulVec]) }
  have hrew : (fun v : { v : Fin N → 𝓞 F₀ // v ≠ 0 } ↦
      (epsteinQuadAmb v.1 (archConeAct (archEmbed F₀ N γ) P).1) ^ (-(epsteinExp F₀ N : ℝ))) =
      (fun v : { v : Fin N → 𝓞 F₀ // v ≠ 0 } ↦
        (epsteinQuadAmb (e v).1 P.1) ^ (-(epsteinExp F₀ N : ℝ))) := funext fun v ↦ by
    rw [epsteinQuadAmb_archEmbed]; rfl
  rw [hrew]
  exact e.tsum_eq (fun v : { v : Fin N → 𝓞 F₀ // v ≠ 0 } ↦
    (epsteinQuadAmb v.1 P.1) ^ (-(epsteinExp F₀ N : ℝ)))

private theorem epsteinZeta_local_fderiv_bound (P₀ : ArchPosCone F₀ N) :
    ∃ (r : ℝ) (u : { v : Fin N → 𝓞 F₀ // v ≠ 0 } → ℝ),
      0 < r ∧ Metric.ball P₀.1 r ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∧
      Summable u ∧ ∀ (v : { v : Fin N → 𝓞 F₀ // v ≠ 0 }) (x : ArchHermSpace F₀ N),
        x ∈ Metric.ball P₀.1 r →
          ‖((-(epsteinExp F₀ N : ℝ)) *
              (epsteinQuadAmb v.1 x) ^ (-(epsteinExp F₀ N : ℝ) - 1)) •
            epsteinQuadDeriv v.1 x‖ ≤ u v := by
  let D : ℝ := (epsteinExp F₀ N : ℝ)
  obtain ⟨r, c_lo, C_hi, hr_pos, hclo_pos, hChi_pos, hsub, hbd⟩ :=
    epsteinQuadAmb_local_lower_upper P₀
  let K : ℝ := D * C_hi ^ 2 * c_lo ^ (-D - 1)
  let u : { v : Fin N → 𝓞 F₀ // v ≠ 0 } → ℝ := fun v ↦
    K * (∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2) ^ (-D)
  refine ⟨r, u, hr_pos, hsub, (summable_emb_normSq_inv F₀ N).mul_left K, fun v x hx ↦ ?_⟩
  obtain ⟨hR_hi, hC_hi, hlow⟩ := hbd x hx
  have hnorm_d : ‖epsteinQuadDeriv v.1 x‖ ≤
      C_hi ^ 2 * (∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      exact mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) fun V ↦ ?_
    rw [← sum_emb_normSq_eq v.1, mul_add, Finset.mul_sum, mul_left_comm, Finset.mul_sum,
      add_mul, Finset.sum_mul, Real.norm_eq_abs]
    unfold epsteinQuadDeriv
    simp only [add_apply, _root_.smul_apply, sum_apply, realQuadBil, cpxQuadBil,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
      rw [abs_neg]
      have h1 := mat_quad_bound (Ring.inverse (x.1 w).1 * (V.1 w).1 * Ring.inverse (x.1 w).1)
        (realVec w v.1)
      rw [star_trivial, Real.norm_eq_abs] at h1
      have hm : ‖Ring.inverse (x.1 w).1 * (V.1 w).1 * Ring.inverse (x.1 w).1‖ ≤
          C_hi ^ 2 * ‖V‖ := by
        have hVn : ‖(V.1 w).1‖ ≤ ‖V‖ := (norm_le_pi_norm V.1 w).trans (norm_fst_le V)
        calc ‖Ring.inverse (x.1 w).1 * (V.1 w).1 * Ring.inverse (x.1 w).1‖
            ≤ ‖Ring.inverse (x.1 w).1 * (V.1 w).1‖ * ‖Ring.inverse (x.1 w).1‖ :=
                Matrix.l2_opNorm_mul _ _
          _ ≤ (‖Ring.inverse (x.1 w).1‖ * ‖(V.1 w).1‖) * ‖Ring.inverse (x.1 w).1‖ :=
                mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (C_hi * ‖V‖) * C_hi :=
                mul_le_mul (mul_le_mul (hR_hi w) hVn (norm_nonneg _) hChi_pos.le) (hR_hi w)
                  (norm_nonneg _) (mul_nonneg hChi_pos.le (norm_nonneg _))
          _ = C_hi ^ 2 * ‖V‖ := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_right hm
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring))
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
      rw [abs_neg]
      have h1 := (Complex.abs_re_le_norm _).trans
        (mat_quad_bound
          (Ring.inverse (x.2 w).1 * (V.2 w).1 * Ring.inverse (x.2 w).1) (cpxVec w v.1))
      have hm : ‖Ring.inverse (x.2 w).1 * (V.2 w).1 * Ring.inverse (x.2 w).1‖ ≤
          C_hi ^ 2 * ‖V‖ := by
        have hVn : ‖(V.2 w).1‖ ≤ ‖V‖ := (norm_le_pi_norm V.2 w).trans (norm_snd_le V)
        calc ‖Ring.inverse (x.2 w).1 * (V.2 w).1 * Ring.inverse (x.2 w).1‖
            ≤ ‖Ring.inverse (x.2 w).1 * (V.2 w).1‖ * ‖Ring.inverse (x.2 w).1‖ :=
                Matrix.l2_opNorm_mul _ _
          _ ≤ (‖Ring.inverse (x.2 w).1‖ * ‖(V.2 w).1‖) * ‖Ring.inverse (x.2 w).1‖ :=
                mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (C_hi * ‖V‖) * C_hi :=
                mul_le_mul (mul_le_mul (hC_hi w) hVn (norm_nonneg _) hChi_pos.le) (hC_hi w)
                  (norm_nonneg _) (mul_nonneg hChi_pos.le (norm_nonneg _))
          _ = C_hi ^ 2 * ‖V‖ := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_right hm
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring))
  let Nv : ℝ := ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2
  have hNv_pos : 0 < Nv := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, v.1 i ≠ 0 := by by_contra h; push Not at h; exact v.2 (funext h)
    let σ₀ : F₀ →+* ℂ := Classical.arbitrary _
    have hne : σ₀ (algebraMap (𝓞 F₀) F₀ (v.1 i₀)) ≠ 0 :=
      (map_ne_zero_iff σ₀ σ₀.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hi₀)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hne))
      ((Finset.single_le_sum (f := fun i : Fin N ↦ ‖σ₀ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans
        (Finset.single_le_sum (f := fun σ : F₀ →+* ℂ ↦
            ∑ i : Fin N, ‖σ (algebraMap (𝓞 F₀) F₀ (v.1 i))‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ σ₀)))
  have hpow : (epsteinQuadAmb v.1 x) ^ (-D - 1) ≤ (c_lo * Nv) ^ (-D - 1) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hclo_pos hNv_pos) (hlow v.1)
      (by dsimp only [D]; linarith [Nat.cast_nonneg (α := ℝ) (epsteinExp F₀ N)])
  rw [Real.mul_rpow hclo_pos.le hNv_pos.le] at hpow
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg (epsteinQuadAmb_pos v.2 ⟨x, hsub hx⟩).le _)]
  calc D * (epsteinQuadAmb v.1 x) ^ (-D - 1) * ‖epsteinQuadDeriv v.1 x‖
      ≤ D * (c_lo ^ (-D - 1) * Nv ^ (-D - 1)) * (C_hi ^ 2 * Nv) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hnorm_d
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hclo_pos.le _) (Real.rpow_nonneg hNv_pos.le _)))
    _ = K * (Nv ^ (-D - 1) * Nv) := by dsimp only [K]; ring
    _ = u v := by
          congr 1
          have h1 : Nv ^ (-D - 1) * Nv = Nv ^ (-D - 1 + 1) := by
            nth_rw 2 [← Real.rpow_one Nv]; rw [← Real.rpow_add hNv_pos]
          rw [h1, sub_add_cancel]

/-- `C¹` regularity of `epsteinZeta` on `archPosConeOpens F₀ N` together with the uniform
Cartan-frame gradient bound `|d(Ψ)(q • I₀)[archHermAct q V]| ≤ D * ‖V‖ * Ψ(q • I₀)`
(`\label{thm:br-ez-c1}`). -/
theorem contDiffOn_epsteinZeta_and_grad :
    ContDiffOn ℝ 1 (epsteinZeta (F₀ := F₀) (N := N))
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∧
    ∀ (q : ArchProd F₀ N) (V : ArchHermSpace F₀ N),
      |fderiv ℝ (epsteinZeta (F₀ := F₀) (N := N))
          (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q V)| ≤
        (epsteinExp F₀ N : ℝ) * ‖V‖ * epsteinZeta (archConeAct q (archConeBasepoint F₀ N)).1 := by
  let D : ℝ := (epsteinExp F₀ N : ℝ)
  let f : { v : Fin N → 𝓞 F₀ // v ≠ 0 } → ArchHermSpace F₀ N → ℝ :=
    fun v x ↦ (epsteinQuadAmb v.1 x) ^ (-D)
  let f' : { v : Fin N → 𝓞 F₀ // v ≠ 0 } → ArchHermSpace F₀ N → (ArchHermSpace F₀ N →L[ℝ] ℝ) :=
    fun v x ↦ ((-D) * (epsteinQuadAmb v.1 x) ^ (-D - 1)) • epsteinQuadDeriv v.1 x
  have hterm_fd : ∀ (v : { v : Fin N → 𝓞 F₀ // v ≠ 0 }) (P : ArchPosCone F₀ N),
      HasFDerivAt (f v) (f' v P.1) P.1 := fun v P ↦ by
    have hpos := epsteinQuadAmb_pos v.2 P
    have hrp := Real.hasDerivAt_rpow_const (p := -D) (Or.inl hpos.ne')
    exact hrp.comp_hasFDerivAt P.1 (hasFDerivAt_epsteinQuadAmb v.1 P)
  have hfd_all : ∀ P : ArchPosCone F₀ N,
      HasFDerivAt (epsteinZeta (F₀ := F₀) (N := N)) (∑' v, f' v P.1) P.1 := fun P ↦ by
    obtain ⟨r, u, hr_pos, hsub, hu_sum, hbd⟩ := epsteinZeta_local_fderiv_bound P
    exact hasFDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball P.1 r).isPreconnected (fun v x hx ↦ hterm_fd v ⟨x, hsub hx⟩) hbd
      (Metric.mem_ball_self hr_pos) (epsteinZeta_summable P) (Metric.mem_ball_self hr_pos)
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (archPosConeOpens F₀ N).isOpen).mpr
      ⟨?_, by simp, contDiffOn_zero.mpr ?_⟩, ?_⟩
  · exact fun x hx ↦ (hfd_all ⟨x, hx⟩).differentiableAt.differentiableWithinAt
  · intro x₀ hx₀
    let P₀ : ArchPosCone F₀ N := ⟨x₀, hx₀⟩
    obtain ⟨r, u, hr_pos, hsub, hu_sum, hbd⟩ := epsteinZeta_local_fderiv_bound P₀
    have hcont_f' : ∀ v : { v : Fin N → 𝓞 F₀ // v ≠ 0 },
        ContinuousOn (f' v) (Metric.ball P₀.1 r) := fun v ↦ by
      have hqd : ContinuousOn (fun x ↦ epsteinQuadAmb v.1 x) (Metric.ball P₀.1 r) :=
        fun x hx ↦ (hasFDerivAt_epsteinQuadAmb v.1 ⟨x, hsub hx⟩).continuousAt.continuousWithinAt
      have hsc_c : ContinuousOn (fun x ↦ (-D) * (epsteinQuadAmb v.1 x) ^ (-D - 1))
          (Metric.ball P₀.1 r) :=
        continuousOn_const.mul
          (hqd.rpow_const fun x hx ↦ Or.inl (epsteinQuadAmb_pos v.2 ⟨x, hsub hx⟩).ne')
      have hd_c : ContinuousOn (epsteinQuadDeriv v.1) (Metric.ball P₀.1 r) := by
        have hsum_co : ∀ {ι : Type} (s : Finset ι)
            (g : ι → ArchHermSpace F₀ N → (ArchHermSpace F₀ N →L[ℝ] ℝ)),
            (∀ i ∈ s, ContinuousOn (g i) (Metric.ball P₀.1 r)) →
            ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) (Metric.ball P₀.1 r) := by
          classical
          intro ι s g hg
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact continuousOn_const
          | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (hg a (Finset.mem_insert_self _ _)).add
                (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        unfold epsteinQuadDeriv
        refine ContinuousOn.add (hsum_co Finset.univ _ fun w _ ↦ ?_)
          (ContinuousOn.const_smul (hsum_co Finset.univ _ fun w _ ↦ ?_) (2 : ℝ))
        · intro x hx
          have hinv0 : ContinuousAt Ring.inverse (x.1 w).1 := by
            simpa only [IsUnit.unit_spec] using
              (hasFDerivAt_ringInverse (𝕜 := ℝ)
                (posDef_isUnit ((hsub hx).1 w)).unit).continuousAt
          have hinv_c : ContinuousAt (fun y : ArchHermSpace F₀ N ↦ Ring.inverse (y.1 w).1) x :=
            ContinuousAt.comp (f := fun y : ArchHermSpace F₀ N ↦ (y.1 w).1) hinv0
              ((CartanCoframe.selfAdjointValL ℝ N).comp
                (CartanCoframe.realPlaceProj w)).continuous.continuousAt
          exact ((realQuadBil v.1 w).continuous₂.continuousAt.comp₂
            hinv_c hinv_c).continuousWithinAt
        · intro x hx
          have hinv0 : ContinuousAt Ring.inverse (x.2 w).1 := by
            simpa only [IsUnit.unit_spec] using
              (hasFDerivAt_ringInverse (𝕜 := ℂ)
                (posDef_isUnit ((hsub hx).2 w)).unit).continuousAt
          have hinv_c : ContinuousAt (fun y : ArchHermSpace F₀ N ↦ Ring.inverse (y.2 w).1) x :=
            ContinuousAt.comp (f := fun y : ArchHermSpace F₀ N ↦ (y.2 w).1) hinv0
              ((CartanCoframe.selfAdjointValL ℂ N).comp
                (CartanCoframe.cpxPlaceProj w)).continuous.continuousAt
          exact ((cpxQuadBil v.1 w).continuous₂.continuousAt.comp₂
            hinv_c hinv_c).continuousWithinAt
      exact hsc_c.smul hd_c
    have htsum_c : ContinuousOn (fun x ↦ ∑' v, f' v x) (Metric.ball P₀.1 r) :=
      continuousOn_tsum hcont_f' hu_sum fun v x hx ↦ hbd v x hx
    have hcont_at : ContinuousAt (fun x ↦ ∑' v, f' v x) x₀ :=
      htsum_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
    have hev : fderiv ℝ (epsteinZeta (F₀ := F₀) (N := N)) =ᶠ[𝓝 x₀] (fun x ↦ ∑' v, f' v x) :=
      Filter.eventually_of_mem ((archPosConeOpens F₀ N).isOpen.mem_nhds hx₀) fun x hx ↦
        (hfd_all ⟨x, hx⟩).fderiv
    exact (hcont_at.congr hev.symm).continuousWithinAt
  · intro q V
    let P := archConeAct q (archConeBasepoint F₀ N)
    rw [(hfd_all P).fderiv]
    obtain ⟨r, u, hr_pos, _, hu_sum, hbd⟩ := epsteinZeta_local_fderiv_bound P
    have hsum_f' : Summable (fun v ↦ f' v P.1) :=
      Summable.of_norm_bounded hu_sum fun v ↦ hbd v P.1 (Metric.mem_ball_self hr_pos)
    have heval : (∑' v, f' v P.1) (archHermAct q V) = ∑' v, f' v P.1 (archHermAct q V) :=
      (hsum_f'.hasSum.map
        (ContinuousLinearMap.apply ℝ ℝ (archHermAct q V)).toLinearMap.toAddMonoidHom
        (ContinuousLinearMap.apply ℝ ℝ (archHermAct q V)).continuous).tsum_eq.symm
    rw [heval]
    have hterm_bd : ∀ v : { v : Fin N → 𝓞 F₀ // v ≠ 0 },
        ‖f' v P.1 (archHermAct q V)‖ ≤ D * ‖V‖ * (epsteinQuadAmb v.1 P.1) ^ (-D) := fun v ↦ by
      dsimp only [f']
      rw [_root_.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (epsteinQuadAmb_pos v.2 P).le _)]
      have hpos := epsteinQuadAmb_pos v.2 P
      calc D * (epsteinQuadAmb v.1 P.1) ^ (-D - 1) * |epsteinQuadDeriv v.1 P.1 (archHermAct q V)|
          ≤ D * (epsteinQuadAmb v.1 P.1) ^ (-D - 1) * (‖V‖ * epsteinQuadAmb v.1 P.1) :=
              mul_le_mul_of_nonneg_left (abs_epsteinQuadDeriv_archHermAct_le v.1 q V)
                (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hpos.le _))
        _ = D * ‖V‖ * ((epsteinQuadAmb v.1 P.1) ^ (-D - 1) * epsteinQuadAmb v.1 P.1) := by ring
        _ = D * ‖V‖ * (epsteinQuadAmb v.1 P.1) ^ (-D) := by
              congr 1
              nth_rw 2 [← Real.rpow_one (epsteinQuadAmb v.1 P.1)]
              rw [← Real.rpow_add hpos, sub_add_cancel]
    have hsum_rhs : Summable (fun v : { v : Fin N → 𝓞 F₀ // v ≠ 0 } ↦
        D * ‖V‖ * (epsteinQuadAmb v.1 P.1) ^ (-D)) :=
      (epsteinZeta_summable P).mul_left (D * ‖V‖)
    have hsum_abs : Summable (fun v ↦ ‖f' v P.1 (archHermAct q V)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsum_rhs
    calc |∑' v : { v : Fin N → 𝓞 F₀ // v ≠ 0 }, f' v P.1 (archHermAct q V)|
        = ‖∑' v : { v : Fin N → 𝓞 F₀ // v ≠ 0 }, f' v P.1 (archHermAct q V)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∑' v : { v : Fin N → 𝓞 F₀ // v ≠ 0 }, ‖f' v P.1 (archHermAct q V)‖ :=
            norm_tsum_le_tsum_norm hsum_abs
      _ ≤ ∑' v : { v : Fin N → 𝓞 F₀ // v ≠ 0 }, D * ‖V‖ * (epsteinQuadAmb v.1 P.1) ^ (-D) :=
            Summable.tsum_le_tsum hterm_bd hsum_abs hsum_rhs
      _ = D * ‖V‖ * epsteinZeta P.1 := tsum_mul_left

end EpsteinZetaPotential

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `epsteinZeta_pos`
(`\label{prop:br-ez-ground}`). -/
theorem ground_epstein_zeta :
    0 < epsteinZeta (archConeBasepoint ℚ 12).1 :=
  epsteinZeta_pos (by omega) (archConeBasepoint ℚ 12)

end PaperLib.Algebra.KTheory.BorelRegulator.EpsteinZeta

end
