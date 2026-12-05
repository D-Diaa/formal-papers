/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.RieffelBimodule.FiberImprimitivity
public import PaperLib.Analysis.CStarAlgebra.TwistedGroupoid.TorusBundleContinuity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# Rieffel–Li Heisenberg Bimodules: Smooth Bundle Algebra and Module Space

Part 7 of the Rieffel–Li Heisenberg bimodule construction: establishes the smooth bundle torus
algebra and smooth bundle Schwartz module space over any compact Hausdorff base `X`:

1. **Continuous dual alternating path and embeddings** (`continuous_γDualFin`,
   `continuous_embedT`, `continuous_embedS`): proves continuity of $r \mapsto T(r)_{11}^{-1}$,
   $r \mapsto \gamma(r)_{11}^{-1}$, the Schur-complement dual path $\gamma(r)'$, and the Li
   embedding matrices $T(r), S(r)$.
2. **Fiberwise positivity criterion** (`nonneg_twistedTorusBundle_of_eval_nonneg`): proves that
   an element of `TwistedTorusBundle` is positive if and only if every fiber evaluation is
   positive.
3. **Smooth bundle torus algebra `BundleSmoothTorus`** ($\mathcal{A}^\infty =
   \mathcal{S}(\mathbb{Z}^n \times X, \Omega)$): rapidly decreasing $C(X, \mathbb{C})$-valued
   sequences on $\mathbb{Z}^n$ with fiberwise Moyal product, embedding as a dense
   $*$-subalgebra into `TwistedTorusBundle` compatibly with every fiber evaluation `eval r`.
4. **Smooth bundle module `BundleSpace X p q`** ($\mathcal{E}^\infty = \mathcal{S}(M, X)$):
   families of Schwartz functions on $M = \mathbb{R}^p \times \mathbb{Z}^q$ continuous in
   $r \in X$ with uniform rapid decay, joint continuity on $X \times \mathbb{R}^p$, and
   `ℂ`-vector space structure.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Real SchwartzMap Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 1: Continuity of Dual Alternating Paths and Li Embeddings -/

section PathContinuity

/-- Continuity of $x \mapsto (M x)^{-1}$ for any continuous family of square real matrices with
nowhere-vanishing determinant. -/
lemma continuous_matrix_inv_of_det_ne_zero {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (hM : Continuous M) (hdet : ∀ x, (M x).det ≠ 0) :
    Continuous fun x ↦ (M x)⁻¹ := by
  have heq : (fun x ↦ (M x)⁻¹) = fun x ↦ ((M x).det)⁻¹ • (M x).adjugate := funext fun x ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hM.matrix_det.inv₀ hdet).smul hM.matrix_adjugate

/-- Continuity of the block matrix `r ↦ (D r).γ` from continuity of `r ↦ (D r).γFin h`. -/
lemma continuous_γ_of_γFin {X : Type*} [TopologicalSpace X] {p q n : ℕ} (h : 2 * p + q = n)
    {D : X → SymplecticFrame p q} (hγ : Continuous fun x ↦ (D x).γFin h) :
    Continuous fun x ↦ (D x).γ := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun x ↦ (D x).γ i j) =
      fun x ↦ (D x).γFin h (blockFinEquiv h i) (blockFinEquiv h j) := funext fun x ↦ by
    rw [SymplecticFrame.γFin_def, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  rw [heq]
  exact (continuous_apply _).comp ((continuous_apply _).comp hγ)

private lemma continuous_toBlocks₂₁ {X : Type*} [TopologicalSpace X] {m k : Type}
    {M : X → Matrix (m ⊕ k) (m ⊕ k) ℝ} (hM : Continuous M) :
    Continuous fun x ↦ (M x).toBlocks₂₁ :=
  continuous_matrix fun i j ↦ (continuous_apply (Sum.inl j)).comp
    ((continuous_apply (Sum.inr i)).comp hM)

private lemma continuous_toBlocks₂₂ {X : Type*} [TopologicalSpace X] {m k : Type}
    {M : X → Matrix (m ⊕ k) (m ⊕ k) ℝ} (hM : Continuous M) :
    Continuous fun x ↦ (M x).toBlocks₂₂ :=
  continuous_matrix fun i j ↦ (continuous_apply (Sum.inr j)).comp
    ((continuous_apply (Sum.inr i)).comp hM)

/-- Continuity of the Schur-complement dual path `x ↦ (D x).γDualFin h`. -/
theorem continuous_γDualFin {X : Type*} [TopologicalSpace X] {p q n : ℕ} (h : 2 * p + q = n)
    {D : X → SymplecticFrame p q} (hγ : Continuous fun x ↦ (D x).γFin h) :
    Continuous fun x ↦ (D x).γDualFin h := by
  have hγB := continuous_γ_of_γFin h hγ
  have h11 : Continuous fun x ↦ (D x).γ.toBlocks₁₁ :=
    continuous_matrix fun i j ↦ (continuous_apply (Sum.inl j)).comp
      ((continuous_apply (Sum.inl i)).comp hγB)
  have h12 : Continuous fun x ↦ (D x).γ.toBlocks₁₂ :=
    continuous_matrix fun i j ↦ (continuous_apply (Sum.inr j)).comp
      ((continuous_apply (Sum.inl i)).comp hγB)
  have h21 := continuous_toBlocks₂₁ hγB
  have h22 := continuous_toBlocks₂₂ hγB
  have hdet11 : ∀ x, (D x).γ.toBlocks₁₁.det ≠ 0 := fun x ↦ by
    rw [← (D x).factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      PaperLib.Matrix.det_symplecticSplit, mul_one]
    exact mul_ne_zero (D x).det_ne_zero (D x).det_ne_zero
  have h11inv := continuous_matrix_inv_of_det_ne_zero h11 hdet11
  have hmatMul : ∀ {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
      {A : X → Matrix a b ℝ} {B : X → Matrix b c ℝ},
      Continuous A → Continuous B → Continuous fun x ↦ A x * B x :=
    fun hA hB ↦ continuous_matrix fun i j ↦
      continuous_finsetSum _ fun k _ ↦
        ((continuous_apply k).comp ((continuous_apply i).comp hA)).mul
          ((continuous_apply j).comp ((continuous_apply k).comp hB))
  have hDual : Continuous fun x ↦ (D x).γDual := by
    refine continuous_matrix fun r c ↦ ?_
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
    · exact (continuous_apply c₁).comp ((continuous_apply r₁).comp h11inv)
    · exact (continuous_apply c₂).comp ((continuous_apply r₁).comp (hmatMul h11inv.neg h12))
    · exact (continuous_apply c₁).comp ((continuous_apply r₂).comp (hmatMul h21 h11inv))
    · exact (continuous_apply c₂).comp
        ((continuous_apply r₂).comp (h22.sub (hmatMul (hmatMul h21 h11inv) h12)))
  exact continuous_matrix fun i j ↦
    (continuous_apply ((blockFinEquiv h).symm j)).comp
      ((continuous_apply ((blockFinEquiv h).symm i)).comp hDual)

/-- Continuity of the primal Li embedding matrix `x ↦ (D x).embedT`. -/
lemma continuous_embedT {X : Type*} [TopologicalSpace X] {p q n : ℕ} (h : 2 * p + q = n)
    {D : X → SymplecticFrame p q} (hγ : Continuous fun x ↦ (D x).γFin h)
    (hT : Continuous fun x ↦ (D x).T₁₁) :
    Continuous fun x ↦ (D x).embedT := by
  have hγB := continuous_γ_of_γFin h hγ
  have h21 := continuous_toBlocks₂₁ hγB
  have h22 := continuous_toBlocks₂₂ hγB
  have h32 : Continuous fun x ↦ upperTriPart (D x).γ.toBlocks₂₂ := continuous_upperTriPart h22
  refine continuous_matrix fun r c ↦ ?_
  rcases r with r₁ | (r₂ | r₃) <;> rcases c with c₁ | c₂
  · exact (continuous_apply c₁).comp ((continuous_apply r₁).comp hT)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply c₁).comp ((continuous_apply r₃).comp h21)
  · exact (continuous_apply c₂).comp ((continuous_apply r₃).comp h32)

/-- Continuity of the dual Li embedding matrix `x ↦ (D x).embedS`. -/
lemma continuous_embedS {X : Type*} [TopologicalSpace X] {p q n : ℕ} (h : 2 * p + q = n)
    {D : X → SymplecticFrame p q} (hγ : Continuous fun x ↦ (D x).γFin h)
    (hT : Continuous fun x ↦ (D x).T₁₁) :
    Continuous fun x ↦ (D x).embedS := by
  have hγB := continuous_γ_of_γFin h hγ
  have h21 := continuous_toBlocks₂₁ hγB
  have h22 := continuous_toBlocks₂₂ hγB
  have h32 : Continuous fun x ↦ (upperTriPart (D x).γ.toBlocks₂₂)ᵀ :=
    (continuous_upperTriPart h22).matrix_transpose
  have hTinv : Continuous fun x ↦ ((D x).T₁₁ᵀ)⁻¹ :=
    continuous_matrix_inv_of_det_ne_zero hT.matrix_transpose fun x ↦ by
      rw [Matrix.det_transpose]; exact (D x).det_ne_zero
  have hS11 : Continuous fun x ↦ -(PaperLib.Matrix.symplecticSplit ℝ p * ((D x).T₁₁ᵀ)⁻¹) :=
    (continuous_const.mul hTinv).neg
  have hS12 : Continuous fun x ↦
      -(PaperLib.Matrix.symplecticSplit ℝ p * ((D x).T₁₁ᵀ)⁻¹) * (D x).γ.toBlocks₂₁ᵀ := by
    refine continuous_matrix fun i j ↦ ?_
    have hmul : (fun x ↦ (-(PaperLib.Matrix.symplecticSplit ℝ p * ((D x).T₁₁ᵀ)⁻¹) *
        (D x).γ.toBlocks₂₁ᵀ) i j) =
        fun x ↦ ∑ k, (-(PaperLib.Matrix.symplecticSplit ℝ p * ((D x).T₁₁ᵀ)⁻¹)) i k *
          (D x).γ.toBlocks₂₁ᵀ k j :=
      funext fun x ↦ Matrix.mul_apply ..
    rw [hmul]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp hS11)).mul
        ((continuous_apply j).comp ((continuous_apply k).comp h21.matrix_transpose))
  refine continuous_matrix fun r c ↦ ?_
  rcases r with r₁ | (r₂ | r₃) <;> rcases c with c₁ | c₂
  · exact (continuous_apply c₁).comp ((continuous_apply r₁).comp hS11)
  · exact (continuous_apply c₂).comp ((continuous_apply r₁).comp hS12)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply c₂).comp ((continuous_apply r₃).comp h32)

end PathContinuity

/-! ### Section 2: Fiberwise Positivity Transfer in `TwistedTorusBundle` -/

section BundleOrder

/-- Canonical spectral `PartialOrder` on `TwistedTorusBundle`. -/
noncomputable instance instPartialOrderTwistedTorusBundle {X : Type} [TopologicalSpace X]
    [CompactSpace X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) :
    PartialOrder (TwistedTorusBundle hθ halt) :=
  CStarAlgebra.spectralOrder _

/-- Canonical spectral `StarOrderedRing` on `TwistedTorusBundle`. -/
noncomputable instance instStarOrderedRingTwistedTorusBundle {X : Type} [TopologicalSpace X]
    [CompactSpace X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) :
    StarOrderedRing (TwistedTorusBundle hθ halt) :=
  CStarAlgebra.spectralOrderedRing _

/-- Fiberwise positivity characterization in `TwistedTorusBundle`: a self-adjoint element `x` is
nonnegative (`0 ≤ x`) whenever `0 ≤ eval hθ halt r x` for every fiber `r : X`. -/
theorem nonneg_twistedTorusBundle_of_eval_nonneg {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) {x : TwistedTorusBundle hθ halt}
    (hsa : IsSelfAdjoint x)
    (hpos : ∀ r : X,
      (0 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ r))) ≤
        TwistedTorusBundle.eval hθ halt r x) :
    (0 : TwistedTorusBundle hθ halt) ≤ x := by
  have hxneg0 : x⁻ = 0 := by
    refine TwistedTorusBundle.eq_zero_of_eval_eq_zero hθ halt fun r ↦ ?_
    have h1 : TwistedTorusBundle.eval hθ halt r (x⁻) =
        (TwistedTorusBundle.eval hθ halt r x)⁻ := by
      rw [CFC.negPart_def, CFC.negPart_def,
        cfcₙ_eq_cfc (hf0 := by simp), cfcₙ_eq_cfc (hf0 := by simp)]
      have hnegCont : Continuous (·⁻ : ℝ → ℝ) := by
        simpa [negPart_def] using continuous_neg.sup continuous_const
      exact (TwistedTorusBundle.eval hθ halt r).map_cfc (·⁻ : ℝ → ℝ) x
        hnegCont.continuousOn
        (map_continuous (TwistedTorusBundle.eval hθ halt r).toNonUnitalStarAlgHom)
        hsa (hsa.map _)
    rw [h1]
    exact (CFC.negPart_eq_zero_iff (TwistedTorusBundle.eval hθ halt r x) (hsa.map _)).mpr (hpos r)
  have hdec : x = x⁺ - x⁻ := (CFC.posPart_sub_negPart x hsa).symm
  rw [hdec, hxneg0, sub_zero]
  exact CFC.posPart_nonneg x

end BundleOrder

/-! ### Section 3: Smooth Bundle Torus Algebra `BundleSmoothTorus` ($\mathcal{A}^\infty$) -/

section BundleSmoothTorusSection

lemma continuous_moyalPhase_bundle {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j k : Fin n → ℤ) :
    Continuous fun r : X ↦ moyalPhase (θ r) j k := by
  have hskew : Continuous fun r : X ↦ skewForm (θ r) j k := by
    change Continuous fun r : X ↦
      ∑ a : Fin n, ∑ b : Fin n, (j a : ℝ) * ((θ r a b - θ r b a) / 2) * (k b : ℝ)
    exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      (continuous_const.mul ((((continuous_apply b).comp ((continuous_apply a).comp hθ)).sub
        ((continuous_apply a).comp ((continuous_apply b).comp hθ))).div_const 2)).mul
        continuous_const
  have hexp : (fun r : X ↦ moyalPhase (θ r) j k) =
      fun r : X ↦ Complex.exp (Real.pi * Complex.I * ((skewForm (θ r) j k : ℝ) : ℂ)) :=
    funext fun _ ↦ moyalPhase_def ..
  rw [hexp]
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp hskew))

/-- Smooth noncommutative torus bundle $\mathcal{A}^\infty = \mathcal{S}(\mathbb{Z}^n \times X,
\Omega_\theta)$ over a compact space $X$: rapidly decreasing $C(X, \mathbb{C})$-valued sequences on
$\mathbb{Z}^n$, equipped with the fiberwise Moyal product. -/
structure BundleSmoothTorus {X : Type} [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) where
  /-- Fourier coefficient functions `k ↦ a_k ∈ C(X, ℂ)`. -/
  coeff : (Fin n → ℤ) → C(X, ℂ)
  /-- Uniform rapid decay `(1 + |k|_1)^d * ‖a_k‖_∞ ≤ C_d`. -/
  rapid : ∀ d : ℕ, ∃ C : ℝ, ∀ k : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ d * ‖coeff k‖ ≤ C

namespace BundleSmoothTorus

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
  {θ : X → Matrix (Fin n) (Fin n) ℝ} {hθ : Continuous θ}

@[ext] lemma ext {a b : BundleSmoothTorus hθ} (h : ∀ k r, a.coeff k r = b.coeff k r) :
    a = b := by
  cases a; cases b; congr; funext k; ext r; exact h k r

/-- Fiber evaluation `a.eval r : SmoothTorus n (θ r)` at a point `r ∈ X`. -/
def eval (a : BundleSmoothTorus hθ) (r : X) : SmoothTorus n (θ r) where
  coeff k := a.coeff k r
  summable_weight d := by
    obtain ⟨C, hC⟩ := a.rapid (d + 2 * n)
    refine ((summable_inv_one_add_latLen_pow n).mul_left (max 0 C)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * n) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc (1 + (latLen k : ℝ)) ^ d * ‖a.coeff k r‖ * (1 + (latLen k : ℝ)) ^ (2 * n)
        = (1 + (latLen k : ℝ)) ^ (d + 2 * n) * ‖a.coeff k r‖ := by rw [pow_add]; ring
      _ ≤ (1 + (latLen k : ℝ)) ^ (d + 2 * n) * ‖a.coeff k‖ :=
          mul_le_mul_of_nonneg_left ((a.coeff k).norm_coe_le_norm r) (by positivity)
      _ ≤ max 0 C := (hC k).trans (le_max_right 0 C)

@[simp] lemma eval_coeff (a : BundleSmoothTorus hθ) (r : X) (k : Fin n → ℤ) :
    (a.eval r).coeff k = a.coeff k r := rfl

lemma eq_of_eval_eq {a b : BundleSmoothTorus hθ} (h : ∀ r : X, a.eval r = b.eval r) :
    a = b :=
  ext fun k r ↦ congrArg (fun z : SmoothTorus n (θ r) ↦ z.coeff k) (h r)

lemma summable_weighted_norm (a : BundleSmoothTorus hθ) (d : ℕ) :
    Summable fun k : Fin n → ℤ ↦ (1 + (latLen k : ℝ)) ^ d * ‖a.coeff k‖ := by
  obtain ⟨C, hC⟩ := a.rapid (d + 2 * n)
  refine ((summable_inv_one_add_latLen_pow n).mul_left (max 0 C)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ ?_
  have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * n) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc (1 + (latLen k : ℝ)) ^ d * ‖a.coeff k‖ * (1 + (latLen k : ℝ)) ^ (2 * n)
      = (1 + (latLen k : ℝ)) ^ (d + 2 * n) * ‖a.coeff k‖ := by rw [pow_add]; ring
    _ ≤ max 0 C := (hC k).trans (le_max_right 0 C)

lemma summable_norm (a : BundleSmoothTorus hθ) :
    Summable fun k : Fin n → ℤ ↦ ‖a.coeff k‖ := by
  simpa using a.summable_weighted_norm 0

/-- Single-mode smooth bundle element `f · U_k` for `f : C(X, ℂ)` and `k : Fin n → ℤ`. -/
noncomputable def single (hθ : Continuous θ) (f : C(X, ℂ)) (k₀ : Fin n → ℤ) :
    BundleSmoothTorus hθ where
  coeff k := by classical exact if k = k₀ then f else 0
  rapid d := by
    classical
    refine ⟨(1 + (latLen k₀ : ℝ)) ^ d * ‖f‖, fun k ↦ ?_⟩
    by_cases hk : k = k₀
    · subst hk; simp
    · simp only [hk, ↓reduceIte, norm_zero, mul_zero]; positivity

@[simp] lemma single_coeff (hθ : Continuous θ) (f : C(X, ℂ)) (k₀ k : Fin n → ℤ) :
    (single hθ f k₀).coeff k = (by classical exact if k = k₀ then f else 0) := rfl

lemma single_eval_coeff (hθ : Continuous θ) (f : C(X, ℂ)) (k₀ k : Fin n → ℤ) (r : X) :
    ((single hθ f k₀).eval r).coeff k = (by classical exact if k = k₀ then f r else 0) := by
  classical
  change (if k = k₀ then f else (0 : C(X, ℂ))) r = _
  split_ifs <;> rfl

noncomputable instance : Zero (BundleSmoothTorus hθ) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ ⟨0, fun _ ↦ by simp⟩⟩

noncomputable instance : One (BundleSmoothTorus hθ) where
  one := single hθ 1 0

noncomputable instance : Add (BundleSmoothTorus hθ) where
  add a b :=
    ⟨fun k ↦ a.coeff k + b.coeff k, fun d ↦ by
      obtain ⟨C₁, hC₁⟩ := a.rapid d; obtain ⟨C₂, hC₂⟩ := b.rapid d
      refine ⟨C₁ + C₂, fun k ↦ ?_⟩
      calc (1 + (latLen k : ℝ)) ^ d * ‖a.coeff k + b.coeff k‖
          ≤ (1 + (latLen k : ℝ)) ^ d * (‖a.coeff k‖ + ‖b.coeff k‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = (1 + (latLen k : ℝ)) ^ d * ‖a.coeff k‖ +
              (1 + (latLen k : ℝ)) ^ d * ‖b.coeff k‖ := mul_add ..
        _ ≤ C₁ + C₂ := add_le_add (hC₁ k) (hC₂ k)⟩

noncomputable instance : Neg (BundleSmoothTorus hθ) where
  neg a := ⟨fun k ↦ -a.coeff k, fun d ↦ by
    obtain ⟨C, hC⟩ := a.rapid d
    exact ⟨C, fun k ↦ by rw [norm_neg]; exact hC k⟩⟩

noncomputable instance : SMul ℂ (BundleSmoothTorus hθ) where
  smul c a := ⟨fun k ↦ c • a.coeff k, fun d ↦ by
    obtain ⟨C, hC⟩ := a.rapid d
    refine ⟨‖c‖ * max 0 C, fun k ↦ ?_⟩
    rw [norm_smul]
    calc (1 + (latLen k : ℝ)) ^ d * (‖c‖ * ‖a.coeff k‖)
        = ‖c‖ * ((1 + (latLen k : ℝ)) ^ d * ‖a.coeff k‖) := by ring
      _ ≤ ‖c‖ * max 0 C :=
          mul_le_mul_of_nonneg_left ((hC k).trans (le_max_right 0 C)) (norm_nonneg c)⟩

noncomputable instance : Mul (BundleSmoothTorus hθ) where
  mul a b :=
    { coeff := fun k ↦
        ⟨fun r ↦ ∑' j : Fin n → ℤ, moyalPhase (θ r) j (k - j) * a.coeff j r * b.coeff (k - j) r,
          by
            obtain ⟨Cb, hCb⟩ := b.rapid 0
            have hb_le : ∀ m, ‖b.coeff m‖ ≤ max 0 Cb := fun m ↦ by
              have := hCb m; simp only [pow_zero, one_mul] at this
              exact this.trans (le_max_right 0 Cb)
            refine continuous_tsum
              (fun j ↦ ((continuous_moyalPhase_bundle hθ j (k - j)).mul
                (a.coeff j).continuous).mul (b.coeff (k - j)).continuous)
              (a.summable_norm.mul_right (max 0 Cb)) fun j r ↦ ?_
            rw [norm_mul, norm_mul, norm_moyalPhase, one_mul]
            exact mul_le_mul ((a.coeff j).norm_coe_le_norm r)
              (((b.coeff (k - j)).norm_coe_le_norm r).trans (hb_le (k - j)))
              (norm_nonneg _) (norm_nonneg _)⟩
      rapid := fun d ↦ by
        let Sa := ∑' j : Fin n → ℤ, (1 + (latLen j : ℝ)) ^ d * ‖a.coeff j‖
        obtain ⟨Cb, hCb⟩ := b.rapid d
        have hb_le : ∀ m, (1 + (latLen m : ℝ)) ^ d * ‖b.coeff m‖ ≤ max 0 Cb := fun m ↦
          (hCb m).trans (le_max_right 0 Cb)
        refine ⟨Sa * max 0 Cb, fun k ↦ ?_⟩
        have hsum_term : ∀ r : X, Summable fun j : Fin n → ℤ ↦
            ‖moyalPhase (θ r) j (k - j) * a.coeff j r * b.coeff (k - j) r‖ := fun r ↦ by
          obtain ⟨Cb0, hCb0⟩ := b.rapid 0
          refine (a.summable_norm.mul_right (max 0 Cb0)).of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) fun j ↦ ?_
          rw [norm_mul, norm_mul, norm_moyalPhase, one_mul]
          have hb0 : ‖b.coeff (k - j)‖ ≤ max 0 Cb0 := by
            have := hCb0 (k - j); simp only [pow_zero, one_mul] at this
            exact this.trans (le_max_right 0 Cb0)
          exact mul_le_mul ((a.coeff j).norm_coe_le_norm r)
            (((b.coeff (k - j)).norm_coe_le_norm r).trans hb0)
            (norm_nonneg _) (norm_nonneg _)
        have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ d := by positivity
        rw [← le_div_iff₀' hpos]
        refine (ContinuousMap.norm_le _ (div_nonneg (mul_nonneg
          (tsum_nonneg fun _ ↦ by positivity) (le_max_left 0 Cb)) hpos.le)).mpr fun r ↦ ?_
        rw [le_div_iff₀' hpos]
        change (1 + (latLen k : ℝ)) ^ d *
            ‖∑' j : Fin n → ℤ,
              moyalPhase (θ r) j (k - j) * a.coeff j r * b.coeff (k - j) r‖ ≤ _
        have hpt : ∀ j : Fin n → ℤ,
            (1 + (latLen k : ℝ)) ^ d *
              ‖moyalPhase (θ r) j (k - j) * a.coeff j r * b.coeff (k - j) r‖ ≤
            ((1 + (latLen j : ℝ)) ^ d * ‖a.coeff j‖) * max 0 Cb := fun j ↦ by
          rw [norm_mul, norm_mul, norm_moyalPhase, one_mul]
          have htri : (1 + (latLen k : ℝ)) ^ d ≤
              (1 + (latLen j : ℝ)) ^ d * (1 + (latLen (k - j) : ℝ)) ^ d := by
            have hk : k = j + (k - j) := (add_sub_cancel j k).symm
            have h1 := one_add_latLen_pow_add_le d j (k - j)
            rwa [← hk] at h1
          calc (1 + (latLen k : ℝ)) ^ d * (‖a.coeff j r‖ * ‖b.coeff (k - j) r‖)
              ≤ ((1 + (latLen j : ℝ)) ^ d * (1 + (latLen (k - j) : ℝ)) ^ d) *
                  (‖a.coeff j‖ * ‖b.coeff (k - j)‖) :=
                mul_le_mul htri (mul_le_mul ((a.coeff j).norm_coe_le_norm r)
                  ((b.coeff (k - j)).norm_coe_le_norm r) (norm_nonneg _) (norm_nonneg _))
                  (by positivity) (by positivity)
            _ = ((1 + (latLen j : ℝ)) ^ d * ‖a.coeff j‖) *
                  ((1 + (latLen (k - j) : ℝ)) ^ d * ‖b.coeff (k - j)‖) := by ring
            _ ≤ ((1 + (latLen j : ℝ)) ^ d * ‖a.coeff j‖) * max 0 Cb :=
                mul_le_mul_of_nonneg_left (hb_le (k - j)) (by positivity)
        calc (1 + (latLen k : ℝ)) ^ d *
              ‖∑' j : Fin n → ℤ,
                moyalPhase (θ r) j (k - j) * a.coeff j r * b.coeff (k - j) r‖
            ≤ (1 + (latLen k : ℝ)) ^ d *
                ∑' j : Fin n → ℤ,
                  ‖moyalPhase (θ r) j (k - j) * a.coeff j r * b.coeff (k - j) r‖ :=
              mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum_term r)) hpos.le
          _ = ∑' j : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ d *
                ‖moyalPhase (θ r) j (k - j) * a.coeff j r * b.coeff (k - j) r‖ :=
              tsum_mul_left.symm
          _ ≤ ∑' j : Fin n → ℤ, ((1 + (latLen j : ℝ)) ^ d * ‖a.coeff j‖) * max 0 Cb :=
              ((hsum_term r).mul_left _).tsum_le_tsum hpt
                ((a.summable_weighted_norm d).mul_right (max 0 Cb))
          _ = Sa * max 0 Cb := tsum_mul_right }

noncomputable instance : Star (BundleSmoothTorus hθ) where
  star a :=
    { coeff := fun k ↦
        ⟨fun r ↦ star (a.coeff (-k) r), continuous_star.comp (a.coeff (-k)).continuous⟩
      rapid := fun d ↦ by
        obtain ⟨C, hC⟩ := a.rapid d
        refine ⟨max 0 C, fun k ↦ ?_⟩
        have hnorm : ‖(⟨fun r ↦ star (a.coeff (-k) r),
            continuous_star.comp (a.coeff (-k)).continuous⟩ : C(X, ℂ))‖ ≤ ‖a.coeff (-k)‖ := by
          refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun r ↦ ?_
          change ‖star (a.coeff (-k) r)‖ ≤ ‖a.coeff (-k)‖
          rw [norm_star]; exact (a.coeff (-k)).norm_coe_le_norm r
        calc (1 + (latLen k : ℝ)) ^ d * _
            ≤ (1 + (latLen k : ℝ)) ^ d * ‖a.coeff (-k)‖ :=
              mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = (1 + (latLen (-k) : ℝ)) ^ d * ‖a.coeff (-k)‖ := by rw [latLen_neg]
          _ ≤ max 0 C := (hC (-k)).trans (le_max_right 0 C) }

@[simp] lemma eval_zero (r : X) : (0 : BundleSmoothTorus hθ).eval r = 0 := rfl

@[simp] lemma eval_one (r : X) : (1 : BundleSmoothTorus hθ).eval r = 1 := by
  ext k; classical
  change (if k = 0 then (1 : C(X, ℂ)) else 0) r = if k = 0 then 1 else 0
  split_ifs <;> rfl

@[simp] lemma eval_add (a b : BundleSmoothTorus hθ) (r : X) :
    (a + b).eval r = a.eval r + b.eval r := rfl

@[simp] lemma eval_neg (a : BundleSmoothTorus hθ) (r : X) : (-a).eval r = -(a.eval r) := rfl

@[simp] lemma eval_smul (c : ℂ) (a : BundleSmoothTorus hθ) (r : X) :
    (c • a).eval r = c • (a.eval r) := rfl

@[simp] lemma eval_mul (a b : BundleSmoothTorus hθ) (r : X) :
    (a * b).eval r = a.eval r * b.eval r := by
  ext k; rfl

@[simp] lemma eval_star (a : BundleSmoothTorus hθ) (r : X) :
    (star a).eval r = star (a.eval r) := by
  ext k; rfl

noncomputable instance : AddCommGroup (BundleSmoothTorus hθ) where
  add_assoc _ _ _ := eq_of_eval_eq fun r ↦ by
    simp only [eval_add]; exact add_assoc ..
  zero_add _ := eq_of_eval_eq fun r ↦ by
    simp only [eval_add, eval_zero]; exact zero_add _
  add_zero _ := eq_of_eval_eq fun r ↦ by
    simp only [eval_add, eval_zero]; exact add_zero _
  neg_add_cancel _ := eq_of_eval_eq fun r ↦ by
    simp only [eval_add, eval_neg, eval_zero]; exact neg_add_cancel _
  add_comm _ _ := eq_of_eval_eq fun r ↦ by
    simp only [eval_add]; exact add_comm ..
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module ℂ (BundleSmoothTorus hθ) where
  one_smul _ := eq_of_eval_eq fun r ↦ by simp only [eval_smul]; exact one_smul ℂ _
  mul_smul _ _ _ := eq_of_eval_eq fun r ↦ by simp only [eval_smul]; exact mul_smul ..
  smul_zero _ := eq_of_eval_eq fun r ↦ by simp only [eval_smul, eval_zero]; exact smul_zero _
  smul_add _ _ _ := eq_of_eval_eq fun r ↦ by simp only [eval_smul, eval_add]; exact smul_add ..
  add_smul _ _ _ := eq_of_eval_eq fun r ↦ by simp only [eval_smul, eval_add]; exact add_smul ..
  zero_smul _ := eq_of_eval_eq fun r ↦ by simp only [eval_smul, eval_zero]; exact zero_smul ℂ _

noncomputable instance : Ring (BundleSmoothTorus hθ) where
  left_distrib _ _ _ := eq_of_eval_eq fun r ↦ by simp [mul_add]
  right_distrib _ _ _ := eq_of_eval_eq fun r ↦ by simp [add_mul]
  zero_mul _ := eq_of_eval_eq fun r ↦ by simp
  mul_zero _ := eq_of_eval_eq fun r ↦ by simp
  mul_assoc _ _ _ := eq_of_eval_eq fun r ↦ by simp [mul_assoc]
  one_mul _ := eq_of_eval_eq fun r ↦ by simp
  mul_one _ := eq_of_eval_eq fun r ↦ by simp
  natCast m := single hθ (m : C(X, ℂ)) 0
  natCast_zero := by
    ext k r; classical
    change (if k = 0 then ((0 : ℕ) : C(X, ℂ)) else 0) r = (0 : C(X, ℂ)) r
    split_ifs <;> simp
  natCast_succ m := by
    ext k r; classical
    change (if k = 0 then ((m + 1 : ℕ) : C(X, ℂ)) else 0) r =
      (if k = 0 then ((m : ℕ) : C(X, ℂ)) else 0) r + (if k = 0 then (1 : C(X, ℂ)) else 0) r
    split_ifs <;> simp
  intCast m := single hθ (m : C(X, ℂ)) 0
  intCast_ofNat m := by
    ext k r; classical
    change (if k = 0 then ((m : ℤ) : C(X, ℂ)) else 0) r =
      (if k = 0 then ((m : ℕ) : C(X, ℂ)) else 0) r
    split_ifs <;> simp
  intCast_negSucc m := by
    ext k r; classical
    change (if k = 0 then ((Int.negSucc m : ℤ) : C(X, ℂ)) else 0) r =
      -((if k = 0 then ((m + 1 : ℕ) : C(X, ℂ)) else 0) r)
    split_ifs <;> simp

noncomputable instance : Algebra ℂ (BundleSmoothTorus hθ) :=
  Algebra.ofModule
    (fun _ _ _ ↦ eq_of_eval_eq fun _ ↦ by simp)
    (fun _ _ _ ↦ eq_of_eval_eq fun _ ↦ by simp)

noncomputable instance : StarRing (BundleSmoothTorus hθ) where
  star_involutive _ := eq_of_eval_eq fun _ ↦ by simp
  star_mul _ _ := eq_of_eval_eq fun _ ↦ by simp [star_mul]
  star_add _ _ := eq_of_eval_eq fun _ ↦ by simp [star_add]

noncomputable instance : StarModule ℂ (BundleSmoothTorus hθ) where
  star_smul _ _ := eq_of_eval_eq fun _ ↦ by simp [star_smul]

end BundleSmoothTorus

/-! ### Section 4: Embedding `BundleSmoothTorus` into `TwistedTorusBundle` -/

/-- Continuous unit-modulus phase for `k : ℕ` powers of the `j`-th generator. -/
noncomputable def powGenPhase {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j : Fin n) : ℕ → C(X, ℂ)
  | 0 => 1
  | k + 1 => powGenPhase hθ j k *
      ⟨fun r ↦ (torusCocycle (θ r) (torusLatticeGen j ^ k) (torusLatticeGen j) : ℂ),
        by
          have heq : (fun r ↦ (torusCocycle (θ r) (torusLatticeGen j ^ k)
              (torusLatticeGen j) : ℂ)) =
              fun r ↦ moyalPhase (θ r)
                (Multiplicative.toAdd (torusLatticeGen j ^ k))
                (Multiplicative.toAdd (torusLatticeGen j)) :=
            funext fun r ↦ coe_torusCocycle_eq_moyalPhase (θ r) _ _
          rw [heq]; exact continuous_moyalPhase_bundle hθ _ _⟩

/-- Continuous unit-modulus phase for negative integer powers `-(k + 1)` of the `j`-th generator. -/
noncomputable def negPowGenPhase {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j : Fin n) : ℕ → C(X, ℂ)
  | 0 => 1
  | k + 1 => negPowGenPhase hθ j k *
      ⟨fun r ↦ ((torusCocycle (θ r) (torusLatticeGen j) (torusLatticeGen j)⁻¹ : ℂ)⁻¹),
        (by
          have heq : (fun r ↦ (torusCocycle (θ r) (torusLatticeGen j)
              (torusLatticeGen j)⁻¹ : ℂ)) =
              fun r ↦ moyalPhase (θ r) (Multiplicative.toAdd (torusLatticeGen j))
                (Multiplicative.toAdd (torusLatticeGen j)⁻¹) :=
            funext fun r ↦ coe_torusCocycle_eq_moyalPhase (θ r) _ _
          rw [heq]; exact continuous_moyalPhase_bundle hθ _ _ :
            Continuous fun r ↦
              (torusCocycle (θ r) (torusLatticeGen j) (torusLatticeGen j)⁻¹ : ℂ)).inv₀
          (fun r ↦ Circle.coe_ne_zero _)⟩ *
      ⟨fun r ↦ (torusCocycle (θ r) (torusLatticeGen j ^ (-(k : ℤ))) (torusLatticeGen j)⁻¹ : ℂ),
        by
          have heq : (fun r ↦ (torusCocycle (θ r) (torusLatticeGen j ^ (-(k : ℤ)))
              (torusLatticeGen j)⁻¹ : ℂ)) =
              fun r ↦ moyalPhase (θ r)
                (Multiplicative.toAdd (torusLatticeGen j ^ (-(k : ℤ))))
                (Multiplicative.toAdd (torusLatticeGen j)⁻¹) :=
            funext fun r ↦ coe_torusCocycle_eq_moyalPhase (θ r) _ _
          rw [heq]; exact continuous_moyalPhase_bundle hθ _ _⟩

/-- Explicit continuous unit-modulus phase reconciling `TwistedTorusBundle.weyl` at fiber `r` with
`twistedLeftRegular (torusCocycle (θ r)) (Multiplicative.ofAdd k)`. -/
noncomputable def zpowGenPhase {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j : Fin n) : ℤ → C(X, ℂ)
  | Int.ofNat k => powGenPhase hθ j k
  | Int.negSucc k => negPowGenPhase hθ j (k + 1)

private lemma powGenPhase_spec {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j : Fin n) (k : ℕ) (r : X) :
    ‖powGenPhase hθ j k r‖ = 1 ∧
      (((twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j) ^ k : unitary _) :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ r)))) =
        (powGenPhase hθ j k r) •
          (twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j ^ k) : _) := by
  induction k with
  | zero =>
    refine ⟨by simp [powGenPhase], ?_⟩
    simp [powGenPhase, twistedLeftRegular_one]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · simp only [powGenPhase, ContinuousMap.mul_apply, ContinuousMap.coe_mk, norm_mul, ih.1,
        Circle.norm_coe, mul_one]
    · simp only [pow_succ, Submonoid.coe_mul, powGenPhase, ContinuousMap.mul_apply,
        ContinuousMap.coe_mk]
      rw [ih.2, smul_mul_assoc, twistedLeftRegular_mul, smul_smul]

private lemma negPowGenPhase_spec {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j : Fin n) (k : ℕ) (r : X) :
    ‖negPowGenPhase hθ j k r‖ = 1 ∧
      (((twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j) ^ (-(k : ℤ)) : unitary _) :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ r)))) =
        (negPowGenPhase hθ j k r) •
          (twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j ^ (-(k : ℤ))) : _) := by
  let u := twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j)
  induction k with
  | zero =>
    refine ⟨by simp [negPowGenPhase], ?_⟩
    simp [negPowGenPhase, twistedLeftRegular_one]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · simp only [negPowGenPhase, ContinuousMap.mul_apply, ContinuousMap.coe_mk, norm_mul, ih.1,
        norm_inv, Circle.norm_coe, inv_one, mul_one]
    · have hexp : (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) := by omega
      have huinv : ((u⁻¹ : unitary _) : TwistedGroupCStar _ (torusCocycle (θ r))) =
          ((torusCocycle (θ r) (torusLatticeGen j) (torusLatticeGen j)⁻¹ : ℂ)⁻¹) •
            (twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j)⁻¹ : _) :=
        star_twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j)
      have hgp : torusLatticeGen j ^ (-(k : ℤ)) * (torusLatticeGen j)⁻¹ =
          torusLatticeGen j ^ (-(k : ℤ) + (-1 : ℤ)) := by
        rw [zpow_add, zpow_neg_one]
      rw [hexp, zpow_add, zpow_neg_one, Submonoid.coe_mul, ih.2, huinv, smul_mul_smul_comm,
        twistedLeftRegular_mul, smul_smul, hgp]
      rfl

private lemma zpowGenPhase_spec {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j : Fin n) (m : ℤ) (r : X) :
    ‖zpowGenPhase hθ j m r‖ = 1 ∧
      (((twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j) ^ m : unitary _) :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ r)))) =
        (zpowGenPhase hθ j m r) •
          (twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen j ^ m) : _) := by
  cases m with
  | ofNat k =>
    simpa [zpowGenPhase] using powGenPhase_spec hθ j k r
  | negSucc k =>
    have hm : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [zpowGenPhase, hm]
    exact negPowGenPhase_spec hθ j (k + 1) r

/-- Cumulative Moyal phase factor comparing an ordered list of generator powers with the
canonical twisted group element in `TwistedTorusBundle`. -/
noncomputable def listWeylPhase {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) :
    List (Fin n × ℤ) → C(X, ℂ)
  | [] => 1
  | p :: t =>
      zpowGenPhase hθ p.1 p.2 * listWeylPhase hθ t *
        ⟨fun r ↦ (torusCocycle (θ r) (torusLatticeGen p.1 ^ p.2)
          ((t.map fun q ↦ torusLatticeGen q.1 ^ q.2).prod) : ℂ),
          by
            have heq : (fun r ↦ (torusCocycle (θ r) (torusLatticeGen p.1 ^ p.2)
                ((t.map fun q ↦ torusLatticeGen q.1 ^ q.2).prod) : ℂ)) =
                fun r ↦ moyalPhase (θ r)
                  (Multiplicative.toAdd (torusLatticeGen p.1 ^ p.2))
                  (Multiplicative.toAdd ((t.map fun q ↦ torusLatticeGen q.1 ^ q.2).prod)) :=
              funext fun r ↦ coe_torusCocycle_eq_moyalPhase (θ r) _ _
            rw [heq]; exact continuous_moyalPhase_bundle hθ _ _⟩

private lemma listWeylPhase_spec {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (l : List (Fin n × ℤ)) (r : X) :
    ‖listWeylPhase hθ l r‖ = 1 ∧
      (((l.map fun p ↦ (twistedLeftRegular (torusCocycle (θ r)) (torusLatticeGen p.1) ^ p.2 :
          unitary _)).prod :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ r)))) =
        listWeylPhase hθ l r •
          (twistedLeftRegular (torusCocycle (θ r))
            ((l.map fun p ↦ torusLatticeGen p.1 ^ p.2).prod) : _) := by
  induction l with
  | nil => simp [listWeylPhase, twistedLeftRegular_one]
  | cons p t ih =>
    have h1 := zpowGenPhase_spec hθ p.1 p.2 r
    refine ⟨?_, ?_⟩
    · simp only [listWeylPhase, ContinuousMap.mul_apply, ContinuousMap.coe_mk, norm_mul,
        h1.1, ih.1, Circle.norm_coe, mul_one]
    · simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, listWeylPhase,
        ContinuousMap.mul_apply, ContinuousMap.coe_mk]
      rw [h1.2, ih.2, smul_mul_smul_comm, twistedLeftRegular_mul, smul_smul]

/-- Continuous unit-modulus phase `bundleWeylPhase hθ k : C(X, ℂ)` such that
`eval hθ halt r (weyl hθ halt k) = bundleWeylPhase hθ k r • λ_k`. -/
noncomputable def bundleWeylPhase {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (k : Fin n → ℤ) : C(X, ℂ) :=
  listWeylPhase hθ (List.ofFn fun j : Fin n ↦ (j, k j))

lemma norm_bundleWeylPhase_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (k : Fin n → ℤ) (r : X) :
    ‖bundleWeylPhase hθ k r‖ = 1 :=
  (listWeylPhase_spec hθ _ r).1

lemma eval_weyl_eq_bundleWeylPhase {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (k : Fin n → ℤ) (r : X) :
    TwistedTorusBundle.eval hθ halt r (TwistedTorusBundle.weyl hθ halt k : _) =
      bundleWeylPhase hθ k r •
        (twistedLeftRegular (torusCocycle (θ r)) (Multiplicative.ofAdd k) : _) := by
  rw [TwistedTorusBundle.eval_weyl]
  have hspec := (listWeylPhase_spec hθ (List.ofFn fun j : Fin n ↦ (j, k j)) r).2
  rw [List.map_ofFn, List.map_ofFn] at hspec
  simpa [bundleWeylPhase, Function.comp_def, list_prod_torusLatticeGen] using hspec

/-- Phase-calibrated global Weyl unitary `bundleBasis hθ halt k` in `TwistedTorusBundle hθ halt`
evaluating on the nose to `twistedLeftRegular (torusCocycle (θ r)) (Multiplicative.ofAdd k)` at
every fiber `r ∈ X`. -/
noncomputable def bundleBasis {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (k : Fin n → ℤ) : TwistedTorusBundle hθ halt :=
  TwistedTorusBundle.centerIncl hθ halt (star (bundleWeylPhase hθ k)) *
    (TwistedTorusBundle.weyl hθ halt k : _)

@[simp] lemma eval_bundleBasis {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (k : Fin n → ℤ) (r : X) :
    TwistedTorusBundle.eval hθ halt r (bundleBasis hθ halt k) =
      (twistedLeftRegular (torusCocycle (θ r)) (Multiplicative.ofAdd k) : _) := by
  rw [bundleBasis, map_mul, TwistedTorusBundle.eval_centerIncl, eval_weyl_eq_bundleWeylPhase,
    smul_mul_smul_comm, one_mul]
  have h1 : star (bundleWeylPhase hθ k) r * bundleWeylPhase hθ k r = 1 := by
    change star (bundleWeylPhase hθ k r) * bundleWeylPhase hθ k r = 1
    rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_bundleWeylPhase_apply]
    norm_num
  rw [h1, one_smul]

lemma norm_bundleBasis_le {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (k : Fin n → ℤ) :
    ‖bundleBasis hθ halt k‖ ≤ 1 := by
  have hph : ‖star (bundleWeylPhase hθ k)‖ ≤ 1 := by
    rw [norm_star]
    exact (ContinuousMap.norm_le _ zero_le_one).mpr fun r ↦ (norm_bundleWeylPhase_apply hθ k r).le
  calc ‖bundleBasis hθ halt k‖
      ≤ ‖TwistedTorusBundle.centerIncl hθ halt (star (bundleWeylPhase hθ k))‖ *
          ‖(TwistedTorusBundle.weyl hθ halt k : TwistedTorusBundle hθ halt)‖ := norm_mul_le _ _
    _ ≤ ‖star (bundleWeylPhase hθ k)‖ * 1 := by
        gcongr
        · exact NonUnitalStarAlgHom.norm_apply_le
            (TwistedTorusBundle.centerIncl hθ halt).toNonUnitalStarAlgHom _
        · by_cases hnt : Nonempty X
          · exact le_of_eq (CStarRing.norm_coe_unitary _)
          · have hsub : Subsingleton (TwistedTorusBundle hθ halt) := by
              refine ⟨fun x y ↦ ?_⟩
              rw [← sub_eq_zero]
              exact TwistedTorusBundle.eq_zero_of_eval_eq_zero hθ halt fun r ↦ (hnt ⟨r⟩).elim
            rw [Subsingleton.elim (TwistedTorusBundle.weyl hθ halt k : TwistedTorusBundle hθ halt)
              0, norm_zero]
            exact zero_le_one
    _ ≤ 1 := by linarith

lemma summable_bundleSmoothToCStar_term {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (a : BundleSmoothTorus hθ) :
    Summable fun k : Fin n → ℤ ↦
      ‖TwistedTorusBundle.centerIncl hθ halt (a.coeff k) * bundleBasis hθ halt k‖ := by
  refine a.summable_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  calc ‖TwistedTorusBundle.centerIncl hθ halt (a.coeff k) * bundleBasis hθ halt k‖
      ≤ ‖TwistedTorusBundle.centerIncl hθ halt (a.coeff k)‖ * ‖bundleBasis hθ halt k‖ :=
        norm_mul_le _ _
    _ ≤ ‖a.coeff k‖ * 1 :=
        mul_le_mul
          (NonUnitalStarAlgHom.norm_apply_le
            (TwistedTorusBundle.centerIncl hθ halt).toNonUnitalStarAlgHom _)
          (norm_bundleBasis_le hθ halt k) (norm_nonneg _) (norm_nonneg _)
    _ = ‖a.coeff k‖ := mul_one _

/-- Underlying map `BundleSmoothTorus hθ → TwistedTorusBundle hθ halt` sending `a` to
`∑' k, centerIncl (a.coeff k) * bundleBasis k`. -/
noncomputable def bundleSmoothToCStarFun {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (a : BundleSmoothTorus hθ) : TwistedTorusBundle hθ halt :=
  ∑' k : Fin n → ℤ, TwistedTorusBundle.centerIncl hθ halt (a.coeff k) * bundleBasis hθ halt k

private lemma eval_bundleSmoothToCStarFun {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (a : BundleSmoothTorus hθ) (r : X) :
    TwistedTorusBundle.eval hθ halt r (bundleSmoothToCStarFun hθ halt a) =
      smoothToTwistedGroupCStar (halt r) (a.eval r) := by
  have hcont : Continuous (TwistedTorusBundle.eval hθ halt r) :=
    map_continuous (TwistedTorusBundle.eval hθ halt r).toNonUnitalStarAlgHom
  have hsum := ((summable_bundleSmoothToCStar_term hθ halt a).of_norm).hasSum.map
    (TwistedTorusBundle.eval hθ halt r) hcont
  rw [bundleSmoothToCStarFun, ← hsum.tsum_eq]
  change (∑' k : Fin n → ℤ, TwistedTorusBundle.eval hθ halt r
      (TwistedTorusBundle.centerIncl hθ halt (a.coeff k) * bundleBasis hθ halt k)) =
    ∑' k : Fin n → ℤ, (a.eval r).coeff k •
      ((twistedLeftRegular (torusCocycle (θ r)) (Multiplicative.ofAdd k) : unitary _) :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ r)))
  refine tsum_congr fun k ↦ ?_
  rw [map_mul, TwistedTorusBundle.eval_centerIncl, eval_bundleBasis, smul_mul_assoc, one_mul,
    BundleSmoothTorus.eval_coeff]

lemma eq_of_eval_twistedTorusBundle {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) {x y : TwistedTorusBundle hθ halt}
    (h : ∀ r : X, TwistedTorusBundle.eval hθ halt r x = TwistedTorusBundle.eval hθ halt r y) :
    x = y :=
  sub_eq_zero.mp <| TwistedTorusBundle.eq_zero_of_eval_eq_zero hθ halt fun r ↦ by
    rw [map_sub, h r, sub_self]

/-- Canonical unital $*$-algebra embedding `BundleSmoothTorus hθ →⋆ₐ[ℂ] TwistedTorusBundle hθ halt`
sending `a` to `∑' k, centerIncl (a.coeff k) * bundleBasis k`. -/
noncomputable def bundleSmoothToCStar {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) :
    BundleSmoothTorus hθ →⋆ₐ[ℂ] TwistedTorusBundle hθ halt where
  toFun := bundleSmoothToCStarFun hθ halt
  map_one' := eq_of_eval_twistedTorusBundle hθ halt fun r ↦ by
    rw [eval_bundleSmoothToCStarFun, BundleSmoothTorus.eval_one, map_one, map_one]
  map_mul' a b := eq_of_eval_twistedTorusBundle hθ halt fun r ↦ by
    rw [eval_bundleSmoothToCStarFun, BundleSmoothTorus.eval_mul, map_mul, map_mul,
      eval_bundleSmoothToCStarFun, eval_bundleSmoothToCStarFun]
  map_zero' := eq_of_eval_twistedTorusBundle hθ halt fun r ↦ by
    rw [eval_bundleSmoothToCStarFun, BundleSmoothTorus.eval_zero, map_zero, map_zero]
  map_add' a b := eq_of_eval_twistedTorusBundle hθ halt fun r ↦ by
    rw [eval_bundleSmoothToCStarFun, BundleSmoothTorus.eval_add, map_add, map_add,
      eval_bundleSmoothToCStarFun, eval_bundleSmoothToCStarFun]
  commutes' c := eq_of_eval_twistedTorusBundle hθ halt fun r ↦ by
    rw [Algebra.algebraMap_eq_smul_one, eval_bundleSmoothToCStarFun,
      BundleSmoothTorus.eval_smul, BundleSmoothTorus.eval_one, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  map_star' a := eq_of_eval_twistedTorusBundle hθ halt fun r ↦ by
    rw [eval_bundleSmoothToCStarFun, BundleSmoothTorus.eval_star, map_star, map_star,
      eval_bundleSmoothToCStarFun]

/-- Fiber compatibility of `bundleSmoothToCStar`: for every `r : X`,
`eval hθ halt r (bundleSmoothToCStar hθ halt a)` equals
`smoothToTwistedGroupCStar (halt r) (a.eval r)`. -/
@[simp] theorem eval_bundleSmoothToCStar {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (a : BundleSmoothTorus hθ) (r : X) :
    TwistedTorusBundle.eval hθ halt r (bundleSmoothToCStar hθ halt a) =
      smoothToTwistedGroupCStar (halt r) (a.eval r) :=
  eval_bundleSmoothToCStarFun hθ halt a r

@[simp] lemma bundleSmoothToCStar_single {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (f : C(X, ℂ)) (k₀ : Fin n → ℤ) :
    bundleSmoothToCStar hθ halt (BundleSmoothTorus.single hθ f k₀) =
      TwistedTorusBundle.centerIncl hθ halt f * bundleBasis hθ halt k₀ := by
  classical
  change (∑' k : Fin n → ℤ,
    TwistedTorusBundle.centerIncl hθ halt
      (if k = k₀ then f else 0) * bundleBasis hθ halt k) = _
  rw [tsum_eq_single k₀]
  · simp
  · intro k hk; simp [hk]

/-- Injectivity of `bundleSmoothToCStar hθ halt`. -/
theorem bundleSmoothToCStar_injective {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) :
    Function.Injective (bundleSmoothToCStar hθ halt) := by
  intro a b hab
  refine BundleSmoothTorus.eq_of_eval_eq fun r ↦ smoothToTwistedGroupCStar_injective (halt r) ?_
  rw [← eval_bundleSmoothToCStar hθ halt, ← eval_bundleSmoothToCStar hθ halt, hab]

/-- Density of the range of `bundleSmoothToCStar hθ halt` in `TwistedTorusBundle hθ halt`. -/
theorem denseRange_bundleSmoothToCStar {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) :
    Dense ((bundleSmoothToCStar hθ halt).range : Set (TwistedTorusBundle hθ halt)) := by
  let R : StarSubalgebra ℂ (TwistedTorusBundle hθ halt) := (bundleSmoothToCStar hθ halt).range
  have hsub : (Submodule.span ℂ
      {b : TwistedTorusBundle hθ halt |
        ∃ (f : C(X, ℂ)) (k : Fin n → ℤ),
          b = TwistedTorusBundle.centerIncl hθ halt f * (TwistedTorusBundle.weyl hθ halt k : _)} :
      Set (TwistedTorusBundle hθ halt)) ⊆ (R : Set (TwistedTorusBundle hθ halt)) := by
    change Submodule.span ℂ _ ≤ R.toSubmodule
    rw [Submodule.span_le]
    rintro _ ⟨f, k, rfl⟩
    refine ⟨BundleSmoothTorus.single hθ (f * bundleWeylPhase hθ k) k, ?_⟩
    change bundleSmoothToCStar hθ halt
      (BundleSmoothTorus.single hθ (f * bundleWeylPhase hθ k) k) = _
    rw [bundleSmoothToCStar_single, bundleBasis, ← mul_assoc, ← map_mul, mul_assoc f]
    have hph : bundleWeylPhase hθ k * star (bundleWeylPhase hθ k) = 1 := by
      ext r
      change bundleWeylPhase hθ k r * star (bundleWeylPhase hθ k r) = 1
      rw [Complex.star_def, Complex.mul_conj', norm_bundleWeylPhase_apply]
      norm_num
    rw [hph, mul_one]
  exact (TwistedTorusBundle.span_center_weyl_dense hθ halt).mono hsub

/-- Canonical dense smooth $*$-subalgebra `bundleSmoothSubalgebra hθ halt` inside
`TwistedTorusBundle hθ halt`. -/
noncomputable def bundleSmoothSubalgebra {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) :
    StarSubalgebra ℂ (TwistedTorusBundle hθ halt) :=
  (bundleSmoothToCStar hθ halt).range

/-- Canonical $*$-algebra equivalence
`BundleSmoothTorus hθ ≃⋆ₐ[ℂ] bundleSmoothSubalgebra hθ halt`. -/
noncomputable def bundleSmoothSubalgebraEquiv {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) :
    BundleSmoothTorus hθ ≃⋆ₐ[ℂ] bundleSmoothSubalgebra hθ halt :=
  StarAlgEquiv.ofBijective (bundleSmoothToCStar hθ halt).rangeRestrict
    ⟨fun _ _ hab ↦ bundleSmoothToCStar_injective hθ halt (congrArg Subtype.val hab),
      (bundleSmoothToCStar hθ halt).rangeRestrict_surjective⟩

@[simp] lemma coe_bundleSmoothSubalgebraEquiv {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (a : BundleSmoothTorus hθ) :
    ((bundleSmoothSubalgebraEquiv hθ halt a : bundleSmoothSubalgebra hθ halt) :
      TwistedTorusBundle hθ halt) =
    bundleSmoothToCStar hθ halt a := rfl

end BundleSmoothTorusSection

/-! ### Section 5: Smooth Bundle Space `BundleSpace X p q` -/

section BundleSpaceSection

/-- Smooth bundle module $\mathcal{E}^\infty = \mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q, X)$
over a compact space $X$: families of Schwartz functions on $\mathbb{R}^p \times \mathbb{Z}^q$
whose evaluations vary continuously in $r \in X$ and whose Schwartz seminorms decay rapidly in the
discrete variable uniformly over $r \in X$. -/
structure BundleSpace (X : Type) [TopologicalSpace X] [CompactSpace X] (p q : ℕ) where
  /-- Fiber Schwartz element at each `r ∈ X`. -/
  fiber : X → Space p q
  /-- Pointwise continuity of `r ↦ (fiber r).eval x k` on `X`. -/
  eval_continuous : ∀ (k : DiscSpace q) (x : RealSpace p), Continuous fun r : X ↦ (fiber r).eval x k
  /-- Uniform rapid decay of Schwartz seminorms over `r ∈ X` and `k ∈ ℤ^q`. -/
  rapid_unif : ∀ d a b : ℕ, ∃ C : ℝ, ∀ (r : X) (k : DiscSpace q),
    (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b ((fiber r).slice k) ≤ C

namespace BundleSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {p q : ℕ}

@[ext] lemma ext {f g : BundleSpace X p q} (h : ∀ r : X, f.fiber r = g.fiber r) : f = g := by
  cases f; cases g; congr; funext r; exact h r

/-- Joint continuity of `(r, x) ↦ (f.fiber r).eval x k` on `X × ℝ^p`, proved via uniform boundedness
of `fderiv ℝ ((f.fiber r).slice k)` (`rapid_unif 0 0 1`) and the mean value inequality. -/
lemma joint_continuous_eval (f : BundleSpace X p q) (k : DiscSpace q) :
    Continuous fun rx : X × RealSpace p ↦ (f.fiber rx.1).eval rx.2 k := by
  obtain ⟨C, hC⟩ := f.rapid_unif 0 0 1
  set L := max 0 C
  have hLip : ∀ (r : X) (x y : RealSpace p),
      ‖(f.fiber r).eval x k - (f.fiber r).eval y k‖ ≤ L * ‖x - y‖ := fun r x y ↦ by
    have hdiff : ∀ z ∈ (Set.univ : Set (RealSpace p)), DifferentiableAt ℝ ((f.fiber r).slice k) z :=
      fun z _ ↦ (((f.fiber r).slice k).smooth ⊤).differentiable (by simp) z
    have hbd : ∀ z ∈ (Set.univ : Set (RealSpace p)), ‖fderiv ℝ ((f.fiber r).slice k) z‖ ≤ L :=
      fun z _ ↦ by
        have h1 : ‖fderiv ℝ ((f.fiber r).slice k) z‖ ≤
            SchwartzMap.seminorm ℝ 0 1 ((f.fiber r).slice k) := by
          simpa [norm_iteratedFDeriv_one] using
            SchwartzMap.le_seminorm ℝ 0 1 ((f.fiber r).slice k) z
        have h2 := hC r k
        simp only [pow_zero, one_mul] at h2
        exact h1.trans (h2.trans (le_max_right 0 C))
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd trivial trivial
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, x₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_r : ∀ᶠ r in 𝓝 r₀, dist ((f.fiber r).eval x₀ k) ((f.fiber r₀).eval x₀ k) < ε / 2 :=
    (f.eval_continuous k x₀).continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hcont_x : ∀ᶠ x in 𝓝 x₀, L * ‖x - x₀‖ < ε / 2 := by
    have ht : Filter.Tendsto (fun x : RealSpace p ↦ L * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
      have hc : Continuous fun x : RealSpace p ↦ L * ‖x - x₀‖ :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      simpa using hc.tendsto x₀
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hcont_r.prod_nhds hcont_x] with ⟨r, x⟩ ⟨hr, hx⟩
  rw [dist_eq_norm] at hr ⊢
  calc ‖(f.fiber r).eval x k - (f.fiber r₀).eval x₀ k‖
      ≤ ‖(f.fiber r).eval x k - (f.fiber r).eval x₀ k‖ +
          ‖(f.fiber r).eval x₀ k - (f.fiber r₀).eval x₀ k‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ L * ‖x - x₀‖ + ‖(f.fiber r).eval x₀ k - (f.fiber r₀).eval x₀ k‖ :=
        add_le_add_left (hLip r x x₀) _
    _ < ε / 2 + ε / 2 := add_lt_add hx hr
    _ = ε := add_halves ε

noncomputable instance : Zero (BundleSpace X p q) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ continuous_const, fun _ _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩

noncomputable instance : Add (BundleSpace X p q) where
  add f g :=
    { fiber := fun r ↦ f.fiber r + g.fiber r
      eval_continuous := fun k x ↦ (f.eval_continuous k x).add (g.eval_continuous k x)
      rapid_unif := fun d a b ↦ by
        obtain ⟨C₁, hC₁⟩ := f.rapid_unif d a b
        obtain ⟨C₂, hC₂⟩ := g.rapid_unif d a b
        refine ⟨C₁ + C₂, fun r k ↦ ?_⟩
        have htri := map_add_le_add (SchwartzMap.seminorm ℝ a b)
          ((f.fiber r).slice k) ((g.fiber r).slice k)
        calc (1 + (latLen k : ℝ)) ^ d *
              SchwartzMap.seminorm ℝ a b (((f.fiber r + g.fiber r).slice k))
            ≤ (1 + (latLen k : ℝ)) ^ d *
                (SchwartzMap.seminorm ℝ a b ((f.fiber r).slice k) +
                  SchwartzMap.seminorm ℝ a b ((g.fiber r).slice k)) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b ((f.fiber r).slice k) +
                (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b ((g.fiber r).slice k) :=
              mul_add ..
          _ ≤ C₁ + C₂ := add_le_add (hC₁ r k) (hC₂ r k) }

noncomputable instance : Neg (BundleSpace X p q) where
  neg f :=
    { fiber := fun r ↦ -(f.fiber r)
      eval_continuous := fun k x ↦ (f.eval_continuous k x).neg
      rapid_unif := fun d a b ↦ by
        obtain ⟨C, hC⟩ := f.rapid_unif d a b
        exact ⟨C, fun r k ↦ by rw [Space.slice_neg, map_neg_eq_map]; exact hC r k⟩ }

noncomputable instance : SMul ℂ (BundleSpace X p q) where
  smul c f :=
    { fiber := fun r ↦ c • f.fiber r
      eval_continuous := fun k x ↦ continuous_const.mul (f.eval_continuous k x)
      rapid_unif := fun d a b ↦ by
        obtain ⟨C, hC⟩ := f.rapid_unif d a b
        refine ⟨‖c‖ * max 0 C, fun r k ↦ ?_⟩
        rw [Space.slice_smul]
        have hsm : SchwartzMap.seminorm ℝ a b (c • (f.fiber r).slice k) ≤
            ‖c‖ * SchwartzMap.seminorm ℝ a b ((f.fiber r).slice k) := by
          refine SchwartzMap.seminorm_le_bound ℝ a b _ (by positivity) fun x ↦ ?_
          have hder : iteratedFDeriv ℝ b (⇑(c • (f.fiber r).slice k)) x =
              c • iteratedFDeriv ℝ b (⇑((f.fiber r).slice k)) x :=
            iteratedFDeriv_const_smul_apply (R := ℂ)
              ((((f.fiber r).slice k).smooth ⊤).of_le (by simp)).contDiffAt
          rw [hder, norm_smul, ← mul_assoc, mul_comm (‖x‖ ^ a), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (SchwartzMap.le_seminorm ℝ a b ((f.fiber r).slice k) x) (norm_nonneg c)
        calc (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b (c • (f.fiber r).slice k)
            ≤ (1 + (latLen k : ℝ)) ^ d *
                (‖c‖ * SchwartzMap.seminorm ℝ a b ((f.fiber r).slice k)) :=
              mul_le_mul_of_nonneg_left hsm (by positivity)
          _ = ‖c‖ * ((1 + (latLen k : ℝ)) ^ d *
                SchwartzMap.seminorm ℝ a b ((f.fiber r).slice k)) := by ring
          _ ≤ ‖c‖ * max 0 C :=
              mul_le_mul_of_nonneg_left ((hC r k).trans (le_max_right 0 C)) (norm_nonneg c) }

noncomputable instance : AddCommGroup (BundleSpace X p q) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc ..
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm ..
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module ℂ (BundleSpace X p q) where
  one_smul _ := ext fun _ ↦ one_smul ℂ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul ..
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add ..
  add_smul _ _ _ := ext fun _ ↦ add_smul ..
  zero_smul _ := ext fun _ ↦ zero_smul ℂ _

@[simp] lemma fiber_zero (r : X) : (0 : BundleSpace X p q).fiber r = 0 := rfl

@[simp] lemma fiber_add (f g : BundleSpace X p q) (r : X) :
    (f + g).fiber r = f.fiber r + g.fiber r := rfl

@[simp] lemma fiber_neg (f : BundleSpace X p q) (r : X) : (-f).fiber r = -(f.fiber r) := rfl

@[simp] lemma fiber_smul (c : ℂ) (f : BundleSpace X p q) (r : X) :
    (c • f).fiber r = c • f.fiber r := rfl

variable (X) in
/-- Constant bundle section `const X f₀` with fiber `f₀` at every `r ∈ X`. -/
def const (f₀ : Space p q) : BundleSpace X p q where
  fiber _ := f₀
  eval_continuous _ _ := continuous_const
  rapid_unif d a b := by
    obtain ⟨C, hC⟩ := f₀.rapid d a b
    exact ⟨C, fun _ k ↦ hC k⟩

@[simp] lemma const_fiber (f₀ : Space p q) (r : X) : (const X f₀).fiber r = f₀ := rfl

end BundleSpace

end BundleSpaceSection

end RieffelHeisenberg

end CStarAlgebra
