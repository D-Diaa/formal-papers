/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.RieffelBimodule.Assoc
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Rieffel–Li Heisenberg Bimodules: Poisson-Summation Associativity

Part 3 of the Rieffel–Li Heisenberg pre-imprimitivity bimodule construction: proves Rieffel's
associativity identity
$$({}_{\mathcal{B}^\infty}\langle f, g \rangle) \cdot h =
  f \cdot \langle g, h \rangle_{\mathcal{A}^\infty}$$
on $\mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q, \mathbb{C})$ under standard Lean axioms via
multivariate Poisson summation (`SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis`),
linear change of variables (`ContinuousLinearEquiv.fourier_comp`), and Fourier inversion
(`Continuous.fourierInv_fourier_eq`).

## Main declarations

- `CStarAlgebra.RieffelHeisenberg.phaseSplitCLE`: canonical measure-preserving split
  `RealSpace (2 * p) ≃L[ℝ] RealSpace p × RealSpace p`.
- `CStarAlgebra.RieffelHeisenberg.tensorSchwartz`, `fourier_tensorSchwartz`: Schwartz tensor
  product on `RealSpace (2 * p)` and its factored Fourier transform.
- `CStarAlgebra.RieffelHeisenberg.poisson_tsum_matrix`: multivariate Poisson summation for any
  `f : 𝓢(RealSpace (2 * p), ℂ)` and invertible `M : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ` with
  shift `v : RealSpace (2 * p)`.
- `CStarAlgebra.RieffelHeisenberg.poisson_heisenberg_real`: the core `2p`-dimensional Poisson
  summation identity transforming the primal Heisenberg kernel sum into `|det T₁₁|⁻¹` times
  the dual Heisenberg kernel sum.
- `CStarAlgebra.RieffelHeisenberg.rieffel_assoc`: Rieffel's bimodule associativity identity
  `leftSmoothAct h D (leftSmoothInner h D f g) h' =`
  `rightSmoothAct h D f (rightSmoothInner h D g h')`.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite
open scoped CStarAlgebra ComplexOrder FourierTransform InnerProductSpace Matrix Real SchwartzMap
  Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 1: Phase-Space Split, Tensor Schwartz Functions, and Matrix Poisson Summation -/

section PhaseSpacePoisson

/-- Canonical real continuous linear equivalence `RealSpace (2 * p) ≃L[ℝ] RealSpace p × RealSpace p`
splitting coordinates `0, ..., p - 1` and `p, ..., 2p - 1`. -/
noncomputable def phaseSplitCLE (p : ℕ) :
    RealSpace (2 * p) ≃L[ℝ] (RealSpace p × RealSpace p) :=
  { toFun := fun v ↦
      ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ v ⟨i.1, by omega⟩),
       (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ v ⟨p + i.1, by omega⟩))
    invFun := fun xy ↦
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm fun k ↦
        if hk : k.1 < p then xy.1 ⟨k.1, hk⟩ else xy.2 ⟨k.1 - p, by omega⟩
    map_add' := fun _ _ ↦ by ext i <;> rfl
    map_smul' := fun _ _ ↦ by ext i <;> rfl
    left_inv := fun v ↦ by
      ext k
      change (if hk : k.1 < p then v ⟨k.1, by omega⟩ else v ⟨p + (k.1 - p), by omega⟩) = v k
      by_cases hk : k.1 < p
      · simp only [hk, ↓reduceDIte]
      · simp only [hk, ↓reduceDIte]
        exact congrArg (fun j : Fin (2 * p) ↦ v j) (Fin.ext (by dsimp only; omega))
    right_inv := fun ⟨x, y⟩ ↦ by
      refine Prod.ext (by ext i; change (if hk : i.1 < p then x ⟨i.1, hk⟩ else _) = x i
                          simp only [i.isLt, ↓reduceDIte]) ?_
      ext i
      change (if hk : p + i.1 < p then x ⟨p + i.1, hk⟩ else y ⟨p + i.1 - p, by omega⟩) = y i
      simp only [show ¬ p + i.1 < p by omega, ↓reduceDIte]
      exact congrArg (fun j : Fin p ↦ y j) (Fin.ext (by dsimp only; omega))
    continuous_toFun :=
      (Continuous.prodMk
        ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦
            (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin (2 * p))).continuous))
        ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦
            (EuclideanSpace.proj (⟨p + i.1, by omega⟩ : Fin (2 * p))).continuous)))
    continuous_invFun :=
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm.continuous.comp
        (continuous_pi fun k ↦ by
          by_cases hk : k.1 < p
          · simp only [hk, ↓reduceDIte]
            exact (EuclideanSpace.proj (⟨k.1, hk⟩ : Fin p)).continuous.comp continuous_fst
          · simp only [hk, ↓reduceDIte]
            exact (EuclideanSpace.proj (⟨k.1 - p, by omega⟩ : Fin p)).continuous.comp
              continuous_snd) }

@[simp] lemma phaseSplitCLE_fst {p : ℕ} (v : RealSpace (2 * p)) (i : Fin p) :
    (phaseSplitCLE p v).1 i = v ⟨i.1, by omega⟩ := rfl

@[simp] lemma phaseSplitCLE_snd {p : ℕ} (v : RealSpace (2 * p)) (i : Fin p) :
    (phaseSplitCLE p v).2 i = v ⟨p + i.1, by omega⟩ := rfl

lemma phaseSplitCLE_inner {p : ℕ} (u v : RealSpace (2 * p)) :
    ⟪u, v⟫_ℝ = ⟪(phaseSplitCLE p u).1, (phaseSplitCLE p v).1⟫_ℝ +
      ⟪(phaseSplitCLE p u).2, (phaseSplitCLE p v).2⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨p + i.1, by omega⟩)
      invFun := fun k ↦ if hk : k.1 < p then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - p, by omega⟩
      left_inv := fun x ↦ by
        rcases x with i | i
        · simp
        · simp [show ¬ p + i.1 < p by omega]
      right_inv := fun k ↦ by
        by_cases hk : k.1 < p <;> simp [hk, Fin.ext_iff]; omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

/-- `phaseSplitCLE p` is measure-preserving between Lebesgue measure on `RealSpace (2 * p)` and
the product Lebesgue measure on `RealSpace p × RealSpace p`. -/
lemma measurePreserving_phaseSplitCLE (p : ℕ) :
    MeasurePreserving (phaseSplitCLE p)
      (volume : Measure (RealSpace (2 * p)))
      ((volume : Measure (RealSpace p)).prod (volume : Measure (RealSpace p))) := by
  let σ : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨p + i.1, by omega⟩)
      invFun := fun k ↦ if hk : k.1 < p then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - p, by omega⟩
      left_inv := fun x ↦ by
        rcases x with i | i
        · simp
        · simp [show ¬ p + i.1 < p by omega]
      right_inv := fun k ↦ by
        by_cases hk : k.1 < p <;> simp [hk, Fin.ext_iff]; omega }
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ).symm
      (volume : Measure (Fin (2 * p) → ℝ))
      (volume : Measure (Fin p ⊕ Fin p → ℝ)) :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin p ↦ ℝ))
      (volume : Measure (Fin p ⊕ Fin p → ℝ))
      ((volume : Measure (Fin p → ℝ)).prod (volume : Measure (Fin p → ℝ))) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ ↦ volume)
  have hcomp := ((PiLp.volume_preserving_toLp (Fin p)).prod
    (PiLp.volume_preserving_toLp (Fin p))).comp
    (h2.comp (h1.comp (PiLp.volume_preserving_ofLp (Fin (2 * p)))))
  have hfun : (⇑(phaseSplitCLE p)) =
      (fun xy : (Fin p → ℝ) × (Fin p → ℝ) ↦ (WithLp.toLp 2 xy.1, WithLp.toLp 2 xy.2)) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin p ↦ ℝ)) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ).symm ∘
        (@WithLp.ofLp 2 (Fin (2 * p) → ℝ)) := by
    funext v
    refine Prod.ext (by ext i; rfl) (by ext i; rfl)
  rw [hfun]
  exact hcomp

/-- Integral over `RealSpace (2 * p)` equals the integral over `RealSpace p × RealSpace p`
via `phaseSplitCLE p`. -/
lemma integral_phaseSplit {p : ℕ} (F : RealSpace (2 * p) → ℂ) :
    ∫ v : RealSpace (2 * p), F v =
      ∫ xy : RealSpace p × RealSpace p, F ((phaseSplitCLE p).symm xy) := by
  let e : RealSpace (2 * p) ≃ᵐ RealSpace p × RealSpace p :=
    (phaseSplitCLE p).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e.symm
      ((volume : Measure (RealSpace p)).prod (volume : Measure (RealSpace p)))
      (volume : Measure (RealSpace (2 * p))) :=
    (measurePreserving_phaseSplitCLE p).symm e
  exact (hmp.integral_comp' F).symm

/-- **Tensor product** of two Schwartz functions `α, β : 𝓢(RealSpace p, ℂ)` as a Schwartz function
on `RealSpace (2 * p)`: `(tensorSchwartz α β)(u', u'') = α u' * β u''`. -/
noncomputable def tensorSchwartz {p : ℕ} (α β : 𝓢(RealSpace p, ℂ)) :
    𝓢(RealSpace (2 * p), ℂ) := by
  let p1 : RealSpace (2 * p) →L[ℝ] RealSpace p :=
    (ContinuousLinearMap.fst ℝ (RealSpace p) (RealSpace p)).comp
      (phaseSplitCLE p).toContinuousLinearMap
  let p2 : RealSpace (2 * p) →L[ℝ] RealSpace p :=
    (ContinuousLinearMap.snd ℝ (RealSpace p) (RealSpace p)).comp
      (phaseSplitCLE p).toContinuousLinearMap
  have hs1 : ContDiff ℝ (⊤ : ℕ∞) (α ∘ p1) := (α.smooth ⊤).comp p1.contDiff
  have hs2 : ContDiff ℝ (⊤ : ℕ∞) (β ∘ p2) := (β.smooth ⊤).comp p2.contDiff
  refine
    { toFun := fun u ↦ α (p1 u) * β (p2 u)
      smooth' := ContDiff.mul hs1 hs2
      decay' := fun k n ↦ ?_ }
  have hnorm_le : ∀ u : RealSpace (2 * p), ‖u‖ ≤ ‖p1 u‖ + ‖p2 u‖ := fun u ↦ by
    have hsq : ‖u‖ ^ 2 = ‖p1 u‖ ^ 2 + ‖p2 u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      exact phaseSplitCLE_inner u u
    have h1 : ‖u‖ ^ 2 ≤ (‖p1 u‖ + ‖p2 u‖) ^ 2 := by
      nlinarith [norm_nonneg (p1 u), norm_nonneg (p2 u)]
    exact (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp h1
  have hpow_le : ∀ u : RealSpace (2 * p), ‖u‖ ^ k ≤ (2 : ℝ) ^ k * (‖p1 u‖ ^ k + ‖p2 u‖ ^ k) :=
    fun u ↦ by
      have hm : ‖p1 u‖ + ‖p2 u‖ ≤ 2 * max ‖p1 u‖ ‖p2 u‖ := by
        have := le_max_left ‖p1 u‖ ‖p2 u‖; have := le_max_right ‖p1 u‖ ‖p2 u‖; linarith
      calc ‖u‖ ^ k ≤ (‖p1 u‖ + ‖p2 u‖) ^ k := pow_le_pow_left₀ (norm_nonneg u) (hnorm_le u) k
        _ ≤ (2 * max ‖p1 u‖ ‖p2 u‖) ^ k := pow_le_pow_left₀ (by positivity) hm k
        _ = 2 ^ k * (max ‖p1 u‖ ‖p2 u‖) ^ k := mul_pow ..
        _ ≤ 2 ^ k * (‖p1 u‖ ^ k + ‖p2 u‖ ^ k) := by
            gcongr
            rcases le_total ‖p1 u‖ ‖p2 u‖ with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
            · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  let C : ℝ := (2 : ℝ) ^ k * ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * ‖p1‖ ^ j * ‖p2‖ ^ (n - j) *
      (SchwartzMap.seminorm ℝ k j α * SchwartzMap.seminorm ℝ 0 (n - j) β +
        SchwartzMap.seminorm ℝ 0 j α * SchwartzMap.seminorm ℝ k (n - j) β)
  refine ⟨C, fun u ↦ ?_⟩
  have hfun : (fun v ↦ α (p1 v) * β (p2 v)) = fun v ↦ (α ∘ p1) v • (β ∘ p2) v := rfl
  rw [hfun]
  have hleib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (n := n) hs1 hs2 u (by simp)
  have hd1 : ∀ j : ℕ, ‖iteratedFDeriv ℝ j (α ∘ p1) u‖ ≤
      ‖p1‖ ^ j * ‖iteratedFDeriv ℝ j α (p1 u)‖ := fun j ↦ by
    rw [p1.iteratedFDeriv_comp_right (α.smooth ⊤) u (by simp)]
    calc ‖(iteratedFDeriv ℝ j α (p1 u)).compContinuousLinearMap fun _ ↦ p1‖
        ≤ ‖iteratedFDeriv ℝ j α (p1 u)‖ * ∏ _i : Fin j, ‖p1‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖p1‖ ^ j * ‖iteratedFDeriv ℝ j α (p1 u)‖ := by
          simp [Finset.prod_const, mul_comm]
  have hd2 : ∀ j : ℕ, ‖iteratedFDeriv ℝ j (β ∘ p2) u‖ ≤
      ‖p2‖ ^ j * ‖iteratedFDeriv ℝ j β (p2 u)‖ := fun j ↦ by
    rw [p2.iteratedFDeriv_comp_right (β.smooth ⊤) u (by simp)]
    calc ‖(iteratedFDeriv ℝ j β (p2 u)).compContinuousLinearMap fun _ ↦ p2‖
        ≤ ‖iteratedFDeriv ℝ j β (p2 u)‖ * ∏ _i : Fin j, ‖p2‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖p2‖ ^ j * ‖iteratedFDeriv ℝ j β (p2 u)‖ := by
          simp [Finset.prod_const, mul_comm]
  calc ‖u‖ ^ k * ‖iteratedFDeriv ℝ n (fun v ↦ (α ∘ p1) v • (β ∘ p2) v) u‖
      ≤ (2 : ℝ) ^ k * (‖p1 u‖ ^ k + ‖p2 u‖ ^ k) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (α ∘ p1) u‖ *
              ‖iteratedFDeriv ℝ (n - j) (β ∘ p2) u‖ :=
        mul_le_mul (hpow_le u) hleib (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ k * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) *
            ((‖p1 u‖ ^ k + ‖p2 u‖ ^ k) *
              (‖iteratedFDeriv ℝ j (α ∘ p1) u‖ * ‖iteratedFDeriv ℝ (n - j) (β ∘ p2) u‖)) := by
        rw [mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ C := by
        simp only [C]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        have h1 := hd1 j; have h2 := hd2 (n - j)
        have ha_k : ‖p1 u‖ ^ k * ‖iteratedFDeriv ℝ j α (p1 u)‖ ≤ SchwartzMap.seminorm ℝ k j α :=
          SchwartzMap.le_seminorm ℝ k j α (p1 u)
        have ha_0 : ‖iteratedFDeriv ℝ j α (p1 u)‖ ≤ SchwartzMap.seminorm ℝ 0 j α := by
          simpa using SchwartzMap.le_seminorm ℝ 0 j α (p1 u)
        have hb_k : ‖p2 u‖ ^ k * ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖ ≤
            SchwartzMap.seminorm ℝ k (n - j) β :=
          SchwartzMap.le_seminorm ℝ k (n - j) β (p2 u)
        have hb_0 : ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖ ≤ SchwartzMap.seminorm ℝ 0 (n - j) β := by
          simpa using SchwartzMap.le_seminorm ℝ 0 (n - j) β (p2 u)
        have hprod : ‖iteratedFDeriv ℝ j (α ∘ p1) u‖ * ‖iteratedFDeriv ℝ (n - j) (β ∘ p2) u‖ ≤
            ‖p1‖ ^ j * ‖p2‖ ^ (n - j) *
              (‖iteratedFDeriv ℝ j α (p1 u)‖ * ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖) := by
          calc ‖iteratedFDeriv ℝ j (α ∘ p1) u‖ * ‖iteratedFDeriv ℝ (n - j) (β ∘ p2) u‖
              ≤ (‖p1‖ ^ j * ‖iteratedFDeriv ℝ j α (p1 u)‖) *
                  (‖p2‖ ^ (n - j) * ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = _ := by ring
        have hmid : (‖p1 u‖ ^ k + ‖p2 u‖ ^ k) *
              (‖iteratedFDeriv ℝ j α (p1 u)‖ * ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖) ≤
            SchwartzMap.seminorm ℝ k j α * SchwartzMap.seminorm ℝ 0 (n - j) β +
              SchwartzMap.seminorm ℝ 0 j α * SchwartzMap.seminorm ℝ k (n - j) β := by
          have t1 : ‖p1 u‖ ^ k * (‖iteratedFDeriv ℝ j α (p1 u)‖ *
              ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖) ≤
              SchwartzMap.seminorm ℝ k j α * SchwartzMap.seminorm ℝ 0 (n - j) β := by
            rw [← mul_assoc]
            exact mul_le_mul ha_k hb_0 (norm_nonneg _) (apply_nonneg _ _)
          have t2 : ‖p2 u‖ ^ k * (‖iteratedFDeriv ℝ j α (p1 u)‖ *
              ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖) ≤
              SchwartzMap.seminorm ℝ 0 j α * SchwartzMap.seminorm ℝ k (n - j) β := by
            have : ‖p2 u‖ ^ k * (‖iteratedFDeriv ℝ j α (p1 u)‖ *
                ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖) =
                ‖iteratedFDeriv ℝ j α (p1 u)‖ *
                  (‖p2 u‖ ^ k * ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖) := by ring
            rw [this]
            exact mul_le_mul ha_0 hb_k (by positivity) (apply_nonneg _ _)
          linarith
        calc (n.choose j : ℝ) *
              ((‖p1 u‖ ^ k + ‖p2 u‖ ^ k) *
                (‖iteratedFDeriv ℝ j (α ∘ p1) u‖ * ‖iteratedFDeriv ℝ (n - j) (β ∘ p2) u‖))
            ≤ (n.choose j : ℝ) *
                ((‖p1 u‖ ^ k + ‖p2 u‖ ^ k) *
                  (‖p1‖ ^ j * ‖p2‖ ^ (n - j) *
                    (‖iteratedFDeriv ℝ j α (p1 u)‖ * ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖))) := by
              gcongr
          _ = (n.choose j : ℝ) * ‖p1‖ ^ j * ‖p2‖ ^ (n - j) *
                ((‖p1 u‖ ^ k + ‖p2 u‖ ^ k) *
                  (‖iteratedFDeriv ℝ j α (p1 u)‖ * ‖iteratedFDeriv ℝ (n - j) β (p2 u)‖)) := by
              ring
          _ ≤ (n.choose j : ℝ) * ‖p1‖ ^ j * ‖p2‖ ^ (n - j) *
                (SchwartzMap.seminorm ℝ k j α * SchwartzMap.seminorm ℝ 0 (n - j) β +
                  SchwartzMap.seminorm ℝ 0 j α * SchwartzMap.seminorm ℝ k (n - j) β) := by
              gcongr

@[simp] lemma tensorSchwartz_apply {p : ℕ} (α β : 𝓢(RealSpace p, ℂ)) (u : RealSpace (2 * p)) :
    tensorSchwartz α β u = α (phaseSplitCLE p u).1 * β (phaseSplitCLE p u).2 := rfl

/-- Reflect a Schwartz function `φ : 𝓢(RealSpace p, ℂ)` by `x ↦ φ (-x)`. -/
noncomputable def negSchwartz {p : ℕ} (φ : 𝓢(RealSpace p, ℂ)) : 𝓢(RealSpace p, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) φ

@[simp] lemma negSchwartz_apply {p : ℕ} (φ : 𝓢(RealSpace p, ℂ)) (x : RealSpace p) :
    negSchwartz φ x = φ (-x) := rfl

/-- The `2p`-dimensional Fourier transform of `tensorSchwartz α β` factors as
`(𝓕 α) u' * (𝓕 β) u''`. -/
lemma fourier_tensorSchwartz {p : ℕ} (α β : 𝓢(RealSpace p, ℂ)) (w : RealSpace (2 * p)) :
    𝓕 (tensorSchwartz α β : RealSpace (2 * p) → ℂ) w =
      𝓕 (α : RealSpace p → ℂ) (phaseSplitCLE p w).1 *
        𝓕 (β : RealSpace p → ℂ) (phaseSplitCLE p w).2 := by
  rw [Real.fourier_eq, integral_phaseSplit]
  have hfn : (fun xy : RealSpace p × RealSpace p ↦
        𝐞 (-⟪(phaseSplitCLE p).symm xy, w⟫_ℝ) • tensorSchwartz α β ((phaseSplitCLE p).symm xy)) =
      fun xy : RealSpace p × RealSpace p ↦
        (𝐞 (-⟪xy.1, (phaseSplitCLE p w).1⟫_ℝ) • α xy.1) *
        (𝐞 (-⟪xy.2, (phaseSplitCLE p w).2⟫_ℝ) • β xy.2) := by
    funext ⟨u', u''⟩
    have hsp : phaseSplitCLE p ((phaseSplitCLE p).symm (u', u'')) = (u', u'') :=
      (phaseSplitCLE p).apply_symm_apply (u', u'')
    rw [tensorSchwartz_apply, phaseSplitCLE_inner, hsp]
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    have hexp :
        Complex.exp (((2 * Real.pi * -(⟪u', (phaseSplitCLE p w).1⟫_ℝ +
            ⟪u'', (phaseSplitCLE p w).2⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * -⟪u', (phaseSplitCLE p w).1⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * -⟪u'', (phaseSplitCLE p w).2⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hfn]
  have hvol : (volume : Measure (RealSpace p × RealSpace p)) =
      (volume : Measure (RealSpace p)).prod (volume : Measure (RealSpace p)) := rfl
  rw [hvol]
  exact (MeasureTheory.integral_prod_mul
    (f := fun u' : RealSpace p ↦ 𝐞 (-⟪u', (phaseSplitCLE p w).1⟫_ℝ) • α u')
    (g := fun u'' : RealSpace p ↦ 𝐞 (-⟪u'', (phaseSplitCLE p w).2⟫_ℝ) • β u'')).trans
    (by rw [Real.fourier_eq, Real.fourier_eq])

/-- Invertible real matrix `M : Matrix (Fin d) (Fin d) ℝ` as a `ContinuousLinearEquiv` on
`RealSpace d = EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matrixCLE {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    RealSpace d ≃L[ℝ] RealSpace d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (M *ᵥ v.ofLp)
      invFun := fun v ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (M⁻¹ *ᵥ v.ofLp)
      map_add' := fun u v ↦ by
        ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r u ↦ by
        ext i; simp [Matrix.mulVec_smul]
      left_inv := fun v ↦ by
        ext i
        change (M⁻¹ *ᵥ (M *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
          Matrix.one_mulVec]
      right_inv := fun v ↦ by
        ext i
        change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM),
          Matrix.one_mulVec] }

@[simp] lemma matrixCLE_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (v : RealSpace d) (i : Fin d) :
    matrixCLE M hM v i = (M *ᵥ v.ofLp) i := rfl

@[simp] lemma matrixCLE_symm_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (v : RealSpace d) (i : Fin d) :
    (matrixCLE M hM).symm v i = (M⁻¹ *ᵥ v.ofLp) i := rfl

lemma det_matrixCLE {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    LinearMap.det (matrixCLE M hM).toLinearEquiv.toLinearMap = M.det := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hlin : (matrixCLE M hM).toLinearEquiv.toLinearMap = Matrix.toLin b b M := by
    refine b.ext fun j ↦ ?_
    ext i
    change (M *ᵥ (b j).ofLp) i = (Matrix.toLin b b M (b j)) i
    rw [Matrix.toLin_self]
    have hL : (M *ᵥ (b j).ofLp) i = M i j := by
      simp [b, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    have hR : (∑ k : Fin d, M k j • b k).ofLp i = M i j := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [EuclideanSpace.single, Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hL.trans hR.symm
  rw [hlin, LinearMap.det_toLin]

lemma adjoint_matrixCLE_symm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (y : RealSpace d) :
    ContinuousLinearMap.adjoint ((matrixCLE M hM).symm : RealSpace d →L[ℝ] RealSpace d) y =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ((Mᵀ)⁻¹ *ᵥ y.ofLp) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change dotProduct y.ofLp (M⁻¹ *ᵥ x.ofLp) = dotProduct ((Mᵀ)⁻¹ *ᵥ y.ofLp) x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_nonsing_inv, dotProduct_comm,
    ← Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]

/-- Cast an integer lattice vector `l : Fin d → ℤ` into `RealSpace d`. -/
noncomputable def intToRealSpace {d : ℕ} (l : Fin d → ℤ) : RealSpace d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (l i : ℝ))

@[simp] lemma intToRealSpace_apply {d : ℕ} (l : Fin d → ℤ) (i : Fin d) :
    intToRealSpace l i = (l i : ℝ) := rfl

/-- **Multivariate Poisson summation over `M(ℤ^d)` with shift `v`**:
for any `f : 𝓢(RealSpace d, ℂ)`, invertible `M : Matrix (Fin d) (Fin d) ℝ`, and `v : RealSpace d`,
$$\sum_{l \in \mathbb{Z}^d} f(M l + v) =
  |\det M|^{-1} \sum_{m \in \mathbb{Z}^d}
    \widehat{f}((M^T)^{-1} m) \, e(\langle M^{-1} v, m \rangle).$$
Note that `⟪M⁻¹ v, m⟫ = ⟪v, (Mᵀ)⁻¹ m⟫`. -/
theorem poisson_tsum_matrix {d : ℕ} (f : 𝓢(RealSpace d, ℂ))
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) (v : RealSpace d) :
    ∑' l : Fin d → ℤ, f (matrixCLE M hM (intToRealSpace l) + v) =
      (|M.det|⁻¹ : ℝ) •
        ∑' m : Fin d → ℤ,
          𝓕 (f : RealSpace d → ℂ)
              ((EuclideanSpace.equiv (Fin d) ℝ).symm ((Mᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))) *
            ePhase ⟪v, (EuclideanSpace.equiv (Fin d) ℝ).symm
              ((Mᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))⟫_ℝ := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let A := matrixCLE M hM
  let g : 𝓢(RealSpace d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hpoiss := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis g o (A.symm v)
  let eZ : (Fin d → ℤ) ≃ Submodule.span ℤ (Set.range o) :=
    ((o.toBasis.restrictScalars ℤ).equivFun.symm.trans
      (LinearEquiv.ofEq _ _ (by rw [o.coe_toBasis]))).toEquiv
  have heZ_coe : ∀ l : Fin d → ℤ, ((eZ l : Submodule.span ℤ (Set.range o)) : RealSpace d) =
      intToRealSpace l := fun l ↦ by
    ext j
    have h1 : ((eZ l : Submodule.span ℤ (Set.range o)) : RealSpace d) =
        ∑ i : Fin d, l i • o i := by
      change (((o.toBasis.restrictScalars ℤ).equivFun.symm l :
        Submodule.span ℤ (Set.range o.toBasis)) : RealSpace d) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [SetLike.val_smul, Module.Basis.restrictScalars_apply, OrthonormalBasis.coe_toBasis]
    rw [h1]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, zsmul_eq_mul,
      intToRealSpace, o, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [EuclideanSpace.single, Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hlhs : ∑' l : Fin d → ℤ, f (A (intToRealSpace l) + v) =
      ∑' ℓ : Submodule.span ℤ (Set.range o), g (A.symm v + ℓ) := by
    rw [← eZ.tsum_eq]
    refine tsum_congr fun l ↦ ?_
    change f (A (intToRealSpace l) + v) = f (A (A.symm v + (eZ l : RealSpace d)))
    rw [heZ_coe l, A.map_add, A.apply_symm_apply, add_comm]
  have hrhs : ∑' m : Submodule.span ℤ (Set.range o),
        𝓕 (g : RealSpace d → ℂ) m * cexp (2 * π * I * ⟪A.symm v, (m : RealSpace d)⟫_ℝ) =
      (|M.det|⁻¹ : ℝ) •
        ∑' m : Fin d → ℤ,
          𝓕 (f : RealSpace d → ℂ)
              ((EuclideanSpace.equiv (Fin d) ℝ).symm ((Mᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))) *
            ePhase ⟪v, (EuclideanSpace.equiv (Fin d) ℝ).symm
              ((Mᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))⟫_ℝ := by
    rw [← eZ.tsum_eq, Complex.real_smul, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [heZ_coe m]
    have hg_four : 𝓕 (g : RealSpace d → ℂ) (intToRealSpace m) =
        (|M.det|⁻¹ : ℝ) • 𝓕 (f : RealSpace d → ℂ)
          ((EuclideanSpace.equiv (Fin d) ℝ).symm ((Mᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))) := by
      have h1 := A.fourier_comp (f : RealSpace d → ℂ) (intToRealSpace m)
      rw [det_matrixCLE, adjoint_matrixCLE_symm] at h1
      exact h1
    have hinner : ⟪A.symm v, intToRealSpace m⟫_ℝ =
        ⟪v, (EuclideanSpace.equiv (Fin d) ℝ).symm ((Mᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))⟫_ℝ := by
      have hadj := adjoint_matrixCLE_symm M hM (intToRealSpace m)
      change ⟪(A.symm : RealSpace d →L[ℝ] RealSpace d) v, intToRealSpace m⟫_ℝ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
      rfl
    have hexp : cexp (2 * π * I *
          ⟪v, (EuclideanSpace.equiv (Fin d) ℝ).symm ((Mᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))⟫_ℝ) =
        ePhase ⟪v, (EuclideanSpace.equiv (Fin d) ℝ).symm ((Mᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))⟫_ℝ := rfl
    rw [hg_four, hinner, hexp, Complex.real_smul, mul_assoc]
  exact hlhs.trans (hpoiss.trans hrhs)

end PhaseSpacePoisson

/-! ### Section 2: `2p`-Dimensional Heisenberg Poisson Identity -/

section HeisenbergPoisson

/-- Single-factor Fourier transform of `u' ↦ e(-⟪u', ξ⟫) * φ (x - u')` at `w'`:
`e(-⟪x, w' + ξ⟫) * ∫ z, e(⟪z, w' + ξ⟫) * φ z`. -/
lemma fourier_modulate_translate_neg {p : ℕ} (φ : 𝓢(RealSpace p, ℂ)) (x ξ w' : RealSpace p) :
    𝓕 (modulateSchwartz (-ξ) (translateSchwartz x (negSchwartz φ)) : RealSpace p → ℂ) w' =
      ePhase (-⟪x, w' + ξ⟫_ℝ) * ∫ z : RealSpace p, ePhase ⟪z, w' + ξ⟫_ℝ * φ z := by
  rw [Real.fourier_eq, ← integral_const_mul]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun u' : RealSpace p ↦
      ePhase (-⟪x, w' + ξ⟫_ℝ) * (ePhase ⟪u', w' + ξ⟫_ℝ * φ u')) x
  rw [← hshift]
  have hrefl := (MeasureTheory.integral_neg_eq_self
    (fun u' : RealSpace p ↦
      ePhase (-⟪x, w' + ξ⟫_ℝ) * (ePhase ⟪u' + x, w' + ξ⟫_ℝ * φ (u' + x))) volume).symm
  rw [hrefl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u' ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, modulateSchwartz_apply,
    translateSchwartz_apply, negSchwartz_apply]
  have harg1 : -(u' - x) = -u' + x := by abel
  rw [harg1, ← mul_assoc, ← mul_assoc, ← ePhase_add]
  have hphase : Complex.exp (((2 * Real.pi * (-⟪u', w'⟫_ℝ) : ℝ) : ℂ) * Complex.I) *
        ePhase ⟪u', -ξ⟫_ℝ =
      ePhase (-⟪x, w' + ξ⟫_ℝ + ⟪-u' + x, w' + ξ⟫_ℝ) := by
    simp only [ePhase_eq_exp]
    rw [← Complex.exp_add]
    congr 1
    have hi : -⟪u', w'⟫_ℝ + ⟪u', -ξ⟫_ℝ = -⟪x, w' + ξ⟫_ℝ + ⟪-u' + x, w' + ξ⟫_ℝ := by
      rw [inner_add_left, inner_neg_left, inner_neg_right, inner_add_right, inner_add_right]; ring
    push_cast
    have hci : (-⟪u', w'⟫_ℝ : ℂ) + (⟪u', -ξ⟫_ℝ : ℂ) =
        (-⟪x, w' + ξ⟫_ℝ : ℂ) + (⟪-u' + x, w' + ξ⟫_ℝ : ℂ) := by exact_mod_cast hi
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hci
  rw [hphase]

/-- Single-factor Fourier transform of `u'' ↦ (𝓕 (translateSchwartz (-x) η)) (u'' - ξ)` at `w''`:
`e(-⟪ξ, w''⟫) * η (x - w'')`. -/
lemma fourier_translate_fourier_translate {p : ℕ} (η : 𝓢(RealSpace p, ℂ))
    (x ξ w'' : RealSpace p) :
    𝓕 (translateSchwartz ξ (SchwartzMap.fourierTransformCLM ℂ (translateSchwartz (-x) η)) :
        RealSpace p → ℂ) w'' =
      ePhase (-⟪ξ, w''⟫_ℝ) * η (x - w'') := by
  let ψ : 𝓢(RealSpace p, ℂ) := translateSchwartz (-x) η
  have hFψ : (SchwartzMap.fourierTransformCLM ℂ ψ : RealSpace p → ℂ) =
      𝓕 (ψ : RealSpace p → ℂ) := rfl
  rw [Real.fourier_eq]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun u'' : RealSpace p ↦
      𝐞 (-⟪u'', w''⟫_ℝ) •
        (translateSchwartz ξ (SchwartzMap.fourierTransformCLM ℂ ψ) u'')) ξ
  change ∫ u'' : RealSpace p,
      𝐞 (-⟪u'', w''⟫_ℝ) •
        (translateSchwartz ξ (SchwartzMap.fourierTransformCLM ℂ ψ) u'') = _
  rw [← hshift]
  have hfactor : ∫ u'' : RealSpace p,
        𝐞 (-⟪u'' + ξ, w''⟫_ℝ) •
          (translateSchwartz ξ (SchwartzMap.fourierTransformCLM ℂ ψ) (u'' + ξ)) =
      ePhase (-⟪ξ, w''⟫_ℝ) *
        ∫ u'' : RealSpace p, 𝐞 (⟪u'', -w''⟫_ℝ) • (𝓕 (ψ : RealSpace p → ℂ) u'') := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u'' ↦ ?_)
    simp only [translateSchwartz_apply, add_sub_cancel_right, hFψ, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, inner_add_left, inner_neg_right, ePhase_eq_exp]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfactor]
  congr 1
  have hinv : 𝓕⁻ (𝓕 (ψ : RealSpace p → ℂ)) (-w'') = ψ (-w'') :=
    congrFun (ψ.continuous.fourierInv_fourier_eq ψ.integrable
      (SchwartzMap.fourierTransformCLM ℂ ψ).integrable) (-w'')
  rw [Real.fourierInv_eq] at hinv
  rw [hinv]
  simp only [ψ, translateSchwartz_apply, sub_neg_eq_add, neg_add_eq_sub]

/-- **Core `2p`-dimensional Heisenberg Poisson summation identity**:
for any `φ, ψ, η : 𝓢(RealSpace p, ℂ)`, `x : RealSpace p`, invertible
`T₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ`, and shift `v : RealSpace (2 * p)`,
$$\sum_{l \in \mathbb{Z}^{2p}}
  \varphi(x - u') \int_y e(\langle x - u' - y, u'' \rangle) \eta(y + u') \overline{\psi(y)}\, dy$$
(with `u = T₁₁ l + v = (u', u'')`) transforms via Poisson summation into `|det T₁₁|⁻¹` times the
dual sum over `m ∈ ℤ^{2p}` with `w = (T₁₁ᵀ)⁻¹ m = (w', w'')`. -/
theorem poisson_heisenberg_real {p : ℕ} (φ ψ η : 𝓢(RealSpace p, ℂ)) (x : RealSpace p)
    (T₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) (hT : T₁₁.det ≠ 0) (v : RealSpace (2 * p)) :
    ∑' l : Fin (2 * p) → ℤ,
      (let u := matrixCLE T₁₁ hT (intToRealSpace l) + v
       let u' := (phaseSplitCLE p u).1
       let u'' := (phaseSplitCLE p u).2
       φ (x - u') *
         ∫ y : RealSpace p, ePhase (⟪x - u' - y, u''⟫_ℝ) * (η (y + u') * star (ψ y))) =
    (|T₁₁.det|⁻¹ : ℝ) •
      ∑' m : Fin (2 * p) → ℤ,
        (let w : RealSpace (2 * p) :=
           (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
             ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
         let w' := (phaseSplitCLE p w).1
         let w'' := (phaseSplitCLE p w).2
         ePhase ⟪v, w⟫_ℝ * ePhase (-⟪x, w'⟫_ℝ) * η (x - w'') *
           ∫ z : RealSpace p, ePhase ⟪z, w'⟫_ℝ * (star (ψ (z - w'')) * φ z)) := by
  let cSch : 𝓢(RealSpace p, ℂ) :=
    SchwartzMap.fourierTransformCLM ℂ (conjSchwartz (translateSchwartz (-x) ψ))
  let ηHat : 𝓢(RealSpace p, ℂ) := SchwartzMap.fourierTransformCLM ℂ (translateSchwartz (-x) η)
  let α : RealSpace p → 𝓢(RealSpace p, ℂ) := fun ξ ↦
    modulateSchwartz (-ξ) (translateSchwartz x (negSchwartz φ))
  let β : RealSpace p → 𝓢(RealSpace p, ℂ) := fun ξ ↦ translateSchwartz ξ ηHat
  let T : RealSpace p → 𝓢(RealSpace (2 * p), ℂ) := fun ξ ↦ tensorSchwartz (α ξ) (β ξ)
  -- Step 1: Pointwise in `ξ`, apply `poisson_tsum_matrix` to `T ξ`.
  have hpoiss_ξ : ∀ ξ : RealSpace p,
      cSch ξ * ∑' l : Fin (2 * p) → ℤ,
          T ξ (matrixCLE T₁₁ hT (intToRealSpace l) + v) =
        (|T₁₁.det|⁻¹ : ℝ) •
          (cSch ξ * ∑' m : Fin (2 * p) → ℤ,
            (let w : RealSpace (2 * p) :=
               (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
                 ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
             𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)) := fun ξ ↦ by
    rw [poisson_tsum_matrix (T ξ) T₁₁ hT v, Complex.real_smul, Complex.real_smul,
      ← mul_assoc, mul_comm (cSch ξ), mul_assoc]
  -- Step 2: Integrate both sides over `ξ : RealSpace p`.
  have hint_eq :
      ∫ ξ : RealSpace p,
        ∑' l : Fin (2 * p) → ℤ, cSch ξ * T ξ (matrixCLE T₁₁ hT (intToRealSpace l) + v) =
      (|T₁₁.det|⁻¹ : ℝ) •
        ∫ ξ : RealSpace p,
          ∑' m : Fin (2 * p) → ℤ,
            (let w : RealSpace (2 * p) :=
               (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
                 ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
             cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)) := by
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [tsum_mul_left, tsum_mul_left, hpoiss_ξ ξ]
  -- Step 3: Evaluate the `ξ`-integral of a single LHS term `cSch ξ * T ξ u`.
  have hlhs_eval : ∀ u : RealSpace (2 * p),
      ∫ ξ : RealSpace p, cSch ξ * T ξ u =
        φ (x - (phaseSplitCLE p u).1) *
          ∫ y : RealSpace p,
            ePhase (⟪x - (phaseSplitCLE p u).1 - y, (phaseSplitCLE p u).2⟫_ℝ) *
              (η (y + (phaseSplitCLE p u).1) * star (ψ y)) := fun u ↦ by
    set u' := (phaseSplitCLE p u).1
    set u'' := (phaseSplitCLE p u).2
    -- Rewrite the `y`-integral via `s = y + u' - x` (`y = s + x - u'`).
    have hy_shift : ∫ y : RealSpace p, ePhase (⟪x - u' - y, u''⟫_ℝ) * (η (y + u') * star (ψ y)) =
        ∫ s : RealSpace p, ePhase (-⟪s, u''⟫_ℝ) * (η (s + x) * star (ψ (s + x - u'))) := by
      have hsub := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun y : RealSpace p ↦ ePhase (⟪x - u' - y, u''⟫_ℝ) * (η (y + u') * star (ψ y))) (x - u')
      rw [← hsub]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have h1 : x - u' - (s + (x - u')) = -s := by abel
      have h2 : s + (x - u') + u' = s + x := by abel
      have h3 : s + (x - u') = s + x - u' := by abel
      rw [h1, h2, h3, inner_neg_left]
    rw [hy_shift]
    -- Use Fourier inversion for `star (ψ (s + x - u')) = ∫ ξ, e(⟪s - u', ξ⟫) * cSch ξ dξ`
    -- and Fubini on `ℝ^p × ℝ^p`.
    have hψ_inv : ∀ s : RealSpace p,
        star (ψ (s + x - u')) = ∫ ξ : RealSpace p, ePhase ⟪s - u', ξ⟫_ℝ * cSch ξ := fun s ↦ by
      have hinv : 𝓕⁻ (𝓕 (conjSchwartz (translateSchwartz (-x) ψ) : RealSpace p → ℂ)) (s - u') =
          conjSchwartz (translateSchwartz (-x) ψ) (s - u') :=
        congrFun ((conjSchwartz (translateSchwartz (-x) ψ)).continuous.fourierInv_fourier_eq
          (conjSchwartz (translateSchwartz (-x) ψ)).integrable cSch.integrable) (s - u')
      rw [Real.fourierInv_eq] at hinv
      have hlhs' : conjSchwartz (translateSchwartz (-x) ψ) (s - u') = star (ψ (s + x - u')) := by
        simp only [conjSchwartz_apply, translateSchwartz_apply, sub_neg_eq_add]
        congr 2; abel
      rw [← hlhs', ← hinv]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      change (𝐞 ⟪ξ, s - u'⟫_ℝ : ℂ) • cSch ξ = ePhase ⟪s - u', ξ⟫_ℝ * cSch ξ
      simp only [smul_eq_mul, Real.fourierChar_apply, ePhase_eq_exp,
        real_inner_comm ξ (s - u')]
      congr 2; push_cast; ring
    have hfub_int : Integrable (fun p : RealSpace p × RealSpace p ↦
        (ePhase (-⟪p.1, u''⟫_ℝ) * η (p.1 + x)) * (ePhase ⟪p.1 - u', p.2⟫_ℝ * cSch p.2))
        ((volume : Measure (RealSpace p)).prod (volume : Measure (RealSpace p))) := by
      have hnorm_eq : ∀ p : RealSpace p × RealSpace p,
          ‖(ePhase (-⟪p.1, u''⟫_ℝ) * η (p.1 + x)) * (ePhase ⟪p.1 - u', p.2⟫_ℝ * cSch p.2)‖ =
            ‖translateSchwartz (-x) η p.1‖ * ‖cSch p.2‖ := fun ⟨s, ξ⟩ ↦ by
        simp only [norm_mul, norm_ePhase, one_mul, translateSchwartz_apply, sub_neg_eq_add]
      refine Integrable.mono'
        (((translateSchwartz (-x) η).integrable.norm).mul_prod cSch.integrable.norm) ?_
        (Filter.Eventually.of_forall fun p ↦ le_of_eq (hnorm_eq p))
      exact (Continuous.aestronglyMeasurable (by
        have hc1 : Continuous fun p : RealSpace p × RealSpace p ↦ ePhase (-⟪p.1, u''⟫_ℝ) :=
          (Complex.continuous_exp.comp (by fun_prop))
        have hc2 : Continuous fun p : RealSpace p × RealSpace p ↦ η (p.1 + x) :=
          η.continuous.comp (continuous_fst.add continuous_const)
        have hc3 : Continuous fun p : RealSpace p × RealSpace p ↦ ePhase ⟪p.1 - u', p.2⟫_ℝ :=
          (Complex.continuous_exp.comp (by fun_prop))
        have hc4 : Continuous fun p : RealSpace p × RealSpace p ↦ cSch p.2 :=
          cSch.continuous.comp continuous_snd
        exact (hc1.mul hc2).mul (hc3.mul hc4)))
    have hcalc : ∫ s : RealSpace p, ePhase (-⟪s, u''⟫_ℝ) * (η (s + x) * star (ψ (s + x - u'))) =
        ∫ ξ : RealSpace p, cSch ξ * (ePhase (-⟪u', ξ⟫_ℝ) * ηHat (u'' - ξ)) := by
      calc ∫ s : RealSpace p, ePhase (-⟪s, u''⟫_ℝ) * (η (s + x) * star (ψ (s + x - u')))
          = ∫ s : RealSpace p, ∫ ξ : RealSpace p,
              (ePhase (-⟪s, u''⟫_ℝ) * η (s + x)) * (ePhase ⟪s - u', ξ⟫_ℝ * cSch ξ) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
            dsimp only
            rw [hψ_inv s, ← integral_const_mul, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
        _ = ∫ ξ : RealSpace p, ∫ s : RealSpace p,
              (ePhase (-⟪s, u''⟫_ℝ) * η (s + x)) * (ePhase ⟪s - u', ξ⟫_ℝ * cSch ξ) :=
            MeasureTheory.integral_integral_swap hfub_int
        _ = ∫ ξ : RealSpace p, cSch ξ * (ePhase (-⟪u', ξ⟫_ℝ) * ηHat (u'' - ξ)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
            dsimp only
            change _ = cSch ξ * (ePhase (-⟪u', ξ⟫_ℝ) *
              𝓕 (translateSchwartz (-x) η : RealSpace p → ℂ) (u'' - ξ))
            rw [Real.fourier_eq, ← integral_const_mul, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
            dsimp only
            simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
              translateSchwartz_apply, sub_neg_eq_add]
            have hphase : ePhase (-⟪s, u''⟫_ℝ) * ePhase ⟪s - u', ξ⟫_ℝ =
                ePhase (-⟪u', ξ⟫_ℝ) *
                  Complex.exp (((2 * Real.pi * (-⟪s, u'' - ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
              simp only [ePhase_eq_exp]
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1
              have hi : -⟪s, u''⟫_ℝ + ⟪s - u', ξ⟫_ℝ = -⟪u', ξ⟫_ℝ + -⟪s, u'' - ξ⟫_ℝ := by
                rw [inner_sub_left, inner_sub_right]; ring
              push_cast
              have hci : (-⟪s, u''⟫_ℝ : ℂ) + (⟪s - u', ξ⟫_ℝ : ℂ) =
                  (-⟪u', ξ⟫_ℝ : ℂ) + (-⟪s, u'' - ξ⟫_ℝ : ℂ) := by exact_mod_cast hi
              linear_combination 2 * (Real.pi : ℂ) * Complex.I * hci
            calc (ePhase (-⟪s, u''⟫_ℝ) * η (s + x)) * (ePhase ⟪s - u', ξ⟫_ℝ * cSch ξ)
                = cSch ξ * ((ePhase (-⟪s, u''⟫_ℝ) * ePhase ⟪s - u', ξ⟫_ℝ) * η (s + x)) := by ring
              _ = cSch ξ * (ePhase (-⟪u', ξ⟫_ℝ) *
                    (Complex.exp (((2 * Real.pi * (-⟪s, u'' - ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) *
                      η (s + x))) := by
                  rw [hphase]; ring
    rw [hcalc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    simp only [T, α, β, tensorSchwartz_apply, modulateSchwartz_apply, translateSchwartz_apply,
      negSchwartz_apply, inner_neg_right]
    have h1 : -(u' - x) = x - u' := by abel
    rw [h1]; ring
  -- Step 4: Evaluate the `ξ`-integral of a single RHS term `cSch ξ * (𝓕 (T ξ) w * e(⟪v, w⟫))`.
  have hrhs_eval : ∀ w : RealSpace (2 * p),
      ∫ ξ : RealSpace p, cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ) =
        ePhase ⟪v, w⟫_ℝ * ePhase (-⟪x, (phaseSplitCLE p w).1⟫_ℝ) *
          η (x - (phaseSplitCLE p w).2) *
          ∫ z : RealSpace p,
            ePhase ⟪z, (phaseSplitCLE p w).1⟫_ℝ *
              (star (ψ (z - (phaseSplitCLE p w).2)) * φ z) := fun w ↦ by
    set w' := (phaseSplitCLE p w).1
    set w'' := (phaseSplitCLE p w).2
    have hψ_inv : ∀ z : RealSpace p,
        star (ψ (z - w'')) = ∫ ξ : RealSpace p, ePhase ⟪z - x - w'', ξ⟫_ℝ * cSch ξ := fun z ↦ by
      have hinv : 𝓕⁻ (𝓕 (conjSchwartz (translateSchwartz (-x) ψ) : RealSpace p → ℂ))
            (z - x - w'') = conjSchwartz (translateSchwartz (-x) ψ) (z - x - w'') :=
        congrFun ((conjSchwartz (translateSchwartz (-x) ψ)).continuous.fourierInv_fourier_eq
          (conjSchwartz (translateSchwartz (-x) ψ)).integrable cSch.integrable) (z - x - w'')
      rw [Real.fourierInv_eq] at hinv
      have hlhs' : conjSchwartz (translateSchwartz (-x) ψ) (z - x - w'') = star (ψ (z - w'')) := by
        simp only [conjSchwartz_apply, translateSchwartz_apply, sub_neg_eq_add]
        congr 2; abel
      rw [← hlhs', ← hinv]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      change (𝐞 ⟪ξ, z - x - w''⟫_ℝ : ℂ) • cSch ξ = ePhase ⟪z - x - w'', ξ⟫_ℝ * cSch ξ
      simp only [smul_eq_mul, Real.fourierChar_apply, ePhase_eq_exp,
        real_inner_comm ξ (z - x - w'')]
      congr 2; push_cast; ring
    have hfub_int : Integrable (fun p : RealSpace p × RealSpace p ↦
        (ePhase ⟪p.1, w'⟫_ℝ * φ p.1) * (ePhase ⟪p.1 - x - w'', p.2⟫_ℝ * cSch p.2))
        ((volume : Measure (RealSpace p)).prod (volume : Measure (RealSpace p))) := by
      have hnorm_eq : ∀ p : RealSpace p × RealSpace p,
          ‖(ePhase ⟪p.1, w'⟫_ℝ * φ p.1) * (ePhase ⟪p.1 - x - w'', p.2⟫_ℝ * cSch p.2)‖ =
            ‖φ p.1‖ * ‖cSch p.2‖ := fun ⟨z, ξ⟩ ↦ by
        simp only [norm_mul, norm_ePhase, one_mul]
      refine Integrable.mono' (φ.integrable.norm.mul_prod cSch.integrable.norm) ?_
        (Filter.Eventually.of_forall fun p ↦ le_of_eq (hnorm_eq p))
      exact Continuous.aestronglyMeasurable (by
        have hc1 : Continuous fun p : RealSpace p × RealSpace p ↦ ePhase ⟪p.1, w'⟫_ℝ :=
          Complex.continuous_exp.comp (by fun_prop)
        have hc2 : Continuous fun p : RealSpace p × RealSpace p ↦ φ p.1 :=
          φ.continuous.comp continuous_fst
        have hc3 : Continuous fun p : RealSpace p × RealSpace p ↦ ePhase ⟪p.1 - x - w'', p.2⟫_ℝ :=
          Complex.continuous_exp.comp (by fun_prop)
        have hc4 : Continuous fun p : RealSpace p × RealSpace p ↦ cSch p.2 :=
          cSch.continuous.comp continuous_snd
        exact (hc1.mul hc2).mul (hc3.mul hc4))
    have hcalc : ∫ z : RealSpace p, ePhase ⟪z, w'⟫_ℝ * (star (ψ (z - w'')) * φ z) =
        ∫ ξ : RealSpace p,
          cSch ξ * (ePhase (-⟪x, ξ⟫_ℝ) * ePhase (-⟪ξ, w''⟫_ℝ) *
            ∫ z : RealSpace p, ePhase ⟪z, w' + ξ⟫_ℝ * φ z) := by
      calc ∫ z : RealSpace p, ePhase ⟪z, w'⟫_ℝ * (star (ψ (z - w'')) * φ z)
          = ∫ z : RealSpace p, ∫ ξ : RealSpace p,
              (ePhase ⟪z, w'⟫_ℝ * φ z) * (ePhase ⟪z - x - w'', ξ⟫_ℝ * cSch ξ) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [hψ_inv z, ← integral_mul_const, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
        _ = ∫ ξ : RealSpace p, ∫ z : RealSpace p,
              (ePhase ⟪z, w'⟫_ℝ * φ z) * (ePhase ⟪z - x - w'', ξ⟫_ℝ * cSch ξ) :=
            MeasureTheory.integral_integral_swap hfub_int
        _ = ∫ ξ : RealSpace p,
              cSch ξ * (ePhase (-⟪x, ξ⟫_ℝ) * ePhase (-⟪ξ, w''⟫_ℝ) *
                ∫ z : RealSpace p, ePhase ⟪z, w' + ξ⟫_ℝ * φ z) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
            dsimp only
            rw [← integral_const_mul, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            dsimp only
            have hphase : ePhase ⟪z, w'⟫_ℝ * ePhase ⟪z - x - w'', ξ⟫_ℝ =
                ePhase (-⟪x, ξ⟫_ℝ) * ePhase (-⟪ξ, w''⟫_ℝ) * ePhase ⟪z, w' + ξ⟫_ℝ := by
              rw [← ePhase_add, ← ePhase_add, ← ePhase_add]
              congr 1
              rw [inner_sub_left, inner_sub_left, inner_add_right, real_inner_comm ξ w'']; ring
            calc (ePhase ⟪z, w'⟫_ℝ * φ z) * (ePhase ⟪z - x - w'', ξ⟫_ℝ * cSch ξ)
                = cSch ξ * ((ePhase ⟪z, w'⟫_ℝ * ePhase ⟪z - x - w'', ξ⟫_ℝ) * φ z) := by ring
              _ = cSch ξ * (ePhase (-⟪x, ξ⟫_ℝ) * ePhase (-⟪ξ, w''⟫_ℝ) *
                    (ePhase ⟪z, w' + ξ⟫_ℝ * φ z)) := by rw [hphase]; ring
    rw [hcalc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourier_tensorSchwartz, fourier_modulate_translate_neg,
      fourier_translate_fourier_translate]
    have hph : ePhase (-⟪x, w' + ξ⟫_ℝ) = ePhase (-⟪x, w'⟫_ℝ) * ePhase (-⟪x, ξ⟫_ℝ) := by
      rw [← ePhase_add]; congr 1; rw [inner_add_right]; ring
    rw [hph]; ring
  -- Step 5: Justify exchanging `∫ ξ` and `∑' l` on LHS, and `∫ ξ` and `∑' m` on RHS, via
  -- `integral_tsum_of_summable_integral_norm`.
  have hlhs_swap :
      ∑' l : Fin (2 * p) → ℤ,
        ∫ ξ : RealSpace p, cSch ξ * T ξ (matrixCLE T₁₁ hT (intToRealSpace l) + v) =
      ∫ ξ : RealSpace p,
        ∑' l : Fin (2 * p) → ℤ, cSch ξ * T ξ (matrixCLE T₁₁ hT (intToRealSpace l) + v) := by
    let d := 4 * p
    obtain ⟨C_mat, hC_mat, hinv_bd⟩ := sum_natAbs_inl_le_of_invertible T₁₁ hT
    -- For each `l`, bound `∫ ξ, ‖cSch ξ * T ξ u_l‖` by `C / (1 + latLen l)^(4p)`.
    have hpt_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ l : Fin (2 * p) → ℤ,
        (1 + (latLen l : ℝ)) ^ d *
          ∫ ξ : RealSpace p, ‖cSch ξ * T ξ (matrixCLE T₁₁ hT (intToRealSpace l) + v)‖ ≤ K := by
      let Cφ := (2 : ℝ) ^ d * (1 + ‖x‖) ^ d *
        ((2 : ℝ) ^ d * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ d 0 φ))
      let Cη := (2 : ℝ) ^ d * (SchwartzMap.seminorm ℝ 0 0 ηHat + SchwartzMap.seminorm ℝ d 0 ηHat)
      let I_c := ∫ ξ : RealSpace p, (1 + ‖ξ‖) ^ d * ‖cSch ξ‖
      have hIc_int : Integrable (fun ξ : RealSpace p ↦ (1 + ‖ξ‖) ^ d * ‖cSch ξ‖) := by
        have hpt_c : ∀ ξ : RealSpace p, (1 + ‖ξ‖) ^ d * ‖cSch ξ‖ ≤
            ((2 : ℝ) ^ (d + p + 1) *
              (SchwartzMap.seminorm ℝ 0 0 cSch + SchwartzMap.seminorm ℝ (d + p + 1) 0 cSch)) *
            ((1 + ‖ξ‖) ^ (p + 1))⁻¹ := fun ξ ↦ by
          have hpos : (0 : ℝ) < (1 + ‖ξ‖) ^ (p + 1) := by positivity
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          have h1 := one_add_norm_pow_mul_norm_le (d + p + 1) cSch ξ
          have hsp : (1 + ‖ξ‖) ^ (d + p + 1) = (1 + ‖ξ‖) ^ d * (1 + ‖ξ‖) ^ (p + 1) := by
            rw [show d + p + 1 = d + (p + 1) by omega, pow_add]
          rw [hsp] at h1; linarith
        refine ((integrable_inv_one_add_norm_pow p).const_mul _).mono' ?_
          (Filter.Eventually.of_forall fun ξ ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact hpt_c ξ)
        exact Continuous.aestronglyMeasurable (by fun_prop)
      have hIc_nn : 0 ≤ I_c := integral_nonneg fun _ ↦ by positivity
      let Mφ := SchwartzMap.seminorm ℝ 0 0 φ
      let Mη := SchwartzMap.seminorm ℝ 0 0 ηHat
      let K_u := (2 : ℝ) ^ d * (Cφ * Mη + Mφ * Cη) * I_c
      let K_lat := ((1 + C_mat) * (1 + ‖(phaseSplitCLE p v).1‖ + ‖(phaseSplitCLE p v).2‖)) ^ d
      refine ⟨K_lat * K_u, by positivity, fun l ↦ ?_⟩
      set u := matrixCLE T₁₁ hT (intToRealSpace l) + v
      set u' := (phaseSplitCLE p u).1
      set u'' := (phaseSplitCLE p u).2
      have hlat_le : 1 + (latLen l : ℝ) ≤
          (1 + C_mat) * (1 + ‖(phaseSplitCLE p v).1‖ + ‖(phaseSplitCLE p v).2‖) *
            (1 + ‖u'‖ + ‖u''‖) := by
        have h1 : (latLen l : ℝ) = ∑ i : Fin (2 * p), |((l i : ℤ) : ℝ)| := by
          rw [latLen_def, Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Int.cast_abs]
        have h2 := hinv_bd (fun i ↦ (l i : ℝ))
        have hu1 : (EuclideanSpace.equiv (Fin p) ℝ).symm
              (fun i ↦ (T₁₁ *ᵥ (fun j ↦ (l j : ℝ))) ⟨i.1, by omega⟩) =
            u' - (phaseSplitCLE p v).1 := by
          ext i
          simp only [u', u, phaseSplitCLE_fst, PiLp.sub_apply, PiLp.add_apply, matrixCLE_apply,
            intToRealSpace]
          exact (add_sub_cancel_right _ _).symm
        have hu2 : (EuclideanSpace.equiv (Fin p) ℝ).symm
              (fun i ↦ (T₁₁ *ᵥ (fun j ↦ (l j : ℝ))) ⟨p + i.1, by omega⟩) =
            u'' - (phaseSplitCLE p v).2 := by
          ext i
          simp only [u'', u, phaseSplitCLE_snd, PiLp.sub_apply, PiLp.add_apply, matrixCLE_apply,
            intToRealSpace]
          exact (add_sub_cancel_right _ _).symm
        rw [hu1, hu2] at h2
        have hn1 : ‖u' - (phaseSplitCLE p v).1‖ ≤ ‖u'‖ + ‖(phaseSplitCLE p v).1‖ :=
          norm_sub_le _ _
        have hn2 : ‖u'' - (phaseSplitCLE p v).2‖ ≤ ‖u''‖ + ‖(phaseSplitCLE p v).2‖ :=
          norm_sub_le _ _
        rw [h1]
        have hsum_le : (∑ i : Fin (2 * p), |(l i : ℝ)|) ≤
            C_mat * ((‖u'‖ + ‖u''‖) + (‖(phaseSplitCLE p v).1‖ + ‖(phaseSplitCLE p v).2‖)) := by
          have := h2.trans (mul_le_mul_of_nonneg_left (add_le_add hn1 hn2) hC_mat.le)
          linarith
        have hA : 0 ≤ ‖u'‖ + ‖u''‖ := by positivity
        have hB : 0 ≤ ‖(phaseSplitCLE p v).1‖ + ‖(phaseSplitCLE p v).2‖ := by positivity
        have hstep1 : 1 + (∑ i : Fin (2 * p), |(l i : ℝ)|) ≤
            (1 + C_mat) *
              (1 + (‖u'‖ + ‖u''‖) + (‖(phaseSplitCLE p v).1‖ + ‖(phaseSplitCLE p v).2‖)) := by
          nlinarith
        have hstep2 : 1 + (‖u'‖ + ‖u''‖) + (‖(phaseSplitCLE p v).1‖ + ‖(phaseSplitCLE p v).2‖) ≤
            (1 + (‖(phaseSplitCLE p v).1‖ + ‖(phaseSplitCLE p v).2‖)) * (1 + (‖u'‖ + ‖u''‖)) := by
          nlinarith
        have hstep3 := hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by linarith))
        nlinarith
      have hpow_lat : (1 + (latLen l : ℝ)) ^ d ≤ K_lat * (1 + ‖u'‖ + ‖u''‖) ^ d := by
        calc (1 + (latLen l : ℝ)) ^ d
            ≤ ((1 + C_mat) * (1 + ‖(phaseSplitCLE p v).1‖ + ‖(phaseSplitCLE p v).2‖) *
                (1 + ‖u'‖ + ‖u''‖)) ^ d :=
              pow_le_pow_left₀ (by positivity) hlat_le d
          _ = K_lat * (1 + ‖u'‖ + ‖u''‖) ^ d := mul_pow ..
      have hu_bound : (1 + ‖u'‖ + ‖u''‖) ^ d *
          ∫ ξ : RealSpace p, ‖cSch ξ * T ξ u‖ ≤ K_u := by
        have h1 : (1 + ‖u'‖) ^ d * ‖φ (x - u')‖ ≤ Cφ := by
          have htri : 1 + ‖u'‖ ≤ (1 + ‖x‖) * (1 + ‖x - u'‖) := by
            have : ‖u'‖ ≤ ‖x‖ + ‖x - u'‖ := by
              calc ‖u'‖ = ‖x - (x - u')‖ := by rw [sub_sub_cancel]
                _ ≤ ‖x‖ + ‖x - u'‖ := norm_sub_le _ _
            nlinarith [norm_nonneg x, norm_nonneg (x - u')]
          have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          calc (1 + ‖u'‖) ^ d * ‖φ (x - u')‖
              ≤ ((1 + ‖x‖) * (1 + ‖x - u'‖)) ^ d * ‖φ (x - u')‖ := by
                gcongr
            _ = (1 + ‖x‖) ^ d * ((1 + ‖x - u'‖) ^ d * ‖φ (x - u')‖) := by rw [mul_pow]; ring
            _ ≤ (1 + ‖x‖) ^ d * ((2 : ℝ) ^ d *
                  (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ d 0 φ)) :=
                mul_le_mul_of_nonneg_left
                  (one_add_norm_pow_mul_norm_le d φ (x - u')) (by positivity)
            _ ≤ Cφ := by
                have hnn : 0 ≤ (1 + ‖x‖) ^ d * ((2 : ℝ) ^ d *
                    (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ d 0 φ)) := by positivity
                simp only [Cφ]
                nlinarith
        have hφ0 : ‖φ (x - u')‖ ≤ Mφ := by
          simpa [Mφ, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 φ (x - u')
        have hη0 : ∀ ξ : RealSpace p, ‖ηHat (u'' - ξ)‖ ≤ Mη := fun ξ ↦ by
          simpa [Mη, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 ηHat (u'' - ξ)
        have hpt_ξ : ∀ ξ : RealSpace p,
            (1 + ‖u'‖ + ‖u''‖) ^ d * ‖cSch ξ * T ξ u‖ ≤
              (2 : ℝ) ^ d * (Cφ * Mη + Mφ * Cη) * ((1 + ‖ξ‖) ^ d * ‖cSch ξ‖) := fun ξ ↦ by
          have hnormT : ‖cSch ξ * T ξ u‖ = ‖cSch ξ‖ * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖) := by
            simp only [T, α, β, tensorSchwartz_apply, modulateSchwartz_apply,
              translateSchwartz_apply, negSchwartz_apply, norm_mul, norm_ePhase, one_mul]
            have : -(u' - x) = x - u' := by abel
            rw [this]
          rw [hnormT]
          have hcomb : (1 + ‖u'‖ + ‖u''‖) ^ d ≤
              (2 : ℝ) ^ d * ((1 + ‖u'‖) ^ d + (1 + ‖u''‖) ^ d) := by
            have hle : 1 + ‖u'‖ + ‖u''‖ ≤ 2 * max (1 + ‖u'‖) (1 + ‖u''‖) := by
              have := le_max_left (1 + ‖u'‖) (1 + ‖u''‖)
              have := le_max_right (1 + ‖u'‖) (1 + ‖u''‖)
              linarith [norm_nonneg u', norm_nonneg u'']
            calc (1 + ‖u'‖ + ‖u''‖) ^ d ≤ (2 * max (1 + ‖u'‖) (1 + ‖u''‖)) ^ d :=
                  pow_le_pow_left₀ (by positivity) hle d
              _ = 2 ^ d * (max (1 + ‖u'‖) (1 + ‖u''‖)) ^ d := mul_pow ..
              _ ≤ 2 ^ d * ((1 + ‖u'‖) ^ d + (1 + ‖u''‖) ^ d) := by
                  gcongr
                  rcases le_total (1 + ‖u'‖) (1 + ‖u''‖) with h | h
                  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
                  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
          have h2 : (1 + ‖u''‖) ^ d * ‖ηHat (u'' - ξ)‖ ≤ Cη * (1 + ‖ξ‖) ^ d := by
            have htri : 1 + ‖u''‖ ≤ (1 + ‖u'' - ξ‖) * (1 + ‖ξ‖) := by
              have : ‖u''‖ ≤ ‖u'' - ξ‖ + ‖ξ‖ := by
                calc ‖u''‖ = ‖(u'' - ξ) + ξ‖ := by rw [sub_add_cancel]
                  _ ≤ ‖u'' - ξ‖ + ‖ξ‖ := norm_add_le _ _
              nlinarith [norm_nonneg (u'' - ξ), norm_nonneg ξ]
            calc (1 + ‖u''‖) ^ d * ‖ηHat (u'' - ξ)‖
                ≤ ((1 + ‖u'' - ξ‖) * (1 + ‖ξ‖)) ^ d * ‖ηHat (u'' - ξ)‖ := by gcongr
              _ = ((1 + ‖u'' - ξ‖) ^ d * ‖ηHat (u'' - ξ)‖) * (1 + ‖ξ‖) ^ d := by
                  rw [mul_pow]; ring
              _ ≤ Cη * (1 + ‖ξ‖) ^ d :=
                  mul_le_mul_of_nonneg_right (one_add_norm_pow_mul_norm_le d ηHat (u'' - ξ))
                    (by positivity)
          have h1_le_ξ : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg ξ])
          have ht1 : (1 + ‖u'‖) ^ d * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖) ≤
              Cφ * Mη * (1 + ‖ξ‖) ^ d := by
            calc (1 + ‖u'‖) ^ d * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖)
                = ((1 + ‖u'‖) ^ d * ‖φ (x - u')‖) * ‖ηHat (u'' - ξ)‖ := by ring
              _ ≤ Cφ * Mη := mul_le_mul h1 (hη0 ξ) (norm_nonneg _) (by positivity)
              _ ≤ Cφ * Mη * (1 + ‖ξ‖) ^ d := le_mul_of_one_le_right (by positivity) h1_le_ξ
          have ht2 : (1 + ‖u''‖) ^ d * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖) ≤
              Mφ * Cη * (1 + ‖ξ‖) ^ d := by
            calc (1 + ‖u''‖) ^ d * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖)
                = ‖φ (x - u')‖ * ((1 + ‖u''‖) ^ d * ‖ηHat (u'' - ξ)‖) := by ring
              _ ≤ Mφ * (Cη * (1 + ‖ξ‖) ^ d) := mul_le_mul hφ0 h2 (by positivity) (by positivity)
              _ = Mφ * Cη * (1 + ‖ξ‖) ^ d := by ring
          calc (1 + ‖u'‖ + ‖u''‖) ^ d * (‖cSch ξ‖ * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖))
              ≤ (2 : ℝ) ^ d * ((1 + ‖u'‖) ^ d + (1 + ‖u''‖) ^ d) *
                  (‖cSch ξ‖ * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖)) :=
                mul_le_mul_of_nonneg_right hcomb (by positivity)
            _ = (2 : ℝ) ^ d * ‖cSch ξ‖ *
                  ((1 + ‖u'‖) ^ d * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖) +
                    (1 + ‖u''‖) ^ d * (‖φ (x - u')‖ * ‖ηHat (u'' - ξ)‖)) := by ring
            _ ≤ (2 : ℝ) ^ d * ‖cSch ξ‖ * (Cφ * Mη * (1 + ‖ξ‖) ^ d + Mφ * Cη * (1 + ‖ξ‖) ^ d) := by
                gcongr
            _ = (2 : ℝ) ^ d * (Cφ * Mη + Mφ * Cη) * ((1 + ‖ξ‖) ^ d * ‖cSch ξ‖) := by ring
        have hint_u : Integrable (fun ξ : RealSpace p ↦ ‖cSch ξ * T ξ u‖) := by
          refine (cSch.integrable.norm.const_mul (Mφ * Mη)).mono' ?_
            (Filter.Eventually.of_forall fun ξ ↦ ?_)
          · exact Continuous.aestronglyMeasurable (by
              have hc1 : Continuous fun ξ : RealSpace p ↦ cSch ξ := cSch.continuous
              have hc2 : Continuous fun ξ : RealSpace p ↦ T ξ u := by
                have hfn : (fun ξ : RealSpace p ↦ T ξ u) =
                    fun ξ ↦ (ePhase ⟪u', -ξ⟫_ℝ * φ (x - u')) * ηHat (u'' - ξ) := funext fun ξ ↦ by
                  simp only [T, α, β, tensorSchwartz_apply, modulateSchwartz_apply,
                    translateSchwartz_apply, negSchwartz_apply]
                  have : -(u' - x) = x - u' := by abel
                  rw [this]
                rw [hfn]
                exact ((Complex.continuous_exp.comp (by fun_prop)).mul continuous_const).mul
                  (ηHat.continuous.comp (continuous_const.sub continuous_id))
              exact (hc1.mul hc2).norm)
          · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
            have hTle : ‖T ξ u‖ ≤ Mφ * Mη := by
              simp only [T, α, β, tensorSchwartz_apply, modulateSchwartz_apply,
                translateSchwartz_apply, negSchwartz_apply, norm_mul, norm_ePhase, one_mul]
              have : -(u' - x) = x - u' := by abel
              rw [this]
              exact mul_le_mul hφ0 (hη0 ξ) (norm_nonneg _) (by positivity)
            calc ‖cSch ξ‖ * ‖T ξ u‖ ≤ ‖cSch ξ‖ * (Mφ * Mη) :=
                  mul_le_mul_of_nonneg_left hTle (norm_nonneg _)
              _ = Mφ * Mη * ‖cSch ξ‖ := mul_comm _ _
        calc (1 + ‖u'‖ + ‖u''‖) ^ d * ∫ ξ : RealSpace p, ‖cSch ξ * T ξ u‖
            = ∫ ξ : RealSpace p, (1 + ‖u'‖ + ‖u''‖) ^ d * ‖cSch ξ * T ξ u‖ :=
              (integral_const_mul ..).symm
          _ ≤ ∫ ξ : RealSpace p, (2 : ℝ) ^ d * (Cφ * Mη + Mφ * Cη) *
                ((1 + ‖ξ‖) ^ d * ‖cSch ξ‖) :=
              integral_mono (hint_u.const_mul _) (hIc_int.const_mul _) hpt_ξ
          _ = K_u := integral_const_mul ..
      calc (1 + (latLen l : ℝ)) ^ d * ∫ ξ : RealSpace p, ‖cSch ξ * T ξ u‖
          ≤ (K_lat * (1 + ‖u'‖ + ‖u''‖) ^ d) * ∫ ξ : RealSpace p, ‖cSch ξ * T ξ u‖ :=
            mul_le_mul_of_nonneg_right hpow_lat (integral_nonneg fun _ ↦ norm_nonneg _)
        _ = K_lat * ((1 + ‖u'‖ + ‖u''‖) ^ d * ∫ ξ : RealSpace p, ‖cSch ξ * T ξ u‖) := mul_assoc ..
        _ ≤ K_lat * K_u := mul_le_mul_of_nonneg_left hu_bound (by positivity)
    obtain ⟨K, hK, hbd⟩ := hpt_bd
    have hsum_int : Summable fun l : Fin (2 * p) → ℤ ↦
        ∫ ξ : RealSpace p, ‖cSch ξ * T ξ (matrixCLE T₁₁ hT (intToRealSpace l) + v)‖ := by
      have hsum_2p := summable_inv_one_add_latLen_pow (2 * p)
      refine (hsum_2p.mul_left K).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun l ↦ ?_
      have hpos : (0 : ℝ) < (1 + (latLen l : ℝ)) ^ d := by positivity
      have hEq : d = 2 * (2 * p) := by omega
      rw [← hEq, mul_comm K, mul_comm (((1 + (latLen l : ℝ)) ^ d)⁻¹), ← div_eq_mul_inv,
        le_div_iff₀ hpos, mul_comm]
      exact hbd l
    refine MeasureTheory.integral_tsum_of_summable_integral_norm (fun l ↦ ?_) hsum_int
    set u := matrixCLE T₁₁ hT (intToRealSpace l) + v
    set u' := (phaseSplitCLE p u).1
    set u'' := (phaseSplitCLE p u).2
    let Mφ := SchwartzMap.seminorm ℝ 0 0 φ
    let Mη := SchwartzMap.seminorm ℝ 0 0 ηHat
    refine (cSch.integrable.norm.const_mul (Mφ * Mη)).mono' ?_
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by
        have hc2 : Continuous fun ξ : RealSpace p ↦ T ξ u := by
          have hfn : (fun ξ : RealSpace p ↦ T ξ u) =
              fun ξ ↦ (ePhase ⟪u', -ξ⟫_ℝ * φ (x - u')) * ηHat (u'' - ξ) := funext fun ξ ↦ by
            simp only [T, α, β, tensorSchwartz_apply, modulateSchwartz_apply,
              translateSchwartz_apply, negSchwartz_apply]
            have : -(u' - x) = x - u' := by abel
            rw [this]
          rw [hfn]
          exact ((Complex.continuous_exp.comp (by fun_prop)).mul continuous_const).mul
            (ηHat.continuous.comp (continuous_const.sub continuous_id))
        exact cSch.continuous.mul hc2)
    · rw [norm_mul]
      have hφ0 : ‖φ (x - u')‖ ≤ Mφ := by
        simpa [Mφ, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 φ (x - u')
      have hη0 : ‖ηHat (u'' - ξ)‖ ≤ Mη := by
        simpa [Mη, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 ηHat (u'' - ξ)
      have hTle : ‖T ξ u‖ ≤ Mφ * Mη := by
        simp only [T, α, β, tensorSchwartz_apply, modulateSchwartz_apply,
          translateSchwartz_apply, negSchwartz_apply, norm_mul, norm_ePhase, one_mul]
        have : -(u' - x) = x - u' := by abel
        rw [this]
        exact mul_le_mul hφ0 hη0 (norm_nonneg _) (by positivity)
      calc ‖cSch ξ‖ * ‖T ξ u‖ ≤ ‖cSch ξ‖ * (Mφ * Mη) :=
            mul_le_mul_of_nonneg_left hTle (norm_nonneg _)
        _ = Mφ * Mη * ‖cSch ξ‖ := mul_comm _ _
  -- Step 6: Same `integral_tsum_of_summable_integral_norm` on the RHS!
  have hrhs_swap :
      ∑' m : Fin (2 * p) → ℤ,
        ∫ ξ : RealSpace p,
          (let w : RealSpace (2 * p) :=
             (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
               ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
           cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)) =
      ∫ ξ : RealSpace p,
        ∑' m : Fin (2 * p) → ℤ,
          (let w : RealSpace (2 * p) :=
             (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
               ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
           cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)) := by
    let φHat : 𝓢(RealSpace p, ℂ) := SchwartzMap.fourierTransformCLM ℂ φ
    have hFT_norm : ∀ (ξ : RealSpace p) (w : RealSpace (2 * p)),
        ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖ =
          ‖cSch ξ‖ * (‖φHat (-(phaseSplitCLE p w).1 - ξ)‖ *
            ‖η (x - (phaseSplitCLE p w).2)‖) := fun ξ w ↦ by
      rw [fourier_tensorSchwartz, fourier_modulate_translate_neg,
        fourier_translate_fourier_translate]
      have hfour_φ : ∫ z : RealSpace p, ePhase ⟪z, (phaseSplitCLE p w).1 + ξ⟫_ℝ * φ z =
          φHat (-(phaseSplitCLE p w).1 - ξ) := by
        change _ = 𝓕 (φ : RealSpace p → ℂ) (-(phaseSplitCLE p w).1 - ξ)
        rw [Real.fourier_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase_eq_exp]
        congr 2
        have hi : -⟪z, -(phaseSplitCLE p w).1 - ξ⟫_ℝ = ⟪z, (phaseSplitCLE p w).1 + ξ⟫_ℝ := by
          rw [show -(phaseSplitCLE p w).1 - ξ = -((phaseSplitCLE p w).1 + ξ) by abel,
            inner_neg_right, neg_neg]
        rw [hi]; push_cast; ring
      rw [hfour_φ, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase,
        norm_ePhase, mul_one, one_mul, one_mul]
    let d := 4 * p
    have hTinv_det : ((T₁₁ᵀ)⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv']
      exact inv_ne_zero hT
    obtain ⟨C_mat, hC_mat, hinv_bd⟩ := sum_natAbs_inl_le_of_invertible (T₁₁ᵀ)⁻¹ hTinv_det
    have hpt_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : Fin (2 * p) → ℤ,
        (1 + (latLen m : ℝ)) ^ d *
          ∫ ξ : RealSpace p,
            (let w : RealSpace (2 * p) :=
               (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
                 ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
             ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖) ≤ K := by
      let Cη := (2 : ℝ) ^ d * (1 + ‖x‖) ^ d *
        ((2 : ℝ) ^ d * (SchwartzMap.seminorm ℝ 0 0 η + SchwartzMap.seminorm ℝ d 0 η))
      let Cφ := (2 : ℝ) ^ d * (SchwartzMap.seminorm ℝ 0 0 φHat + SchwartzMap.seminorm ℝ d 0 φHat)
      let I_c := ∫ ξ : RealSpace p, (1 + ‖ξ‖) ^ d * ‖cSch ξ‖
      have hIc_int : Integrable (fun ξ : RealSpace p ↦ (1 + ‖ξ‖) ^ d * ‖cSch ξ‖) := by
        have hpt_c : ∀ ξ : RealSpace p, (1 + ‖ξ‖) ^ d * ‖cSch ξ‖ ≤
            ((2 : ℝ) ^ (d + p + 1) *
              (SchwartzMap.seminorm ℝ 0 0 cSch + SchwartzMap.seminorm ℝ (d + p + 1) 0 cSch)) *
            ((1 + ‖ξ‖) ^ (p + 1))⁻¹ := fun ξ ↦ by
          have hpos : (0 : ℝ) < (1 + ‖ξ‖) ^ (p + 1) := by positivity
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          have h1 := one_add_norm_pow_mul_norm_le (d + p + 1) cSch ξ
          have hsp : (1 + ‖ξ‖) ^ (d + p + 1) = (1 + ‖ξ‖) ^ d * (1 + ‖ξ‖) ^ (p + 1) := by
            rw [show d + p + 1 = d + (p + 1) by omega, pow_add]
          rw [hsp] at h1; linarith
        refine ((integrable_inv_one_add_norm_pow p).const_mul _).mono' ?_
          (Filter.Eventually.of_forall fun ξ ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact hpt_c ξ)
        exact Continuous.aestronglyMeasurable (by fun_prop)
      have hIc_nn : 0 ≤ I_c := integral_nonneg fun _ ↦ by positivity
      let Mφ := SchwartzMap.seminorm ℝ 0 0 φHat
      let Mη := SchwartzMap.seminorm ℝ 0 0 η
      let K_w := (2 : ℝ) ^ d * (Cφ * Mη + Mφ * Cη) * I_c
      let K_lat := (1 + C_mat) ^ d
      refine ⟨K_lat * K_w, by positivity, fun m ↦ ?_⟩
      set w : RealSpace (2 * p) :=
        (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
      set w' := (phaseSplitCLE p w).1
      set w'' := (phaseSplitCLE p w).2
      have hlat_le : 1 + (latLen m : ℝ) ≤ (1 + C_mat) * (1 + ‖w'‖ + ‖w''‖) := by
        have h1 : (latLen m : ℝ) = ∑ i : Fin (2 * p), |((m i : ℤ) : ℝ)| := by
          rw [latLen_def, Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Int.cast_abs]
        have h2 := hinv_bd (fun i ↦ (m i : ℝ))
        have hw1 : (EuclideanSpace.equiv (Fin p) ℝ).symm
            (fun i ↦ ((T₁₁ᵀ)⁻¹ *ᵥ (fun j ↦ (m j : ℝ))) ⟨i.1, by omega⟩) = w' := by
          ext i; rfl
        have hw2 : (EuclideanSpace.equiv (Fin p) ℝ).symm
            (fun i ↦ ((T₁₁ᵀ)⁻¹ *ᵥ (fun j ↦ (m j : ℝ))) ⟨p + i.1, by omega⟩) = w'' := by
          ext i; rfl
        rw [hw1, hw2] at h2
        rw [h1]
        have hnn : 0 ≤ ‖w'‖ + ‖w''‖ := by positivity
        nlinarith
      have hpow_lat : (1 + (latLen m : ℝ)) ^ d ≤ K_lat * (1 + ‖w'‖ + ‖w''‖) ^ d := by
        calc (1 + (latLen m : ℝ)) ^ d
            ≤ ((1 + C_mat) * (1 + ‖w'‖ + ‖w''‖)) ^ d :=
              pow_le_pow_left₀ (by positivity) hlat_le d
          _ = K_lat * (1 + ‖w'‖ + ‖w''‖) ^ d := mul_pow ..
      have hw_bound : (1 + ‖w'‖ + ‖w''‖) ^ d *
          ∫ ξ : RealSpace p, ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖ ≤
            K_w := by
        have h1 : (1 + ‖w''‖) ^ d * ‖η (x - w'')‖ ≤ Cη := by
          have htri : 1 + ‖w''‖ ≤ (1 + ‖x‖) * (1 + ‖x - w''‖) := by
            have : ‖w''‖ ≤ ‖x‖ + ‖x - w''‖ := by
              calc ‖w''‖ = ‖x - (x - w'')‖ := by rw [sub_sub_cancel]
                _ ≤ ‖x‖ + ‖x - w''‖ := norm_sub_le _ _
            nlinarith [norm_nonneg x, norm_nonneg (x - w'')]
          have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          calc (1 + ‖w''‖) ^ d * ‖η (x - w'')‖
              ≤ ((1 + ‖x‖) * (1 + ‖x - w''‖)) ^ d * ‖η (x - w'')‖ := by gcongr
            _ = (1 + ‖x‖) ^ d * ((1 + ‖x - w''‖) ^ d * ‖η (x - w'')‖) := by rw [mul_pow]; ring
            _ ≤ (1 + ‖x‖) ^ d * ((2 : ℝ) ^ d *
                  (SchwartzMap.seminorm ℝ 0 0 η + SchwartzMap.seminorm ℝ d 0 η)) :=
                mul_le_mul_of_nonneg_left
                  (one_add_norm_pow_mul_norm_le d η (x - w'')) (by positivity)
            _ ≤ Cη := by
                have hnn : 0 ≤ (1 + ‖x‖) ^ d * ((2 : ℝ) ^ d *
                    (SchwartzMap.seminorm ℝ 0 0 η + SchwartzMap.seminorm ℝ d 0 η)) := by positivity
                simp only [Cη]; nlinarith
        have hη0 : ‖η (x - w'')‖ ≤ Mη := by
          simpa [Mη, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 η (x - w'')
        have hφ0 : ∀ ξ : RealSpace p, ‖φHat (-w' - ξ)‖ ≤ Mφ := fun ξ ↦ by
          simpa [Mφ, norm_iteratedFDeriv_zero] using
            SchwartzMap.le_seminorm ℝ 0 0 φHat (-w' - ξ)
        have hpt_ξ : ∀ ξ : RealSpace p,
            (1 + ‖w'‖ + ‖w''‖) ^ d *
              ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖ ≤
              (2 : ℝ) ^ d * (Cφ * Mη + Mφ * Cη) * ((1 + ‖ξ‖) ^ d * ‖cSch ξ‖) := fun ξ ↦ by
          rw [hFT_norm ξ w]
          have hcomb : (1 + ‖w'‖ + ‖w''‖) ^ d ≤
              (2 : ℝ) ^ d * ((1 + ‖w'‖) ^ d + (1 + ‖w''‖) ^ d) := by
            have hle : 1 + ‖w'‖ + ‖w''‖ ≤ 2 * max (1 + ‖w'‖) (1 + ‖w''‖) := by
              have := le_max_left (1 + ‖w'‖) (1 + ‖w''‖)
              have := le_max_right (1 + ‖w'‖) (1 + ‖w''‖)
              linarith [norm_nonneg w', norm_nonneg w'']
            calc (1 + ‖w'‖ + ‖w''‖) ^ d ≤ (2 * max (1 + ‖w'‖) (1 + ‖w''‖)) ^ d :=
                  pow_le_pow_left₀ (by positivity) hle d
              _ = 2 ^ d * (max (1 + ‖w'‖) (1 + ‖w''‖)) ^ d := mul_pow ..
              _ ≤ 2 ^ d * ((1 + ‖w'‖) ^ d + (1 + ‖w''‖) ^ d) := by
                  gcongr
                  rcases le_total (1 + ‖w'‖) (1 + ‖w''‖) with h | h
                  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
                  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
          have h2 : (1 + ‖w'‖) ^ d * ‖φHat (-w' - ξ)‖ ≤ Cφ * (1 + ‖ξ‖) ^ d := by
            have htri : 1 + ‖w'‖ ≤ (1 + ‖-w' - ξ‖) * (1 + ‖ξ‖) := by
              have : ‖w'‖ ≤ ‖-w' - ξ‖ + ‖ξ‖ := by
                calc ‖w'‖ = ‖-((-w' - ξ) + ξ)‖ := by rw [sub_add_cancel, neg_neg]
                  _ = ‖(-w' - ξ) + ξ‖ := norm_neg _
                  _ ≤ ‖-w' - ξ‖ + ‖ξ‖ := norm_add_le _ _
              nlinarith [norm_nonneg (-w' - ξ), norm_nonneg ξ]
            calc (1 + ‖w'‖) ^ d * ‖φHat (-w' - ξ)‖
                ≤ ((1 + ‖-w' - ξ‖) * (1 + ‖ξ‖)) ^ d * ‖φHat (-w' - ξ)‖ := by gcongr
              _ = ((1 + ‖-w' - ξ‖) ^ d * ‖φHat (-w' - ξ)‖) * (1 + ‖ξ‖) ^ d := by
                  rw [mul_pow]; ring
              _ ≤ Cφ * (1 + ‖ξ‖) ^ d :=
                  mul_le_mul_of_nonneg_right (one_add_norm_pow_mul_norm_le d φHat (-w' - ξ))
                    (by positivity)
          have h1_le_ξ : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg ξ])
          have ht1 : (1 + ‖w'‖) ^ d * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖) ≤
              Cφ * Mη * (1 + ‖ξ‖) ^ d := by
            calc (1 + ‖w'‖) ^ d * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖)
                = ((1 + ‖w'‖) ^ d * ‖φHat (-w' - ξ)‖) * ‖η (x - w'')‖ := by ring
              _ ≤ (Cφ * (1 + ‖ξ‖) ^ d) * Mη := mul_le_mul h2 hη0 (norm_nonneg _) (by positivity)
              _ = Cφ * Mη * (1 + ‖ξ‖) ^ d := by ring
          have ht2 : (1 + ‖w''‖) ^ d * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖) ≤
              Mφ * Cη * (1 + ‖ξ‖) ^ d := by
            calc (1 + ‖w''‖) ^ d * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖)
                = ‖φHat (-w' - ξ)‖ * ((1 + ‖w''‖) ^ d * ‖η (x - w'')‖) := by ring
              _ ≤ Mφ * Cη := mul_le_mul (hφ0 ξ) h1 (by positivity) (by positivity)
              _ ≤ Mφ * Cη * (1 + ‖ξ‖) ^ d := le_mul_of_one_le_right (by positivity) h1_le_ξ
          calc (1 + ‖w'‖ + ‖w''‖) ^ d * (‖cSch ξ‖ * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖))
              ≤ (2 : ℝ) ^ d * ((1 + ‖w'‖) ^ d + (1 + ‖w''‖) ^ d) *
                  (‖cSch ξ‖ * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖)) :=
                mul_le_mul_of_nonneg_right hcomb (by positivity)
            _ = (2 : ℝ) ^ d * ‖cSch ξ‖ *
                  ((1 + ‖w'‖) ^ d * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖) +
                    (1 + ‖w''‖) ^ d * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖)) := by ring
            _ ≤ (2 : ℝ) ^ d * ‖cSch ξ‖ * (Cφ * Mη * (1 + ‖ξ‖) ^ d + Mφ * Cη * (1 + ‖ξ‖) ^ d) := by
                gcongr
            _ = (2 : ℝ) ^ d * (Cφ * Mη + Mφ * Cη) * ((1 + ‖ξ‖) ^ d * ‖cSch ξ‖) := by ring
        have hint_w : Integrable (fun ξ : RealSpace p ↦
            ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖) := by
          have hfn : (fun ξ : RealSpace p ↦
              ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖) =
              fun ξ ↦ ‖cSch ξ‖ * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖) :=
            funext fun ξ ↦ hFT_norm ξ w
          rw [hfn]
          refine (cSch.integrable.norm.const_mul (Mφ * Mη)).mono' ?_
            (Filter.Eventually.of_forall fun ξ ↦ ?_)
          · exact Continuous.aestronglyMeasurable (by
              exact cSch.continuous.norm.mul
                ((φHat.continuous.comp (continuous_const.sub continuous_id)).norm.mul
                  continuous_const))
          · rw [Real.norm_of_nonneg (by positivity)]
            calc ‖cSch ξ‖ * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖)
                ≤ ‖cSch ξ‖ * (Mφ * Mη) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (hφ0 ξ) hη0 (norm_nonneg _) (by positivity))
                    (norm_nonneg _)
              _ = Mφ * Mη * ‖cSch ξ‖ := mul_comm _ _
        calc (1 + ‖w'‖ + ‖w''‖) ^ d *
              ∫ ξ : RealSpace p, ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖
            = ∫ ξ : RealSpace p, (1 + ‖w'‖ + ‖w''‖) ^ d *
                ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖ :=
              (integral_const_mul ..).symm
          _ ≤ ∫ ξ : RealSpace p, (2 : ℝ) ^ d * (Cφ * Mη + Mφ * Cη) *
                ((1 + ‖ξ‖) ^ d * ‖cSch ξ‖) :=
              integral_mono (hint_w.const_mul _) (hIc_int.const_mul _) hpt_ξ
          _ = K_w := integral_const_mul ..
      calc (1 + (latLen m : ℝ)) ^ d *
            ∫ ξ : RealSpace p, ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖
          ≤ (K_lat * (1 + ‖w'‖ + ‖w''‖) ^ d) *
              ∫ ξ : RealSpace p, ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖ :=
            mul_le_mul_of_nonneg_right hpow_lat (integral_nonneg fun _ ↦ norm_nonneg _)
        _ = K_lat * ((1 + ‖w'‖ + ‖w''‖) ^ d *
              ∫ ξ : RealSpace p,
                ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖) :=
            mul_assoc ..
        _ ≤ K_lat * K_w := mul_le_mul_of_nonneg_left hw_bound (by positivity)
    obtain ⟨K, hK, hbd⟩ := hpt_bd
    have hsum_int : Summable fun m : Fin (2 * p) → ℤ ↦
        ∫ ξ : RealSpace p,
          (let w : RealSpace (2 * p) :=
             (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
               ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
           ‖cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)‖) := by
      have hsum_2p := summable_inv_one_add_latLen_pow (2 * p)
      refine (hsum_2p.mul_left K).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hpos : (0 : ℝ) < (1 + (latLen m : ℝ)) ^ d := by positivity
      have hEq : d = 2 * (2 * p) := by omega
      rw [← hEq, mul_comm K, mul_comm (((1 + (latLen m : ℝ)) ^ d)⁻¹), ← div_eq_mul_inv,
        le_div_iff₀ hpos, mul_comm]
      exact hbd m
    refine MeasureTheory.integral_tsum_of_summable_integral_norm (fun m ↦ ?_) hsum_int
    set w : RealSpace (2 * p) :=
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
    set w' := (phaseSplitCLE p w).1
    set w'' := (phaseSplitCLE p w).2
    let Mφ := SchwartzMap.seminorm ℝ 0 0 φHat
    let Mη := SchwartzMap.seminorm ℝ 0 0 η
    refine (cSch.integrable.norm.const_mul (Mφ * Mη)).mono' ?_
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by
        have hfn : (fun ξ : RealSpace p ↦
              cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)) =
            fun ξ ↦ cSch ξ * ((ePhase (-⟪x, w' + ξ⟫_ℝ) * φHat (-w' - ξ)) *
              (ePhase (-⟪ξ, w''⟫_ℝ) * η (x - w'')) * ePhase ⟪v, w⟫_ℝ) := funext fun ξ ↦ by
          rw [fourier_tensorSchwartz, fourier_modulate_translate_neg,
            fourier_translate_fourier_translate]
          have hfour_φ : ∫ z : RealSpace p, ePhase ⟪z, w' + ξ⟫_ℝ * φ z = φHat (-w' - ξ) := by
            change _ = 𝓕 (φ : RealSpace p → ℂ) (-w' - ξ)
            rw [Real.fourier_eq]
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase_eq_exp]
            congr 2
            have hi : -⟪z, -w' - ξ⟫_ℝ = ⟪z, w' + ξ⟫_ℝ := by
              rw [show -w' - ξ = -(w' + ξ) by abel, inner_neg_right, neg_neg]
            rw [hi]; push_cast; ring
          rw [hfour_φ]
        rw [hfn]
        have hc1 : Continuous fun ξ : RealSpace p ↦ ePhase (-⟪x, w' + ξ⟫_ℝ) :=
          Complex.continuous_exp.comp (by fun_prop)
        have hc2 : Continuous fun ξ : RealSpace p ↦ φHat (-w' - ξ) :=
          φHat.continuous.comp (continuous_const.sub continuous_id)
        have hc3 : Continuous fun ξ : RealSpace p ↦ ePhase (-⟪ξ, w''⟫_ℝ) :=
          Complex.continuous_exp.comp (by fun_prop)
        exact cSch.continuous.mul
          (((hc1.mul hc2).mul (hc3.mul continuous_const)).mul continuous_const))
    · rw [hFT_norm ξ w]
      have hφ0 : ‖φHat (-w' - ξ)‖ ≤ Mφ := by
        simpa [Mφ, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 φHat (-w' - ξ)
      have hη0 : ‖η (x - w'')‖ ≤ Mη := by
        simpa [Mη, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 η (x - w'')
      calc ‖cSch ξ‖ * (‖φHat (-w' - ξ)‖ * ‖η (x - w'')‖)
          ≤ ‖cSch ξ‖ * (Mφ * Mη) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hφ0 hη0 (norm_nonneg _) (by positivity))
              (norm_nonneg _)
        _ = Mφ * Mη * ‖cSch ξ‖ := mul_comm _ _
  -- Step 7: Combine `hlhs_swap`, `hint_eq`, `hrhs_swap`, `hlhs_eval`, `hrhs_eval`!
  calc ∑' l : Fin (2 * p) → ℤ,
        (let u := matrixCLE T₁₁ hT (intToRealSpace l) + v
         let u' := (phaseSplitCLE p u).1
         let u'' := (phaseSplitCLE p u).2
         φ (x - u') *
           ∫ y : RealSpace p, ePhase (⟪x - u' - y, u''⟫_ℝ) * (η (y + u') * star (ψ y)))
      = ∑' l : Fin (2 * p) → ℤ,
          ∫ ξ : RealSpace p, cSch ξ * T ξ (matrixCLE T₁₁ hT (intToRealSpace l) + v) :=
        tsum_congr fun l ↦ (hlhs_eval _).symm
    _ = ∫ ξ : RealSpace p,
          ∑' l : Fin (2 * p) → ℤ, cSch ξ * T ξ (matrixCLE T₁₁ hT (intToRealSpace l) + v) :=
        hlhs_swap
    _ = (|T₁₁.det|⁻¹ : ℝ) •
          ∫ ξ : RealSpace p,
            ∑' m : Fin (2 * p) → ℤ,
              (let w : RealSpace (2 * p) :=
                 (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
                   ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
               cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)) :=
        hint_eq
    _ = (|T₁₁.det|⁻¹ : ℝ) •
          ∑' m : Fin (2 * p) → ℤ,
            ∫ ξ : RealSpace p,
              (let w : RealSpace (2 * p) :=
                 (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
                   ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
               cSch ξ * (𝓕 (T ξ : RealSpace (2 * p) → ℂ) w * ePhase ⟪v, w⟫_ℝ)) := by
        rw [hrhs_swap]
    _ = _ := by
        congr 1; exact tsum_congr fun m ↦ hrhs_eval _

end HeisenbergPoisson

end RieffelHeisenberg

end CStarAlgebra
