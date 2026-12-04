/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.RieffelBimodule.PoissonAssoc

/-!
# Rieffel–Li Heisenberg Bimodules: Full Bimodule Associativity (`RieffelAssoc`)

Combines the `2p`-dimensional Heisenberg Poisson summation identity `poisson_heisenberg_real`
with the discrete `ℤ^q` lattice reindexing and symplectic phase algebra of Li's embeddings
`T = D.embedT` and `S = D.embedS` to establish Rieffel's associativity identity
$$({}_{\mathcal{B}^\infty}\langle f, g \rangle) \cdot h =
  f \cdot \langle g, h \rangle_{\mathcal{A}^\infty}$$
on $\mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q, \mathbb{C})$ under standard Lean axioms.

## Main declarations

- `CStarAlgebra.RieffelHeisenberg.poisson_heisenberg_real_phase`: linear-phase generalization of
  `poisson_heisenberg_real` absorbing `ePhase ⟪T₁₁ l₁, b⟫_ℝ` into a dual shift `w ↦ w - b`.
- `CStarAlgebra.RieffelHeisenberg.rieffel_assoc`:
  `leftSmoothAct h D (leftSmoothInner h D f g) h' =`
  `rightSmoothAct h D f (rightSmoothInner h D g h')`.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite
open scoped CStarAlgebra ComplexOrder FourierTransform InnerProductSpace Matrix Real SchwartzMap
  Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 1: Linear-Phase Generalization of `poisson_heisenberg_real` -/

section LinearPhasePoisson

/-- **Linear-phase Heisenberg Poisson summation identity**: multiplying the primal sum by
`ePhase ⟪T₁₁ l, b⟫_ℝ` shifts the dual lattice vector `w = (T₁₁ᵀ)⁻¹ m` to `w - b` (via
modulating `φ, ψ, η` by `b'`, `b''` and applying `poisson_heisenberg_real` at `v = 0`). -/
theorem poisson_heisenberg_real_phase {p : ℕ} (φ ψ η : 𝓢(RealSpace p, ℂ)) (x : RealSpace p)
    (T₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) (hT : T₁₁.det ≠ 0)
    (b : RealSpace (2 * p)) :
    ∑' l : Fin (2 * p) → ℤ,
      (let u := matrixCLE T₁₁ hT (intToRealSpace l)
       let u' := (phaseSplitCLE p u).1
       let u'' := (phaseSplitCLE p u).2
       ePhase ⟪u, b⟫_ℝ * φ (x - u') *
         ∫ y : RealSpace p, ePhase (⟪x - u' - y, u''⟫_ℝ) * (η (y + u') * star (ψ y))) =
    (|T₁₁.det|⁻¹ : ℝ) •
      ∑' m : Fin (2 * p) → ℤ,
        (let w0 : RealSpace (2 * p) :=
           (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
             ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
         let w := w0 - b
         let w' := (phaseSplitCLE p w).1
         let w'' := (phaseSplitCLE p w).2
         ePhase (-⟪x, w'⟫_ℝ) * η (x - w'') *
           ∫ z : RealSpace p, ePhase ⟪z, w'⟫_ℝ * (star (ψ (z - w'')) * φ z)) := by
  set b' := (phaseSplitCLE p b).1
  set b'' := (phaseSplitCLE p b).2
  let φ₁ : 𝓢(RealSpace p, ℂ) := modulateSchwartz (-b') φ
  let ψ₁ : 𝓢(RealSpace p, ℂ) := translateSchwartz (-b'') ψ
  let η₁ : 𝓢(RealSpace p, ℂ) := translateSchwartz (-b'') η
  have hpoiss := poisson_heisenberg_real φ₁ ψ₁ η₁ x T₁₁ hT 0
  have hlhs :
      (∑' l : Fin (2 * p) → ℤ,
        (let u := matrixCLE T₁₁ hT (intToRealSpace l)
         let u' := (phaseSplitCLE p u).1
         let u'' := (phaseSplitCLE p u).2
         ePhase ⟪u, b⟫_ℝ * φ (x - u') *
           ∫ y : RealSpace p, ePhase (⟪x - u' - y, u''⟫_ℝ) * (η (y + u') * star (ψ y)))) =
      ePhase ⟪x, b'⟫_ℝ *
        ∑' l : Fin (2 * p) → ℤ,
          (let u := matrixCLE T₁₁ hT (intToRealSpace l) + 0
           let u' := (phaseSplitCLE p u).1
           let u'' := (phaseSplitCLE p u).2
           φ₁ (x - u') *
             ∫ y : RealSpace p, ePhase (⟪x - u' - y, u''⟫_ℝ) * (η₁ (y + u') * star (ψ₁ y))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    set u := matrixCLE T₁₁ hT (intToRealSpace l)
    set u' := (phaseSplitCLE p u).1
    set u'' := (phaseSplitCLE p u).2
    have hadd0 : u + 0 = u := add_zero u
    dsimp only
    rw [hadd0]
    have hshift_y :
        ∫ y : RealSpace p, ePhase ⟪x - u' - y, u''⟫_ℝ * (η₁ (y + u') * star (ψ₁ y)) =
        ePhase ⟪b'', u''⟫_ℝ *
          ∫ y : RealSpace p, ePhase ⟪x - u' - y, u''⟫_ℝ * (η (y + u') * star (ψ y)) := by
      have hsub := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun y : RealSpace p ↦ ePhase ⟪x - u' - y, u''⟫_ℝ * (η (y + u') * star (ψ y))) b''
      rw [← hsub, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      simp only [η₁, ψ₁, translateSchwartz_apply, sub_neg_eq_add]
      have harg1 : y + u' + b'' = y + b'' + u' := by abel
      rw [harg1, ← mul_assoc, ← mul_assoc, ← ePhase_add]
      have hph : ⟪b'', u''⟫_ℝ + ⟪x - u' - (y + b''), u''⟫_ℝ = ⟪x - u' - y, u''⟫_ℝ := by
        rw [← inner_add_left]
        congr 1; abel
      rw [hph, mul_assoc]
    rw [hshift_y]
    simp only [φ₁, modulateSchwartz_apply]
    have hu : ⟪u, b⟫_ℝ = ⟪u', b'⟫_ℝ + ⟪u'', b''⟫_ℝ := phaseSplitCLE_inner u b
    have hph : ePhase ⟪x, b'⟫_ℝ * ePhase ⟪x - u', -b'⟫_ℝ * ePhase ⟪b'', u''⟫_ℝ =
        ePhase ⟪u, b⟫_ℝ := by
      rw [← ePhase_add, ← ePhase_add, hu]
      congr 1
      rw [inner_sub_left, inner_neg_right, inner_neg_right, real_inner_comm b'' u'']
      ring
    calc ePhase ⟪u, b⟫_ℝ * φ (x - u') *
          ∫ y : RealSpace p, ePhase ⟪x - u' - y, u''⟫_ℝ * (η (y + u') * star (ψ y))
        = (ePhase ⟪x, b'⟫_ℝ * ePhase ⟪x - u', -b'⟫_ℝ * ePhase ⟪b'', u''⟫_ℝ) * φ (x - u') *
            ∫ y : RealSpace p, ePhase ⟪x - u' - y, u''⟫_ℝ * (η (y + u') * star (ψ y)) := by
          rw [hph]
      _ = _ := by ring
  have hrhs :
      ePhase ⟪x, b'⟫_ℝ *
        ((|T₁₁.det|⁻¹ : ℝ) •
          ∑' m : Fin (2 * p) → ℤ,
            (let w0 : RealSpace (2 * p) :=
               (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
                 ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
             let w0' := (phaseSplitCLE p w0).1
             let w0'' := (phaseSplitCLE p w0).2
             ePhase ⟪(0 : RealSpace (2 * p)), w0⟫_ℝ * ePhase (-⟪x, w0'⟫_ℝ) * η₁ (x - w0'') *
               ∫ z : RealSpace p, ePhase ⟪z, w0'⟫_ℝ * (star (ψ₁ (z - w0'')) * φ₁ z))) =
      (|T₁₁.det|⁻¹ : ℝ) •
        ∑' m : Fin (2 * p) → ℤ,
          (let w0 : RealSpace (2 * p) :=
             (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
               ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
           let w := w0 - b
           let w' := (phaseSplitCLE p w).1
           let w'' := (phaseSplitCLE p w).2
           ePhase (-⟪x, w'⟫_ℝ) * η (x - w'') *
             ∫ z : RealSpace p, ePhase ⟪z, w'⟫_ℝ * (star (ψ (z - w'')) * φ z)) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm (ePhase ⟪x, b'⟫_ℝ), mul_assoc,
      ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m ↦ ?_
    set w0 : RealSpace (2 * p) :=
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm ((T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
    set w := w0 - b
    have hw1 : (phaseSplitCLE p w).1 = (phaseSplitCLE p w0).1 - b' := by
      rw [show w = w0 - b from rfl, map_sub]; rfl
    have hw2 : (phaseSplitCLE p w).2 = (phaseSplitCLE p w0).2 - b'' := by
      rw [show w = w0 - b from rfl, map_sub]; rfl
    dsimp only
    rw [inner_zero_left, ePhase_zero, one_mul, hw1, hw2]
    simp only [η₁, ψ₁, φ₁, translateSchwartz_apply, modulateSchwartz_apply, sub_neg_eq_add]
    have hη_arg : x - (phaseSplitCLE p w0).2 + b'' = x - ((phaseSplitCLE p w0).2 - b'') := by abel
    have hph_x : ePhase ⟪x, b'⟫_ℝ * ePhase (-⟪x, (phaseSplitCLE p w0).1⟫_ℝ) =
        ePhase (-⟪x, (phaseSplitCLE p w0).1 - b'⟫_ℝ) := by
      rw [← ePhase_add]; congr 1; rw [inner_sub_right]; ring
    have hint_z :
        ∫ z : RealSpace p, ePhase ⟪z, (phaseSplitCLE p w0).1⟫_ℝ *
            (star (ψ (z - (phaseSplitCLE p w0).2 + b'')) * (ePhase ⟪z, -b'⟫_ℝ * φ z)) =
        ∫ z : RealSpace p, ePhase ⟪z, (phaseSplitCLE p w0).1 - b'⟫_ℝ *
            (star (ψ (z - ((phaseSplitCLE p w0).2 - b''))) * φ z) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      have hz_arg : z - (phaseSplitCLE p w0).2 + b'' = z - ((phaseSplitCLE p w0).2 - b'') := by abel
      have hz_ph : ePhase ⟪z, (phaseSplitCLE p w0).1⟫_ℝ * ePhase ⟪z, -b'⟫_ℝ =
          ePhase ⟪z, (phaseSplitCLE p w0).1 - b'⟫_ℝ := by
        rw [← ePhase_add]; congr 1; rw [inner_neg_right, inner_sub_right]; ring
      rw [hz_arg, ← hz_ph]; ring
    rw [hη_arg, hint_z, ← hph_x]; ring
  rw [hlhs, hpoiss, hrhs]

end LinearPhasePoisson

/-! ### Section 2: Symplectic Phase Identity and `rieffel_assoc` -/

section RieffelAssociativity

/-- Block evaluation of `embedT *ᵥ (l₁, l₂)` in the `ℝ^{2p}` coordinates:
`T₁₁ *ᵥ l₁`. -/
private lemma embedT_real_part {p q : ℕ} (D : SymplecticFrame p q)
    (l₁ : Fin (2 * p) → ℤ) (l₂ : Fin q → ℤ) :
    ((EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm fun i ↦
        (D.embedT *ᵥ SymplecticFrame.castLat (Sum.elim l₁ l₂)) (Sum.inl i)) =
      matrixCLE D.T₁₁ D.det_ne_zero (intToRealSpace l₁) := by
  ext i
  simp only [SymplecticFrame.embedT_def, PaperLib.Matrix.symplecticPrimalEmbed_def,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    SymplecticFrame.castLat_apply, Sum.elim_inl, matrixCLE_apply, intToRealSpace_apply]
  rfl

/-- Block evaluation of `projDualDisc (embedT *ᵥ (l₁, l₂))` = `T₃₁ l₁ + T₃₂ l₂`. -/
private lemma projDualDisc_embedT {p q : ℕ} (D : SymplecticFrame p q)
    (l₁ : Fin (2 * p) → ℤ) (l₂ : Fin q → ℤ) :
    projDualDisc (D.embedT *ᵥ SymplecticFrame.castLat (Sum.elim l₁ l₂)) =
      D.γ.toBlocks₂₁ *ᵥ (fun i ↦ (l₁ i : ℝ)) +
        upperTriPart D.γ.toBlocks₂₂ *ᵥ (fun j ↦ (l₂ j : ℝ)) := by
  ext j
  simp only [projDualDisc_apply, SymplecticFrame.embedT_def,
    PaperLib.Matrix.symplecticPrimalEmbed_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inr, Pi.add_apply,
    SymplecticFrame.castLat_apply, Sum.elim_inl, Sum.elim_inr]

/-- Block evaluation of `projDualDisc (embedS *ᵥ (m₁, m₂))` = `T₃₂ᵀ m₂`. -/
private lemma projDualDisc_embedS {p q : ℕ} (D : SymplecticFrame p q)
    (m₁ : Fin (2 * p) → ℤ) (m₂ : Fin q → ℤ) :
    projDualDisc (D.embedS *ᵥ SymplecticFrame.castLat (Sum.elim m₁ m₂)) =
      (upperTriPart D.γ.toBlocks₂₂)ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ)) := by
  ext j
  simp only [projDualDisc_apply, SymplecticFrame.embedS_def,
    PaperLib.Matrix.symplecticDualEmbed_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inr,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    SymplecticFrame.castLat_apply, Sum.elim_inr]

/-- Block evaluation of `embedS *ᵥ (m₁, m₂)` in the `ℝ^{2p}` coordinates:
`-J₀ * (T₁₁ᵀ)⁻¹ *ᵥ (m₁ + T₃₁ᵀ m₂)`. -/
private lemma embedS_real_part {p q : ℕ} (D : SymplecticFrame p q)
    (m₁ : Fin (2 * p) → ℤ) (m₂ : Fin q → ℤ) :
    ((EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm fun i ↦
        (D.embedS *ᵥ SymplecticFrame.castLat (Sum.elim m₁ m₂)) (Sum.inl i)) =
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
        (-((PaperLib.Matrix.symplecticSplit ℝ p * (D.T₁₁ᵀ)⁻¹) *ᵥ
          ((fun i ↦ (m₁ i : ℝ)) + D.γ.toBlocks₂₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ))))) := by
  ext i
  change (∑ x : Fin (2 * p) ⊕ Fin q,
      Matrix.fromBlocks (-(PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁ᵀ⁻¹))
        (-(PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁ᵀ⁻¹) * D.γ.toBlocks₂₁ᵀ) 0
        (Matrix.fromRows 1 (upperTriPart D.γ.toBlocks₂₂)ᵀ) (Sum.inl i) x *
        SymplecticFrame.castLat (Sum.elim m₁ m₂) x) =
    -((PaperLib.Matrix.symplecticSplit ℝ p * (D.T₁₁ᵀ)⁻¹) *ᵥ
      ((fun k ↦ (m₁ k : ℝ)) + D.γ.toBlocks₂₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ)))) i
  rw [Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, SymplecticFrame.castLat_apply,
    Sum.elim_inl,
    Sum.elim_inr, Matrix.neg_mul, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have h1 : ∑ x : Fin (2 * p),
        (PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁ᵀ⁻¹) i x * (m₁ x : ℝ) =
      ((PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁ᵀ⁻¹) *ᵥ (fun x ↦ (m₁ x : ℝ))) i := rfl
  have h2 : ∑ x : Fin q,
        ((PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁ᵀ⁻¹) * D.γ.toBlocks₂₁ᵀ) i x * (m₂ x : ℝ) =
      (((PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁ᵀ⁻¹) * D.γ.toBlocks₂₁ᵀ) *ᵥ
        (fun x ↦ (m₂ x : ℝ))) i :=
    rfl
  rw [h1, h2, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec]; ring

/-- Applying `symplecticSplit ℝ p` to a vector `w = (w', w'')` maps it to `(w'', -w')`. -/
private lemma phaseSplitCLE_symplecticSplit {p : ℕ} (w : RealSpace (2 * p)) :
    phaseSplitCLE p ((EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
        (PaperLib.Matrix.symplecticSplit ℝ p *ᵥ w.ofLp)) =
      ((phaseSplitCLE p w).2, -(phaseSplitCLE p w).1) := by
  refine Prod.ext ?_ ?_
  · ext i
    simp only [phaseSplitCLE_fst, phaseSplitCLE_snd]
    change ∑ j : Fin (2 * p),
        PaperLib.Matrix.symplecticSplit ℝ p ⟨i.1, by omega⟩ j * w.ofLp j =
      w.ofLp ⟨p + i.1, by omega⟩
    rw [Finset.sum_eq_single ⟨p + i.1, by omega⟩]
    · simp only [PaperLib.Matrix.symplecticSplit_apply]
      have h1 : i.1 + p = p + i.1 := by omega
      simp [h1]
    · intro j _ hj
      simp only [PaperLib.Matrix.symplecticSplit_apply]
      have h1 : ¬ i.1 + p = j.1 := fun h ↦ hj (Fin.ext (by dsimp only; omega))
      have h2 : ¬ j.1 + p = i.1 := by omega
      simp [h1, h2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · ext i
    change ∑ j : Fin (2 * p),
        PaperLib.Matrix.symplecticSplit ℝ p ⟨p + i.1, by omega⟩ j * w.ofLp j =
      -w.ofLp ⟨i.1, by omega⟩
    rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
    · simp only [PaperLib.Matrix.symplecticSplit_apply]
      have h1 : ¬ (p + i.1) + p = i.1 := by omega
      have h2 : i.1 + p = p + i.1 := by omega
      simp [h1, h2]
    · intro j _ hj
      simp only [PaperLib.Matrix.symplecticSplit_apply]
      have h1 : ¬ (p + i.1) + p = j.1 := by omega
      have h2 : ¬ j.1 + p = p + i.1 := fun h ↦ hj (Fin.ext (by dsimp only; omega))
      simp [h1, h2]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Key sign-flipped symplectic phase identity: for `w = (w', w'')` and `w_S = -J₀ w = (-w'', w')`,
we have `projReal w_S = -w''` and `projDualReal w_S = w'`. -/
private lemma phaseSplitCLE_neg_symplecticSplit {p : ℕ} (w : RealSpace (2 * p)) :
    phaseSplitCLE p ((EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
        (-(PaperLib.Matrix.symplecticSplit ℝ p *ᵥ w.ofLp))) =
      (-(phaseSplitCLE p w).2, (phaseSplitCLE p w).1) := by
  have h1 : ((EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
        (-(PaperLib.Matrix.symplecticSplit ℝ p *ᵥ w.ofLp))) =
      -((EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
        (PaperLib.Matrix.symplecticSplit ℝ p *ᵥ w.ofLp)) := by ext i; rfl
  rw [h1, map_neg, phaseSplitCLE_symplecticSplit]
  exact Prod.ext rfl (neg_neg _)

private lemma conjSchwartz_seminorm_le {p : ℕ} (k0 j : ℕ) (φ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ k0 j (conjSchwartz φ) ≤ SchwartzMap.seminorm ℝ k0 j φ := by
  refine SchwartzMap.seminorm_le_bound ℝ k0 j _ (apply_nonneg _ _) fun z ↦ ?_
  have hfd : iteratedFDeriv ℝ j (conjSchwartz φ : RealSpace p → ℂ) z =
      (Complex.conjCLE.toContinuousLinearMap).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (φ : RealSpace p → ℂ) z) :=
    (Complex.conjCLE.toContinuousLinearMap).iteratedFDeriv_comp_left
      ((φ.smooth ⊤).contDiffAt) (by simp)
  rw [hfd]
  have hnc : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
  have hle := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
    Complex.conjCLE.toContinuousLinearMap (iteratedFDeriv ℝ j (φ : RealSpace p → ℂ) z)
  calc ‖z‖ ^ k0 * ‖(Complex.conjCLE.toContinuousLinearMap).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (φ : RealSpace p → ℂ) z)‖
      ≤ ‖z‖ ^ k0 * (1 * ‖iteratedFDeriv ℝ j (φ : RealSpace p → ℂ) z‖) :=
        mul_le_mul_of_nonneg_left
          (hle.trans (mul_le_mul_of_nonneg_right hnc (norm_nonneg _))) (by positivity)
    _ = ‖z‖ ^ k0 * ‖iteratedFDeriv ℝ j (φ : RealSpace p → ℂ) z‖ := by rw [one_mul]
    _ ≤ SchwartzMap.seminorm ℝ k0 j φ := SchwartzMap.le_seminorm ℝ k0 j φ z

private lemma realSpace_norm_le_sum_abs {p : ℕ} (v : RealSpace p) :
    ‖v‖ ≤ ∑ i : Fin p, |v i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin p, |v i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∑ i : Fin p, ‖v i‖ ^ 2 = ∑ i : Fin p, |v i| ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
    rw [hterm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) two_ne_zero).mp hsq

private lemma tsum_swap_of_summable_prod {α β : Type*} {F : α → β → ℂ}
    (hF : Summable (Function.uncurry F)) :
    (∑' a : α, ∑' b : β, F a b) = ∑' b : β, ∑' a : α, F a b := by
  have hrow : ∀ a : α, Summable (fun b ↦ F a b) := fun a ↦
    hF.comp_injective (i := fun b ↦ (a, b)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hcol : ∀ b : β, Summable (fun a ↦ F a b) := fun b ↦
    hF.comp_injective (i := fun a ↦ (a, b)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hswap : Summable (fun pr : β × α ↦ F pr.2 pr.1) :=
    (Equiv.prodComm β α).summable_iff.mpr hF
  have h1 : (∑' pr : α × β, F pr.1 pr.2) = ∑' a : α, ∑' b : β, F a b :=
    hF.tsum_prod' hrow
  have h2 : (∑' pr : β × α, F pr.2 pr.1) = ∑' b : β, ∑' a : α, F a b :=
    hswap.tsum_prod' hcol
  have h3 : (∑' pr : β × α, F pr.2 pr.1) = ∑' pr : α × β, F pr.1 pr.2 :=
    (Equiv.prodComm β α).tsum_eq (fun pr : α × β ↦ F pr.1 pr.2)
  exact h1.symm.trans (h3.symm.trans h2)

private lemma rhs_term_expand {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g h' : Space p q) (m : DiscSpace q) (x : RealSpace p)
    (l₂ : Fin q → ℤ) (l₁ : Fin (2 * p) → ℤ) :
    let eProd : (Fin (2 * p) → ℤ) × (Fin q → ℤ) ≃ (Fin n → ℤ) :=
      (Equiv.sumArrowEquivProdArrow (Fin (2 * p)) (Fin q) ℤ).symm.trans
        (Equiv.arrowCongr (blockFinEquiv h) (Equiv.refl ℤ))
    let T₃₁ := D.γ.toBlocks₂₁
    let T₃₂ := upperTriPart D.γ.toBlocks₂₂
    (rightSmoothInner h D g h').coeff (eProd (l₁, l₂)) *
      (rightWeyl D (ofFinLat h (eProd (l₁, l₂))) f).eval x m =
    ∑' k : DiscSpace q,
      (let u := matrixCLE D.T₁₁ D.det_ne_zero (intToRealSpace l₁)
       let u' := (phaseSplitCLE p u).1
       let u'' := (phaseSplitCLE p u).2
       let phase_disc : ℝ :=
         ∑ j : Fin q, (((m - l₂ - k) j : ℤ) : ℝ) * (T₃₂ *ᵥ (fun r ↦ (l₂ r : ℝ))) j
       let b_vec : RealSpace (2 * p) :=
         (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
           ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ))))
       ePhase phase_disc *
         (ePhase ⟪u, b_vec⟫_ℝ * (f.slice (m - l₂)) (x - u') *
           ∫ y : RealSpace p,
             ePhase ⟪x - u' - y, u''⟫_ℝ *
               ((h'.slice (k + l₂)) (y + u') * star ((g.slice k) y)))) := by
  intro eProd T₃₁ T₃₂
  have heProd_ofFinLat : ofFinLat h (eProd (l₁, l₂)) = Sum.elim l₁ l₂ := by
    ext (i | j) <;> simp [ofFinLat_apply, eProd, Equiv.arrowCongr]
  rw [rightSmoothInner_coeff, heProd_ofFinLat, rightInnerCoeff_eq_tsum_integral]
  set l := Sum.elim l₁ l₂
  set v := D.embedT *ᵥ SymplecticFrame.castLat l
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  set u := matrixCLE D.T₁₁ D.det_ne_zero (intToRealSpace l₁)
  have hv_r : projReal v = (phaseSplitCLE p u).1 := by
    ext i
    exact congrArg (fun z : RealSpace (2 * p) ↦ z ⟨i.1, by omega⟩) (embedT_real_part D l₁ l₂)
  have hv_dr : projDualReal v = (phaseSplitCLE p u).2 := by
    ext i
    exact congrArg (fun z : RealSpace (2 * p) ↦ z ⟨p + i.1, by omega⟩) (embedT_real_part D l₁ l₂)
  have hv_dd : projDualDisc v =
      T₃₁ *ᵥ (fun i ↦ (l₁ i : ℝ)) + T₃₂ *ᵥ (fun j ↦ (l₂ j : ℝ)) :=
    projDualDisc_embedT D l₁ l₂
  have hquad : dotProduct v (J' *ᵥ v) =
      ⟪(phaseSplitCLE p u).1, (phaseSplitCLE p u).2⟫_ℝ +
        ∑ j : Fin q, (l₂ j : ℝ) * projDualDisc v j := by
    rw [dotProduct_liSymplecticJPos_mulVec, hv_r, hv_dr]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [D.projDisc_embedT l j]; rfl
  have hrw_eval : (rightWeyl D l f).eval x m =
      ePhase (-dotProduct v (J' *ᵥ v) / 2) *
        ePhase (⟪x, (phaseSplitCLE p u).2⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * projDualDisc v j) *
        (f.slice (m - l₂)) (x - (phaseSplitCLE p u).1) := by
    change ePhase (-dotProduct v (J' *ᵥ v) / 2) *
      (heisenbergOp (projReal v) (projDualReal v) l₂ (projDualDisc v) f).eval x m = _
    rw [heisenbergOp_eval, hv_r, hv_dr, mul_assoc]; rfl
  rw [hrw_eval, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  dsimp only
  have hphase_int : ∀ y : RealSpace p,
      ePhase (-dotProduct v (J' *ᵥ v) / 2) *
        (ePhase (-dotProduct v (J' *ᵥ v) / 2) *
          ePhase (⟪x, (phaseSplitCLE p u).2⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * projDualDisc v j)) *
        ePhase (-(⟪y, (phaseSplitCLE p u).2⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * projDualDisc v j)) =
      ePhase (∑ j : Fin q, (((m - l₂ - k) j : ℤ) : ℝ) * (T₃₂ *ᵥ (fun r ↦ (l₂ r : ℝ))) j) *
        ePhase ⟪u, (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
          ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ))))⟫_ℝ *
        ePhase ⟪x - (phaseSplitCLE p u).1 - y, (phaseSplitCLE p u).2⟫_ℝ := fun y ↦ by
    simp_rw [← ePhase_add]
    congr 1
    have hlin_u :
        ⟪u, (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
          ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ))))⟫_ℝ =
        ∑ j : Fin q, (((m - l₂ - k) j : ℤ) : ℝ) * (T₃₁ *ᵥ (fun i ↦ (l₁ i : ℝ))) j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change dotProduct ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ))))
          (D.T₁₁ *ᵥ (fun i ↦ (l₁ i : ℝ))) = _
      have hT1 : D.T₁₁ᵀ * (D.T₁₁ᵀ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv D.T₁₁ᵀ
          (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact D.det_ne_zero))
      calc dotProduct ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ))))
              (D.T₁₁ *ᵥ (fun i ↦ (l₁ i : ℝ)))
          = dotProduct (D.T₁₁ *ᵥ (fun i ↦ (l₁ i : ℝ)))
              ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ)))) := dotProduct_comm _ _
        _ = dotProduct ((fun i ↦ (l₁ i : ℝ)) ᵥ* D.T₁₁ᵀ)
              ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ)))) := by
            rw [← Matrix.vecMul_transpose]
        _ = dotProduct ((fun i ↦ (l₁ i : ℝ)) ᵥ* (D.T₁₁ᵀ * (D.T₁₁ᵀ)⁻¹))
              (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ))) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        _ = dotProduct (fun i ↦ (l₁ i : ℝ)) (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ))) := by
            rw [hT1, Matrix.vecMul_one]
        _ = dotProduct (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ)) (T₃₁ *ᵥ (fun i ↦ (l₁ i : ℝ))) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        _ = _ := rfl
    have hsum_disc :
        ∑ j : Fin q, (m j : ℝ) * projDualDisc v j -
          ∑ j : Fin q, (l₂ j : ℝ) * projDualDisc v j -
          ∑ j : Fin q, (k j : ℝ) * projDualDisc v j =
        ∑ j : Fin q, (((m - l₂ - k) j : ℤ) : ℝ) * (T₃₂ *ᵥ (fun r ↦ (l₂ r : ℝ))) j +
          ∑ j : Fin q, (((m - l₂ - k) j : ℤ) : ℝ) * (T₃₁ *ᵥ (fun i ↦ (l₁ i : ℝ))) j := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hv_dd]; simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub]; ring
    rw [hquad, hlin_u, inner_sub_left, inner_sub_left]
    linarith
  have hreord :
      (ePhase (-dotProduct v (J' *ᵥ v) / 2) *
        ∫ y : RealSpace p,
          ePhase (-(⟪y, projDualReal v⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * projDualDisc v j)) *
            h'.eval (y + projReal v) (k + fun j ↦ l (Sum.inr j)) * star (g.eval y k)) *
        (ePhase (-dotProduct v (J' *ᵥ v) / 2) *
          ePhase (⟪x, (phaseSplitCLE p u).2⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * projDualDisc v j) *
          (f.slice (m - l₂)) (x - (phaseSplitCLE p u).1)) =
      (f.slice (m - l₂)) (x - (phaseSplitCLE p u).1) *
        ∫ y : RealSpace p,
          (ePhase (-dotProduct v (J' *ᵥ v) / 2) *
            (ePhase (-dotProduct v (J' *ᵥ v) / 2) *
              ePhase (⟪x, (phaseSplitCLE p u).2⟫_ℝ +
                ∑ j : Fin q, (m j : ℝ) * projDualDisc v j)) *
            ePhase (-(⟪y, (phaseSplitCLE p u).2⟫_ℝ +
              ∑ j : Fin q, (k j : ℝ) * projDualDisc v j))) *
          ((h'.slice (k + l₂)) (y + (phaseSplitCLE p u).1) * star ((g.slice k) y)) := by
    rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [hv_r, hv_dr]
    have hfl : (fun j : Fin q ↦ l (Sum.inr j)) = l₂ := rfl
    rw [hfl]; simp only [Space.eval_def]; ring
  rw [hreord]
  have hint_eq :
      ∫ y : RealSpace p,
        (ePhase (-dotProduct v (J' *ᵥ v) / 2) *
          (ePhase (-dotProduct v (J' *ᵥ v) / 2) *
            ePhase (⟪x, (phaseSplitCLE p u).2⟫_ℝ +
              ∑ j : Fin q, (m j : ℝ) * projDualDisc v j)) *
          ePhase (-(⟪y, (phaseSplitCLE p u).2⟫_ℝ +
            ∑ j : Fin q, (k j : ℝ) * projDualDisc v j))) *
        ((h'.slice (k + l₂)) (y + (phaseSplitCLE p u).1) * star ((g.slice k) y)) =
      (ePhase (∑ j : Fin q, (((m - l₂ - k) j : ℤ) : ℝ) * (T₃₂ *ᵥ (fun r ↦ (l₂ r : ℝ))) j) *
        ePhase ⟪u, (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
          ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - k) j : ℤ) : ℝ))))⟫_ℝ) *
      ∫ y : RealSpace p,
        ePhase ⟪x - (phaseSplitCLE p u).1 - y, (phaseSplitCLE p u).2⟫_ℝ *
          ((h'.slice (k + l₂)) (y + (phaseSplitCLE p u).1) * star ((g.slice k) y)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [hphase_int y]; ring
  rw [hint_eq]; ring

private noncomputable def lhsPoissonTerm {p q : ℕ} (D : SymplecticFrame p q)
    (f g h' : Space p q) (m k : DiscSpace q) (x : RealSpace p)
    (m₂ : Fin q → ℤ) (m₁ : Fin (2 * p) → ℤ) : ℂ :=
  let T₃₁ := D.γ.toBlocks₂₁
  let T₃₂ := upperTriPart D.γ.toBlocks₂₂
  let w0 : RealSpace (2 * p) :=
    (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m₁ i : ℝ)))
  let b_vec : RealSpace (2 * p) :=
    (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
      ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ))))
  let w := w0 + b_vec
  let w' := (phaseSplitCLE p w).1
  let w'' := (phaseSplitCLE p w).2
  let phase_disc : ℝ :=
    ∑ j : Fin q, (((k - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ))) j
  ePhase phase_disc *
    (ePhase (-⟪x, w'⟫_ℝ) * (h'.slice (m + m₂)) (x - w'') *
      ∫ z : RealSpace p,
        ePhase ⟪z, w'⟫_ℝ * (star ((g.slice (k + m₂)) (z - w'')) * (f.slice k) z))

private lemma lhs_term_expand {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g h' : Space p q) (m : DiscSpace q) (x : RealSpace p)
    (m₂ : Fin q → ℤ) (m₁ : Fin (2 * p) → ℤ) :
    let eProd : (Fin (2 * p) → ℤ) × (Fin q → ℤ) ≃ (Fin n → ℤ) :=
      (Equiv.sumArrowEquivProdArrow (Fin (2 * p)) (Fin q) ℤ).symm.trans
        (Equiv.arrowCongr (blockFinEquiv h) (Equiv.refl ℤ))
    (leftSmoothInner h D f g).coeff (eProd (m₁, m₂)) *
      (leftWeyl D (ofFinLat h (eProd (m₁, m₂))) h').eval x m =
    (|D.T₁₁.det|⁻¹ : ℝ) •
      ∑' k : DiscSpace q, lhsPoissonTerm D f g h' m k x m₂ m₁ := by
  intro eProd
  set T₃₁ := D.γ.toBlocks₂₁
  set T₃₂ := upperTriPart D.γ.toBlocks₂₂
  have heProd_ofFinLat : ofFinLat h (eProd (m₁, m₂)) = Sum.elim m₁ m₂ := by
    ext (i | j) <;> simp [ofFinLat_apply, eProd, Equiv.arrowCongr]
  rw [leftSmoothInner_coeff, heProd_ofFinLat, leftInnerCoeff_eq_tsum_integral]
  set l := Sum.elim m₁ m₂
  set vS := D.embedS *ᵥ SymplecticFrame.castLat l
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  set w0 : RealSpace (2 * p) :=
    (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m₁ i : ℝ)))
  set b_vec : RealSpace (2 * p) :=
    (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
      ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ))))
  set w := w0 + b_vec
  have hw_vec : w.ofLp = (D.T₁₁ᵀ)⁻¹ *ᵥ ((fun i ↦ (m₁ i : ℝ)) + T₃₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ))) := by
    ext i; simp only [w, w0, b_vec, PiLp.add_apply, Matrix.mulVec_add]; rfl
  have hvS_split :
      ((EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm fun i ↦ vS (Sum.inl i)) =
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
        (-(PaperLib.Matrix.symplecticSplit ℝ p *ᵥ w.ofLp)) := by
    rw [embedS_real_part D m₁ m₂, hw_vec, Matrix.mulVec_mulVec]
  have hvS_r : projReal vS = -(phaseSplitCLE p w).2 := by
    have h1 := congrArg Prod.fst (phaseSplitCLE_neg_symplecticSplit w)
    rw [← hvS_split] at h1
    ext i; exact congrArg (fun z : RealSpace p ↦ z i) h1
  have hvS_dr : projDualReal vS = (phaseSplitCLE p w).1 := by
    have h1 := congrArg Prod.snd (phaseSplitCLE_neg_symplecticSplit w)
    rw [← hvS_split] at h1
    ext i; exact congrArg (fun z : RealSpace p ↦ z i) h1
  have hvS_dd : projDualDisc vS = T₃₂ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ)) :=
    projDualDisc_embedS D m₁ m₂
  have hlw_eval : (leftWeyl D l h').eval x m =
      ePhase (-dotProduct vS (J' *ᵥ vS) / 2) *
        ePhase (⟪x, -(phaseSplitCLE p w).1⟫_ℝ +
          ∑ j : Fin q, (m j : ℝ) * (-(projDualDisc vS)) j) *
        (h'.slice (m + m₂)) (x - (phaseSplitCLE p w).2) := by
    change ePhase (-dotProduct vS (J' *ᵥ vS) / 2) *
      (heisenbergOp (-projReal vS) (-projDualReal vS) (fun j ↦ -m₂ j)
        (-projDualDisc vS) h').eval x m = _
    rw [heisenbergOp_eval, hvS_r, hvS_dr, neg_neg, mul_assoc]
    have hm_add : m - (fun j ↦ -m₂ j) = m + m₂ := funext fun j ↦ by simp
    rw [hm_add]; rfl
  rw [hlw_eval, smul_mul_assoc]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  simp only [lhsPoissonTerm]
  have hcancel : ePhase (dotProduct vS (J' *ᵥ vS) / 2) *
      ePhase (-dotProduct vS (J' *ᵥ vS) / 2) = 1 := by
    rw [← ePhase_add, show dotProduct vS (J' *ᵥ vS) / 2 + -dotProduct vS (J' *ᵥ vS) / 2 = 0 by ring,
      ePhase_zero]
  have hdisc_ph :
      ePhase (⟪x, -(phaseSplitCLE p w).1⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * (-(projDualDisc vS)) j) *
        ePhase (∑ j : Fin q, (k j : ℝ) * projDualDisc vS j) =
      ePhase (∑ j : Fin q, (((k - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ))) j) *
        ePhase (-⟪x, (phaseSplitCLE p w).1⟫_ℝ) := by
    rw [← ePhase_add, ← ePhase_add]
    congr 1
    rw [inner_neg_right, hvS_dd]
    have hs : (∑ j : Fin q, (m j : ℝ) * (-(T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ)))) j) +
        ∑ j : Fin q, (k j : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ))) j =
        ∑ j : Fin q, (((k - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ))) j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub]; ring
    linarith
  have hint_pull :
      ∫ z : RealSpace p,
        ePhase (⟪z, projDualReal vS⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * projDualDisc vS j) *
          star (g.eval (z + projReal vS) (k + fun j ↦ l (Sum.inr j))) * f.eval z k =
      ePhase (∑ j : Fin q, (k j : ℝ) * projDualDisc vS j) *
        ∫ z : RealSpace p,
          ePhase ⟪z, (phaseSplitCLE p w).1⟫_ℝ *
            (star ((g.slice (k + m₂)) (z - (phaseSplitCLE p w).2)) * (f.slice k) z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [hvS_dr, hvS_r, ePhase_add, ← sub_eq_add_neg]
    have hfl : (fun j : Fin q ↦ l (Sum.inr j)) = m₂ := rfl
    rw [hfl]; simp only [Space.eval_def]; ring
  rw [hint_pull]
  calc ePhase (dotProduct vS (J' *ᵥ vS) / 2) *
          (ePhase (∑ j : Fin q, (k j : ℝ) * projDualDisc vS j) *
            ∫ z : RealSpace p,
              ePhase ⟪z, (phaseSplitCLE p w).1⟫_ℝ *
                (star ((g.slice (k + m₂)) (z - (phaseSplitCLE p w).2)) * (f.slice k) z)) *
        (ePhase (-dotProduct vS (J' *ᵥ vS) / 2) *
          ePhase (⟪x, -(phaseSplitCLE p w).1⟫_ℝ +
            ∑ j : Fin q, (m j : ℝ) * (-(projDualDisc vS)) j) *
          (h'.slice (m + m₂)) (x - (phaseSplitCLE p w).2))
      = (ePhase (dotProduct vS (J' *ᵥ vS) / 2) * ePhase (-dotProduct vS (J' *ᵥ vS) / 2)) *
          (ePhase (⟪x, -(phaseSplitCLE p w).1⟫_ℝ +
              ∑ j : Fin q, (m j : ℝ) * (-(projDualDisc vS)) j) *
            ePhase (∑ j : Fin q, (k j : ℝ) * projDualDisc vS j)) *
          (h'.slice (m + m₂)) (x - (phaseSplitCLE p w).2) *
          (∫ z : RealSpace p,
            ePhase ⟪z, (phaseSplitCLE p w).1⟫_ℝ *
              (star ((g.slice (k + m₂)) (z - (phaseSplitCLE p w).2)) * (f.slice k) z)) := by ring
    _ = _ := by rw [hcancel, one_mul, hdisc_ph]; ring

private lemma rieffel_assoc_swap_R {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g h' : Space p q) (m : DiscSpace q) (x : RealSpace p) :
    let eProd : (Fin (2 * p) → ℤ) × (Fin q → ℤ) ≃ (Fin n → ℤ) :=
      (Equiv.sumArrowEquivProdArrow (Fin (2 * p)) (Fin q) ℤ).symm.trans
        (Equiv.arrowCongr (blockFinEquiv h) (Equiv.refl ℤ))
    let T₃₁ := D.γ.toBlocks₂₁
    let T₃₂ := upperTriPart D.γ.toBlocks₂₂
    (∑' l₂ : Fin q → ℤ, ∑' l₁ : Fin (2 * p) → ℤ,
      (rightSmoothInner h D g h').coeff (eProd (l₁, l₂)) *
        (rightWeyl D (ofFinLat h (eProd (l₁, l₂))) f).eval x m) =
    ∑' a : DiscSpace q, ∑' b : DiscSpace q,
      ∑' l₁ : Fin (2 * p) → ℤ,
        (let l₂ := m - a
         let u := matrixCLE D.T₁₁ D.det_ne_zero (intToRealSpace l₁)
         let u' := (phaseSplitCLE p u).1
         let u'' := (phaseSplitCLE p u).2
         let phase_disc : ℝ :=
           ∑ j : Fin q, (((m - l₂ - b) j : ℤ) : ℝ) * (T₃₂ *ᵥ (fun r ↦ (l₂ r : ℝ))) j
         let b_vec : RealSpace (2 * p) :=
           (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
             ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - b) j : ℤ) : ℝ))))
         ePhase phase_disc *
           (ePhase ⟪u, b_vec⟫_ℝ * (f.slice (m - l₂)) (x - u') *
             ∫ y : RealSpace p,
               ePhase ⟪x - u' - y, u''⟫_ℝ *
                 ((h'.slice (b + l₂)) (y + u') * star ((g.slice b) y)))) := by
  intro eProd T₃₁ T₃₂
  let e_a : DiscSpace q ≃ (Fin q → ℤ) :=
    { toFun := fun a ↦ m - a
      invFun := fun l₂ ↦ m - l₂
      left_inv := fun a ↦ by ext j; simp
      right_inv := fun l₂ ↦ by ext j; simp }
  rw [← e_a.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  set l₂ := m - a
  let G : (Fin (2 * p) → ℤ) → DiscSpace q → ℂ := fun l₁ b ↦
    let u := matrixCLE D.T₁₁ D.det_ne_zero (intToRealSpace l₁)
    let u' := (phaseSplitCLE p u).1
    let u'' := (phaseSplitCLE p u).2
    let phase_disc : ℝ :=
      ∑ j : Fin q, (((m - l₂ - b) j : ℤ) : ℝ) * (T₃₂ *ᵥ (fun r ↦ (l₂ r : ℝ))) j
    let b_vec : RealSpace (2 * p) :=
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
        ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - b) j : ℤ) : ℝ))))
    ePhase phase_disc *
      (ePhase ⟪u, b_vec⟫_ℝ * (f.slice (m - l₂)) (x - u') *
        ∫ y : RealSpace p,
          ePhase ⟪x - u' - y, u''⟫_ℝ *
            ((h'.slice (b + l₂)) (y + u') * star ((g.slice b) y)))
  have hre : (fun l₁ ↦ (rightSmoothInner h D g h').coeff (eProd (l₁, l₂)) *
      (rightWeyl D (ofFinLat h (eProd (l₁, l₂))) f).eval x m) =
      fun l₁ ↦ ∑' b : DiscSpace q, G l₁ b :=
    funext fun l₁ ↦ rhs_term_expand h D f g h' m x l₂ l₁
  change ∑' l₁, (rightSmoothInner h D g h').coeff (eProd (l₁, l₂)) *
    (rightWeyl D (ofFinLat h (eProd (l₁, l₂))) f).eval x m = _
  rw [hre]
  refine tsum_swap_of_summable_prod ?_
  let d1 := 4 * p
  let d2 := 2 * q
  obtain ⟨C_mat, hC_mat, hinv_bd⟩ := sum_natAbs_inl_le_of_invertible D.T₁₁ D.det_ne_zero
  obtain ⟨N, K_mc, hK_mc, hmc⟩ := exists_joint_matrixCoeff_bound (p := p) d1
  choose Cg_ij hCg_ij using fun i j : ℕ ↦ g.rapid d2 i j
  choose Ch_ij hCh_ij using fun i j : ℕ ↦ h'.rapid 0 i j
  let Mg_sum : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), max 0 (Cg_ij i j)
  let Mh_sum : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), max 0 (Ch_ij i j)
  let Mf0 : ℝ := SchwartzMap.seminorm ℝ 0 0 (f.slice (m - l₂))
  let K_R : ℝ := (1 + C_mat) ^ d1 * (Mf0 * (K_mc * Mh_sum * Mg_sum))
  have hprod_sum : Summable fun pr : (Fin (2 * p) → ℤ) × DiscSpace q ↦
      K_R * (((1 + (latLen pr.1 : ℝ)) ^ d1)⁻¹ * ((1 + (latLen pr.2 : ℝ)) ^ d2)⁻¹) := by
    have hEq1 : d1 = 2 * (2 * p) := by omega
    have hEq2 : d2 = 2 * q := rfl
    rw [hEq1, hEq2]
    exact ((summable_inv_one_add_latLen_pow (2 * p)).mul_of_nonneg
      (summable_inv_one_add_latLen_pow q) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left K_R
  refine hprod_sum.of_norm_bounded fun ⟨l₁, b⟩ ↦ ?_
  have hpos : (0 : ℝ) < (1 + (latLen l₁ : ℝ)) ^ d1 * (1 + (latLen b : ℝ)) ^ d2 := by positivity
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  set u := matrixCLE D.T₁₁ D.det_ne_zero (intToRealSpace l₁)
  set u' := (phaseSplitCLE p u).1
  set u'' := (phaseSplitCLE p u).2
  have hnorm_eq : ‖Function.uncurry G (l₁, b)‖ =
      ‖(f.slice (m - l₂)) (x - u')‖ *
        ‖∫ z : RealSpace p,
          star ((conjSchwartz (h'.slice (b + l₂))) z) *
            (ePhase ⟪z, -u''⟫_ℝ * (conjSchwartz (g.slice b)) (z - u'))‖ := by
    change ‖ePhase _ * (ePhase _ * (f.slice (m - l₂)) (x - u') *
      ∫ y : RealSpace p,
        ePhase ⟪x - u' - y, u''⟫_ℝ *
          ((h'.slice (b + l₂)) (y + u') * star ((g.slice b) y)))‖ = _
    rw [norm_mul, norm_ePhase, one_mul, norm_mul, norm_mul, norm_ePhase, one_mul]
    congr 1
    have hsub := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : RealSpace p ↦
        ePhase ⟪x - u' - y, u''⟫_ℝ *
          ((h'.slice (b + l₂)) (y + u') * star ((g.slice b) y))) u'
    rw [← hsub]
    have heq :
        ∫ z : RealSpace p,
          ePhase ⟪x - u' - (z - u'), u''⟫_ℝ *
            ((h'.slice (b + l₂)) (z - u' + u') * star ((g.slice b) (z - u'))) =
        ePhase ⟪x, u''⟫_ℝ *
          ∫ z : RealSpace p,
            star ((conjSchwartz (h'.slice (b + l₂))) z) *
              (ePhase ⟪z, -u''⟫_ℝ * (conjSchwartz (g.slice b)) (z - u')) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only; simp only [conjSchwartz_apply, star_star, sub_add_cancel]
      have h1 : x - u' - (z - u') = x - z := by abel
      rw [h1, inner_sub_left, sub_eq_add_neg, ePhase_add, ← inner_neg_right]; ring
    rw [heq, norm_mul, norm_ePhase, one_mul]
  rw [hnorm_eq]
  have hlat_le : (1 + (latLen l₁ : ℝ)) ^ d1 ≤ (1 + C_mat) ^ d1 * (1 + ‖u'‖ + ‖u''‖) ^ d1 := by
    have h1 : (latLen l₁ : ℝ) = ∑ i : Fin (2 * p), |((l₁ i : ℤ) : ℝ)| := by
      rw [latLen_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Int.cast_abs]
    have h2 := hinv_bd (fun i ↦ (l₁ i : ℝ))
    have hu1 : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (fun i ↦ (D.T₁₁ *ᵥ (fun j ↦ (l₁ j : ℝ))) ⟨i.1, by omega⟩) = u' := by ext i; rfl
    have hu2 : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (fun i ↦ (D.T₁₁ *ᵥ (fun j ↦ (l₁ j : ℝ))) ⟨p + i.1, by omega⟩) = u'' := by ext i; rfl
    rw [hu1, hu2] at h2
    have h3 : 1 + (latLen l₁ : ℝ) ≤ (1 + C_mat) * (1 + ‖u'‖ + ‖u''‖) := by
      rw [h1]; nlinarith [norm_nonneg u', norm_nonneg u'']
    exact (pow_le_pow_left₀ (by positivity) h3 d1).trans_eq (mul_pow ..)
  have hf0 : ‖(f.slice (m - l₂)) (x - u')‖ ≤ Mf0 := by
    simpa [Mf0, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℝ 0 0 (f.slice (m - l₂)) (x - u')
  have hmc_b := hmc u' (-u'') (conjSchwartz (h'.slice (b + l₂))) (conjSchwartz (g.slice b))
  rw [norm_neg] at hmc_b
  have hs1 : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      SchwartzMap.seminorm ℝ i j (conjSchwartz (h'.slice (b + l₂))) ≤ Mh_sum :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      have h1 := hCh_ij i j (b + l₂); simp only [pow_zero, one_mul] at h1
      exact (conjSchwartz_seminorm_le i j _).trans (h1.trans (le_max_right 0 _))
  have hs2 : (1 + (latLen b : ℝ)) ^ d2 *
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        SchwartzMap.seminorm ℝ i j (conjSchwartz (g.slice b)) ≤ Mg_sum := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (conjSchwartz_seminorm_le i j _) (by positivity)).trans
      ((hCg_ij i j b).trans (le_max_right 0 _))
  have hnn2 : 0 ≤ (1 + (latLen b : ℝ)) ^ d2 *
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        SchwartzMap.seminorm ℝ i j (conjSchwartz (g.slice b)) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
  have hMh_nn : 0 ≤ Mh_sum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hint_bd : (1 + ‖u'‖ + ‖u''‖) ^ d1 * (1 + (latLen b : ℝ)) ^ d2 *
      ‖∫ z : RealSpace p,
        star ((conjSchwartz (h'.slice (b + l₂))) z) *
          (ePhase ⟪z, -u''⟫_ℝ * (conjSchwartz (g.slice b)) (z - u'))‖ ≤
      K_mc * Mh_sum * Mg_sum := by
    calc (1 + ‖u'‖ + ‖u''‖) ^ d1 * (1 + (latLen b : ℝ)) ^ d2 *
          ‖∫ z : RealSpace p,
            star ((conjSchwartz (h'.slice (b + l₂))) z) *
              (ePhase ⟪z, -u''⟫_ℝ * (conjSchwartz (g.slice b)) (z - u'))‖
        = (1 + (latLen b : ℝ)) ^ d2 * ((1 + ‖u'‖ + ‖u''‖) ^ d1 *
            ‖∫ z : RealSpace p,
              star ((conjSchwartz (h'.slice (b + l₂))) z) *
                (ePhase ⟪z, -u''⟫_ℝ * (conjSchwartz (g.slice b)) (z - u'))‖) := by ring
      _ ≤ (1 + (latLen b : ℝ)) ^ d2 *
            (K_mc *
              (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                SchwartzMap.seminorm ℝ i j (conjSchwartz (h'.slice (b + l₂)))) *
              (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                SchwartzMap.seminorm ℝ i j (conjSchwartz (g.slice b)))) :=
          mul_le_mul_of_nonneg_left hmc_b (by positivity)
      _ = K_mc *
            (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              SchwartzMap.seminorm ℝ i j (conjSchwartz (h'.slice (b + l₂)))) *
            ((1 + (latLen b : ℝ)) ^ d2 *
              ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                SchwartzMap.seminorm ℝ i j (conjSchwartz (g.slice b))) := by ring
      _ ≤ K_mc * Mh_sum * Mg_sum :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 hK_mc) hs2 hnn2 (by positivity)
  calc (1 + (latLen l₁ : ℝ)) ^ d1 * (1 + (latLen b : ℝ)) ^ d2 *
        (‖(f.slice (m - l₂)) (x - u')‖ *
          ‖∫ z : RealSpace p,
            star ((conjSchwartz (h'.slice (b + l₂))) z) *
              (ePhase ⟪z, -u''⟫_ℝ * (conjSchwartz (g.slice b)) (z - u'))‖)
      ≤ ((1 + C_mat) ^ d1 * (1 + ‖u'‖ + ‖u''‖) ^ d1) * (1 + (latLen b : ℝ)) ^ d2 *
          (‖(f.slice (m - l₂)) (x - u')‖ *
            ‖∫ z : RealSpace p,
              star ((conjSchwartz (h'.slice (b + l₂))) z) *
                (ePhase ⟪z, -u''⟫_ℝ * (conjSchwartz (g.slice b)) (z - u'))‖) := by gcongr
    _ = (1 + C_mat) ^ d1 * (‖(f.slice (m - l₂)) (x - u')‖ *
          ((1 + ‖u'‖ + ‖u''‖) ^ d1 * (1 + (latLen b : ℝ)) ^ d2 *
            ‖∫ z : RealSpace p,
              star ((conjSchwartz (h'.slice (b + l₂))) z) *
                (ePhase ⟪z, -u''⟫_ℝ * (conjSchwartz (g.slice b)) (z - u'))‖)) := by ring
    _ ≤ K_R :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hf0 hint_bd (by positivity) (apply_nonneg _ _)) (by positivity)

private lemma phaseSplit_shift_norm_le {p q : ℕ} (M : Matrix (Fin (2 * p)) (Fin q) ℝ)
    (m₂ : Fin q → ℤ) :
    let b_vec : RealSpace (2 * p) :=
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm (M *ᵥ (fun j ↦ (m₂ j : ℝ)))
    ‖(phaseSplitCLE p b_vec).1‖ + ‖(phaseSplitCLE p b_vec).2‖ ≤
      2 * (p : ℝ) * (1 + ∑ i : Fin (2 * p), ∑ j : Fin q, |M i j|) * (latLen m₂ : ℝ) := by
  intro b_vec
  set M_b : ℝ := 1 + ∑ i : Fin (2 * p), ∑ j : Fin q, |M i j|
  have hcoord : ∀ i : Fin (2 * p), |b_vec i| ≤ M_b * (latLen m₂ : ℝ) := fun i ↦ by
    have h1 : |(M *ᵥ (fun j ↦ (m₂ j : ℝ))) i| ≤
        ∑ j : Fin q, |M i j| * |(m₂ j : ℝ)| := by
      change |∑ j : Fin q, M i j * (m₂ j : ℝ)| ≤ _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
    have h2 : ∀ j : Fin q, |(m₂ j : ℝ)| ≤ (latLen m₂ : ℝ) := fun j ↦ by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact Nat.cast_le.mpr (natAbs_le_latLen m₂ j)
    calc |b_vec i| = |(M *ᵥ (fun j ↦ (m₂ j : ℝ))) i| := rfl
      _ ≤ ∑ j : Fin q, |M i j| * (latLen m₂ : ℝ) :=
          h1.trans (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (h2 j) (abs_nonneg _))
      _ = (∑ j : Fin q, |M i j|) * (latLen m₂ : ℝ) := (Finset.sum_mul ..).symm
      _ ≤ M_b * (latLen m₂ : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hle : ∑ j, |M i j| ≤ ∑ i', ∑ j, |M i' j| :=
            Finset.single_le_sum (f := fun i' ↦ ∑ j, |M i' j|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          simp only [M_b]; linarith
  have hn1 : ‖(phaseSplitCLE p b_vec).1‖ ≤ (p : ℝ) * M_b * (latLen m₂ : ℝ) := by
    have hsum : ∑ i : Fin p, |((phaseSplitCLE p b_vec).1) i| ≤ (p : ℝ) * M_b * (latLen m₂ : ℝ) := by
      calc ∑ i : Fin p, |((phaseSplitCLE p b_vec).1) i|
          ≤ ∑ _i : Fin p, M_b * (latLen m₂ : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [phaseSplitCLE_fst]; exact hcoord ⟨i.1, by omega⟩
        _ = (p : ℝ) * M_b * (latLen m₂ : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    exact (realSpace_norm_le_sum_abs _).trans hsum
  have hn2 : ‖(phaseSplitCLE p b_vec).2‖ ≤ (p : ℝ) * M_b * (latLen m₂ : ℝ) := by
    have hsum : ∑ i : Fin p, |((phaseSplitCLE p b_vec).2) i| ≤ (p : ℝ) * M_b * (latLen m₂ : ℝ) := by
      calc ∑ i : Fin p, |((phaseSplitCLE p b_vec).2) i|
          ≤ ∑ _i : Fin p, M_b * (latLen m₂ : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [phaseSplitCLE_snd]; exact hcoord ⟨p + i.1, by omega⟩
        _ = (p : ℝ) * M_b * (latLen m₂ : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    exact (realSpace_norm_le_sum_abs _).trans hsum
  linarith

private lemma rieffel_assoc_swap_L_summable {p q : ℕ} (D : SymplecticFrame p q)
    (f g h' : Space p q) (m : DiscSpace q) (x : RealSpace p) :
    let T₃₁ := D.γ.toBlocks₂₁
    let T₃₂ := upperTriPart D.γ.toBlocks₂₂
    Summable fun pr : (Fin q → ℤ) × DiscSpace q × (Fin (2 * p) → ℤ) ↦
      (|D.T₁₁.det|⁻¹ : ℝ) •
        (let w0 : RealSpace (2 * p) :=
           (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
             ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (pr.2.2 i : ℝ)))
         let b_vec : RealSpace (2 * p) :=
           (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
             ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (pr.1 j : ℝ))))
         let w := w0 + b_vec
         let w' := (phaseSplitCLE p w).1
         let w'' := (phaseSplitCLE p w).2
         let phase_disc : ℝ :=
           ∑ j : Fin q, (((pr.2.1 - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (pr.1 r : ℝ))) j
         ePhase phase_disc *
           (ePhase (-⟪x, w'⟫_ℝ) * (h'.slice (m + pr.1)) (x - w'') *
             ∫ z : RealSpace p,
               ePhase ⟪z, w'⟫_ℝ *
                 (star ((g.slice (pr.2.1 + pr.1)) (z - w'')) * (f.slice pr.2.1) z))) := by
  intro T₃₁ T₃₂
  let d1 := 4 * p
  let d2 := 2 * q
  let D_m2 := d2 + d1
  have hTinv_det : ((D.T₁₁ᵀ)⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv']
    exact inv_ne_zero D.det_ne_zero
  obtain ⟨C_mat, hC_mat, hinv_bd⟩ := sum_natAbs_inl_le_of_invertible (D.T₁₁ᵀ)⁻¹ hTinv_det
  set M_mat : Matrix (Fin (2 * p)) (Fin q) ℝ := (D.T₁₁ᵀ)⁻¹ * T₃₁ᵀ
  set M_b : ℝ := 1 + ∑ i : Fin (2 * p), ∑ j : Fin q, |M_mat i j|
  have hMb_ge : 1 ≤ M_b := by
    have hnn : 0 ≤ ∑ i, ∑ j, |M_mat i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [M_b]; linarith
  obtain ⟨Ch0, hCh0⟩ := h'.rapid D_m2 0 0
  obtain ⟨N, K_mc, hK_mc, hmc⟩ := exists_joint_matrixCoeff_bound (p := p) d1
  choose Cf_ij hCf_ij using fun i j : ℕ ↦ f.rapid d2 i j
  choose Cg_ij hCg_ij using fun i j : ℕ ↦ g.rapid 0 i j
  let Mh0 : ℝ := (1 + (latLen m : ℝ)) ^ D_m2 * max 0 Ch0
  let Mf_sum : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), max 0 (Cf_ij i j)
  let Mg_sum : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), max 0 (Cg_ij i j)
  let K_lat : ℝ := ((1 + C_mat) * (1 + 2 * (p : ℝ) * M_b)) ^ d1
  let K_tot : ℝ := |D.T₁₁.det|⁻¹ * K_lat * (Mh0 * (K_mc * Mf_sum * Mg_sum))
  have hprod2 : Summable fun pr : DiscSpace q × (Fin (2 * p) → ℤ) ↦
      ((1 + (latLen pr.1 : ℝ)) ^ d2)⁻¹ * ((1 + (latLen pr.2 : ℝ)) ^ d1)⁻¹ := by
    have hEq1 : d1 = 2 * (2 * p) := by omega
    have hEq2 : d2 = 2 * q := rfl
    rw [hEq1, hEq2]
    exact (summable_inv_one_add_latLen_pow q).mul_of_nonneg
      (summable_inv_one_add_latLen_pow (2 * p)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hprod3 : Summable fun pr : (Fin q → ℤ) × DiscSpace q × (Fin (2 * p) → ℤ) ↦
      K_tot * (((1 + (latLen pr.1 : ℝ)) ^ d2)⁻¹ *
        (((1 + (latLen pr.2.1 : ℝ)) ^ d2)⁻¹ * ((1 + (latLen pr.2.2 : ℝ)) ^ d1)⁻¹)) :=
    ((summable_inv_one_add_latLen_pow q).mul_of_nonneg hprod2
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left K_tot
  refine hprod3.of_norm_bounded fun ⟨m₂, k, m₁⟩ ↦ ?_
  dsimp only
  have hpos : (0 : ℝ) <
      (1 + (latLen m₂ : ℝ)) ^ d2 * (1 + (latLen k : ℝ)) ^ d2 * (1 + (latLen m₁ : ℝ)) ^ d1 := by
    positivity
  rw [← mul_inv, ← mul_inv, ← mul_assoc, ← div_eq_mul_inv,
    ← mul_assoc ((1 + (latLen m₂ : ℝ)) ^ d2), le_div_iff₀ hpos, mul_comm]
  set w0 : RealSpace (2 * p) :=
    (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m₁ i : ℝ)))
  set b_vec : RealSpace (2 * p) :=
    (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
      ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ))))
  set w := w0 + b_vec
  set w' := (phaseSplitCLE p w).1
  set w'' := (phaseSplitCLE p w).2
  have hb_eq : b_vec =
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm (M_mat *ᵥ (fun j ↦ (m₂ j : ℝ))) := by
    ext i; simp only [b_vec, M_mat, Matrix.mulVec_mulVec]
  have hbn : ‖(phaseSplitCLE p b_vec).1‖ + ‖(phaseSplitCLE p b_vec).2‖ ≤
      2 * (p : ℝ) * M_b * (latLen m₂ : ℝ) := by
    rw [hb_eq]; exact phaseSplit_shift_norm_le M_mat m₂
  have hnormF :
      ‖(|D.T₁₁.det|⁻¹ : ℝ) •
          (ePhase (∑ j : Fin q, (((k - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ))) j) *
            (ePhase (-⟪x, w'⟫_ℝ) * (h'.slice (m + m₂)) (x - w'')) *
            ∫ z : RealSpace p,
              ePhase ⟪z, w'⟫_ℝ * (star ((g.slice (k + m₂)) (z - w'')) * (f.slice k) z))‖ =
      |D.T₁₁.det|⁻¹ *
        (‖(h'.slice (m + m₂)) (x - w'')‖ *
          ‖∫ z : RealSpace p,
            star ((conjSchwartz (f.slice k)) z) *
              (ePhase ⟪z, w'⟫_ℝ * (conjSchwartz (g.slice (k + m₂))) (z - w''))‖) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
      norm_mul, norm_mul, norm_ePhase, one_mul, norm_mul, norm_ePhase, one_mul]
    congr 2
    exact congrArg norm <| integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; simp only [conjSchwartz_apply, star_star]; ring)
  rw [hnormF]
  have hm1_le : (1 + (latLen m₁ : ℝ)) ^ d1 ≤
      K_lat * (1 + (latLen m₂ : ℝ)) ^ d1 * (1 + ‖w''‖ + ‖w'‖) ^ d1 := by
    have h1 : (latLen m₁ : ℝ) = ∑ i : Fin (2 * p), |((m₁ i : ℤ) : ℝ)| := by
      rw [latLen_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Int.cast_abs]
    have h2 := hinv_bd (fun i ↦ (m₁ i : ℝ))
    have hw01 : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (fun i ↦ ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun j ↦ (m₁ j : ℝ))) ⟨i.1, by omega⟩) =
        w' - (phaseSplitCLE p b_vec).1 := by
      ext i; simp only [w', w, w0, phaseSplitCLE_fst, PiLp.sub_apply, PiLp.add_apply]
      exact (add_sub_cancel_right _ _).symm
    have hw02 : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (fun i ↦ ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun j ↦ (m₁ j : ℝ))) ⟨p + i.1, by omega⟩) =
        w'' - (phaseSplitCLE p b_vec).2 := by
      ext i; simp only [w'', w, w0, phaseSplitCLE_snd, PiLp.sub_apply, PiLp.add_apply]
      exact (add_sub_cancel_right _ _).symm
    rw [hw01, hw02] at h2
    have hn1 := norm_sub_le w' (phaseSplitCLE p b_vec).1
    have hn2 := norm_sub_le w'' (phaseSplitCLE p b_vec).2
    have hsum_le : (latLen m₁ : ℝ) ≤
        C_mat * ((‖w''‖ + ‖w'‖) + 2 * (p : ℝ) * M_b * (latLen m₂ : ℝ)) := by
      rw [h1]
      have h3 := h2.trans (mul_le_mul_of_nonneg_left (add_le_add hn1 hn2) hC_mat.le)
      nlinarith
    set S := ‖w''‖ + ‖w'‖
    set B := 2 * (p : ℝ) * M_b
    set L := (latLen m₂ : ℝ)
    have hS : 0 ≤ S := by positivity
    have hB : 0 ≤ B := by positivity
    have hL : 0 ≤ L := Nat.cast_nonneg _
    have ha : 1 + (latLen m₁ : ℝ) ≤ (1 + C_mat) * (1 + S + B * L) := by nlinarith
    have hb : 1 + S + B * L ≤ (1 + B) * (1 + L) * (1 + S) := by
      have h1 : 0 ≤ B * (S + S * L) + L * (1 + S) := by positivity
      nlinarith
    have hbase : 1 + (latLen m₁ : ℝ) ≤
        ((1 + C_mat) * (1 + B)) * (1 + L) * (1 + ‖w''‖ + ‖w'‖) := by
      have h3 := ha.trans (mul_le_mul_of_nonneg_left hb (by linarith))
      linarith [show (1 + C_mat) * ((1 + B) * (1 + L) * (1 + S)) =
        ((1 + C_mat) * (1 + B)) * (1 + L) * (1 + ‖w''‖ + ‖w'‖) by simp only [S]; ring]
    exact (pow_le_pow_left₀ (by positivity) hbase d1).trans_eq (by rw [mul_pow, mul_pow])
  have hh_0 : (1 + (latLen m₂ : ℝ)) ^ D_m2 * ‖(h'.slice (m + m₂)) (x - w'')‖ ≤ Mh0 := by
    have hm2_tri : (1 + (latLen m₂ : ℝ)) ^ D_m2 ≤
        (1 + (latLen m : ℝ)) ^ D_m2 * (1 + (latLen (m + m₂) : ℝ)) ^ D_m2 := by
      have h1 : m₂ = (-m) + (m + m₂) := by ext j; simp
      have h2 := one_add_latLen_pow_add_le D_m2 (-m) (m + m₂)
      rwa [← h1, latLen_neg] at h2
    have h0 : ‖(h'.slice (m + m₂)) (x - w'')‖ ≤
        SchwartzMap.seminorm ℝ 0 0 (h'.slice (m + m₂)) := by
      simpa [norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 0 0 (h'.slice (m + m₂)) (x - w'')
    calc (1 + (latLen m₂ : ℝ)) ^ D_m2 * ‖(h'.slice (m + m₂)) (x - w'')‖
        ≤ (1 + (latLen m : ℝ)) ^ D_m2 *
            ((1 + (latLen (m + m₂) : ℝ)) ^ D_m2 *
              SchwartzMap.seminorm ℝ 0 0 (h'.slice (m + m₂))) := by
          rw [← mul_assoc]; exact mul_le_mul hm2_tri h0 (norm_nonneg _) (by positivity)
      _ ≤ Mh0 := mul_le_mul_of_nonneg_left ((hCh0 _).trans (le_max_right 0 _)) (by positivity)
  have hmc_k := hmc w'' w' (conjSchwartz (f.slice k)) (conjSchwartz (g.slice (k + m₂)))
  have hs1 : (1 + (latLen k : ℝ)) ^ d2 *
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        SchwartzMap.seminorm ℝ i j (conjSchwartz (f.slice k)) ≤ Mf_sum := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (conjSchwartz_seminorm_le i j _) (by positivity)).trans
      ((hCf_ij i j k).trans (le_max_right 0 _))
  have hs2 : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      SchwartzMap.seminorm ℝ i j (conjSchwartz (g.slice (k + m₂))) ≤ Mg_sum :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      have h1 := hCg_ij i j (k + m₂); simp only [pow_zero, one_mul] at h1
      exact (conjSchwartz_seminorm_le i j _).trans (h1.trans (le_max_right 0 _))
  have hnn2 : 0 ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      SchwartzMap.seminorm ℝ i j (conjSchwartz (g.slice (k + m₂))) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hMf_nn : 0 ≤ Mf_sum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hint_bd : (1 + ‖w''‖ + ‖w'‖) ^ d1 * (1 + (latLen k : ℝ)) ^ d2 *
      ‖∫ z : RealSpace p,
        star ((conjSchwartz (f.slice k)) z) *
          (ePhase ⟪z, w'⟫_ℝ * (conjSchwartz (g.slice (k + m₂))) (z - w''))‖ ≤
      K_mc * Mf_sum * Mg_sum := by
    calc (1 + ‖w''‖ + ‖w'‖) ^ d1 * (1 + (latLen k : ℝ)) ^ d2 *
          ‖∫ z : RealSpace p,
            star ((conjSchwartz (f.slice k)) z) *
              (ePhase ⟪z, w'⟫_ℝ * (conjSchwartz (g.slice (k + m₂))) (z - w''))‖
        = (1 + (latLen k : ℝ)) ^ d2 * ((1 + ‖w''‖ + ‖w'‖) ^ d1 *
            ‖∫ z : RealSpace p,
              star ((conjSchwartz (f.slice k)) z) *
                (ePhase ⟪z, w'⟫_ℝ * (conjSchwartz (g.slice (k + m₂))) (z - w''))‖) := by ring
      _ ≤ (1 + (latLen k : ℝ)) ^ d2 *
            (K_mc *
              (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                SchwartzMap.seminorm ℝ i j (conjSchwartz (f.slice k))) *
              (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                SchwartzMap.seminorm ℝ i j (conjSchwartz (g.slice (k + m₂))))) :=
          mul_le_mul_of_nonneg_left hmc_k (by positivity)
      _ = K_mc *
            ((1 + (latLen k : ℝ)) ^ d2 *
              ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                SchwartzMap.seminorm ℝ i j (conjSchwartz (f.slice k))) *
            (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              SchwartzMap.seminorm ℝ i j (conjSchwartz (g.slice (k + m₂)))) := by ring
      _ ≤ K_mc * Mf_sum * Mg_sum :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 hK_mc) hs2 hnn2 (by positivity)
  have hpow_m2 : (1 + (latLen m₂ : ℝ)) ^ d2 * (1 + (latLen m₂ : ℝ)) ^ d1 =
      (1 + (latLen m₂ : ℝ)) ^ D_m2 := (pow_add _ d2 d1).symm
  calc (1 + (latLen m₂ : ℝ)) ^ d2 * (1 + (latLen k : ℝ)) ^ d2 * (1 + (latLen m₁ : ℝ)) ^ d1 *
        (|D.T₁₁.det|⁻¹ *
          (‖(h'.slice (m + m₂)) (x - w'')‖ *
            ‖∫ z : RealSpace p,
              star ((conjSchwartz (f.slice k)) z) *
                (ePhase ⟪z, w'⟫_ℝ * (conjSchwartz (g.slice (k + m₂))) (z - w''))‖))
      ≤ (1 + (latLen m₂ : ℝ)) ^ d2 * (1 + (latLen k : ℝ)) ^ d2 *
          (K_lat * (1 + (latLen m₂ : ℝ)) ^ d1 * (1 + ‖w''‖ + ‖w'‖) ^ d1) *
          (|D.T₁₁.det|⁻¹ *
            (‖(h'.slice (m + m₂)) (x - w'')‖ *
              ‖∫ z : RealSpace p,
                star ((conjSchwartz (f.slice k)) z) *
                  (ePhase ⟪z, w'⟫_ℝ * (conjSchwartz (g.slice (k + m₂))) (z - w''))‖)) := by
        gcongr
    _ = |D.T₁₁.det|⁻¹ * K_lat *
          (((1 + (latLen m₂ : ℝ)) ^ D_m2 * ‖(h'.slice (m + m₂)) (x - w'')‖) *
            ((1 + ‖w''‖ + ‖w'‖) ^ d1 * (1 + (latLen k : ℝ)) ^ d2 *
              ‖∫ z : RealSpace p,
                star ((conjSchwartz (f.slice k)) z) *
                  (ePhase ⟪z, w'⟫_ℝ * (conjSchwartz (g.slice (k + m₂))) (z - w''))‖)) := by
        rw [← hpow_m2]; ring
    _ ≤ K_tot :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hh_0 hint_bd (by positivity) (by positivity)) (by positivity)

private lemma rieffel_assoc_swap_L {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f g h' : Space p q) (m : DiscSpace q) (x : RealSpace p) :
    let eProd : (Fin (2 * p) → ℤ) × (Fin q → ℤ) ≃ (Fin n → ℤ) :=
      (Equiv.sumArrowEquivProdArrow (Fin (2 * p)) (Fin q) ℤ).symm.trans
        (Equiv.arrowCongr (blockFinEquiv h) (Equiv.refl ℤ))
    let T₃₁ := D.γ.toBlocks₂₁
    let T₃₂ := upperTriPart D.γ.toBlocks₂₂
    (∑' m₂ : Fin q → ℤ, ∑' m₁ : Fin (2 * p) → ℤ,
      (leftSmoothInner h D f g).coeff (eProd (m₁, m₂)) *
        (leftWeyl D (ofFinLat h (eProd (m₁, m₂))) h').eval x m) =
    ∑' a : DiscSpace q, ∑' b : DiscSpace q,
      (|D.T₁₁.det|⁻¹ : ℝ) •
        ∑' m₁ : Fin (2 * p) → ℤ,
          (let m₂ := b - a
           let w0 : RealSpace (2 * p) :=
             (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
               ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m₁ i : ℝ)))
           let b_vec : RealSpace (2 * p) :=
             (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
               ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ))))
           let w := w0 + b_vec
           let w' := (phaseSplitCLE p w).1
           let w'' := (phaseSplitCLE p w).2
           let phase_disc : ℝ :=
             ∑ j : Fin q, (((a - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ))) j
           ePhase phase_disc *
             (ePhase (-⟪x, w'⟫_ℝ) * (h'.slice (m + m₂)) (x - w'') *
               ∫ z : RealSpace p,
                 ePhase ⟪z, w'⟫_ℝ * (star ((g.slice (a + m₂)) (z - w'')) * (f.slice a) z))) := by
  intro eProd T₃₁ T₃₂
  let F : (Fin q → ℤ) × DiscSpace q × (Fin (2 * p) → ℤ) → ℂ := fun ⟨m₂, k, m₁⟩ ↦
    (|D.T₁₁.det|⁻¹ : ℝ) •
      (let w0 : RealSpace (2 * p) :=
         (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
           ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m₁ i : ℝ)))
       let b_vec : RealSpace (2 * p) :=
         (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
           ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ))))
       let w := w0 + b_vec
       let w' := (phaseSplitCLE p w).1
       let w'' := (phaseSplitCLE p w).2
       let phase_disc : ℝ :=
         ∑ j : Fin q, (((k - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ))) j
       ePhase phase_disc *
         (ePhase (-⟪x, w'⟫_ℝ) * (h'.slice (m + m₂)) (x - w'') *
           ∫ z : RealSpace p,
             ePhase ⟪z, w'⟫_ℝ * (star ((g.slice (k + m₂)) (z - w'')) * (f.slice k) z)))
  have hF_sum : Summable F := rieffel_assoc_swap_L_summable D f g h' m x
  let e_ab : (DiscSpace q × DiscSpace q) × (Fin (2 * p) → ℤ) ≃
      (Fin q → ℤ) × DiscSpace q × (Fin (2 * p) → ℤ) :=
    { toFun := fun ⟨⟨a, b⟩, m₁⟩ ↦ (b - a, a, m₁)
      invFun := fun ⟨m₂, k, m₁⟩ ↦ ((k, k + m₂), m₁)
      left_inv := fun ⟨⟨a, b⟩, m₁⟩ ↦ by ext j <;> simp
      right_inv := fun ⟨m₂, k, m₁⟩ ↦ by ext j <;> simp }
  have hstep1 :
      (∑' m₂ : Fin q → ℤ, ∑' m₁ : Fin (2 * p) → ℤ,
        (leftSmoothInner h D f g).coeff (eProd (m₁, m₂)) *
          (leftWeyl D (ofFinLat h (eProd (m₁, m₂))) h').eval x m) =
      ∑' pr : (Fin q → ℤ) × DiscSpace q × (Fin (2 * p) → ℤ), F pr := by
    have h1 : ∀ m₂ : Fin q → ℤ,
        (∑' m₁ : Fin (2 * p) → ℤ,
          (leftSmoothInner h D f g).coeff (eProd (m₁, m₂)) *
            (leftWeyl D (ofFinLat h (eProd (m₁, m₂))) h').eval x m) =
        ∑' pr : DiscSpace q × (Fin (2 * p) → ℤ), F (m₂, pr) := fun m₂ ↦ by
      have hre : (fun m₁ ↦ (leftSmoothInner h D f g).coeff (eProd (m₁, m₂)) *
          (leftWeyl D (ofFinLat h (eProd (m₁, m₂))) h').eval x m) =
          fun m₁ ↦ ∑' k : DiscSpace q, F (m₂, k, m₁) := funext fun m₁ ↦ by
        rw [lhs_term_expand h D f g h' m x m₂ m₁, Complex.real_smul, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rfl
      rw [hre]
      have hsub : Summable fun pr : DiscSpace q × (Fin (2 * p) → ℤ) ↦ F (m₂, pr) :=
        hF_sum.comp_injective (i := fun pr ↦ (m₂, pr)) fun _ _ h ↦ (Prod.mk.inj h).2
      have hsub_swap : Summable (Function.uncurry fun m₁ k ↦ F (m₂, k, m₁)) :=
        (Equiv.prodComm (Fin (2 * p) → ℤ) (DiscSpace q)).summable_iff.mpr hsub
      have hrow_sub : ∀ k : DiscSpace q, Summable fun m₁ : Fin (2 * p) → ℤ ↦ F (m₂, k, m₁) :=
        fun k ↦ hsub.comp_injective (i := fun m₁ ↦ (k, m₁)) fun _ _ h ↦ (Prod.mk.inj h).2
      rw [tsum_swap_of_summable_prod hsub_swap, ← hsub.tsum_prod' hrow_sub]
    simp_rw [h1]
    have hrow_F : ∀ m₂ : Fin q → ℤ,
        Summable fun pr : DiscSpace q × (Fin (2 * p) → ℤ) ↦ F (m₂, pr) := fun m₂ ↦
      hF_sum.comp_injective (i := fun pr ↦ (m₂, pr)) fun _ _ h ↦ (Prod.mk.inj h).2
    exact (hF_sum.tsum_prod' hrow_F).symm
  rw [hstep1, ← e_ab.tsum_eq]
  have hF_ab : Summable (F ∘ e_ab) := e_ab.summable_iff.mpr hF_sum
  have hrow_ab : ∀ ab : DiscSpace q × DiscSpace q,
      Summable fun m₁ : Fin (2 * p) → ℤ ↦ F (e_ab (ab, m₁)) := fun ab ↦
    hF_ab.comp_injective (i := fun m₁ ↦ (ab, m₁)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hF_ab_eq : (∑' pr : (DiscSpace q × DiscSpace q) × (Fin (2 * p) → ℤ), F (e_ab pr)) =
      ∑' ab : DiscSpace q × DiscSpace q, ∑' m₁ : Fin (2 * p) → ℤ, F (e_ab (ab, m₁)) :=
    hF_ab.tsum_prod' hrow_ab
  rw [hF_ab_eq]
  have hF_ab_outer : Summable fun ab : DiscSpace q × DiscSpace q ↦
      ∑' m₁ : Fin (2 * p) → ℤ, F (e_ab (ab, m₁)) :=
    hF_ab.prod
  have hrow_outer : ∀ a : DiscSpace q,
      Summable fun b : DiscSpace q ↦ ∑' m₁ : Fin (2 * p) → ℤ, F (e_ab ((a, b), m₁)) := fun a ↦
    hF_ab_outer.comp_injective (i := fun b ↦ (a, b)) fun _ _ h ↦ (Prod.mk.inj h).2
  rw [hF_ab_outer.tsum_prod' hrow_outer]
  refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
  simp only [F, e_ab, Equiv.coe_fn_mk, Complex.real_smul, tsum_mul_left]

/-- **Rieffel's bimodule associativity theorem** on `Space p q = 𝓢(ℝ^p × ℤ^q, ℂ)`:
$$({}_{\mathcal{B}^\infty}\langle f, g \rangle) \cdot h' =
  f \cdot \langle g, h' \rangle_{\mathcal{A}^\infty}.$$
Proved under standard Lean axioms by splitting the `ℤ^{2p} × ℤ^q` sum into a discrete sum over `l₂
∈ ℤ^q`
and a continuous `2p`-dimensional Heisenberg Poisson summation (`poisson_heisenberg_real_phase`)
over `l₁ ∈ ℤ^{2p}`! -/
theorem rieffel_assoc {p q n : ℕ} (h : 2 * p +
  q = n) (D : SymplecticFrame p q) (f g h' : Space p q) :
    leftSmoothAct h D (leftSmoothInner h D f g) h' =
      rightSmoothAct h D f (rightSmoothInner h D g h') := by
  ext m x
  change (leftSmoothAct h D (leftSmoothInner h D f g) h').eval x m =
    (rightSmoothAct h D f (rightSmoothInner h D g h')).eval x m
  rw [leftSmoothAct_eval, rightSmoothAct_eval]
  let eProd : (Fin (2 * p) → ℤ) × (Fin q → ℤ) ≃ (Fin n → ℤ) :=
    (Equiv.sumArrowEquivProdArrow (Fin (2 * p)) (Fin q) ℤ).symm.trans
      (Equiv.arrowCongr (blockFinEquiv h) (Equiv.refl ℤ))
  rw [← eProd.tsum_eq, ← eProd.tsum_eq]
  have hsum_R : Summable fun pr : (Fin (2 * p) → ℤ) × (Fin q → ℤ) ↦
      (rightSmoothInner h D g h').coeff (eProd pr) *
        (rightWeyl D (ofFinLat h (eProd pr)) f).eval x m := by
    refine (eProd.summable_iff (f := fun k ↦ (rightSmoothInner h D g h').coeff k *
        (rightWeyl D (ofFinLat h k) f).eval x m)).mpr ?_
    obtain ⟨r, K, _, hbd⟩ := rightWeyl_seminorm_poly_growth h D f 0 0 0
    refine ((rightSmoothInner h D g h').summable_weight r |>.mul_right K).of_norm_bounded fun k ↦ ?_
    rw [norm_mul]
    have h1 : ‖(rightWeyl D (ofFinLat h k) f).eval x m‖ ≤ K * (1 + (latLen k : ℝ)) ^ r := by
      have hsem : ‖(rightWeyl D (ofFinLat h k) f).eval x m‖ ≤
          SchwartzMap.seminorm ℝ 0 0 ((rightWeyl D (ofFinLat h k) f).slice m) := by
        simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 ((rightWeyl D (ofFinLat h k) f).slice m) x
      have hb := hbd k m
      simp only [pow_zero, one_mul] at hb
      exact hsem.trans hb
    calc ‖(rightSmoothInner h D g h').coeff k‖ * ‖(rightWeyl D (ofFinLat h k) f).eval x m‖
        ≤ ‖(rightSmoothInner h D g h').coeff k‖ * (K * (1 + (latLen k : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (1 + (latLen k : ℝ)) ^ r * ‖(rightSmoothInner h D g h').coeff k‖ * K := by ring
  have hsum_L : Summable fun pr : (Fin (2 * p) → ℤ) × (Fin q → ℤ) ↦
      (leftSmoothInner h D f g).coeff (eProd pr) *
        (leftWeyl D (ofFinLat h (eProd pr)) h').eval x m := by
    refine (eProd.summable_iff (f := fun k ↦ (leftSmoothInner h D f g).coeff k *
        (leftWeyl D (ofFinLat h k) h').eval x m)).mpr ?_
    obtain ⟨r, K, _, hbd⟩ := leftWeyl_seminorm_poly_growth h D h' 0 0 0
    refine ((leftSmoothInner h D f g).summable_weight r |>.mul_right K).of_norm_bounded fun k ↦ ?_
    rw [norm_mul]
    have h1 : ‖(leftWeyl D (ofFinLat h k) h').eval x m‖ ≤ K * (1 + (latLen k : ℝ)) ^ r := by
      have hsem : ‖(leftWeyl D (ofFinLat h k) h').eval x m‖ ≤
          SchwartzMap.seminorm ℝ 0 0 ((leftWeyl D (ofFinLat h k) h').slice m) := by
        simpa [Space.eval_def, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 ((leftWeyl D (ofFinLat h k) h').slice m) x
      have hb := hbd k m
      simp only [pow_zero, one_mul] at hb
      exact hsem.trans hb
    calc ‖(leftSmoothInner h D f g).coeff k‖ * ‖(leftWeyl D (ofFinLat h k) h').eval x m‖
        ≤ ‖(leftSmoothInner h D f g).coeff k‖ * (K * (1 + (latLen k : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (1 + (latLen k : ℝ)) ^ r * ‖(leftSmoothInner h D f g).coeff k‖ * K := by ring
  have hsum_L' : Summable fun pr : (Fin q → ℤ) × (Fin (2 * p) → ℤ) ↦
      (leftSmoothInner h D f g).coeff (eProd (pr.2, pr.1)) *
        (leftWeyl D (ofFinLat h (eProd (pr.2, pr.1))) h').eval x m :=
    (Equiv.prodComm _ _).summable_iff.mpr hsum_L
  have hsum_R' : Summable fun pr : (Fin q → ℤ) × (Fin (2 * p) → ℤ) ↦
      (rightSmoothInner h D g h').coeff (eProd (pr.2, pr.1)) *
        (rightWeyl D (ofFinLat h (eProd (pr.2, pr.1))) f).eval x m :=
    (Equiv.prodComm _ _).summable_iff.mpr hsum_R
  have hrow_L' : ∀ b : Fin q → ℤ,
      Summable fun c : Fin (2 * p) → ℤ ↦
        (leftSmoothInner h D f g).coeff (eProd (c, b)) *
          (leftWeyl D (ofFinLat h (eProd (c, b))) h').eval x m := fun b ↦
    hsum_L'.comp_injective (i := fun c ↦ (b, c)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hrow_R' : ∀ b : Fin q → ℤ,
      Summable fun c : Fin (2 * p) → ℤ ↦
        (rightSmoothInner h D g h').coeff (eProd (c, b)) *
          (rightWeyl D (ofFinLat h (eProd (c, b))) f).eval x m := fun b ↦
    hsum_R'.comp_injective (i := fun c ↦ (b, c)) fun _ _ h ↦ (Prod.mk.inj h).2
  rw [← (Equiv.prodComm (Fin q → ℤ) (Fin (2 * p) → ℤ)).tsum_eq,
      ← (Equiv.prodComm (Fin q → ℤ) (Fin (2 * p) → ℤ)).tsum_eq]
  change (∑' pr : (Fin q → ℤ) × (Fin (2 * p) → ℤ),
      (leftSmoothInner h D f g).coeff (eProd (pr.2, pr.1)) *
        (leftWeyl D (ofFinLat h (eProd (pr.2, pr.1))) h').eval x m) =
    ∑' pr : (Fin q → ℤ) × (Fin (2 * p) → ℤ),
      (rightSmoothInner h D g h').coeff (eProd (pr.2, pr.1)) *
        (rightWeyl D (ofFinLat h (eProd (pr.2, pr.1))) f).eval x m
  rw [hsum_L'.tsum_prod' hrow_L', hsum_R'.tsum_prod' hrow_R']
  rw [rieffel_assoc_swap_L h D f g h' m x, rieffel_assoc_swap_R h D f g h' m x]
  set T₃₁ := D.γ.toBlocks₂₁
  set T₃₂ := upperTriPart D.γ.toBlocks₂₂
  refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
  have hma : m - (m - a) = a := by ext j; simp
  have hba : a + (b - a) = b := by ext j; simp
  have hmb : m + (b - a) = b + (m - a) := by ext j; dsimp only [Pi.add_apply, Pi.sub_apply]; omega
  set b_R : RealSpace (2 * p) :=
    (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
      ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((a - b) j : ℤ) : ℝ))))
  have hb_neg :
      (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
        ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((b - a) j : ℤ) : ℝ)))) = -b_R := by
    ext i
    simp only [b_R, PiLp.neg_apply]
    change ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((b - a) j : ℤ) : ℝ)))) i =
      -((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((a - b) j : ℤ) : ℝ)))) i
    have hv : (fun j : Fin q ↦ (((b - a) j : ℤ) : ℝ)) =
        -(fun j : Fin q ↦ (((a - b) j : ℤ) : ℝ)) := funext fun j ↦ by
      simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub]; ring
    rw [hv, Matrix.mulVec_neg, Matrix.mulVec_neg, Pi.neg_apply]
  have hphase_eq :
      ePhase (∑ j : Fin q, (((a - m) j : ℤ) : ℝ) *
          (T₃₂ᵀ *ᵥ (fun r ↦ (((b - a) r : ℤ) : ℝ))) j) =
      ePhase (∑ j : Fin q, (((a - b) j : ℤ) : ℝ) *
          (T₃₂ *ᵥ (fun r ↦ (((m - a) r : ℤ) : ℝ))) j) := by
    have hdiff :
        (∑ j : Fin q, (((a - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (((b - a) r : ℤ) : ℝ))) j) -
        (∑ j : Fin q, (((a - b) j : ℤ) : ℝ) * (T₃₂ *ᵥ (fun r ↦ (((m - a) r : ℤ) : ℝ))) j) =
        0 := by
      have h1 : ∑ j : Fin q, (((a - m) j : ℤ) : ℝ) *
            (T₃₂ᵀ *ᵥ (fun r ↦ (((b - a) r : ℤ) : ℝ))) j =
          dotProduct (fun r ↦ (((b - a) r : ℤ) : ℝ))
            (T₃₂ *ᵥ (fun j ↦ (((a - m) j : ℤ) : ℝ))) := by
        change dotProduct (fun j ↦ (((a - m) j : ℤ) : ℝ))
            (T₃₂ᵀ *ᵥ (fun r ↦ (((b - a) r : ℤ) : ℝ))) = _
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      have h2 : ∑ j : Fin q, (((a - b) j : ℤ) : ℝ) *
            (T₃₂ *ᵥ (fun r ↦ (((m - a) r : ℤ) : ℝ))) j =
          dotProduct (fun j ↦ (((a - b) j : ℤ) : ℝ))
            (T₃₂ *ᵥ (fun r ↦ (((m - a) r : ℤ) : ℝ))) := rfl
      rw [h1, h2]
      have hneg1 : (fun j : Fin q ↦ (((a - m) j : ℤ) : ℝ)) =
          -(fun j : Fin q ↦ (((m - a) j : ℤ) : ℝ)) := funext fun j ↦ by
        simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub]; ring
      have hneg2 : (fun r : Fin q ↦ (((b - a) r : ℤ) : ℝ)) =
          -(fun r : Fin q ↦ (((a - b) r : ℤ) : ℝ)) := funext fun r ↦ by
        simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub]; ring
      rw [hneg1, hneg2, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_self]
    exact congrArg ePhase (sub_eq_zero.mp hdiff)
  have hpoiss := (poisson_heisenberg_real_phase (p := p) (f.slice a) (g.slice b)
    (h'.slice (b + (m - a))) x D.T₁₁ D.det_ne_zero b_R).symm
  have hL_pull :
      ((|D.T₁₁.det|⁻¹ : ℝ) •
        ∑' m₁ : Fin (2 * p) → ℤ,
          (let m₂ := b - a
           let w0 : RealSpace (2 * p) :=
             (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
               ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m₁ i : ℝ)))
           let b_vec : RealSpace (2 * p) :=
             (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
               ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (m₂ j : ℝ))))
           let w := w0 + b_vec
           let w' := (phaseSplitCLE p w).1
           let w'' := (phaseSplitCLE p w).2
           let phase_disc : ℝ :=
             ∑ j : Fin q, (((a - m) j : ℤ) : ℝ) * (T₃₂ᵀ *ᵥ (fun r ↦ (m₂ r : ℝ))) j
           ePhase phase_disc *
             (ePhase (-⟪x, w'⟫_ℝ) * (h'.slice (m + m₂)) (x - w'') *
               ∫ z : RealSpace p,
                 ePhase ⟪z, w'⟫_ℝ * (star ((g.slice (a + m₂)) (z - w'')) * (f.slice a) z)))) =
      ePhase (∑ j : Fin q, (((a - m) j : ℤ) : ℝ) *
          (T₃₂ᵀ *ᵥ (fun r ↦ (((b - a) r : ℤ) : ℝ))) j) *
        ((|D.T₁₁.det|⁻¹ : ℝ) •
          ∑' m₁ : Fin (2 * p) → ℤ,
            (let w0 : RealSpace (2 * p) :=
               (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
                 ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun i ↦ (m₁ i : ℝ)))
             let w := w0 - b_R
             let w' := (phaseSplitCLE p w).1
             let w'' := (phaseSplitCLE p w).2
             ePhase (-⟪x, w'⟫_ℝ) * (h'.slice (b + (m - a))) (x - w'') *
               ∫ z : RealSpace p,
                 ePhase ⟪z, w'⟫_ℝ * (star ((g.slice b) (z - w'')) * (f.slice a) z))) := by
    rw [tsum_mul_left, Complex.real_smul, Complex.real_smul, mul_left_comm]
    congr 2
    refine tsum_congr fun m₁ ↦ ?_
    dsimp only
    rw [hb_neg, hba, hmb, ← sub_eq_add_neg]
  have hR_pull :
      (∑' l₁ : Fin (2 * p) → ℤ,
        (let l₂ := m - a
         let u := matrixCLE D.T₁₁ D.det_ne_zero (intToRealSpace l₁)
         let u' := (phaseSplitCLE p u).1
         let u'' := (phaseSplitCLE p u).2
         let phase_disc : ℝ :=
           ∑ j : Fin q, (((m - l₂ - b) j : ℤ) : ℝ) * (T₃₂ *ᵥ (fun r ↦ (l₂ r : ℝ))) j
         let b_vec : RealSpace (2 * p) :=
           (EuclideanSpace.equiv (Fin (2 * p)) ℝ).symm
             ((D.T₁₁ᵀ)⁻¹ *ᵥ (T₃₁ᵀ *ᵥ (fun j ↦ (((m - l₂ - b) j : ℤ) : ℝ))))
         ePhase phase_disc *
           (ePhase ⟪u, b_vec⟫_ℝ * (f.slice (m - l₂)) (x - u') *
             ∫ y : RealSpace p,
               ePhase ⟪x - u' - y, u''⟫_ℝ *
                 ((h'.slice (b + l₂)) (y + u') * star ((g.slice b) y))))) =
      ePhase (∑ j : Fin q, (((a - b) j : ℤ) : ℝ) *
          (T₃₂ *ᵥ (fun r ↦ (((m - a) r : ℤ) : ℝ))) j) *
        ∑' l₁ : Fin (2 * p) → ℤ,
          (let u := matrixCLE D.T₁₁ D.det_ne_zero (intToRealSpace l₁)
           let u' := (phaseSplitCLE p u).1
           let u'' := (phaseSplitCLE p u).2
           ePhase ⟪u, b_R⟫_ℝ * (f.slice a) (x - u') *
             ∫ y : RealSpace p,
               ePhase ⟪x - u' - y, u''⟫_ℝ *
                 ((h'.slice (b + (m - a))) (y + u') * star ((g.slice b) y))) := by
    rw [tsum_mul_left]
    refine congrArg₂ (· * ·) (by simp only [hma]) ?_
    refine tsum_congr fun l₁ ↦ ?_
    dsimp only
    simp only [hma, b_R]
  rw [hL_pull, hR_pull, hphase_eq, hpoiss]

end RieffelAssociativity

end RieffelHeisenberg

end CStarAlgebra
