/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.FourManifold.Geometry
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import all PaperLib.LowDimTopology.FourManifold.Geometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature and Local Symmetry of Complex Hyperbolic 2-Space `ℂℍ²`

This module computes the Levi-Civita connection, Riemann curvature tensor, parallel curvature
(`∇R = 0`), non-positive sectional curvature (`K ≤ 0`, in fact `K ∈ [-4, -1]`), and Ricci tensor
(`Ric = -6 g < 0`) of the Bergman metric on `PaperLib.LowDimTopology.ComplexHyp2`,
`e^{2w}(dx² + dy²) + e^{4w}(dz - (x dy - y dx))² + dw²`, under standard Lean axioms.

## Strategy

The global smooth orthonormal frame
* `e₀ = e^{-w}(∂_x - y ∂_z)`,
* `e₁ = e^{-w}(∂_y + x ∂_z)`,
* `e₂ = e^{-2w} ∂_z`,
* `e₃ = ∂_w`

is left-invariant for the solvable Iwasawa group `AN ⊂ SU(2, 1)` with constant integer Lie brackets
`[e₀, e₁] = 2 e₂`, `[e₃, e₀] = -e₀`, `[e₃, e₁] = -e₁`, `[e₃, e₂] = -2 e₂`. By the Koszul formula
on this constant-inner-product orthonormal frame, all Levi-Civita connection coefficients, curvature
coefficients, and covariant curvature derivative coefficients are constant integers, matching the
Kähler constant-holomorphic-sectional-curvature `-4` tensor.

## Main results

* `PaperLib.LowDimTopology.ComplexHyp2.hasParallelCurvature`: `ComplexHyp2` is locally symmetric
  (`∇R = 0`).
* `PaperLib.LowDimTopology.ComplexHyp2.sectionalCurvature_le_zero`: every tangent two-plane of
  `ComplexHyp2` has non-positive sectional curvature (`K ≤ 0`).
* `PaperLib.LowDimTopology.ComplexHyp2.ricciTensor_self_eq`: the Ricci tensor of `ComplexHyp2`
  equals `-6 g`.
* `PaperLib.LowDimTopology.ComplexHyp2.ricciTensor_neg`: the Ricci tensor of `ComplexHyp2` is
  strictly negative definite.

## Implementation notes

Corresponds 1-to-1
(`\label{sec:complex-hyp2-curvature}`).

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Clarendon Press,
  Oxford (1999), Chapter 3 (Bergman metric and curvature of `ℂℍ²`), ISBN `0-19-853793-X`.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., *Grad. Texts in Math.* **176**,
  Springer (2018), Chapters 5 & 7 (Koszul formula, curvature tensor, and local symmetry).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Real VectorField
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.LowDimTopology.ComplexHyp2

private abbrev P := ℝ × ℝ × ℝ × ℝ

private abbrev J := 𝓘(ℝ, P)

private abbrev lc := leviCivitaConnection J ComplexHyp2

/-! ### 1. Global Left-Invariant Orthonormal Frame -/

private def frameVec : Fin 4 → P → P
  | ⟨0, _⟩, r => (exp (-r.2.2.2), 0, -r.2.1 * exp (-r.2.2.2), 0)
  | ⟨1, _⟩, r => (0, exp (-r.2.2.2), r.1 * exp (-r.2.2.2), 0)
  | ⟨2, _⟩, r => (0, 0, exp (-2 * r.2.2.2), 0)
  | ⟨3, _⟩, _ => (0, 0, 0, 1)

private def frame (i : Fin 4) (p : ComplexHyp2) : TangentSpace J p :=
  (tangentSpaceCastModel J p).symm (frameVec i (toProd p))

private theorem contDiff_frameVec (i : Fin 4) : ContDiff ℝ ∞ (frameVec i) := by
  have hx : ContDiff ℝ ∞ fun r : P ↦ r.1 := contDiff_fst
  have hy : ContDiff ℝ ∞ fun r : P ↦ r.2.1 := contDiff_fst.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun r : P ↦ r.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  fin_cases i
  · exact (hw.neg.exp).prodMk (contDiff_const.prodMk
      ((hy.neg.mul hw.neg.exp).prodMk contDiff_const))
  · exact contDiff_const.prodMk ((hw.neg.exp).prodMk
      ((hx.mul hw.neg.exp).prodMk contDiff_const))
  · exact contDiff_const.prodMk (contDiff_const.prodMk
      (((contDiff_const.mul hw).exp).prodMk contDiff_const))
  · exact contDiff_const

private theorem contMDiff_frame (i : Fin 4) :
    ContMDiff J J.tangent ∞
      (fun p : ComplexHyp2 ↦ (⟨p, frame i p⟩ : TangentBundle J ComplexHyp2)) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := frameVec i)).2 (contDiff_frameVec i)

private theorem mdifferentiableAt_frame (i : Fin 4) (p : ComplexHyp2) :
    MDifferentiableAt J J.tangent
      (fun q : ComplexHyp2 ↦ (⟨q, frame i q⟩ : TangentBundle J ComplexHyp2)) p :=
  (contMDiff_frame i p).mdifferentiableAt (by simp)

private theorem inner_frame (p : ComplexHyp2) (i j : Fin 4) :
    inner ℝ (frame i p) (frame j p) = if i = j then 1 else 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, p = mk a b c d :=
    ⟨p.x, p.y, p.z, p.w, (mk_x_y_z_w p).symm⟩
  have hexp1 : exp (2 * d) * exp (-d) * exp (-d) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : 2 * d + -d + -d = 0 := by ring
    rw [h0, Real.exp_zero]
  have hexp2 : exp (4 * d) * exp (-2 * d) * exp (-2 * d) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : 4 * d + -2 * d + -2 * d = 0 := by ring
    rw [h0, Real.exp_zero]
  fin_cases i <;> fin_cases j <;>
    (simp only [frame, frameVec, inner_def, riemannianMetric_inner,
      ContinuousLinearEquiv.apply_symm_apply, x_mk, y_mk, w_mk, toProd_mk];
     split_ifs with h <;>
       first | exact absurd h (by decide) | linarith [hexp1, hexp2])

private theorem orthonormal_frame (p : ComplexHyp2) : Orthonormal ℝ (fun i ↦ frame i p) := by
  rw [orthonormal_iff_ite]
  exact inner_frame p

private def frameBasis (p : ComplexHyp2) : OrthonormalBasis (Fin 4) ℝ (TangentSpace J p) :=
  (basisOfLinearIndependentOfCardEqFinrank (orthonormal_frame p).linearIndependent (by
    rw [TauCeti.finrank_tangentSpace, Fintype.card_fin]
    simp [P, Module.finrank_prod])).toOrthonormalBasis
    (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using orthonormal_frame p)

private theorem frameBasis_apply (p : ComplexHyp2) (i : Fin 4) : frameBasis p i = frame i p := by
  simp [frameBasis]

private theorem vector_eq_sum_frame (p : ComplexHyp2) (u : TangentSpace J p) :
    u = ∑ i : Fin 4, inner ℝ u (frame i p) • frame i p := by
  have h := (frameBasis p).sum_repr' u
  simpa [frameBasis_apply, real_inner_comm] using h.symm

/-! ### 2. Constant Integer Structure Constants and Lie Brackets -/

private def bracketInt (i j k : Fin 4) : ℤ :=
  if i = 0 ∧ j = 1 ∧ k = 2 then 2
  else if i = 1 ∧ j = 0 ∧ k = 2 then -2
  else if i = 3 ∧ j = 0 ∧ k = 0 then -1
  else if i = 0 ∧ j = 3 ∧ k = 0 then 1
  else if i = 3 ∧ j = 1 ∧ k = 1 then -1
  else if i = 1 ∧ j = 3 ∧ k = 1 then 1
  else if i = 3 ∧ j = 2 ∧ k = 2 then -2
  else if i = 2 ∧ j = 3 ∧ k = 2 then 2
  else 0

private def connInt : Fin 4 → Fin 4 → Fin 4 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨3, _⟩ => -1
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨3, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩, ⟨3, _⟩ => -2
  | ⟨2, _⟩, ⟨3, _⟩, ⟨2, _⟩ => 2
  | _, _, _ => 0

private def curvInt (i j k l : Fin 4) : ℤ :=
  (∑ m : Fin 4, connInt j k m * connInt i m l) -
    (∑ m : Fin 4, connInt i k m * connInt j m l) -
    (∑ m : Fin 4, bracketInt i j m * connInt m k l)

private def jInt (i j : Fin 4) : ℤ :=
  if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 0 then -1
  else if i = 2 ∧ j = 3 then 1
  else if i = 3 ∧ j = 2 then -1
  else 0

private def kronInt (i j : Fin 4) : ℤ := if i = j then 1 else 0

private theorem koszul_int_identity :
    ∀ i j k : Fin 4,
      2 * connInt i j k = bracketInt i j k - bracketInt i k j - bracketInt j k i := by
  decide

private theorem curvInt_eq_kahler :
    ∀ i j k l : Fin 4,
      curvInt i j k l =
        -(kronInt j k * kronInt i l - kronInt i k * kronInt j l +
          jInt j k * jInt i l - jInt i k * jInt j l - 2 * jInt i j * jInt k l) := by
  decide

private theorem derivCurvInt_eq_zero :
    ∀ a i j k l : Fin 4,
      (∑ m : Fin 4, curvInt i j k m * connInt a m l) -
        (∑ m : Fin 4, connInt a i m * curvInt m j k l) -
        (∑ m : Fin 4, connInt a j m * curvInt i m k l) -
        (∑ m : Fin 4, connInt a k m * curvInt i j m l) = 0 := by
  decide

private theorem hasFDerivAt_coord4 (r : P) :
    HasFDerivAt (fun q : P ↦ q.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) r :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp r
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp r
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt)

private theorem hasFDerivAt_exp_neg_coord4 (r : P) :
    HasFDerivAt (fun q : P ↦ exp (-q.2.2.2))
      ((-exp (-r.2.2.2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))) r := by
  convert (hasFDerivAt_coord4 r).neg.exp using 1
  apply ContinuousLinearMap.ext; intro v; simp

private theorem hasFDerivAt_frameVec0 (r : P) :
    HasFDerivAt (frameVec 0)
      (ContinuousLinearMap.prod
        ((-exp (-r.2.2.2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
        (ContinuousLinearMap.prod 0
          (ContinuousLinearMap.prod
            ((-exp (-r.2.2.2)) • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) +
              (r.2.1 * exp (-r.2.2.2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
                ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
                  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
            0))) r := by
  have hy : HasFDerivAt (fun q : P ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) r :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp r
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt
  have hexp := hasFDerivAt_exp_neg_coord4 r
  have h3 : HasFDerivAt (fun q : P ↦ -q.2.1 * exp (-q.2.2.2))
      ((-exp (-r.2.2.2)) • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) +
        (r.2.1 * exp (-r.2.2.2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))) r := by
    convert hy.neg.mul hexp using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  exact hexp.prodMk ((hasFDerivAt_const (0 : ℝ) r).prodMk (h3.prodMk (hasFDerivAt_const (0 : ℝ) r)))

private theorem hasFDerivAt_frameVec1 (r : P) :
    HasFDerivAt (frameVec 1)
      (ContinuousLinearMap.prod 0
        (ContinuousLinearMap.prod
          ((-exp (-r.2.2.2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
          (ContinuousLinearMap.prod
            ((exp (-r.2.2.2)) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) +
              (-(r.1 * exp (-r.2.2.2))) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
                ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
                  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
            0))) r := by
  have hx : HasFDerivAt (fun q : P ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) r :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt
  have hexp := hasFDerivAt_exp_neg_coord4 r
  have h3 : HasFDerivAt (fun q : P ↦ q.1 * exp (-q.2.2.2))
      ((exp (-r.2.2.2)) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) +
        (-(r.1 * exp (-r.2.2.2))) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))) r := by
    convert hx.mul hexp using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  exact (hasFDerivAt_const (0 : ℝ) r).prodMk
    (hexp.prodMk (h3.prodMk (hasFDerivAt_const (0 : ℝ) r)))

private theorem hasFDerivAt_frameVec2 (r : P) :
    HasFDerivAt (frameVec 2)
      (ContinuousLinearMap.prod 0
        (ContinuousLinearMap.prod 0
          (ContinuousLinearMap.prod
            ((-2 * exp (-2 * r.2.2.2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
                (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
            0))) r := by
  have hexp : HasFDerivAt (fun q : P ↦ exp (-2 * q.2.2.2))
      ((-2 * exp (-2 * r.2.2.2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))) r := by
    convert ((hasFDerivAt_coord4 r).const_mul (-2)).exp using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  exact (hasFDerivAt_const (0 : ℝ) r).prodMk
    ((hasFDerivAt_const (0 : ℝ) r).prodMk (hexp.prodMk (hasFDerivAt_const (0 : ℝ) r)))

private theorem fderiv_frameVec (i : Fin 4) (r v : P) :
    fderiv ℝ (frameVec i) r v =
      match i with
      | ⟨0, _⟩ => (-exp (-r.2.2.2) * v.2.2.2, 0,
          -exp (-r.2.2.2) * v.2.1 + r.2.1 * exp (-r.2.2.2) * v.2.2.2, 0)
      | ⟨1, _⟩ => (0, -exp (-r.2.2.2) * v.2.2.2,
          exp (-r.2.2.2) * v.1 - r.1 * exp (-r.2.2.2) * v.2.2.2, 0)
      | ⟨2, _⟩ => (0, 0, -2 * exp (-2 * r.2.2.2) * v.2.2.2, 0)
      | ⟨3, _⟩ => (0, 0, 0, 0) := by
  fin_cases i <;> dsimp only
  · change fderiv ℝ (frameVec 0) r v = _
    rw [(hasFDerivAt_frameVec0 r).fderiv]; simp
  · change fderiv ℝ (frameVec 1) r v = _
    rw [(hasFDerivAt_frameVec1 r).fderiv]; simp; ring_nf
  · change fderiv ℝ (frameVec 2) r v = _
    rw [(hasFDerivAt_frameVec2 r).fderiv]; simp
  · change fderiv ℝ (fun _ : P ↦ ((0, 0, 0, 1) : P)) r v = _
    simp; rfl

private theorem mlieBracket_frame (i j : Fin 4) (p : ComplexHyp2) :
    mlieBracket J (frame i) (frame j) p =
      ∑ k : Fin 4, (bracketInt i j k : ℝ) • frame k p := by
  apply (tangentSpaceCastModel J p).injective
  have hbr : tangentSpaceCastModel J p (mlieBracket J (frame i) (frame j) p) =
      fderiv ℝ (frameVec j) (toProd p) (frameVec i (toProd p)) -
        fderiv ℝ (frameVec i) (toProd p) (frameVec j (toProd p)) :=
    congrFun (mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := P) (V := frameVec i) (W := frameVec j))
      (toProd p)
  rw [hbr, map_sum]
  simp only [map_smul, frame, ContinuousLinearEquiv.apply_symm_apply, Fin.sum_univ_four,
    fderiv_frameVec]
  have h4 : ∀ (Q : Fin 4 → Prop), Q 0 → Q 1 → Q 2 → Q 3 → ∀ x, Q x := by
    intro Q h0 h1 h2 h3 x; fin_cases x <;> assumption
  have hexp : -(toProd p).2.2.2 + -(toProd p).2.2.2 = -(2 * (toProd p).2.2.2) := by ring
  clear hbr
  revert i j
  refine h4 _ ?_ ?_ ?_ ?_ <;> refine h4 _ ?_ ?_ ?_ ?_ <;>
    simp only [frameVec, bracketInt, Fin.isValue, Fin.reduceEq, and_false, false_and, and_self,
      ↓reduceIte, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_smul, add_zero,
      zero_add, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, mul_zero, sub_zero, sub_self, mul_one,
      neg_mul, sub_neg_eq_add] <;>
    (refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [← Real.exp_add, hexp] <;> ring)

/-! ### 3. Levi-Civita Connection and Curvature on the Frame -/

private theorem leviCivitaConnection_frame (i j : Fin 4) (p : ComplexHyp2) :
    lc (frame j) p (frame i p) = ∑ k : Fin 4, (connInt i j k : ℝ) • frame k p := by
  rw [vector_eq_sum_frame p (lc (frame j) p (frame i p))]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • frame k p) ?_
  have hkos := two_inner_leviCivitaConnection_eq_koszul (I := J) (M := ComplexHyp2)
    (mdifferentiableAt_frame i p) (mdifferentiableAt_frame j p) (mdifferentiableAt_frame k p)
  rw [TauCeti.Manifold.koszul_apply] at hkos
  simp only [mvfderiv_const, zero_apply, add_zero, sub_zero, zero_add, mlieBracket_frame,
    sum_inner, real_inner_smul_left, inner_frame, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hkos
  have hint : (2 * connInt i j k : ℝ) =
      (bracketInt i j k : ℝ) - (bracketInt i k j : ℝ) - (bracketInt j k i : ℝ) := by
    exact_mod_cast koszul_int_identity i j k
  linarith

private theorem lc_const_smul_frame (a m : Fin 4) (r : ℝ) (p : ComplexHyp2) :
    lc (r • frame m) p (frame a p) = r • lc (frame m) p (frame a p) := by
  have heq : (r • frame m : Π q : ComplexHyp2, TangentSpace J q) =
      (fun _ : ComplexHyp2 ↦ r) • frame m := rfl
  rw [heq, lc.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_frame m p)
    (mdifferentiableAt_const (c := r))]
  simp [mvfderiv_const]

private theorem lc_sum_frame (a : Fin 4) (c : Fin 4 → ℝ) (p : ComplexHyp2) :
    lc (∑ m : Fin 4, c m • frame m) p (frame a p) =
      ∑ m : Fin 4, c m • lc (frame m) p (frame a p) := by
  have hm (m : Fin 4) : MDifferentiableAt J J.tangent
      (fun q : ComplexHyp2 ↦ (⟨q, (c m • frame m) q⟩ : TangentBundle J ComplexHyp2)) p :=
    mdifferentiableAt_const.smul_section (mdifferentiableAt_frame m p)
  have h01 : MDifferentiableAt J J.tangent
      (fun q : ComplexHyp2 ↦
        (⟨q, (c 0 • frame 0 + c 1 • frame 1) q⟩ : TangentBundle J ComplexHyp2)) p :=
    mdifferentiableAt_add_section (hm 0) (hm 1)
  have h012 : MDifferentiableAt J J.tangent
      (fun q : ComplexHyp2 ↦
        (⟨q, (c 0 • frame 0 + c 1 • frame 1 + c 2 • frame 2) q⟩ :
          TangentBundle J ComplexHyp2)) p :=
    mdifferentiableAt_add_section h01 (hm 2)
  rw [Fin.sum_univ_four, Fin.sum_univ_four,
    lc.isCovariantDerivativeOnUniv.add h012 (hm 3),
    lc.isCovariantDerivativeOnUniv.add h01 (hm 2),
    lc.isCovariantDerivativeOnUniv.add (hm 0) (hm 1)]
  simp only [add_apply, lc_const_smul_frame]

private theorem curvatureTensor_frame (i j k : Fin 4) (p : ComplexHyp2) :
    lc.curvatureTensor p (frame i p) (frame j p) (frame k p) =
      ∑ l : Fin 4, (curvInt i j k l : ℝ) • frame l p := by
  rw [lc.curvatureTensor_apply p (contMDiff_frame i) (contMDiff_frame j) (contMDiff_frame k),
    lc.curvatureOperator_apply]
  have hcov (a b : Fin 4) : (fun q ↦ lc (frame b) q (frame a q)) =
      ∑ m : Fin 4, (connInt a b m : ℝ) • frame m := by
    funext q; simp [leviCivitaConnection_frame]
  rw [hcov j k, hcov i k, lc_sum_frame, lc_sum_frame, mlieBracket_frame, map_sum]
  simp only [map_smul, leviCivitaConnection_frame, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun m l ↦ ((connInt i k m : ℝ) * (connInt j m l : ℝ)) • frame l p),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun m l ↦ ((bracketInt i j m : ℝ) * (connInt m k l : ℝ)) • frame l p)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul, ← sub_smul]
  congr 1
  simp [curvInt]

/-! ### 4. Parallel Curvature, Non-Positive Sectional Curvature, and Ricci Curvature -/

/-- **Local symmetry of `ComplexHyp2`**: the Bergman metric of `ℂℍ²` has parallel curvature tensor
(`∇R = 0`). -/
theorem hasParallelCurvature :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ComplexHyp2).HasParallelCurvature := by
  rw [hasParallelCurvature_iff]
  intro p
  ext v u w s
  simp only [LinearMap.zero_apply]
  rw [vector_eq_sum_frame p v, vector_eq_sum_frame p u, vector_eq_sum_frame p w,
    vector_eq_sum_frame p s]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_eq_zero; intro k _
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero; intro j _
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero; intro i _
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero; intro a _
  apply smul_eq_zero_of_right
  rw [derivCurvatureTensor_apply_eq_curvatureOperator _ _ p (contMDiff_frame a)
    (contMDiff_frame i) (contMDiff_frame j) (contMDiff_frame k)]
  have hcurv : lc.curvatureOperator (frame i) (frame j) (frame k) =
      ∑ m : Fin 4, (curvInt i j k m : ℝ) • frame m := by
    funext q
    rw [← lc.curvatureTensor_apply q (contMDiff_frame i) (contMDiff_frame j) (contMDiff_frame k),
      curvatureTensor_frame]
    simp
  have hsmul_cmd (b : Fin 4) : ContMDiff J J.tangent ∞
      (fun q : ComplexHyp2 ↦ (⟨q, lc (frame b) q (frame a q)⟩ : TangentBundle J ComplexHyp2)) :=
    lc.contMDiff_apply (contMDiff_frame a) (by simpa using contMDiff_frame b)
  rw [hcurv, lc_sum_frame,
    ← lc.curvatureTensor_apply p (hsmul_cmd i) (contMDiff_frame j) (contMDiff_frame k),
    ← lc.curvatureTensor_apply p (contMDiff_frame i) (hsmul_cmd j) (contMDiff_frame k),
    ← lc.curvatureTensor_apply p (contMDiff_frame i) (contMDiff_frame j) (hsmul_cmd k)]
  simp only [leviCivitaConnection_frame, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, curvatureTensor_frame, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun m l ↦ ((curvInt i j k m : ℝ) * (connInt a m l : ℝ)) • frame l p),
    Finset.sum_comm (f := fun m l ↦ ((connInt a i m : ℝ) * (curvInt m j k l : ℝ)) • frame l p),
    Finset.sum_comm (f := fun m l ↦ ((connInt a j m : ℝ) * (curvInt i m k l : ℝ)) • frame l p),
    Finset.sum_comm (f := fun m l ↦ ((connInt a k m : ℝ) * (curvInt i j m l : ℝ)) • frame l p)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul,
    ← sub_smul, ← sub_smul, ← sub_smul]
  have hz :
      ((∑ m : Fin 4, (curvInt i j k m : ℝ) * (connInt a m l : ℝ)) -
        (∑ m : Fin 4, (connInt a i m : ℝ) * (curvInt m j k l : ℝ)) -
        (∑ m : Fin 4, (connInt a j m : ℝ) * (curvInt i m k l : ℝ)) -
        (∑ m : Fin 4, (connInt a k m : ℝ) * (curvInt i j m l : ℝ))) = 0 := by
    exact_mod_cast derivCurvInt_eq_zero a i j k l
  rw [hz, zero_smul]

private theorem inner_curvatureTensor_eq (p : ComplexHyp2) (u v : TangentSpace J p) :
    let a := fun i : Fin 4 ↦ inner ℝ u (frame i p)
    let b := fun i : Fin 4 ↦ inner ℝ v (frame i p)
    inner ℝ (lc.curvatureTensor p u v v) u =
      -(((a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
          (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
          (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2) +
        3 * (a 0 * b 1 - a 1 * b 0 + a 2 * b 3 - a 3 * b 2) ^ 2) := by
  intro a b
  conv_lhs =>
    rw [vector_eq_sum_frame p u, vector_eq_sum_frame p v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, curvatureTensor_frame,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, inner_frame, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [show ∀ i j k l : Fin 4, (curvInt i j k l : ℝ) =
      -((kronInt j k * kronInt i l - kronInt i k * kronInt j l +
          jInt j k * jInt i l - jInt i k * jInt j l - 2 * jInt i j * jInt k l : ℤ) : ℝ) from
    fun i j k l ↦ by exact_mod_cast curvInt_eq_kahler i j k l]
  dsimp only [a, b]
  simp only [Fin.sum_univ_four, kronInt, jInt, Fin.isValue, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Int.cast_ofNat]
  ring

/-- **Non-positive sectional curvature of `ComplexHyp2`**: every tangent two-plane of `ℂℍ²` has
sectional curvature `≤ 0` (in fact in `[-4, -1]`). -/
theorem sectionalCurvature_le_zero (p : ComplexHyp2)
    (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ComplexHyp2).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)) p u v ≤ 0 := by
  revert u v huv
  rw [forall_sectionalCurvature_le_iff]
  intro u v
  rw [zero_mul, inner_curvatureTensor_eq]
  nlinarith [sq_nonneg (inner ℝ u (frame 0 p) * inner ℝ v (frame 1 p) -
      inner ℝ u (frame 1 p) * inner ℝ v (frame 0 p)),
    sq_nonneg (inner ℝ u (frame 0 p) * inner ℝ v (frame 2 p) -
      inner ℝ u (frame 2 p) * inner ℝ v (frame 0 p)),
    sq_nonneg (inner ℝ u (frame 0 p) * inner ℝ v (frame 3 p) -
      inner ℝ u (frame 3 p) * inner ℝ v (frame 0 p)),
    sq_nonneg (inner ℝ u (frame 1 p) * inner ℝ v (frame 2 p) -
      inner ℝ u (frame 2 p) * inner ℝ v (frame 1 p)),
    sq_nonneg (inner ℝ u (frame 1 p) * inner ℝ v (frame 3 p) -
      inner ℝ u (frame 3 p) * inner ℝ v (frame 1 p)),
    sq_nonneg (inner ℝ u (frame 2 p) * inner ℝ v (frame 3 p) -
      inner ℝ u (frame 3 p) * inner ℝ v (frame 2 p)),
    sq_nonneg (inner ℝ u (frame 0 p) * inner ℝ v (frame 1 p) -
      inner ℝ u (frame 1 p) * inner ℝ v (frame 0 p) +
      inner ℝ u (frame 2 p) * inner ℝ v (frame 3 p) -
      inner ℝ u (frame 3 p) * inner ℝ v (frame 2 p))]

/-- **Einstein Ricci curvature of `ComplexHyp2`**: `Ric(u, u) = -6 ‖u‖²` for every tangent vector
`u` of `ℂℍ²`. -/
theorem ricciTensor_self_eq (p : ComplexHyp2) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ComplexHyp2).ricciTensor p u u =
      -6 * inner ℝ u u := by
  rw [(leviCivitaConnection J ComplexHyp2).ricciTensor_eq_sum_inner p (frameBasis p)]
  simp only [frameBasis_apply]
  have hterm (i : Fin 4) :
      inner ℝ (frame i p) (lc.curvatureTensor p (frame i p) u u) =
        inner ℝ (lc.curvatureTensor p (frame i p) u u) (frame i p) :=
    real_inner_comm _ _
  simp only [hterm, inner_curvatureTensor_eq, inner_frame]
  have hu : inner ℝ u u = ∑ i : Fin 4, inner ℝ u (frame i p) ^ 2 := by
    have h := (frameBasis p).sum_sq_inner_right u
    simpa [frameBasis_apply, real_inner_comm] using h.symm
  rw [hu]
  simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- **Strictly negative Ricci curvature of `ComplexHyp2`**: `Ric(v, v) < 0` for every nonzero
tangent vector `v` of `ℂℍ²`. -/
theorem ricciTensor_neg (p : ComplexHyp2) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p)
    (hv : v ≠ 0) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ComplexHyp2).ricciTensor p v v < 0 := by
  rw [ricciTensor_self_eq]
  have hpos : 0 < inner ℝ v v := real_inner_self_pos.2 hv
  linarith

end PaperLib.LowDimTopology.ComplexHyp2

end
