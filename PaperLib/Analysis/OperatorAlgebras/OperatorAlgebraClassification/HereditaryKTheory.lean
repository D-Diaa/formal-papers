/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.FullHereditary
public import PaperLib.Analysis.OperatorAlgebraClassification.KTheorySuspension

import PaperLib.Analysis.OperatorAlgebras.OperatorAlgebraClassification.HereditaryPadding

/-!
# Full Hereditary Subalgebra Invariance of Non-Unital $K_0$ and $K_1$

Proves the Brown–Paschke–Katsura theorem that for every norm-closed full hereditary
$C^*$-subalgebra $B \subseteq A$ of a (possibly non-unital) complex $C^*$-algebra $A$ (with zero
separability or $\sigma$-unitality assumptions), the canonical inclusion
$\iota_B : B \hookrightarrow A$ induces group isomorphisms on both `NonUnitalK0` and
`NonUnitalK1`, together with injective-homomorphism and generated-closed-ideal corollaries and
non-degenerate sharpness examples, all proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CStarAlgebra.NonUnitalK0.fullHereditaryEquiv`,
  `PaperLib.CStarAlgebra.NonUnitalK0.closedSpanEquiv`: canonical additive group isomorphisms
  $K_0(B) \simeq_+ K_0(A)$ and $K_0(C) \simeq_+ K_0(\overline{A \psi(C) A})$.
- `PaperLib.CStarAlgebra.NonUnitalK1.fullHereditaryEquiv`,
  `PaperLib.CStarAlgebra.NonUnitalK1.closedSpanEquiv`: canonical additive group isomorphisms
  $K_1(B) \simeq_+ K_1(A)$ and $K_1(C) \simeq_+ K_1(\overline{A \psi(C) A})$.

## Main results

- `PaperLib.CStarAlgebra.NonUnitalK0.map_subtype_bijective_of_isHereditary_isFull`,
  `PaperLib.CStarAlgebra.NonUnitalK0.fullHereditaryEquiv_apply`,
  `PaperLib.CStarAlgebra.NonUnitalK0.map_bijective_of_isHereditary_isFull_range`,
  `PaperLib.CStarAlgebra.NonUnitalK0.map_codRestrictClosedSpan_bijective`,
  `PaperLib.CStarAlgebra.NonUnitalK0.closedSpanEquiv_apply`: full-hereditary $K_0$-invariance,
  evaluation laws, and ideal corestriction bijectivity.
- `PaperLib.CStarAlgebra.SuspCStar.isHereditary_range_map`,
  `PaperLib.CStarAlgebra.SuspCStar.isFull_range_map`,
  `PaperLib.CStarAlgebra.NonUnitalK1.map_subtype_bijective_of_isHereditary_isFull`,
  `PaperLib.CStarAlgebra.NonUnitalK1.fullHereditaryEquiv_apply`,
  `PaperLib.CStarAlgebra.NonUnitalK1.map_bijective_of_isHereditary_isFull_range`,
  `PaperLib.CStarAlgebra.NonUnitalK1.map_codRestrictClosedSpan_bijective`,
  `PaperLib.CStarAlgebra.NonUnitalK1.closedSpanEquiv_apply`: suspension permanence of full
  hereditary embeddings and full-hereditary $K_1$-invariance.

## References

* L. G. Brown, *Stable isomorphism of hereditary subalgebras of C*-algebras*, Pacific J. Math.
  **71** (1977).
* W. L. Paschke, *On the mapping torus of an automorphism*, Proc. Amer. Math. Soc. **88** (1983).
* T. Katsura, *A class of C*-algebras generalizing both graph algebras and homeomorphism
  C*-algebras. I. Fundamental results*, Trans. Amer. Math. Soc. **356** (2004).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., MSRI Publications 5, Cambridge
  University Press (1998), §§5.5, 8.2.
* M. Rørdam, F. Larsen, and N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  London Mathematical Society Student Texts 49, Cambridge University Press (2000), Ch. 6–8.
* [S. Sakai, *C*-algebras and W*-algebras*][sakai1971] (1971), Ergebnisse der Mathematik und ihrer
  Grenzgebiete 60, Chapter 1, MR442701.
* [J. B. Conway, *A Course in Functional Analysis*][conway1990] (1990), Graduate Texts in
  Mathematics 96, Chapter VIII, ISBN 0-387-97245-5, Zbl 0706.46003.
* [E. M. Alfsen and F. W. Shultz, *Geometry of State Spaces of Operator Algebras*][alfsenshultz2003]
  (2003), Birkhäuser, ISBN 0-8176-4319-2, Zbl 1042.46001.
-/

public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder Matrix

namespace PaperLib

namespace CStarAlgebra

/-! ### Section 1: Full-Hereditary Invariance of `NonUnitalK0` -/

namespace NonUnitalK0
section FullHereditaryK0

private lemma exists_unitary_fst_one_conj {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} (P_A : Matrix (Fin N) (Fin N) (Unitization ℂ A)) (C₀ : Matrix (Fin N) (Fin N) ℂ)
    (hP_fst : P_A.map (_root_.CStarAlgebra.unitizationFst A) = C₀)
    {W₀ : Matrix (Fin N) (Fin N) (Unitization ℂ A)} (hW₀1 : W₀ᴴ * W₀ = 1)
    (hW₀2 : W₀ * W₀ᴴ = 1)
    (hW₀_conj : W₀ * P_A * W₀ᴴ = C₀.map (_root_.CStarAlgebra.unitizationInl A)) :
    ∃ W : Matrix (Fin N) (Fin N) (Unitization ℂ A),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ W.map (_root_.CStarAlgebra.unitizationFst A) = 1 ∧
        W * P_A * Wᴴ = C₀.map (_root_.CStarAlgebra.unitizationInl A) := by
  let W₀_c : Matrix (Fin N) (Fin N) ℂ := W₀.map (_root_.CStarAlgebra.unitizationFst A)
  have hW₀c1 : W₀_cᴴ * W₀_c = 1 := by
    rw [← _root_.CStarAlgebra.matrix_map_conjTranspose, ← _root_.CStarAlgebra.matrix_map_mul,
      hW₀1, _root_.CStarAlgebra.matrix_map_one]
  have hW₀c2 : W₀_c * W₀_cᴴ = 1 := by
    rw [← _root_.CStarAlgebra.matrix_map_conjTranspose, ← _root_.CStarAlgebra.matrix_map_mul,
      hW₀2, _root_.CStarAlgebra.matrix_map_one]
  have hC₀_A_fst :
      (C₀.map (_root_.CStarAlgebra.unitizationInl A)).map
        (_root_.CStarAlgebra.unitizationFst A) = C₀ :=
    Matrix.ext fun i j ↦ by simp
  have hW₀c_conj : W₀_cᴴ * C₀ * W₀_c = C₀ := by
    have h1 := congrArg (Matrix.map · (_root_.CStarAlgebra.unitizationFst A)) hW₀_conj
    rw [_root_.CStarAlgebra.matrix_map_mul, _root_.CStarAlgebra.matrix_map_mul,
      _root_.CStarAlgebra.matrix_map_conjTranspose, hP_fst, hC₀_A_fst] at h1
    calc W₀_cᴴ * C₀ * W₀_c
        = W₀_cᴴ * (W₀_c * C₀ * W₀_cᴴ) * W₀_c := by rw [h1]
      _ = (W₀_cᴴ * W₀_c) * C₀ * (W₀_cᴴ * W₀_c) := by simp only [Matrix.mul_assoc]
      _ = C₀ := by rw [hW₀c1, Matrix.one_mul, Matrix.mul_one]
  let W_inl : Matrix (Fin N) (Fin N) (Unitization ℂ A) :=
    W₀_cᴴ.map (_root_.CStarAlgebra.unitizationInl A)
  have hWinl_ct : W_inlᴴ = W₀_c.map (_root_.CStarAlgebra.unitizationInl A) := by
    rw [← _root_.CStarAlgebra.matrix_map_conjTranspose, Matrix.conjTranspose_conjTranspose]
  refine ⟨W_inl * W₀, ?_, ?_, ?_, ?_⟩
  · calc (W_inl * W₀)ᴴ * (W_inl * W₀)
        = W₀ᴴ * (W_inlᴴ * W_inl) * W₀ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W₀ᴴ * 1 * W₀ := by
          rw [hWinl_ct, ← _root_.CStarAlgebra.matrix_map_mul, hW₀c2,
            _root_.CStarAlgebra.matrix_map_one]
      _ = 1 := by rw [Matrix.mul_one, hW₀1]
  · calc (W_inl * W₀) * (W_inl * W₀)ᴴ
        = W_inl * (W₀ * W₀ᴴ) * W_inlᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W_inl * W_inlᴴ := by rw [hW₀2, Matrix.mul_one]
      _ = 1 := by
          rw [hWinl_ct, ← _root_.CStarAlgebra.matrix_map_mul, hW₀c1,
            _root_.CStarAlgebra.matrix_map_one]
  · rw [_root_.CStarAlgebra.matrix_map_mul,
      show W_inl.map (_root_.CStarAlgebra.unitizationFst A) = W₀_cᴴ from
        Matrix.ext fun _ _ ↦ by simp [W_inl],
      hW₀c1]
  · calc (W_inl * W₀) * P_A * (W_inl * W₀)ᴴ
        = W_inl * (W₀ * P_A * W₀ᴴ) * W_inlᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (W₀_cᴴ * C₀ * W₀_c).map (_root_.CStarAlgebra.unitizationInl A) := by
          rw [hW₀_conj, hWinl_ct, ← _root_.CStarAlgebra.matrix_map_mul,
            ← _root_.CStarAlgebra.matrix_map_mul]
      _ = C₀.map (_root_.CStarAlgebra.unitizationInl A) := by rw [hW₀c_conj]

private lemma norm_sub_conj_mul_left_le {A : Type*} [NonUnitalCStarAlgebra A]
    {e c y : A} {δ : ℝ} (he : ‖e‖ ≤ 1)
    (h1 : ‖e * y - y‖ < δ / 3) (h2 : ‖e * y - c * (e * y)‖ < δ / 3) :
    ‖y - (e * c * e) * y‖ ≤ δ := by
  have hid : y - (e * c * e) * y =
      (y - e * y) + e * (y - e * y) + e * (e * y - c * (e * y)) := by
    noncomm_ring
  rw [hid]
  have ha1 := norm_add_le ((y - e * y) + e * (y - e * y)) (e * (e * y - c * (e * y)))
  have ha2 := norm_add_le (y - e * y) (e * (y - e * y))
  have hm1 := (norm_mul_le e (y - e * y)).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  have hm2 := (norm_mul_le e (e * y - c * (e * y))).trans
    (mul_le_of_le_one_left (norm_nonneg _) he)
  have hr : ‖y - e * y‖ = ‖e * y - y‖ := norm_sub_rev _ _
  linarith

private lemma norm_sub_conj_mul_right_le {A : Type*} [NonUnitalCStarAlgebra A]
    {e c y : A} {δ : ℝ} (he : ‖e‖ ≤ 1)
    (h1 : ‖y * e - y‖ < δ / 3) (h2 : ‖y * e - y * e * c‖ < δ / 3) :
    ‖y - y * (e * c * e)‖ ≤ δ := by
  have hid : y - y * (e * c * e) =
      (y - y * e) + (y - y * e) * e + (y * e - y * e * c) * e := by
    noncomm_ring
  rw [hid]
  have ha1 := norm_add_le ((y - y * e) + (y - y * e) * e) ((y * e - y * e * c) * e)
  have ha2 := norm_add_le (y - y * e) ((y - y * e) * e)
  have hm1 := (norm_mul_le (y - y * e) e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have hm2 := (norm_mul_le (y * e - y * e * c) e).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)
  have hr : ‖y - y * e‖ = ‖y * e - y‖ := norm_sub_rev _ _
  linarith

private lemma norm_sub_mul_left_le {A : Type*} [NonUnitalCStarAlgebra A]
    {e c y : A} {δ : ℝ} (hc : ‖c‖ ≤ 1)
    (h1 : ‖e * y - y‖ < δ / 3) (h2 : ‖e * y - c * (e * y)‖ < δ / 3) :
    ‖y - c * y‖ ≤ δ := by
  have hid : y - c * y = (y - e * y) + (e * y - c * (e * y)) + c * (e * y - y) := by
    noncomm_ring
  rw [hid]
  have ha1 := norm_add_le ((y - e * y) + (e * y - c * (e * y))) (c * (e * y - y))
  have ha2 := norm_add_le (y - e * y) (e * y - c * (e * y))
  have hmul := (norm_mul_le c (e * y - y)).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  rw [norm_sub_rev y] at ha2
  linarith

private lemma norm_sub_mul_right_le {A : Type*} [NonUnitalCStarAlgebra A]
    {e c y : A} {δ : ℝ} (hc : ‖c‖ ≤ 1)
    (h1 : ‖y * e - y‖ < δ / 3) (h2 : ‖y * e - y * e * c‖ < δ / 3) :
    ‖y - y * c‖ ≤ δ := by
  have hid : y - y * c = (y - y * e) + (y * e - y * e * c) + (y * e - y) * c := by
    noncomm_ring
  rw [hid]
  have ha1 := norm_add_le ((y - y * e) + (y * e - y * e * c)) ((y * e - y) * c)
  have ha2 := norm_add_le (y - y * e) (y * e - y * e * c)
  have hmul := (norm_mul_le (y * e - y) c).trans (mul_le_of_le_one_right (norm_nonneg _) hc)
  rw [norm_sub_rev y] at ha2
  linarith

private lemma map_subtype_injective_of_isHereditary_isFull {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull) :
    Function.Injective
      (_root_.CStarAlgebra.NonUnitalK0.map (NonUnitalStarSubalgebraClass.subtype B)) := by
  let ιB : B →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype B
  let φ : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap ιB
  refine (injective_iff_map_eq_zero _).mpr fun x hx0 ↦ _root_.CStarAlgebra.NonUnitalK0.ext ?_
  -- Step 1: Represent `x` in standard form and stabilize to a `2 × 2` unitary equivalence in `A`.
  obtain ⟨n₀, r₀, _, P₀, hP₀, hP₀_fst, hx_val⟩ :=
    _root_.CStarAlgebra.NonUnitalK0.exists_standard_rep x
  let S₀_c := _root_.CStarAlgebra.scalarProjComplex n₀ r₀
  have hS₀_c : IsStarProjection S₀_c := _root_.CStarAlgebra.isStarProjection_scalarProjComplex n₀ r₀
  have hS₀_B : IsStarProjection (S₀_c.map (_root_.CStarAlgebra.unitizationInl B)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (_root_.CStarAlgebra.unitizationInl B) hS₀_c
  have hS₀_A : IsStarProjection (S₀_c.map (_root_.CStarAlgebra.unitizationInl A)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (_root_.CStarAlgebra.unitizationInl A) hS₀_c
  have hS₀_map :
      (S₀_c.map (_root_.CStarAlgebra.unitizationInl B)).map φ =
        S₀_c.map (_root_.CStarAlgebra.unitizationInl A) :=
    Matrix.ext fun i j ↦ by simp [φ, Unitization.algebraMap_eq_inl]
  have hk0_eq_A :
      StarProjection.k0OfProj (P₀.map φ)
          (StarProjection.MatrixProjection.isStarProjection_map_matrix φ hP₀) =
        StarProjection.k0OfProj
          (S₀_c.map (_root_.CStarAlgebra.unitizationInl A)) hS₀_A := by
    have hmap0 : StarProjection.OrderedK0.map φ x.val = 0 := by
      simpa only [_root_.CStarAlgebra.NonUnitalK0.val_map,
        _root_.CStarAlgebra.NonUnitalK0.val_zero] using
        congrArg _root_.CStarAlgebra.NonUnitalK0.val hx0
    rw [hx_val, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj, sub_eq_zero] at hmap0
    refine hmap0.trans (StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_)
    rw [hS₀_map]
    exact StarProjection.murrayVonNeumannEquiv_refl hS₀_A
  obtain ⟨k₁, hmvN₁⟩ := _root_.CStarAlgebra.orderedK0_eq_implies_padOne_mvN
    (StarProjection.MatrixProjection.isStarProjection_map_matrix φ hP₀)
    hS₀_A hk0_eq_A
  let n₁ := n₀ + k₁
  let N := n₁ + n₁
  let C₀ : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.finBlockDiag (Matrix.finBlockDiag S₀_c (1 : Matrix (Fin k₁) (Fin k₁) ℂ))
      (0 : Matrix (Fin n₁) (Fin n₁) ℂ)
  have h1c : IsStarProjection (1 : Matrix (Fin k₁) (Fin k₁) ℂ) := .one _
  have h1B : IsStarProjection (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ B)) := .one _
  have h1A : IsStarProjection (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ A)) := .one _
  have hC₀ : IsStarProjection C₀ :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS₀_c h1c)
      (.zero _)
  let P_B : Matrix (Fin N) (Fin N) (Unitization ℂ B) :=
    Matrix.finBlockDiag
      (Matrix.finBlockDiag P₀ (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ B)))
      (0 : Matrix (Fin n₁) (Fin n₁) (Unitization ℂ B))
  have hP₁_B : IsStarProjection
      (Matrix.finBlockDiag P₀ (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ B))) :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP₀ h1B
  have hP_B : IsStarProjection P_B :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP₁_B (.zero _)
  have hC₀_B : IsStarProjection (C₀.map (_root_.CStarAlgebra.unitizationInl B)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (_root_.CStarAlgebra.unitizationInl B) hC₀
  have hC₀_A : IsStarProjection (C₀.map (_root_.CStarAlgebra.unitizationInl A)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (_root_.CStarAlgebra.unitizationInl A) hC₀
  have hC₀_B_eq :
      C₀.map (_root_.CStarAlgebra.unitizationInl B) =
        Matrix.finBlockDiag
          (Matrix.finBlockDiag (S₀_c.map (_root_.CStarAlgebra.unitizationInl B))
            (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ B)))
          (0 : Matrix (Fin n₁) (Fin n₁) (Unitization ℂ B)) := by
    dsimp [C₀]
    rw [_root_.CStarAlgebra.finBlockDiag_map _ _ _ (map_zero _),
      _root_.CStarAlgebra.finBlockDiag_map _ _ _ (map_zero _),
      _root_.CStarAlgebra.matrix_map_one, Matrix.map_zero _ (map_zero _)]
  have hC₀_A_eq :
      C₀.map (_root_.CStarAlgebra.unitizationInl A) =
        Matrix.finBlockDiag
          (Matrix.finBlockDiag (S₀_c.map (_root_.CStarAlgebra.unitizationInl A))
            (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ A)))
          (0 : Matrix (Fin n₁) (Fin n₁) (Unitization ℂ A)) := by
    dsimp [C₀]
    rw [_root_.CStarAlgebra.finBlockDiag_map _ _ _ (map_zero _),
      _root_.CStarAlgebra.finBlockDiag_map _ _ _ (map_zero _),
      _root_.CStarAlgebra.matrix_map_one, Matrix.map_zero _ (map_zero _)]
  have hx_PB :
      x.val =
        StarProjection.k0OfProj P_B hP_B -
          StarProjection.k0OfProj
            (C₀.map (_root_.CStarAlgebra.unitizationInl B)) hC₀_B := by
    have hk_PB :
        StarProjection.k0OfProj P_B hP_B =
          StarProjection.k0OfProj P₀ hP₀ +
            StarProjection.k0OfProj
              (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ B)) h1B :=
      (_root_.CStarAlgebra.k0OfProj_finBlockDiag_zero _ hP₁_B).trans
        (_root_.CStarAlgebra.k0OfProj_finBlockDiag_one P₀ hP₀)
    have hC₁_B : IsStarProjection
        (Matrix.finBlockDiag (S₀_c.map (_root_.CStarAlgebra.unitizationInl B))
          (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ B))) :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS₀_B h1B
    have hk_CB :
        StarProjection.k0OfProj
            (C₀.map (_root_.CStarAlgebra.unitizationInl B)) hC₀_B =
          StarProjection.k0OfProj
              (S₀_c.map (_root_.CStarAlgebra.unitizationInl B)) hS₀_B +
            StarProjection.k0OfProj
              (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ B)) h1B := by
      refine (StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_).trans
        ((_root_.CStarAlgebra.k0OfProj_finBlockDiag_zero _ hC₁_B).trans
          (_root_.CStarAlgebra.k0OfProj_finBlockDiag_one _ hS₀_B))
      rw [hC₀_B_eq]
      exact StarProjection.murrayVonNeumannEquiv_refl
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          hC₁_B (.zero _))
    rw [hx_val, hk_PB, hk_CB]
    abel
  by_cases hN0 : N = 0
  · rw [_root_.CStarAlgebra.NonUnitalK0.val_zero, hx_PB, sub_eq_zero]
    refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
    have heq : P_B = C₀.map (_root_.CStarAlgebra.unitizationInl B) :=
      Matrix.ext fun i ↦ Fin.elim0 (hN0 ▸ i)
    rw [heq]
    exact StarProjection.murrayVonNeumannEquiv_refl hC₀_B
  -- Step 2: Normalize the conjugating unitary `W` to have scalar part `1_N` and decompose
  -- `P_B` and `W` into scalar and non-scalar parts.
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hPB_fst : P_B.map (_root_.CStarAlgebra.unitizationFst B) = C₀ := by
    dsimp [P_B, C₀]
    rw [_root_.CStarAlgebra.finBlockDiag_map _ _ _ (map_zero _),
      _root_.CStarAlgebra.finBlockDiag_map _ _ _ (map_zero _),
      hP₀_fst, _root_.CStarAlgebra.matrix_map_one, Matrix.map_zero _ (map_zero _)]
  have hPB_map_eq :
      P_B.map φ =
        Matrix.finBlockDiag
          (Matrix.finBlockDiag (P₀.map φ) (1 : Matrix (Fin k₁) (Fin k₁) (Unitization ℂ A)))
          (0 : Matrix (Fin n₁) (Fin n₁) (Unitization ℂ A)) := by
    dsimp [P_B]
    rw [_root_.CStarAlgebra.finBlockDiag_map _ _ _ (map_zero _),
      _root_.CStarAlgebra.finBlockDiag_map _ _ _ (map_zero _),
      _root_.CStarAlgebra.matrix_map_one, Matrix.map_zero _ (map_zero _)]
  obtain ⟨W₀, hW₀1, hW₀2, hW₀_conj⟩ := _root_.CStarAlgebra.mvN_to_twoByTwo_unitary
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_map_matrix φ hP₀) h1A)
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS₀_A h1A)
    hmvN₁
  rw [← hPB_map_eq, ← hC₀_A_eq] at hW₀_conj
  have hPB_A_fst : (P_B.map φ).map (_root_.CStarAlgebra.unitizationFst A) = C₀ := by
    rw [← hPB_fst]
    exact Matrix.ext fun i j ↦ _root_.CStarAlgebra.unitization_starMap_fst ιB (P_B i j)
  obtain ⟨W, hW1, hW2, hW_fst, hW_conj⟩ :=
    exists_unitary_fst_one_conj (P_B.map φ) C₀ hPB_A_fst hW₀1 hW₀2 hW₀_conj
  let Y_B : Matrix (Fin N) (Fin N) B := Matrix.of fun i j ↦ (P_B i j).snd
  let Y_A : Matrix (Fin N) (Fin N) A := Y_B.map ιB
  let Z : Matrix (Fin N) (Fin N) A := Matrix.of fun i j ↦ (W i j).snd
  have hPB_decomp :
      P_B =
        C₀.map (_root_.CStarAlgebra.unitizationInl B) +
          Y_B.map (Unitization.inrNonUnitalStarAlgHom ℂ B) :=
    Matrix.ext fun i j ↦ by
      have hfst : (P_B i j).fst = C₀ i j := congrFun (congrFun hPB_fst i) j
      simpa [Y_B, hfst] using (Unitization.inl_fst_add_inr_snd_eq (P_B i j)).symm
  have hW_decomp : W = 1 + Z.map (Unitization.inrNonUnitalStarAlgHom ℂ A) :=
    Matrix.ext fun i j ↦ by
      have hfst : (W i j).fst = (1 : Matrix (Fin N) (Fin N) ℂ) i j :=
        congrFun (congrFun hW_fst i) j
      have h1 :
          Unitization.inl ((1 : Matrix (Fin N) (Fin N) ℂ) i j) =
            (1 : Matrix (Fin N) (Fin N) (Unitization ℂ A)) i j := by
        simp only [Matrix.one_apply, ← Unitization.algebraMap_eq_inl]
        split_ifs <;> simp
      simpa [Z, hfst, h1] using (Unitization.inl_fst_add_inr_snd_eq (W i j)).symm
  -- Step 3: Choose an approximate unit element `e₀ ∈ B` and apply Katsura's right-ideal
  -- factorization in `A` to `e₀`, `Y_A`, and `Z`.
  let SY : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖Y_B i j‖
  let SZ : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖Z i j‖
  have hSY0 : 0 ≤ SY := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSZ0 : 0 ≤ SZ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let L : ℝ := 1 + SY + SZ
  have hYB_le : SY ≤ L := by dsimp [L]; linarith
  have hYA_le : (∑ i : Fin N, ∑ j : Fin N, ‖Y_A i j‖) ≤ L := by
    have heq : (∑ i : Fin N, ∑ j : Fin N, ‖Y_A i j‖) = SY :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl
    rw [heq]
    exact hYB_le
  have hZ_le : SZ ≤ L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let δ : ℝ := 1 / (810000 * (N : ℝ) ^ 2 * L)
  have hδpos : 0 < δ := div_pos zero_lt_one (by positivity)
  have hN2δ : (N : ℝ) ^ 2 * δ ≤ 1 / 810000 := by
    have hmul : 810000 * (N : ℝ) ^ 2 ≤ 810000 * (N : ℝ) ^ 2 * L :=
      le_mul_of_one_le_right (by positivity) hL1
    dsimp [δ]
    rw [mul_one_div]
    exact (div_le_div_of_nonneg_left (sq_nonneg (N : ℝ)) (by positivity) hmul).trans_eq
      (by field_simp [hNpos.ne'])
  have h3N_sqrt : 3 * (N : ℝ) * Real.sqrt (L * δ) = 1 / 300 := by
    have hLδ : L * δ = (1 / (900 * (N : ℝ))) ^ 2 := by
      dsimp [δ]
      field_simp [hNpos.ne', hLpos.ne']
      norm_num
    rw [hLδ, Real.sqrt_sq (by positivity)]
    field_simp [hNpos.ne']
    norm_num
  have hlB := _root_.CStarAlgebra.increasingApproximateUnit B
  have : NeBot (_root_.CStarAlgebra.approximateUnit B) := hlB.neBot
  have hevB :
      ∀ᶠ e₀ : B in _root_.CStarAlgebra.approximateUnit B,
        0 ≤ e₀ ∧ ‖e₀‖ ≤ 1 ∧
          ∀ i j : Fin N,
            ‖Y_B i j * e₀ - Y_B i j‖ < δ / 3 ∧ ‖e₀ * Y_B i j - Y_B i j‖ < δ / 3 := by
    refine hlB.eventually_nonneg.and (hlB.eventually_norm.and (eventually_all.mpr fun i ↦
      eventually_all.mpr fun j ↦ ?_))
    exact ((tendsto_iff_norm_sub_tendsto_zero.mp (hlB.tendsto_mul_left (Y_B i j))).eventually
      (gt_mem_nhds (by positivity))).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hlB.tendsto_mul_right (Y_B i j))).eventually
        (gt_mem_nhds (by positivity)))
  obtain ⟨e₀, he₀_pos, he₀_norm, he₀_Y⟩ := hevB.exists
  have he₀_sa : star (e₀ : A) = (e₀ : A) := by
    simpa only [StarMemClass.coe_star] using congrArg Subtype.val he₀_pos.isSelfAdjoint.star_eq
  have he₀_norm_A : ‖(e₀ : A)‖ ≤ 1 := he₀_norm
  let fam : Fin 3 × Fin N × Fin N → A
    | (0, i, j) => (e₀ : A) * Y_A i j
    | (1, i, j) => Y_A i j * (e₀ : A)
    | (_, i, j) => Z i j
  obtain ⟨m, _, w, hw_mem, hw_norm, hw_left, hw_right⟩ :=
    _root_.CStarAlgebra.exists_rightIdeal_sum_approx hB hfull fam (by positivity : 0 < δ / 3)
  let b : Fin m → B := fun k ↦
    ⟨w k * (e₀ : A),
      _root_.CStarAlgebra.mul_mem_of_mem_associatedRightIdeal_of_mem hB (hw_mem k) e₀.2⟩
  let c_A : A := ∑ k : Fin m, star (w k) * w k
  let c_B : B := ∑ k : Fin m, star (b k) * b k
  have hcB_val : (c_B : A) = (e₀ : A) * c_A * (e₀ : A) := by
    have h := map_sum (NonUnitalStarSubalgebraClass.subtype B)
      (fun k : Fin m ↦ star (b k) * b k) Finset.univ
    dsimp [c_B] at h ⊢
    rw [h]
    simp only [b, star_mul, he₀_sa, c_A, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hcB_norm : ‖c_B‖ ≤ 1 := by
    change ‖(c_B : A)‖ ≤ 1
    rw [hcB_val]
    exact (norm_mul_le ((e₀ : A) * c_A) (e₀ : A)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) he₀_norm_A).trans
        ((norm_mul_le (e₀ : A) c_A).trans
          ((mul_le_of_le_one_left (norm_nonneg _) he₀_norm_A).trans hw_norm.le)))
  -- Step 4: Verify all `1 / 300` block-column sandwich estimates and cancel `P_B` against `C₀`.
  have he₀_entry :
      ∀ i j : Fin N, ‖(e₀ : A) * (Y_B i j : A) * (e₀ : A) - (Y_B i j : A)‖ ≤ δ := by
    intro i j
    have heq :
        (e₀ : A) * (Y_B i j : A) * (e₀ : A) - (Y_B i j : A) =
          (e₀ : A) * (Y_A i j * (e₀ : A) - Y_A i j) + ((e₀ : A) * Y_A i j - Y_A i j) := by
      dsimp [Y_A, ιB]
      noncomm_ring
    rw [heq]
    have h1 : ‖Y_A i j * (e₀ : A) - Y_A i j‖ < δ / 3 := (he₀_Y i j).1
    have h2 : ‖(e₀ : A) * Y_A i j - Y_A i j‖ < δ / 3 := (he₀_Y i j).2
    have hadd := norm_add_le ((e₀ : A) * (Y_A i j * (e₀ : A) - Y_A i j))
      ((e₀ : A) * Y_A i j - Y_A i j)
    have hmul := (norm_mul_le (e₀ : A) (Y_A i j * (e₀ : A) - Y_A i j)).trans
      (mul_le_of_le_one_left (norm_nonneg _) he₀_norm_A)
    linarith
  have he₀_diff :
      (∑ i : Fin N, ∑ j : Fin N,
        ‖(e₀ : A) * (Y_B i j : A) * (e₀ : A) - (Y_B i j : A)‖) ≤ 1 / 300 := by
    calc (∑ i : Fin N, ∑ j : Fin N, ‖(e₀ : A) * (Y_B i j : A) * (e₀ : A) - (Y_B i j : A)‖)
        ≤ ∑ _ : Fin N, ∑ _ : Fin N, δ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ he₀_entry i j
      _ = (N : ℝ) ^ 2 * δ := by simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
      _ ≤ 1 / 300 := hN2δ.trans (by norm_num)
  have hYB_left : ∀ i j : Fin N, ‖Y_B i j - c_B * Y_B i j‖ ≤ δ := fun i j ↦ by
    change ‖Y_A i j - (c_B : A) * Y_A i j‖ ≤ δ
    rw [hcB_val]
    exact norm_sub_conj_mul_left_le he₀_norm_A (he₀_Y i j).2 (hw_left (0, i, j))
  have hYB_right : ∀ i j : Fin N, ‖Y_B i j - Y_B i j * c_B‖ ≤ δ := fun i j ↦ by
    change ‖Y_A i j - Y_A i j * (c_B : A)‖ ≤ δ
    rw [hcB_val]
    exact norm_sub_conj_mul_right_le he₀_norm_A (he₀_Y i j).1 (hw_right (1, i, j))
  have hYA_left : ∀ i j : Fin N, ‖Y_A i j - c_A * Y_A i j‖ ≤ δ := fun i j ↦
    norm_sub_mul_left_le hw_norm.le (he₀_Y i j).2 (hw_left (0, i, j))
  have hYA_right : ∀ i j : Fin N, ‖Y_A i j - Y_A i j * c_A‖ ≤ δ := fun i j ↦
    norm_sub_mul_right_le hw_norm.le (he₀_Y i j).1 (hw_right (1, i, j))
  have hbnd_YB := _root_.CStarAlgebra.norm_rightIdealColMat_conj_sub_le b hcB_norm Y_B hLpos.le
    hδpos.le hYB_le hYB_left hYB_right
  have hbnd_YA := _root_.CStarAlgebra.norm_rightIdealColMat_conj_sub_le w hw_norm.le Y_A hLpos.le
    hδpos.le hYA_le hYA_left hYA_right
  have hbnd_Z := _root_.CStarAlgebra.norm_rightIdealColMat_conj_sub_le w hw_norm.le Z hLpos.le
    hδpos.le hZ_le
    (fun i j ↦ (hw_left (2, i, j)).le.trans (by linarith))
    (fun i j ↦ (hw_right (2, i, j)).le.trans (by linarith))
  have hk0_lift := _root_.CStarAlgebra.NonUnitalK0.k0OfProj_eq_of_rightIdeal_sandwich
    hB hC₀ hP_B hPB_decomp hW_decomp hW1 hW2 hW_conj he₀_sa he₀_diff w hw_mem
    ⟨hbnd_YB.1, hbnd_YB.2.1, hbnd_YB.2.2.trans_eq h3N_sqrt⟩
    ⟨hbnd_YA.1, hbnd_YA.2.1, hbnd_YA.2.2.trans_eq h3N_sqrt⟩
    (hbnd_Z.2.2.trans_eq h3N_sqrt)
  rw [_root_.CStarAlgebra.NonUnitalK0.val_zero, hx_PB, hk0_lift, sub_self]

/-- **Brown–Paschke–Katsura full-hereditary $K_0$-invariance**: for every norm-closed full
hereditary $C^*$-subalgebra $B \subseteq A$ of a complex $C^*$-algebra $A$ (with zero separability
or $\sigma$-unitality assumptions), the inclusion $\iota_B : B \hookrightarrow A$ induces a
bijection on `NonUnitalK0`. -/
theorem map_subtype_bijective_of_isHereditary_isFull {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull) :
    Function.Bijective
      (_root_.CStarAlgebra.NonUnitalK0.map (NonUnitalStarSubalgebraClass.subtype B)) :=
  ⟨map_subtype_injective_of_isHereditary_isFull hB hfull,
   _root_.CStarAlgebra.NonUnitalK0.map_subtype_surjective_of_isHereditary_isFull hB hfull⟩

/-- Canonical additive group isomorphism $K_0(B) \simeq_+ K_0(A)$ induced by the inclusion of a
norm-closed full hereditary $C^*$-subalgebra $B \subseteq A$. -/
def fullHereditaryEquiv {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull) :
    _root_.CStarAlgebra.NonUnitalK0 B ≃+ _root_.CStarAlgebra.NonUnitalK0 A :=
  AddEquiv.ofBijective
    (_root_.CStarAlgebra.NonUnitalK0.map (NonUnitalStarSubalgebraClass.subtype B))
    (map_subtype_bijective_of_isHereditary_isFull hB hfull)

/-- Evaluation of `PaperLib.CStarAlgebra.NonUnitalK0.fullHereditaryEquiv` agrees with
`NonUnitalK0.map` along the canonical inclusion. -/
@[simp, grind =] lemma fullHereditaryEquiv_apply {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull) (x : _root_.CStarAlgebra.NonUnitalK0 B) :
    fullHereditaryEquiv hB hfull x =
      _root_.CStarAlgebra.NonUnitalK0.map (NonUnitalStarSubalgebraClass.subtype B) x := by
  unfold fullHereditaryEquiv
  rfl

/-- If $\varphi : C \to⋆ₙₐ[\mathbb{C}] A$ is an injective $*$-homomorphism whose image is a full
hereditary $C^*$-subalgebra of $A$, then `NonUnitalK0.map φ` is bijective. -/
theorem map_bijective_of_isHereditary_isFull_range {C A : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ : C →⋆ₙₐ[ℂ] A} (hφ : Function.Injective φ)
    (hher : φ.range.IsHereditary) (hfull : φ.range.IsFull) :
    Function.Bijective (_root_.CStarAlgebra.NonUnitalK0.map φ) := by
  have : IsClosed (φ.range : Set A) := hher.isClosed
  let e : C ≃⋆ₐ[ℂ] φ.range := StarAlgEquiv.ofBijective
    (φ.codRestrict φ.range fun c ↦ ⟨c, rfl⟩)
    ⟨fun _ _ h ↦ hφ (congrArg Subtype.val h), fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
  have hfac :
      φ =
        (NonUnitalStarSubalgebraClass.subtype φ.range).comp
          (_root_.CStarAlgebra.starAlgEquivToNonUnital e) :=
    NonUnitalStarAlgHom.ext fun _ ↦ rfl
  rw [hfac, _root_.CStarAlgebra.NonUnitalK0.map_comp, AddMonoidHom.coe_comp]
  exact (map_subtype_bijective_of_isHereditary_isFull hher hfull).comp
    (_root_.CStarAlgebra.NonUnitalK0.congr e).bijective

/-- If $\psi : C \to⋆ₙₐ[\mathbb{C}] A$ is injective and `ψ.range` is hereditary in $A$, then its
corestriction `ψ.codRestrictClosedSpan` onto `TwoSidedIdeal.closedSpan (ψ.range : Set A)` induces a
bijection on `NonUnitalK0`. -/
theorem map_codRestrictClosedSpan_bijective {C A : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {ψ : C →⋆ₙₐ[ℂ] A} (hψ : Function.Injective ψ)
    (hher : ψ.range.IsHereditary) :
    Function.Bijective (_root_.CStarAlgebra.NonUnitalK0.map ψ.codRestrictClosedSpan) :=
  map_bijective_of_isHereditary_isFull_range (ψ.injective_codRestrictClosedSpan_iff.mpr hψ)
    (ψ.isHereditary_range_codRestrictClosedSpan hher) ψ.isFull_range_codRestrictClosedSpan

/-- Canonical additive group isomorphism $K_0(C) \simeq_+ K_0(\overline{A \psi(C) A})$ induced by an
injective $*$-homomorphism $\psi : C \to⋆ₙₐ[\mathbb{C}] A$ with hereditary range. -/
def closedSpanEquiv {C A : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {ψ : C →⋆ₙₐ[ℂ] A} (hψ : Function.Injective ψ)
    (hher : ψ.range.IsHereditary) :
    _root_.CStarAlgebra.NonUnitalK0 C ≃+
      _root_.CStarAlgebra.NonUnitalK0 (TwoSidedIdeal.closedSpan (ψ.range : Set A)) :=
  AddEquiv.ofBijective (_root_.CStarAlgebra.NonUnitalK0.map ψ.codRestrictClosedSpan)
    (map_codRestrictClosedSpan_bijective hψ hher)

/-- Evaluation of `PaperLib.CStarAlgebra.NonUnitalK0.closedSpanEquiv` agrees with
`NonUnitalK0.map` along `ψ.codRestrictClosedSpan`. -/
@[simp, grind =] lemma closedSpanEquiv_apply {C A : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {ψ : C →⋆ₙₐ[ℂ] A} (hψ : Function.Injective ψ)
    (hher : ψ.range.IsHereditary) (x : _root_.CStarAlgebra.NonUnitalK0 C) :
    closedSpanEquiv hψ hher x =
      _root_.CStarAlgebra.NonUnitalK0.map ψ.codRestrictClosedSpan x := by
  unfold closedSpanEquiv
  rfl

end FullHereditaryK0
end NonUnitalK0

/-! ### Section 2: Suspension Permanence and Full-Hereditary Invariance of `NonUnitalK1` -/

section SuspensionFullHereditary

private lemma suspCStar_isClosed_range_map {A : Type*}
    [NonUnitalCStarAlgebra A] {B : NonUnitalStarSubalgebra ℂ A}
    [IsClosed (B : Set A)] :
    IsClosed ((_root_.CStarAlgebra.SuspCStar.map
      (NonUnitalStarSubalgebraClass.subtype B)).range : Set (_root_.CStarAlgebra.SuspCStar A)) := by
  let ιB := NonUnitalStarSubalgebraClass.subtype B
  have hrange :
      ((_root_.CStarAlgebra.SuspCStar.map ιB).range : Set (_root_.CStarAlgebra.SuspCStar A)) =
        {f : _root_.CStarAlgebra.SuspCStar A | ∀ t : unitInterval, f.1 t ∈ B} := by
    refine Set.ext fun f ↦ ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨g, rfl⟩ t
      exact (g.1 t).2
    · refine ⟨⟨⟨fun t ↦ ⟨f.1 t, hf t⟩, continuous_induced_rng.mpr f.1.continuous⟩,
        ⟨Subtype.ext f.2.1, Subtype.ext f.2.2⟩⟩, Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)⟩
  rw [hrange]
  have hset :
      {f : _root_.CStarAlgebra.SuspCStar A | ∀ t : unitInterval, f.1 t ∈ B} =
        ⋂ t : unitInterval, (fun f : _root_.CStarAlgebra.SuspCStar A ↦ f.1 t) ⁻¹' (B : Set A) := by
    ext f
    simp
  rw [hset]
  have heval : ∀ t : unitInterval, Continuous fun f : _root_.CStarAlgebra.SuspCStar A ↦ f.1 t :=
    fun t ↦ LipschitzWith.continuous (K := 1) fun f g ↦ by
      simpa [edist_dist, Subtype.dist_eq] using ENNReal.ofReal_le_ofReal
        (ContinuousMap.dist_apply_le_dist (f := f.1) (g := g.1) t)
  exact isClosed_iInter fun t ↦ (inferInstance : IsClosed (B : Set A)).preimage (heval t)

/-- If $B \subseteq A$ is a norm-closed hereditary $C^*$-subalgebra, then the range of
`SuspCStar.map ι_B` in $SA$ is hereditary (with respect to the spectral order on $SA$). -/
theorem SuspCStar.isHereditary_range_map {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)] (hB : B.IsHereditary) :
    let _ : PartialOrder (_root_.CStarAlgebra.SuspCStar A) :=
      _root_.CStarAlgebra.spectralOrder (_root_.CStarAlgebra.SuspCStar A)
    let _ : StarOrderedRing (_root_.CStarAlgebra.SuspCStar A) :=
      _root_.CStarAlgebra.spectralOrderedRing (_root_.CStarAlgebra.SuspCStar A)
    (_root_.CStarAlgebra.SuspCStar.map
      (NonUnitalStarSubalgebraClass.subtype B)).range.IsHereditary := by
  let _ : PartialOrder (_root_.CStarAlgebra.SuspCStar A) :=
    _root_.CStarAlgebra.spectralOrder (_root_.CStarAlgebra.SuspCStar A)
  let _ : StarOrderedRing (_root_.CStarAlgebra.SuspCStar A) :=
    _root_.CStarAlgebra.spectralOrderedRing (_root_.CStarAlgebra.SuspCStar A)
  let ιB := NonUnitalStarSubalgebraClass.subtype B
  have hclosed :
      IsClosed ((_root_.CStarAlgebra.SuspCStar.map ιB).range :
        Set (_root_.CStarAlgebra.SuspCStar A)) :=
    suspCStar_isClosed_range_map
  refine (NonUnitalStarSubalgebra.isHereditary_iff_sandwich hclosed).mpr ?_
  rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩ f
  have hf_mem :
      ∀ t : unitInterval,
        (_root_.CStarAlgebra.SuspCStar.map ιB g₁ * f *
          _root_.CStarAlgebra.SuspCStar.map ιB g₂).1 t ∈ B :=
    fun t ↦ hB.mul_mem_sandwich (g₁.1 t).2 (g₂.1 t).2 (f.1 t)
  exact ⟨⟨⟨fun t ↦ ⟨(_root_.CStarAlgebra.SuspCStar.map ιB g₁ * f *
        _root_.CStarAlgebra.SuspCStar.map ιB g₂).1 t, hf_mem t⟩,
      continuous_induced_rng.mpr (_root_.CStarAlgebra.SuspCStar.map ιB g₁ * f *
        _root_.CStarAlgebra.SuspCStar.map ιB g₂).1.continuous⟩,
      ⟨Subtype.ext (_root_.CStarAlgebra.SuspCStar.map ιB g₁ * f *
          _root_.CStarAlgebra.SuspCStar.map ιB g₂).2.1,
       Subtype.ext (_root_.CStarAlgebra.SuspCStar.map ιB g₁ * f *
          _root_.CStarAlgebra.SuspCStar.map ιB g₂).2.2⟩⟩,
    Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)⟩

private def suspTent {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} (hNpos : 0 < N) (k : Fin (N + 1)) (hk0 : 0 < k.1) (hkN : k.1 < N) (a : A) :
    _root_.CStarAlgebra.SuspCStar A :=
  ⟨⟨fun t ↦ ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • a,
    (Complex.continuous_ofReal.comp (_root_.CStarAlgebra.continuous_tentFun N k)).smul
      continuous_const⟩,
    ⟨by simp [_root_.CStarAlgebra.tentFun_zero_of_pos hNpos k hk0],
     by simp [_root_.CStarAlgebra.tentFun_one_of_lt hNpos k hkN]⟩⟩

private lemma suspTent_zero {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} (hNpos : 0 < N) (k : Fin (N + 1)) (hk0 : 0 < k.1) (hkN : k.1 < N) :
    suspTent hNpos k hk0 hkN (0 : A) = 0 :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ smul_zero _)

private lemma suspTent_add {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} (hNpos : 0 < N) (k : Fin (N + 1)) (hk0 : 0 < k.1) (hkN : k.1 < N) (u v : A) :
    suspTent hNpos k hk0 hkN (u + v) =
      suspTent hNpos k hk0 hkN u + suspTent hNpos k hk0 hkN v :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ smul_add _ u v)

private lemma suspTent_smul {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} (hNpos : 0 < N) (k : Fin (N + 1)) (hk0 : 0 < k.1) (hkN : k.1 < N)
    (c : ℂ) (u : A) :
    suspTent hNpos k hk0 hkN (c • u) = c • suspTent hNpos k hk0 hkN u :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ smul_comm _ c u)

private lemma continuous_suspTent {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} (hNpos : 0 < N) (k : Fin (N + 1)) (hk0 : 0 < k.1) (hkN : k.1 < N) :
    Continuous (suspTent hNpos k hk0 hkN : A → _root_.CStarAlgebra.SuspCStar A) := by
  rw [Metric.continuous_iff]
  intro z₀ η hη
  refine ⟨η, hη, fun z hz ↦ ?_⟩
  change dist (suspTent hNpos k hk0 hkN z).1 (suspTent hNpos k hk0 hkN z₀).1 < η
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ dist_nonneg).mpr fun t ↦ ?_) hz
  change ‖((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • z -
    ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • z₀‖ ≤ dist z z₀
  rw [← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (_root_.CStarAlgebra.tentFun_nonneg N k t), ← dist_eq_norm]
  have hle1 : _root_.CStarAlgebra.tentFun N k t ≤ 1 := by
    calc _root_.CStarAlgebra.tentFun N k t
        ≤ ∑ j : Fin (N + 1), _root_.CStarAlgebra.tentFun N j t :=
          Finset.single_le_sum (fun j _ ↦ _root_.CStarAlgebra.tentFun_nonneg N j t)
            (Finset.mem_univ k)
      _ = 1 := _root_.CStarAlgebra.sum_tentFun hNpos t
  exact mul_le_of_le_one_left dist_nonneg hle1

private lemma suspTent_mem_closedSpan {A : Type*} [NonUnitalCStarAlgebra A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)] (hfull : B.IsFull)
    {N : ℕ} (hNpos : 0 < N) (k : Fin (N + 1)) (hk0 : 0 < k.1) (hkN : k.1 < N) (a : A) :
    suspTent hNpos k hk0 hkN a ∈
      (TwoSidedIdeal.closedSpan
        ((_root_.CStarAlgebra.SuspCStar.map
          (NonUnitalStarSubalgebraClass.subtype B)).range :
          Set (_root_.CStarAlgebra.SuspCStar A)) :
        Set (_root_.CStarAlgebra.SuspCStar A)) := by
  let ιB := NonUnitalStarSubalgebraClass.subtype B
  let I : TwoSidedIdeal (_root_.CStarAlgebra.SuspCStar A) :=
    TwoSidedIdeal.closedSpan ((_root_.CStarAlgebra.SuspCStar.map ιB).range :
      Set (_root_.CStarAlgebra.SuspCStar A))
  let M : Submodule ℂ A :=
    Submodule.span ℂ {z : A | ∃ x : A, ∃ b ∈ (B : Set A), ∃ y : A, x * b * y = z}
  have ha_cl : a ∈ closure (M : Set A) := by
    have hcoe := TwoSidedIdeal.coe_closedSpan_eq_closure_span_mul (B : Set A)
    have htop : a ∈ (TwoSidedIdeal.closedSpan (B : Set A) : Set A) := by
      rw [NonUnitalStarSubalgebra.isFull_iff.mp hfull]
      trivial
    rwa [hcoe] at htop
  have hterm_mem :
      ∀ z ∈ M, suspTent hNpos k hk0 hkN z ∈ (I : Set (_root_.CStarAlgebra.SuspCStar A)) :=
    fun z hz ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, b, hb, y, rfl⟩
        let φthird : unitInterval → ℝ := fun t ↦ (_root_.CStarAlgebra.tentFun N k t) ^ (1 / 3 : ℝ)
        have hφ_cont : Continuous φthird :=
          (_root_.CStarAlgebra.continuous_tentFun N k).rpow_const (fun _ ↦ Or.inr (by positivity))
        have hφ0 : φthird 0 = 0 := by
          simp only [φthird, _root_.CStarAlgebra.tentFun_zero_of_pos hNpos k hk0]
          exact Real.zero_rpow (by norm_num)
        have hφ1 : φthird 1 = 0 := by
          simp only [φthird, _root_.CStarAlgebra.tentFun_one_of_lt hNpos k hkN]
          exact Real.zero_rpow (by norm_num)
        have hφ_cube : ∀ t : unitInterval,
            φthird t * φthird t * φthird t = _root_.CStarAlgebra.tentFun N k t := fun t ↦ by
          have hnn := _root_.CStarAlgebra.tentFun_nonneg N k t
          calc φthird t * φthird t * φthird t
              = (_root_.CStarAlgebra.tentFun N k t) ^ (1 / 3 : ℝ) *
                  (_root_.CStarAlgebra.tentFun N k t) ^ (1 / 3 : ℝ) *
                  (_root_.CStarAlgebra.tentFun N k t) ^ (1 / 3 : ℝ) := rfl
            _ = (_root_.CStarAlgebra.tentFun N k t) ^
                  ((1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ)) := by
                rw [← Real.rpow_add' hnn (by norm_num), ← Real.rpow_add' hnn (by norm_num)]
            _ = _root_.CStarAlgebra.tentFun N k t := by norm_num
        let fx : _root_.CStarAlgebra.SuspCStar A :=
          ⟨⟨fun t ↦ ((φthird t : ℝ) : ℂ) • x,
            (Complex.continuous_ofReal.comp hφ_cont).smul continuous_const⟩,
            ⟨by simp [hφ0], by simp [hφ1]⟩⟩
        let fb : _root_.CStarAlgebra.SuspCStar B :=
          ⟨⟨fun t ↦ ((φthird t : ℝ) : ℂ) • (⟨b, hb⟩ : B),
            (Complex.continuous_ofReal.comp hφ_cont).smul continuous_const⟩,
            ⟨Subtype.ext (by change ((φthird 0 : ℝ) : ℂ) • b = 0; simp [hφ0]),
             Subtype.ext (by change ((φthird 1 : ℝ) : ℂ) • b = 0; simp [hφ1])⟩⟩
        let fy : _root_.CStarAlgebra.SuspCStar A :=
          ⟨⟨fun t ↦ ((φthird t : ℝ) : ℂ) • y,
            (Complex.continuous_ofReal.comp hφ_cont).smul continuous_const⟩,
            ⟨by simp [hφ0], by simp [hφ1]⟩⟩
        have hprod :
            fx * _root_.CStarAlgebra.SuspCStar.map ιB fb * fy =
              suspTent hNpos k hk0 hkN (x * b * y) := by
          refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
          change (((φthird t : ℝ) : ℂ) • x) * (((φthird t : ℝ) : ℂ) • b) *
              (((φthird t : ℝ) : ℂ) • y) =
            ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • (x * b * y)
          calc (((φthird t : ℝ) : ℂ) • x) * (((φthird t : ℝ) : ℂ) • b) *
                (((φthird t : ℝ) : ℂ) • y)
              = (((φthird t * φthird t * φthird t : ℝ) : ℂ)) • (x * b * y) := by
                  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul]
                  ring_nf
            _ = ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • (x * b * y) := by rw [hφ_cube t]
        have hfbI : _root_.CStarAlgebra.SuspCStar.map ιB fb ∈ I :=
          TwoSidedIdeal.mem_closedSpan ⟨fb, rfl⟩
        simpa [SetLike.mem_coe, hprod] using I.mul_mem_right _ fy (I.mul_mem_left fx _ hfbI)
      · change suspTent hNpos k hk0 hkN 0 ∈ I
        rw [suspTent_zero]
        exact I.zero_mem
      · intro u v _ _ hu hv
        change suspTent hNpos k hk0 hkN (u + v) ∈ I
        rw [suspTent_add]
        exact I.add_mem hu hv
      · intro c u _ hu
        change suspTent hNpos k hk0 hkN (c • u) ∈ I
        rw [suspTent_smul]
        exact I.smul_mem_of_isClosed c hu
  have hI_closed : IsClosed (I : Set (_root_.CStarAlgebra.SuspCStar A)) :=
    TwoSidedIdeal.isClosed_closedSpan _
  exact hI_closed.closure_eq ▸
    map_mem_closure (continuous_suspTent hNpos k hk0 hkN) ha_cl hterm_mem

/-- If $B \subseteq A$ is a norm-closed full $C^*$-subalgebra, then the range of
`SuspCStar.map ι_B` in $SA$ is full in $SA$. -/
theorem SuspCStar.isFull_range_map {A : Type*}
    [NonUnitalCStarAlgebra A] {B : NonUnitalStarSubalgebra ℂ A}
    [IsClosed (B : Set A)] (hfull : B.IsFull) :
    (_root_.CStarAlgebra.SuspCStar.map (NonUnitalStarSubalgebraClass.subtype B)).range.IsFull := by
  let ιB := NonUnitalStarSubalgebraClass.subtype B
  let I : TwoSidedIdeal (_root_.CStarAlgebra.SuspCStar A) :=
    TwoSidedIdeal.closedSpan ((_root_.CStarAlgebra.SuspCStar.map ιB).range :
      Set (_root_.CStarAlgebra.SuspCStar A))
  rw [NonUnitalStarSubalgebra.isFull_iff]
  refine top_unique fun f _ ↦ ?_
  let J : Set (_root_.CStarAlgebra.SuspCStar A) := (I : Set (_root_.CStarAlgebra.SuspCStar A))
  have hJ_closed : IsClosed J := TwoSidedIdeal.isClosed_closedSpan _
  rw [show f ∈ I ↔ f ∈ J from Iff.rfl, ← hJ_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  -- Step 1: Uniform continuity gives a tent partition of unity on `[0, 1]` with mesh `1 / N < δ`.
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.1.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [one_div_pos.mpr hδpos]
  have hinv_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ hδpos).mp hN
    linarith
  let gridPt : Fin (N + 1) → unitInterval := fun k ↦
    ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩
  -- Step 2: Assemble the piecewise-linear tent interpolant `g` inside `I`.
  let gFun : unitInterval → A := fun t ↦
    ∑ k : Fin (N + 1), ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • f.1 (gridPt k)
  have hg_cont : Continuous gFun := by
    change Continuous fun t : unitInterval ↦
      ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))),
        ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • f.1 (gridPt k)
    refine Finset.induction_on (Finset.univ : Finset (Fin (N + 1))) ?_ ?_
    · simpa using (continuous_const : Continuous fun _ : unitInterval ↦ (0 : A))
    · intro k s hk ih
      have hterm :
          Continuous fun t : unitInterval ↦
            ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • f.1 (gridPt k) :=
        (Complex.continuous_ofReal.comp (_root_.CStarAlgebra.continuous_tentFun N k)).smul
          continuous_const
      simp_rw [Finset.sum_insert hk]
      exact Continuous.add hterm ih
  have hpt0 : f.1 (gridPt ⟨0, Nat.zero_lt_succ N⟩) = 0 := by
    have : gridPt ⟨0, Nat.zero_lt_succ N⟩ = 0 := Subtype.ext (by simp [gridPt])
    rw [this, f.2.1]
  have hptN : f.1 (gridPt ⟨N, Nat.lt_succ_self N⟩) = 0 := by
    have : gridPt ⟨N, Nat.lt_succ_self N⟩ = 1 :=
      Subtype.ext (by simp [gridPt, (Nat.cast_pos.mpr hNpos).ne'])
    rw [this, f.2.2]
  have hg0 : gFun 0 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k.1 = 0
    · have hk' : k = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hk
      rw [hk', hpt0, smul_zero]
    · rw [_root_.CStarAlgebra.tentFun_zero_of_pos hNpos k (Nat.pos_of_ne_zero hk),
        Complex.ofReal_zero, zero_smul]
  have hg1 : gFun 1 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k.1 = N
    · have hk' : k = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hk
      rw [hk', hptN, smul_zero]
    · rw [_root_.CStarAlgebra.tentFun_one_of_lt hNpos k (by omega),
        Complex.ofReal_zero, zero_smul]
  let g : _root_.CStarAlgebra.SuspCStar A := ⟨⟨gFun, hg_cont⟩, hg0, hg1⟩
  let termSusp : Fin (N + 1) → _root_.CStarAlgebra.SuspCStar A := fun k ↦
    ⟨⟨fun t ↦ ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • f.1 (gridPt k),
      (Complex.continuous_ofReal.comp (_root_.CStarAlgebra.continuous_tentFun N k)).smul
        continuous_const⟩,
      ⟨by
         by_cases hk0 : 0 < k.1
         · simp [_root_.CStarAlgebra.tentFun_zero_of_pos hNpos k hk0]
         · have hk' : k = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext (Nat.eq_zero_of_not_pos hk0)
           change ((_root_.CStarAlgebra.tentFun N k 0 : ℝ) : ℂ) • f.1 (gridPt k) = 0
           rw [hk', hpt0, smul_zero],
       by
         by_cases hkN : k.1 < N
         · simp [_root_.CStarAlgebra.tentFun_one_of_lt hNpos k hkN]
         · have hk' : k = ⟨N, Nat.lt_succ_self N⟩ :=
             Fin.ext (le_antisymm (Nat.le_of_lt_succ k.isLt) (not_lt.mp hkN))
           change ((_root_.CStarAlgebra.tentFun N k 1 : ℝ) : ℂ) • f.1 (gridPt k) = 0
           rw [hk', hptN, smul_zero]⟩⟩
  have hg_mem : g ∈ J := by
    let S := Finset.univ.filter (fun k : Fin (N + 1) ↦ 0 < k.1 ∧ k.1 < N)
    have hsum_eval : ∀ (s : Finset (Fin (N + 1))) (t : unitInterval),
        (∑ k ∈ s, termSusp k).1 t = ∑ k ∈ s, (termSusp k).1 t := fun s t ↦ by
      refine Finset.induction_on s rfl fun k s hk ih ↦ ?_
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
      rfl
    have hg_sum : g = ∑ k ∈ S, termSusp k := by
      refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
      rw [hsum_eval S t]
      change gFun t = ∑ k ∈ S, ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • f.1 (gridPt k)
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_nmem ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hk_nmem
      by_cases hk0 : k.1 = 0
      · rw [show k = ⟨0, Nat.zero_lt_succ N⟩ from Fin.ext hk0, hpt0, smul_zero]
      · have hkN : k.1 = N := by
          have hlt := k.2
          have hge := hk_nmem (Nat.pos_of_ne_zero hk0)
          omega
        rw [show k = ⟨N, Nat.lt_succ_self N⟩ from Fin.ext hkN, hptN, smul_zero]
    rw [hg_sum]
    change _ ∈ I
    refine Finset.sum_induction _ (fun z ↦ z ∈ I) (fun _ _ ha hb ↦ I.add_mem ha hb)
      I.zero_mem fun k hk ↦ ?_
    have hk' := (Finset.mem_filter.mp hk).2
    exact suspTent_mem_closedSpan hfull hNpos k hk'.1 hk'.2 (f.1 (gridPt k))
  -- Step 3: Bound `dist f g ≤ ε / 2 < ε` via the partition-of-unity sum.
  refine ⟨g, hg_mem, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t ↦ ?_)
    (half_lt_self hε)
  change ‖gFun t - f.1 t‖ ≤ ε / 2
  have hft : f.1 t = ∑ k : Fin (N + 1), ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • f.1 t := by
    rw [← Finset.sum_smul]
    have hsumC : (∑ k : Fin (N + 1), ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, _root_.CStarAlgebra.sum_tentFun hNpos t, Complex.ofReal_one]
    rw [hsumC, one_smul]
  rw [hft]
  dsimp [gFun]
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin (N + 1), (((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • f.1 (gridPt k) -
          ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • f.1 t)‖
      ≤ ∑ k : Fin (N + 1),
          ‖((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • (f.1 (gridPt k) - f.1 t)‖ := by
        simpa [smul_sub] using norm_sum_le Finset.univ
          (fun k ↦ ((_root_.CStarAlgebra.tentFun N k t : ℝ) : ℂ) • (f.1 (gridPt k) - f.1 t))
    _ = ∑ k : Fin (N + 1), _root_.CStarAlgebra.tentFun N k t * ‖f.1 (gridPt k) - f.1 t‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (_root_.CStarAlgebra.tentFun_nonneg N k t)]
    _ ≤ ∑ k : Fin (N + 1), _root_.CStarAlgebra.tentFun N k t * (ε / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hpos : 0 < _root_.CStarAlgebra.tentFun N k t
        · refine mul_le_mul_of_nonneg_left (le_of_lt ?_)
            (_root_.CStarAlgebra.tentFun_nonneg N k t)
          rw [← dist_eq_norm]
          refine hδ ?_
          change |(k : ℝ) / (N : ℝ) - (t : ℝ)| < δ
          rw [abs_sub_comm]
          exact lt_trans (_root_.CStarAlgebra.dist_lt_of_tentFun_pos hNpos k t hpos) hinv_lt
        · have h0 : _root_.CStarAlgebra.tentFun N k t = 0 :=
            le_antisymm (not_lt.mp hpos) (_root_.CStarAlgebra.tentFun_nonneg N k t)
          rw [h0, zero_mul, zero_mul]
    _ = ε / 2 := by rw [← Finset.sum_mul, _root_.CStarAlgebra.sum_tentFun hNpos t, one_mul]

end SuspensionFullHereditary

namespace NonUnitalK1
section FullHereditaryK1

/-- **Brown–Paschke–Katsura full-hereditary $K_1$-invariance**: for every norm-closed full
hereditary $C^*$-subalgebra $B \subseteq A$ of a complex $C^*$-algebra $A$ (with zero separability
or $\sigma$-unitality assumptions), the inclusion $\iota_B : B \hookrightarrow A$ induces a
bijection on `NonUnitalK1`. -/
theorem map_subtype_bijective_of_isHereditary_isFull {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull) :
    Function.Bijective
      (_root_.CStarAlgebra.NonUnitalK1.map (NonUnitalStarSubalgebraClass.subtype B)) := by
  let _ : PartialOrder (_root_.CStarAlgebra.SuspCStar A) :=
    _root_.CStarAlgebra.spectralOrder (_root_.CStarAlgebra.SuspCStar A)
  let _ : StarOrderedRing (_root_.CStarAlgebra.SuspCStar A) :=
    _root_.CStarAlgebra.spectralOrderedRing (_root_.CStarAlgebra.SuspCStar A)
  let ιB := NonUnitalStarSubalgebraClass.subtype B
  have hS_inj : Function.Injective (_root_.CStarAlgebra.SuspCStar.map ιB) :=
    _root_.CStarAlgebra.SuspCStar.map_injective Subtype.val_injective
  have hS_bij :
      Function.Bijective
        (_root_.CStarAlgebra.NonUnitalK0.map (_root_.CStarAlgebra.SuspCStar.map ιB)) :=
    NonUnitalK0.map_bijective_of_isHereditary_isFull_range hS_inj
      (SuspCStar.isHereditary_range_map hB) (SuspCStar.isFull_range_map hfull)
  have hcomm :
      (_root_.CStarAlgebra.NonUnitalK1.suspEquiv A).toAddMonoidHom.comp
          (_root_.CStarAlgebra.NonUnitalK1.map ιB) =
        (_root_.CStarAlgebra.NonUnitalK0.map (_root_.CStarAlgebra.SuspCStar.map ιB)).comp
          (_root_.CStarAlgebra.NonUnitalK1.suspEquiv B).toAddMonoidHom :=
    AddMonoidHom.ext fun x ↦ (_root_.CStarAlgebra.NonUnitalK1.suspEquiv_natural ιB x).symm
  have hcomp_bij :
      Function.Bijective
        ((_root_.CStarAlgebra.NonUnitalK1.suspEquiv A).toAddMonoidHom.comp
          (_root_.CStarAlgebra.NonUnitalK1.map ιB)) := by
    rw [hcomm, AddMonoidHom.coe_comp]
    exact hS_bij.comp (_root_.CStarAlgebra.NonUnitalK1.suspEquiv B).bijective
  rw [AddMonoidHom.coe_comp] at hcomp_bij
  exact ((_root_.CStarAlgebra.NonUnitalK1.suspEquiv A).bijective.of_comp_iff' _).mp hcomp_bij

/-- Canonical additive group isomorphism $K_1(B) \simeq_+ K_1(A)$ induced by the inclusion of a
norm-closed full hereditary $C^*$-subalgebra $B \subseteq A$. -/
def fullHereditaryEquiv {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull) :
    _root_.CStarAlgebra.NonUnitalK1 B ≃+ _root_.CStarAlgebra.NonUnitalK1 A :=
  AddEquiv.ofBijective
    (_root_.CStarAlgebra.NonUnitalK1.map (NonUnitalStarSubalgebraClass.subtype B))
    (map_subtype_bijective_of_isHereditary_isFull hB hfull)

/-- Evaluation of `PaperLib.CStarAlgebra.NonUnitalK1.fullHereditaryEquiv` agrees with
`NonUnitalK1.map` along the canonical inclusion. -/
@[simp, grind =] lemma fullHereditaryEquiv_apply {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull) (x : _root_.CStarAlgebra.NonUnitalK1 B) :
    fullHereditaryEquiv hB hfull x =
      _root_.CStarAlgebra.NonUnitalK1.map (NonUnitalStarSubalgebraClass.subtype B) x := by
  unfold fullHereditaryEquiv
  rfl

/-- If $\varphi : C \to⋆ₙₐ[\mathbb{C}] A$ is an injective $*$-homomorphism whose image is a full
hereditary $C^*$-subalgebra of $A$, then `NonUnitalK1.map φ` is bijective. -/
theorem map_bijective_of_isHereditary_isFull_range {C A : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ : C →⋆ₙₐ[ℂ] A} (hφ : Function.Injective φ)
    (hher : φ.range.IsHereditary) (hfull : φ.range.IsFull) :
    Function.Bijective (_root_.CStarAlgebra.NonUnitalK1.map φ) := by
  have : IsClosed (φ.range : Set A) := hher.isClosed
  let e : C ≃⋆ₐ[ℂ] φ.range := StarAlgEquiv.ofBijective
    (φ.codRestrict φ.range fun c ↦ ⟨c, rfl⟩)
    ⟨fun _ _ h ↦ hφ (congrArg Subtype.val h), fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
  have hfac :
      φ =
        (NonUnitalStarSubalgebraClass.subtype φ.range).comp
          (_root_.CStarAlgebra.starAlgEquivToNonUnital e) :=
    NonUnitalStarAlgHom.ext fun _ ↦ rfl
  rw [hfac, _root_.CStarAlgebra.NonUnitalK1.map_comp, AddMonoidHom.coe_comp]
  exact (map_subtype_bijective_of_isHereditary_isFull hher hfull).comp
    (_root_.CStarAlgebra.NonUnitalK1.congr e).bijective

/-- If $\psi : C \to⋆ₙₐ[\mathbb{C}] A$ is injective and `ψ.range` is hereditary in $A$, then its
corestriction `ψ.codRestrictClosedSpan` onto `TwoSidedIdeal.closedSpan (ψ.range : Set A)` induces a
bijection on `NonUnitalK1`. -/
theorem map_codRestrictClosedSpan_bijective {C A : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {ψ : C →⋆ₙₐ[ℂ] A} (hψ : Function.Injective ψ)
    (hher : ψ.range.IsHereditary) :
    Function.Bijective (_root_.CStarAlgebra.NonUnitalK1.map ψ.codRestrictClosedSpan) :=
  map_bijective_of_isHereditary_isFull_range (ψ.injective_codRestrictClosedSpan_iff.mpr hψ)
    (ψ.isHereditary_range_codRestrictClosedSpan hher) ψ.isFull_range_codRestrictClosedSpan

/-- Canonical additive group isomorphism $K_1(C) \simeq_+ K_1(\overline{A \psi(C) A})$ induced by an
injective $*$-homomorphism $\psi : C \to⋆ₙₐ[\mathbb{C}] A$ with hereditary range. -/
def closedSpanEquiv {C A : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {ψ : C →⋆ₙₐ[ℂ] A} (hψ : Function.Injective ψ)
    (hher : ψ.range.IsHereditary) :
    _root_.CStarAlgebra.NonUnitalK1 C ≃+
      _root_.CStarAlgebra.NonUnitalK1 (TwoSidedIdeal.closedSpan (ψ.range : Set A)) :=
  AddEquiv.ofBijective (_root_.CStarAlgebra.NonUnitalK1.map ψ.codRestrictClosedSpan)
    (map_codRestrictClosedSpan_bijective hψ hher)

/-- Evaluation of `PaperLib.CStarAlgebra.NonUnitalK1.closedSpanEquiv` agrees with
`NonUnitalK1.map` along `ψ.codRestrictClosedSpan`. -/
@[simp, grind =] lemma closedSpanEquiv_apply {C A : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {ψ : C →⋆ₙₐ[ℂ] A} (hψ : Function.Injective ψ)
    (hher : ψ.range.IsHereditary) (x : _root_.CStarAlgebra.NonUnitalK1 C) :
    closedSpanEquiv hψ hher x =
      _root_.CStarAlgebra.NonUnitalK1.map ψ.codRestrictClosedSpan x := by
  unfold closedSpanEquiv
  rfl

end FullHereditaryK1
end NonUnitalK1

/-! ### Section 3: Positive and Negative Sharpness Examples -/

section Examples

private def proj00FinTwoK : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.twoByTwo 1 0 0 0

private lemma isStarProjection_proj00FinTwoK :
    IsStarProjection proj00FinTwoK := by
  refine ⟨?_, ?_⟩ <;> simp [IsIdempotentElem, IsSelfAdjoint, proj00FinTwoK]

-- Positive and negative `[Nontrivial]` sharpness checks for `NonUnitalK0` full-hereditary
-- invariance:
-- 1. `e_{0,0} M_2(ℂ) e_{0,0} ⊆ M_2(ℂ)` is a proper nonzero norm-closed full hereditary
--    $C^*$-subalgebra whose inclusion induces a bijection on `NonUnitalK0`.
-- 2. `ℂ × {0} ⊆ ℂ × ℂ` is a nonzero norm-closed hereditary $C^*$-subalgebra that fails to be
--    full, and its inclusion fails to be surjective on `NonUnitalK0`.
example :
    (∃ B : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      ∃ hcl : IsClosed (B : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)),
        let _ : IsClosed (B : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) := hcl
        B ≠ ⊥ ∧ B ≠ ⊤ ∧ B.IsHereditary ∧ B.IsFull ∧
        Function.Bijective
          (_root_.CStarAlgebra.NonUnitalK0.map (NonUnitalStarSubalgebraClass.subtype B))) ∧
    (∃ B : NonUnitalStarSubalgebra ℂ (ℂ × ℂ),
      ∃ hcl : IsClosed (B : Set (ℂ × ℂ)),
        let _ : IsClosed (B : Set (ℂ × ℂ)) := hcl
        B ≠ ⊥ ∧ B.IsHereditary ∧ ¬ B.IsFull ∧
        ¬ Function.Surjective
          (_root_.CStarAlgebra.NonUnitalK0.map (NonUnitalStarSubalgebraClass.subtype B))) := by
  refine ⟨?_, ?_⟩
  · have hher := isStarProjection_proj00FinTwoK.isHereditary_corner
    have hfull : isStarProjection_proj00FinTwoK.corner.IsFull := by
      rw [NonUnitalStarSubalgebra.isFull_iff]
      refine top_unique fun M _ ↦ ?_
      let I := TwoSidedIdeal.closedSpan
        (isStarProjection_proj00FinTwoK.corner : Set (CStarMatrix (Fin 2) (Fin 2) ℂ))
      let E10 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 0 1 0
      let E01 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 1 0 0
      have hpI : proj00FinTwoK ∈ I :=
        TwoSidedIdeal.mem_closedSpan isStarProjection_proj00FinTwoK.self_mem_corner
      have h1 :
          (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) =
            proj00FinTwoK + E10 * proj00FinTwoK * E01 := by
        rw [show E10 * proj00FinTwoK * E01 = CStarMatrix.twoByTwo 0 0 0 1 by
          simp [E10, E01, proj00FinTwoK, CStarMatrix.twoByTwo_mul], ← CStarMatrix.twoByTwo_one]
        simp [proj00FinTwoK, CStarMatrix.twoByTwo_add]
      simpa only [mul_one] using I.mul_mem_left M 1 (h1 ▸
        I.add_mem hpI (I.mul_mem_right _ E01 (I.mul_mem_left E10 _ hpI)))
    refine ⟨isStarProjection_proj00FinTwoK.corner, hher.isClosed, ?_, ?_, hher, hfull,
      NonUnitalK0.map_subtype_bijective_of_isHereditary_isFull hher hfull⟩
    · intro hbot
      have hp := isStarProjection_proj00FinTwoK.self_mem_corner
      rw [hbot, NonUnitalStarAlgebra.mem_bot] at hp
      have h00 : proj00FinTwoK 0 0 = 1 := by simp [proj00FinTwoK, CStarMatrix.twoByTwo_apply]
      rw [hp] at h00
      exact zero_ne_one h00
    · intro htop
      have h1 : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ∈ isStarProjection_proj00FinTwoK.corner :=
        htop.symm ▸ trivial
      rw [isStarProjection_proj00FinTwoK.mem_corner_iff, mul_one,
        isStarProjection_proj00FinTwoK.isIdempotentElem.eq, ← CStarMatrix.twoByTwo_one] at h1
      have h11 := congrFun (congrFun h1 1) 1
      simp [proj00FinTwoK, CStarMatrix.twoByTwo_apply] at h11
  · let p₁ : ℂ × ℂ := (1, 0)
    have hp₁ : IsStarProjection p₁ :=
      ⟨by ext <;> simp [p₁], by ext <;> simp [p₁]⟩
    have hher := hp₁.isHereditary_corner
    refine ⟨hp₁.corner, hher.isClosed, ?_, hher, ?_, ?_⟩
    · intro hbot
      have hmem := hp₁.self_mem_corner
      rw [hbot, NonUnitalStarAlgebra.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.fst hmem)
    · rw [NonUnitalStarSubalgebra.isFull_iff_forall_isClosed]
      intro hall
      let I : TwoSidedIdeal (ℂ × ℂ) := TwoSidedIdeal.mk' {w : ℂ × ℂ | w.2 = 0} rfl
        (fun hx hy ↦ by change _ + _ = 0; rw [hx, hy, add_zero])
        (fun hx ↦ by change -_ = 0; rw [hx, neg_zero])
        (fun {a _} hy ↦ by change a.2 * _ = 0; rw [hy, mul_zero])
        (fun {_ b} hx ↦ by change _ * b.2 = 0; rw [hx, zero_mul])
      have hI_coe : (I : Set (ℂ × ℂ)) = {w : ℂ × ℂ | w.2 = 0} := TwoSidedIdeal.coe_mk' _ _ _ _ _ _
      have hsub : (hp₁.corner : Set (ℂ × ℂ)) ⊆ I := fun w hw ↦ by
        rw [hI_coe]
        simpa [p₁] using (congrArg Prod.snd (hp₁.mem_corner_iff.mp hw)).symm
      have htop := hall I (hI_coe ▸ isClosed_eq continuous_snd continuous_const) hsub
      have hmem : ((0, 1) : ℂ × ℂ) ∈ (I : Set (ℂ × ℂ)) := htop ▸ trivial
      rw [hI_coe] at hmem
      exact one_ne_zero hmem
    · intro hsurj
      let sndHom : (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ := NonUnitalStarAlgHom.snd ℂ ℂ ℂ
      let inrHom : ℂ →⋆ₙₐ[ℂ] (ℂ × ℂ) :=
        { toFun := fun z ↦ (0, z)
          map_zero' := rfl
          map_add' := fun _ _ ↦ by ext <;> simp
          map_mul' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp
          map_star' := fun _ ↦ by ext <;> simp }
      let target : _root_.CStarAlgebra.NonUnitalK0 (ℂ × ℂ) :=
        _root_.CStarAlgebra.NonUnitalK0.map inrHom
          (_root_.CStarAlgebra.NonUnitalK0.unitalEquiv ℂ
            (StarProjection.k0Unit ℂ))
      obtain ⟨y, hy⟩ := hsurj target
      have hcomp0 : sndHom.comp (NonUnitalStarSubalgebraClass.subtype hp₁.corner) = 0 := by
        ext w
        simpa [sndHom, p₁] using (congrArg Prod.snd (hp₁.mem_corner_iff.mp w.2)).symm
      have hcomp1 : sndHom.comp inrHom = NonUnitalStarAlgHom.id ℂ ℂ := by
        ext z
        rfl
      have : IsClosed (hp₁.corner : Set (ℂ × ℂ)) := hher.isClosed
      have hleft :
          _root_.CStarAlgebra.NonUnitalK0.map sndHom
              (_root_.CStarAlgebra.NonUnitalK0.map
                (NonUnitalStarSubalgebraClass.subtype hp₁.corner) y) = 0 := by
        rw [← AddMonoidHom.comp_apply, ← _root_.CStarAlgebra.NonUnitalK0.map_comp, hcomp0]
        apply _root_.CStarAlgebra.NonUnitalK0.ext
        rw [_root_.CStarAlgebra.NonUnitalK0.val_map, _root_.CStarAlgebra.NonUnitalK0.val_zero,
          _root_.CStarAlgebra.starMap_zero_eq,
          ← DFunLike.congr_fun (_root_.CStarAlgebra.orderedK0_map_comp_eq
            (_root_.CStarAlgebra.unitizationInl ℂ)
            (_root_.CStarAlgebra.unitizationFst hp₁.corner)
            ((_root_.CStarAlgebra.unitizationInl ℂ).comp
              (_root_.CStarAlgebra.unitizationFst hp₁.corner)) (fun _ ↦ rfl)) _,
          AddMonoidHom.comp_apply, show StarProjection.OrderedK0.map
            (_root_.CStarAlgebra.unitizationFst hp₁.corner) y.val = 0 from y.2, _root_.map_zero]
      have hright :
          _root_.CStarAlgebra.NonUnitalK0.map sndHom target =
            _root_.CStarAlgebra.NonUnitalK0.unitalEquiv ℂ
              (StarProjection.k0Unit ℂ) := by
        dsimp [target]
        rw [← AddMonoidHom.comp_apply, ← _root_.CStarAlgebra.NonUnitalK0.map_comp, hcomp1,
          _root_.CStarAlgebra.NonUnitalK0.map_id, AddMonoidHom.id_apply]
      have heq0 :
          _root_.CStarAlgebra.NonUnitalK0.unitalEquiv ℂ
              (StarProjection.k0Unit ℂ) = 0 :=
        hright.symm.trans
          ((congrArg (_root_.CStarAlgebra.NonUnitalK0.map sndHom) hy).symm.trans hleft)
      exact StarProjection.k0Unit_ne_zero_of_isStablyFinite
        StarProjection.isStablyFinite_complex
        ((_root_.CStarAlgebra.NonUnitalK0.unitalEquiv ℂ).injective
          (heq0.trans (map_zero _).symm))

end Examples

end CStarAlgebra

end PaperLib

end
