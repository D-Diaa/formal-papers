module

public import PaperLib.Analysis.InnerProductSpace.SelfAdjointPreserver.Definiteness
public import Mathlib.LinearAlgebra.Dimension.Basic

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusIsometry.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Order-Isomorphism Classification and Li–Rodman–Šemrl Theorem on Self-Adjoint Operators

This module completes the Li–Rodman–Šemrl classification of continuous `ℝ`-linear
invertibility-preserving bijections on `selfAdjoint (H →L[ℂ] H)`:

1. **Unital order isomorphism classification**: every continuous `ℝ`-linear bijection
   `Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H)` fixing `1` and preserving and
   reflecting the Loewner positive cone (`0 ≤ (Φ A : H →L[ℂ] H) ↔ 0 ≤ (A : H →L[ℂ] H)`) is
   implemented by either a unitary `V : H ≃ₗᵢ[ℂ] H` (`Φ A = V A V⁻¹`) or an antiunitary
   `U : H ≃ₗᵢ⋆[ℂ] H` (`Φ A = U A U⁻¹`). Starting from the Jordan `*-`automorphism extension in
   `exists_jordan_star_aut_of_selfAdjoint_orderIso`, the proof identifies minimal orthogonal
   projections as rank-one projections and solves the Peirce decomposition at a fixed rank-one
   projection `rankOne ℂ e₀ e₀`.
2. **Li–Rodman–Šemrl classification**: combining
   `isStrictlyPositive_or_neg_of_invertibilityPreserver`,
   `nonneg_iff_of_unital_invertibilityPreserver`, `selfAdjoint_orderIso_classification`, and
   `exists_hilbertConjugation`, every continuous `ℝ`-linear bijection
   `Ψ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H)` preserving invertibility in the
   forward direction takes the form `Ψ A = ε • (T ∘ A ∘ T†)` or
   `Ψ A = ε • (T ∘ J ∘ A ∘ J ∘ T†)` for `ε ∈ {1, -1}`, a bounded linear automorphism
   `T : H ≃L[ℂ] H`, and an involutive Hilbert conjugation `J : H ≃ₗᵢ⋆[ℂ] H`.
3. **Witnesses on `EuclideanSpace ℂ (Fin 2)`**: explicit positive witnesses (realizing the
   antiunitary conjugation branch and verifying `2 ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2))`)
   and negative/sharpness witnesses (a continuous `ℝ`-linear bijection on `selfAdjoint` failing
   invertibility preservation).

## Main declarations

- `ContinuousLinearMap.selfAdjoint_orderIso_classification`: every unital continuous `ℝ`-linear
  order isomorphism on `selfAdjoint (H →L[ℂ] H)` is unitary or antiunitary conjugation.
- `ContinuousLinearMap.selfAdjoint_invertibilityPreserver_classification`: Li–Rodman–Šemrl
  classification of continuous `ℝ`-linear invertibility-preserving bijections on
  `selfAdjoint (H →L[ℂ] H)`.
- `ContinuousLinearMap.exists_antiunitary_selfAdjoint_invertibilityPreserver_finTwo`,
  `ContinuousLinearMap.exists_selfAdjoint_equiv_not_invertibilityPreserver_finTwo`:
  positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

- Li–Rodman–Šemrl (2003), *Linear maps on selfadjoint operators preserving invertibility, positive
  definiteness, numerical range*, Canad. Math. Bull. 46(2), 216–228, Theorem 6.
-/

public section

open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace (rankOne rankOne_apply adjoint_rankOne isStarProjection_rankOne_self
  isPositive_rankOne_self rankOne_comp_rankOne)

namespace ContinuousLinearMap

/-! ### Peirce Decomposition and Order-Isomorphism Classification -/

section OrderIso

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `Q` is an orthogonal projection with `(⟪z, Q z⟫_ℂ).re ≤ 0`, then `Q z = 0`. -/
private lemma isStarProjection_apply_eq_zero_of_re_inner_nonpos {Q : H →L[ℂ] H}
    (hQ : IsStarProjection Q) {z : H} (hz : (⟪z, Q z⟫_ℂ).re ≤ 0) : Q z = 0 := by
  have hnorm : (⟪z, Q z⟫_ℂ).re = ‖Q z‖ ^ 2 := by
    have hQ2 : Q (Q z) = Q z := congrArg (fun T : H →L[ℂ] H ↦ T z) hQ.isIdempotentElem
    conv_lhs => rw [← hQ2, ← hQ.isSelfAdjoint.isSymmetric.apply_clm]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (Q z)
  rw [hnorm] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

omit [CompleteSpace H] in
private lemma rankOne_self_ne_zero {u : H} (hu : ‖u‖ = 1) : rankOne ℂ u u ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun T : H →L[ℂ] H ↦ T u) h0
  rw [rankOne_apply, inner_self_eq_norm_sq_to_K, hu, zero_apply] at h1
  norm_num at h1; rw [h1, norm_zero] at hu; norm_num at hu

private lemma isStarProjection_minimal_iff_rankOne (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (hP0 : P ≠ 0) :
    (∀ Q : H →L[ℂ] H, IsStarProjection Q → Q ≤ P → Q = 0 ∨ Q = P) ↔
      ∃ u : H, ‖u‖ = 1 ∧ P = rankOne ℂ u u := by
  constructor
  · intro hmin
    have ⟨v, hv⟩ : ∃ v : H, P v ≠ 0 := by by_contra hall; push Not at hall; exact hP0 (ext hall)
    set u : H := (‖P v‖⁻¹ : ℂ) • P v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hu_mem : P u = u := by
      rw [map_smul]; congr 1; exact congrArg (fun T : H →L[ℂ] H ↦ T v) hP.isIdempotentElem
    set Q : H →L[ℂ] H := rankOne ℂ u u
    have hQ : IsStarProjection Q := isStarProjection_rankOne_self hu_norm
    have hPQ_mul : P * Q = Q := by ext z; simp [mul_def, Q, rankOne_apply, hu_mem]
    have hQP_mul : Q * P = Q := by
      have := congrArg star hPQ_mul
      rwa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at this
    have hPQ : Q ≤ P := by
      rw [← sub_nonneg, nonneg_iff_isPositive]
      refine IsPositive.of_isStarProjection
        ⟨by change (P - Q) * (P - Q) = P - Q
            calc (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
              _ = P - Q := by rw [hP.isIdempotentElem, hPQ_mul, hQP_mul, hQ.isIdempotentElem]; abel,
         hP.isSelfAdjoint.sub hQ.isSelfAdjoint⟩
    exact ⟨u, hu_norm, ((hmin Q hQ hPQ).resolve_left (rankOne_self_ne_zero hu_norm)).symm⟩
  · rintro ⟨u, hu_norm, rfl⟩ Q hQ hPQ
    rw [← sub_nonneg, nonneg_iff_isPositive] at hPQ
    have hu_inner : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
    have hQ_orth : ∀ z : H, ⟪u, z⟫_ℂ = 0 → Q z = 0 := fun z hz ↦ by
      have hnn := hPQ.re_inner_nonneg_right z
      rw [sub_apply, rankOne_apply, hz, zero_smul, zero_sub, inner_neg_right,
        RCLike.re_to_complex, Complex.neg_re] at hnn
      exact isStarProjection_apply_eq_zero_of_re_inner_nonpos hQ (by linarith)
    have hQP : Q = Q * rankOne ℂ u u := by
      ext z
      have hz0 := hQ_orth (z - ⟪u, z⟫_ℂ • u)
        (by rw [inner_sub_right, inner_smul_right, hu_inner, mul_one, sub_self])
      rw [map_sub, map_smul, sub_eq_zero] at hz0; simpa [mul_def, rankOne_apply] using hz0
    have hPQ_eq : rankOne ℂ u u * Q = Q := by
      have := congrArg star hQP
      rw [star_mul, hQ.isSelfAdjoint.star_eq,
        (isStarProjection_rankOne_self hu_norm).isSelfAdjoint.star_eq] at this; exact this.symm
    set c : ℂ := ⟪u, Q u⟫_ℂ
    have hc : c • u = Q u := by
      simpa [c, mul_def, rankOne_apply] using congrArg (fun T : H →L[ℂ] H ↦ T u) hPQ_eq
    have hc2 : c * c = c := by
      have hQ2 := congrArg (fun T : H →L[ℂ] H ↦ T u) hQ.isIdempotentElem
      rw [mul_def, comp_apply, ← hc, map_smul, ← hc, smul_smul] at hQ2
      rcases smul_eq_zero.mp (show (c * c - c) • u = 0 by rw [sub_smul, hQ2, sub_self]) with h | h
      · exact sub_eq_zero.mp h
      · exfalso; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hQ_eq : Q = c • rankOne ℂ u u := by
      ext z
      calc Q z = (Q * rankOne ℂ u u) z := by rw [← hQP]
        _ = ⟪u, z⟫_ℂ • (c • u) := by rw [mul_def, comp_apply, rankOne_apply, map_smul, ← hc]
        _ = (c • rankOne ℂ u u) z := by rw [smul_comm, smul_apply, rankOne_apply]
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2) with hc0 | hc1
    · left; rw [hQ_eq, hc0, zero_smul]
    · right; rw [hQ_eq, sub_eq_zero.mp hc1, one_smul]

omit [CompleteSpace H] in
private lemma rankOne_mul_rankOne (a b c d : H) :
    rankOne ℂ a b * rankOne ℂ c d = ⟪b, c⟫_ℂ • rankOne ℂ a d := rankOne_comp_rankOne a b c d

private lemma rankOne_offDiag_decomp {e : H} (S : H →L[ℂ] H)
    (hJ : rankOne ℂ e e * S + S * rankOne ℂ e e = S)
    (hmid : rankOne ℂ e e * S * rankOne ℂ e e = 0) :
    S = rankOne ℂ e ((1 - rankOne ℂ e e) (S.adjoint e)) +
        rankOne ℂ ((1 - rankOne ℂ e e) (S e)) e := by
  set P : H →L[ℂ] H := rankOne ℂ e e
  have hsplit : S = P * S * (1 - P) + (1 - P) * S * P := by
    calc S = (P * S + S * P) - 2 • (P * S * P) := by rw [hJ, hmid, smul_zero, sub_zero]
      _ = P * S * (1 - P) + (1 - P) * S * P := by noncomm_ring
  have hleft : P * S * (1 - P) = rankOne ℂ e ((1 - P) (S.adjoint e)) := by
    ext z; simp only [mul_def, comp_apply, sub_apply, one_def, id_apply, P, rankOne_apply]
    rw [← adjoint_inner_left S (z - ⟪e, z⟫_ℂ • e) e]; congr 1
    rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
      ← inner_conj_symm (S.adjoint e) e]; ring
  have hright : (1 - P) * S * P = rankOne ℂ ((1 - P) (S e)) e := by
    ext z; simp only [mul_def, comp_apply, sub_apply, one_def, id_apply, P, rankOne_apply,
      map_smul, smul_sub, smul_smul]
  conv_lhs => rw [hsplit, hleft, hright]

private lemma rankOne_add_smul_self (c : ℂ) (e x₀ : H) :
    rankOne ℂ (c • e + x₀) (c • e + x₀) = (c * conj c) • rankOne ℂ e e +
      c • (rankOne ℂ x₀ e).adjoint + (conj c) • rankOne ℂ x₀ e + rankOne ℂ x₀ x₀ := by
  ext z; simp only [add_apply, smul_apply, adjoint_rankOne, rankOne_apply, inner_add_left,
    inner_smul_left, smul_add, add_smul, smul_smul, add_mul]
  rw [show (conj c * ⟪e, z⟫_ℂ * c) • e = (c * conj c * ⟪e, z⟫_ℂ) • e by congr 1; ring,
    show (⟪x₀, z⟫_ℂ * c) • e = (c * ⟪x₀, z⟫_ℂ) • e by congr 1; ring]; abel

omit [CompleteSpace H] in
private lemma rankOne_mul_op_mul_rankOne (x : H) (A : H →L[ℂ] H) :
    rankOne ℂ x x * A * rankOne ℂ x x = ⟪x, A x⟫_ℂ • rankOne ℂ x x := by
  ext z; simp only [mul_def, comp_apply, smul_apply, rankOne_apply, map_smul, smul_smul, mul_comm]

omit [CompleteSpace H] in
private lemma jordan_triple_of_jordan (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A) :
    (∀ C : H →L[ℂ] H, Ψ (C * C) = Ψ C * Ψ C) ∧
    (∀ A B : H →L[ℂ] H, Ψ (A * B * A) = Ψ A * Ψ B * Ψ A) := by
  have hsq : ∀ C : H →L[ℂ] H, Ψ (C * C) = Ψ C * Ψ C := fun C ↦ by
    have hC := hjord C C
    rw [← two_smul ℂ (C * C), ← two_smul ℂ (Ψ C * Ψ C), hsmul] at hC
    exact smul_right_injective (H →L[ℂ] H) (two_ne_zero (α := ℂ)) hC
  refine ⟨hsq, fun A B ↦ ?_⟩
  have h2 : ∀ X Y : H →L[ℂ] H, (2 : ℂ) • (X * Y * X) =
      (X * (X * Y + Y * X) + (X * Y + Y * X) * X) - (X * X * Y + Y * (X * X)) := fun X Y ↦ by
    rw [two_smul]; noncomm_ring
  exact smul_right_injective (H →L[ℂ] H) (two_ne_zero (α := ℂ))
    (by dsimp only; rw [← hsmul, h2 A B, map_sub, hjord, hjord, hjord, hsq, ← h2 (Ψ A) (Ψ B)])

private lemma rankOne_self_eq_jordan_sub {e₀ : H} (he₀ : ⟪e₀, e₀⟫_ℂ = 1) (x₀ : H) :
    rankOne ℂ x₀ x₀ =
      (rankOne ℂ x₀ e₀ * (rankOne ℂ x₀ e₀).adjoint +
          (rankOne ℂ x₀ e₀).adjoint * rankOne ℂ x₀ e₀) -
        ⟪x₀, x₀⟫_ℂ • rankOne ℂ e₀ e₀ := by
  rw [adjoint_rankOne, rankOne_mul_rankOne, rankOne_mul_rankOne, he₀, one_smul,
    add_sub_cancel_right]

omit [CompleteSpace H] in
private lemma inner_map_jordan_triple_eq (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (htriple : ∀ A B : H →L[ℂ] H, Ψ (A * B * A) = Ψ A * Ψ B * Ψ A)
    {F : H → H} (hF_norm : ∀ x : H, ‖F x‖ = ‖x‖)
    (hΨ_diag : ∀ x : H, Ψ (rankOne ℂ x x) = rankOne ℂ (F x) (F x))
    (A : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) : ⟪F x, Ψ A (F x)⟫_ℂ = ⟪x, A x⟫_ℂ := by
  have htrip := htriple (rankOne ℂ x x) A
  rw [rankOne_mul_op_mul_rankOne, hsmul, hΨ_diag x] at htrip
  have hFx : ⟪F x, F x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hF_norm, hx]; norm_num
  simpa only [smul_apply, mul_def, comp_apply, rankOne_apply, hFx, one_smul, inner_smul_right,
    mul_one] using (congrArg (fun T : H →L[ℂ] H ↦ ⟪F x, T (F x)⟫_ℂ) htrip).symm

omit [CompleteSpace H] in
private lemma jordan_equiv_of_rankOne_e₀ {σ : ℂ →+* ℂ} [RingHomInvPair σ σ]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A)
    (F₀ : H →ₛₗ[σ] H) (hF₀_norm : ∀ x : H, ‖F₀ x‖ = ‖x‖)
    (hF₀_surj : Function.Surjective F₀)
    (hΨ_diag : ∀ x : H, Ψ (rankOne ℂ x x) = rankOne ℂ (F₀ x) (F₀ x)) :
    ∃ F : LinearIsometryEquiv σ H H, ∀ x : H, F x = F₀ x ∧
      ∀ A : H →L[ℂ] H, ‖x‖ = 1 → ⟪F x, Ψ A (F x)⟫_ℂ = ⟪x, A x⟫_ℂ := by
  have htriple := (jordan_triple_of_jordan Ψ hsmul hjord).2
  let F : LinearIsometryEquiv σ H H :=
    { LinearEquiv.ofBijective F₀ ⟨fun x y hxy ↦ sub_eq_zero.mp (norm_eq_zero.mp (by
        rw [← hF₀_norm (x - y), map_sub, hxy, sub_self, norm_zero])), hF₀_surj⟩ with
      norm_map' := hF₀_norm }
  exact ⟨F, fun x ↦ ⟨rfl, fun A hx ↦
    inner_map_jordan_triple_eq Ψ hsmul htriple F.norm_map hΨ_diag A hx⟩⟩

omit [CompleteSpace H] in
private lemma unit_peirce_helpers {e : H} (he : ‖e‖ = 1) :
    ⟪e, e⟫_ℂ = 1 ∧ (∀ z : H, ⟪e, (1 - rankOne ℂ e e) z⟫_ℂ = 0) ∧
    (∀ x : H, ⟪e, x - ⟪e, x⟫_ℂ • e⟫_ℂ = 0) ∧
    (∀ x : H, ‖x‖ ^ 2 = ‖⟪e, x⟫_ℂ‖ ^ 2 + ‖x - ⟪e, x⟫_ℂ • e‖ ^ 2) ∧
    (∀ x : H, rankOne ℂ x e = ⟪e, x⟫_ℂ • rankOne ℂ e e + rankOne ℂ (x - ⟪e, x⟫_ℂ • e) e) := by
  have he_in : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  have hx₀ : ∀ x : H, ⟪e, x - ⟪e, x⟫_ℂ • e⟫_ℂ = 0 := fun x ↦ by
    rw [inner_sub_right, inner_smul_right, he_in, mul_one, sub_self]
  refine ⟨he_in, fun z ↦ by
      simp only [sub_apply, one_def, id_apply, rankOne_apply]; exact hx₀ z,
    hx₀, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪e, x⟫_ℂ • e)
      (x - ⟪e, x⟫_ℂ • e) (by rw [inner_smul_left, hx₀ x, mul_zero])
    simp only [← sq, add_sub_cancel, norm_smul, he, mul_one] at h; exact h
  · ext z; simp only [add_apply, smul_apply, rankOne_apply]
    rw [smul_sub, smul_smul, mul_comm, ← smul_smul, add_sub_cancel]

/-- Unitary conjugation branch of a Jordan `*-`automorphism. -/
private lemma exists_unitary_conj_of_peirce_linear
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hadj : ∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A)
    (htriple : ∀ A B : H →L[ℂ] H, Ψ (A * B * A) = Ψ A * Ψ B * Ψ A)
    {e₀ f₀ : H} (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1)
    (hΨe₀ : Ψ (rankOne ℂ e₀ e₀) = rankOne ℂ f₀ f₀)
    (vMap : H →ₗ[ℂ] H) (hvf₀_orth : ∀ x : H, ⟪f₀, vMap x⟫_ℂ = 0)
    (hv_decomp : ∀ x : H, ⟪e₀, x⟫_ℂ = 0 →
      Ψ (rankOne ℂ x e₀) = rankOne ℂ (vMap x) f₀ ∧ ‖vMap x‖ ^ 2 = ‖x‖ ^ 2) :
    ∃ U : H ≃ₗᵢ[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H)) := by
  obtain ⟨he₀_inner, h1Pe₀_orth, hx₀_orth, hpyth_e₀, hsplit_e₀⟩ := unit_peirce_helpers he₀
  obtain ⟨hf₀_inner, -, hf₀_sub, -, -⟩ := unit_peirce_helpers hf₀
  set Pe₀ : H →L[ℂ] H := rankOne ℂ e₀ e₀; set Pf₀ : H →L[ℂ] H := rankOne ℂ f₀ f₀
  let U₀ : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ⟪e₀, x⟫_ℂ • f₀ + vMap (x - ⟪e₀, x⟫_ℂ • e₀)
      map_add' := fun x y ↦ by
        simp only [inner_add_right, add_smul, add_sub_add_comm, map_add]; abel
      map_smul' := fun c x ↦ by
        rw [inner_smul_right, RingHom.id_apply, smul_add, mul_smul, mul_smul, ← smul_sub,
          map_smul] }
  have hU₀_e₀ : U₀ e₀ = f₀ := by
    change ⟪e₀, e₀⟫_ℂ • f₀ + vMap (e₀ - ⟪e₀, e₀⟫_ℂ • e₀) = f₀
    rw [he₀_inner, one_smul, one_smul, sub_self, map_zero, add_zero]
  have hU₀_norm : ∀ x : H, ‖U₀ x‖ = ‖x‖ := fun x ↦ by
    set x₀ := x - ⟪e₀, x⟫_ℂ • e₀
    have hU_sq : ‖U₀ x‖ ^ 2 = ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖vMap x₀‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪e₀, x⟫_ℂ • f₀) (vMap x₀)
        (by rw [inner_smul_left]; exact mul_eq_zero_of_right _ (hvf₀_orth _))
      simp only [← sq, norm_smul, hf₀, mul_one] at h; exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hU_sq, (hv_decomp x₀ (hx₀_orth x)).2, hpyth_e₀ x])
  have hU₀_inner := (LinearMap.norm_map_iff_inner_map_map U₀).mp hU₀_norm
  have hΨ_e₀ : ∀ x : H, Ψ (rankOne ℂ x e₀) = rankOne ℂ (U₀ x) f₀ := fun x ↦ by
    set x₀ := x - ⟪e₀, x⟫_ℂ • e₀
    rw [hsplit_e₀ x, map_add, hsmul, hΨe₀, (hv_decomp x₀ (hx₀_orth x)).1]
    ext z; simp only [add_apply, smul_apply, Pf₀, rankOne_apply, U₀, LinearMap.coe_mk,
      AddHom.coe_mk, x₀]
    rw [smul_add, smul_smul, mul_comm, ← smul_smul]
  have hU₀_surj : Function.Surjective U₀ := fun w ↦ by
    set c : ℂ := ⟪f₀, w⟫_ℂ; set w₀ : H := w - c • f₀
    set S : H →L[ℂ] H := Ψ.symm (rankOne ℂ w₀ f₀)
    have hS_eq : Ψ S = rankOne ℂ w₀ f₀ := Ψ.apply_symm_apply _
    have hPf₀_mul : Pf₀ * Ψ S = 0 := by rw [hS_eq, rankOne_mul_rankOne, hf₀_sub w, zero_smul]
    have hS_mul : Ψ S * Pf₀ = Ψ S := by rw [hS_eq, rankOne_mul_rankOne, hf₀_inner, one_smul]
    set u' : H := (1 - Pe₀) (S.adjoint e₀); set v' : H := (1 - Pe₀) (S e₀)
    have hS_decomp : S = rankOne ℂ e₀ u' + rankOne ℂ v' e₀ :=
      rankOne_offDiag_decomp S (Ψ.injective (by rw [hjord, hΨe₀, hPf₀_mul, hS_mul, zero_add]))
        (Ψ.injective (by rw [htriple, hΨe₀, hPf₀_mul, zero_mul, map_zero]))
    have hΨS_eq : Ψ S = rankOne ℂ f₀ (U₀ u') + rankOne ℂ (U₀ v') f₀ := by
      rw [hS_decomp, map_add, ← adjoint_rankOne u' e₀, hadj, hΨ_e₀ u', adjoint_rankOne, hΨ_e₀ v']
    have hUu'_orth : ⟪U₀ u', f₀⟫_ℂ = 0 := by
      rw [← hU₀_e₀, hU₀_inner, ← inner_conj_symm, h1Pe₀_orth, map_zero]
    have hw₀_val := congrArg (fun T : H →L[ℂ] H ↦ T f₀) (hS_eq.symm.trans hΨS_eq)
    simp only [rankOne_apply, hf₀_inner, one_smul, add_apply, hUu'_orth, zero_smul,
      zero_add] at hw₀_val
    exact ⟨c • e₀ + v', by rw [map_add, map_smul, hU₀_e₀, ← hw₀_val]; simp [w₀]⟩
  have hΨ_diag : ∀ x : H, Ψ (rankOne ℂ x x) = rankOne ℂ (U₀ x) (U₀ x) := fun x ↦ by
    set c : ℂ := ⟪e₀, x⟫_ℂ; set x₀ : H := x - c • e₀
    have hΨx₀ : Ψ (rankOne ℂ x₀ x₀) = rankOne ℂ (U₀ x₀) (U₀ x₀) := by
      rw [rankOne_self_eq_jordan_sub he₀_inner, map_sub, hjord, hadj, hsmul, hΨ_e₀ x₀, hΨe₀,
        adjoint_rankOne, rankOne_mul_rankOne, rankOne_mul_rankOne, hf₀_inner, one_smul,
        hU₀_inner, add_sub_cancel_right]
    have hx_eq : x = c • e₀ + x₀ := by simp [x₀]
    have hUx : U₀ x = c • f₀ + U₀ x₀ := by rw [← hU₀_e₀, ← map_smul, ← map_add, ← hx_eq]
    conv_lhs => rw [hx_eq]
    rw [rankOne_add_smul_self, map_add, map_add, map_add, hsmul, hsmul, hsmul, hadj, hΨe₀,
      hΨ_e₀ x₀, hΨx₀, hUx, rankOne_add_smul_self]
  obtain ⟨U, hU⟩ := jordan_equiv_of_rankOne_e₀ Ψ hsmul hjord U₀ hU₀_norm hU₀_surj hΨ_diag
  refine ⟨U, fun A ↦ ?_⟩
  set B : H →L[ℂ] H := (U.symm : H →L[ℂ] H).comp ((Ψ A).comp (U : H →L[ℂ] H))
  suffices hBA : B = A by
    ext z; simpa [B] using congrArg (fun T : H →L[ℂ] H ↦ U (T (U.symm z))) hBA
  refine eq_of_inner_apply_self_eq fun x hx ↦ ?_
  simp only [B, comp_apply, LinearIsometryEquiv.coe_coe'']
  rw [← U.inner_map_map x (U.symm (Ψ A (U x))), U.apply_symm_apply]; exact (hU x).2 A hx

/-- Antiunitary-adjoint conjugation branch of a Jordan `*-`automorphism. -/
private lemma exists_antiunitary_adjoint_conj_of_peirce_antilinear
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hadj : ∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A)
    (htriple : ∀ A B : H →L[ℂ] H, Ψ (A * B * A) = Ψ A * Ψ B * Ψ A)
    {e₀ f₀ : H} (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1)
    (hΨe₀ : Ψ (rankOne ℂ e₀ e₀) = rankOne ℂ f₀ f₀)
    (uMap : H →ₛₗ[starRingEnd ℂ] H) (huf₀_orth : ∀ x : H, ⟪f₀, uMap x⟫_ℂ = 0)
    (hu_decomp : ∀ x : H, ⟪e₀, x⟫_ℂ = 0 →
      Ψ (rankOne ℂ x e₀) = rankOne ℂ f₀ (uMap x) ∧ ‖uMap x‖ ^ 2 = ‖x‖ ^ 2) :
    ∃ V : H ≃ₗᵢ⋆[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (V : H →L⋆[ℂ] H).comp (A.adjoint.comp (V.symm : H →L⋆[ℂ] H)) := by
  obtain ⟨he₀_inner, h1Pe₀_orth, hx₀_orth, hpyth_e₀, hsplit_e₀⟩ := unit_peirce_helpers he₀
  obtain ⟨hf₀_inner, -, hf₀_sub, -, -⟩ := unit_peirce_helpers hf₀
  set Pe₀ : H →L[ℂ] H := rankOne ℂ e₀ e₀; set Pf₀ : H →L[ℂ] H := rankOne ℂ f₀ f₀
  let V₀ : H →ₛₗ[starRingEnd ℂ] H :=
    { toFun := fun x ↦ conj ⟪e₀, x⟫_ℂ • f₀ + uMap (x - ⟪e₀, x⟫_ℂ • e₀)
      map_add' := fun x y ↦ by
        simp only [inner_add_right, map_add, add_smul, add_sub_add_comm]; abel
      map_smul' := fun c x ↦ by
        rw [inner_smul_right, map_mul, smul_add, mul_smul, mul_smul, ← smul_sub, map_smulₛₗ] }
  have hV₀_apply : ∀ x : H, V₀ x = conj ⟪e₀, x⟫_ℂ • f₀ + uMap (x - ⟪e₀, x⟫_ℂ • e₀) := fun _ ↦ rfl
  have hV₀_e₀ : V₀ e₀ = f₀ := by
    rw [hV₀_apply, he₀_inner, map_one, one_smul, one_smul, sub_self, map_zero, add_zero]
  have hV₀_norm : ∀ x : H, ‖V₀ x‖ = ‖x‖ := fun x ↦ by
    set x₀ := x - ⟪e₀, x⟫_ℂ • e₀
    have hV_sq : ‖V₀ x‖ ^ 2 = ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖uMap x₀‖ ^ 2 := by
      rw [hV₀_apply]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (conj ⟪e₀, x⟫_ℂ • f₀) (uMap x₀)
        (by rw [inner_smul_left]; exact mul_eq_zero_of_right _ (huf₀_orth _))
      simp only [← sq, norm_smul, RCLike.norm_conj, hf₀, mul_one] at h; exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hV_sq, (hu_decomp x₀ (hx₀_orth x)).2, hpyth_e₀ x])
  have hV₀_inner := inner_antilinear_eq_of_norm_eq V₀ hV₀_norm
  have hΨ_e₀ : ∀ x : H, Ψ (rankOne ℂ x e₀) = rankOne ℂ f₀ (V₀ x) := fun x ↦ by
    set x₀ := x - ⟪e₀, x⟫_ℂ • e₀
    rw [hsplit_e₀ x, map_add, hsmul, hΨe₀, (hu_decomp x₀ (hx₀_orth x)).1]
    ext z
    rw [add_apply, smul_apply, rankOne_apply, rankOne_apply, rankOne_apply, hV₀_apply,
      inner_add_left, inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
      add_smul, smul_smul]
  have hV₀_surj : Function.Surjective V₀ := fun w ↦ by
    set c : ℂ := ⟪f₀, w⟫_ℂ; set w₀ : H := w - c • f₀
    set S : H →L[ℂ] H := Ψ.symm (rankOne ℂ f₀ w₀)
    have hS_eq : Ψ S = rankOne ℂ f₀ w₀ := Ψ.apply_symm_apply _
    have hPf₀_mul : Pf₀ * Ψ S = Ψ S := by rw [hS_eq, rankOne_mul_rankOne, hf₀_inner, one_smul]
    have hS_mul : Ψ S * Pf₀ = 0 := by
      rw [hS_eq, rankOne_mul_rankOne, show ⟪w₀, f₀⟫_ℂ = 0 by
        rw [← inner_conj_symm, hf₀_sub w, map_zero], zero_smul]
    set u' : H := (1 - Pe₀) (S.adjoint e₀); set v' : H := (1 - Pe₀) (S e₀)
    have hS_decomp : S = rankOne ℂ e₀ u' + rankOne ℂ v' e₀ :=
      rankOne_offDiag_decomp S (Ψ.injective (by rw [hjord, hΨe₀, hPf₀_mul, hS_mul, add_zero]))
        (Ψ.injective (by rw [htriple, hΨe₀, hPf₀_mul, hS_mul, map_zero]))
    have hΨS_eq : Ψ S = rankOne ℂ (V₀ u') f₀ + rankOne ℂ f₀ (V₀ v') := by
      rw [hS_decomp, map_add, ← adjoint_rankOne u' e₀, hadj, hΨ_e₀ u', adjoint_rankOne, hΨ_e₀ v']
    have hVu'_f₀ : ⟪V₀ u', f₀⟫_ℂ = 0 := by rw [← hV₀_e₀, hV₀_inner]; exact h1Pe₀_orth _
    have hadj_eq := congrArg ContinuousLinearMap.adjoint (hS_eq.symm.trans hΨS_eq)
    rw [map_add, adjoint_rankOne, adjoint_rankOne, adjoint_rankOne] at hadj_eq
    have hw₀_val : w₀ = V₀ v' := by
      have happ := congrArg (fun T : H →L[ℂ] H ↦ T f₀) hadj_eq
      rwa [add_apply, rankOne_apply, rankOne_apply, rankOne_apply, hf₀_inner, one_smul, one_smul,
        hVu'_f₀, zero_smul, zero_add] at happ
    refine ⟨conj c • e₀ + v', ?_⟩
    rw [map_add, map_smulₛₗ, hV₀_e₀, RingHomCompTriple.comp_apply, RingHom.id_apply, ← hw₀_val]
    simp [w₀]
  have hΨ_diag : ∀ x : H, Ψ (rankOne ℂ x x) = rankOne ℂ (V₀ x) (V₀ x) := fun x ↦ by
    set c : ℂ := ⟪e₀, x⟫_ℂ; set x₀ : H := x - c • e₀
    have hΨx₀ : Ψ (rankOne ℂ x₀ x₀) = rankOne ℂ (V₀ x₀) (V₀ x₀) := by
      rw [rankOne_self_eq_jordan_sub he₀_inner, map_sub, hjord, hadj, hsmul, hΨ_e₀ x₀, hΨe₀,
        adjoint_rankOne, rankOne_mul_rankOne, rankOne_mul_rankOne, hf₀_inner, one_smul,
        hV₀_inner, add_comm, add_sub_cancel_right]
    have hx_eq : x = c • e₀ + x₀ := by simp [x₀]
    have hVx : V₀ x = conj c • f₀ + V₀ x₀ := by rw [← hV₀_e₀, ← map_smulₛₗ, ← map_add, ← hx_eq]
    conv_lhs => rw [hx_eq]
    rw [rankOne_add_smul_self, map_add, map_add, map_add, hsmul, hsmul, hsmul, hadj, hΨe₀,
      hΨ_e₀ x₀, hΨx₀, hVx, rankOne_add_smul_self, adjoint_rankOne, adjoint_rankOne,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (conj c) c]; abel
  obtain ⟨V, hV⟩ := jordan_equiv_of_rankOne_e₀ Ψ hsmul hjord V₀ hV₀_norm hV₀_surj hΨ_diag
  refine ⟨V, fun A ↦ ?_⟩
  set B : H →L[ℂ] H := (V.symm : H →L⋆[ℂ] H).comp ((Ψ A).comp (V : H →L⋆[ℂ] H))
  suffices hBA : B = A.adjoint by
    ext z; simpa [B] using congrArg (fun T : H →L[ℂ] H ↦ V (T (V.symm z))) hBA
  refine eq_of_inner_apply_self_eq fun x hx ↦ ?_
  simp only [B, comp_apply, LinearIsometryEquiv.coe_coe'']
  have h1 := inner_antilinearIsometryEquiv_map_map V x (V.symm (Ψ A (V x)))
  rw [V.apply_symm_apply, (hV x).2 A hx] at h1
  rw [adjoint_inner_right, ← inner_conj_symm x (V.symm (Ψ A (V x))), ← h1, inner_conj_symm]

/-- Classification of surjective `ℂ`-linear Jordan `*-`automorphisms on `H →L[ℂ] H`. -/
private lemma unitary_or_antiunitary_of_jordan_star_aut [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hadj : ∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint)
    (hpos : ∀ A : H →L[ℂ] H, 0 ≤ Ψ A ↔ 0 ≤ A)
    (hproj : ∀ P : H →L[ℂ] H, IsStarProjection (Ψ P) ↔ IsStarProjection P)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A) :
    (∃ U : H ≃ₗᵢ[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H))) ∨
    (∃ V : H ≃ₗᵢ⋆[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (V : H →L⋆[ℂ] H).comp (A.adjoint.comp (V.symm : H →L⋆[ℂ] H))) := by
  have ⟨hsq, htriple⟩ := jordan_triple_of_jordan Ψ hsmul hjord
  obtain ⟨e_raw, he_ne⟩ := exists_ne (0 : H)
  set e₀ : H := (‖e_raw‖⁻¹ : ℂ) • e_raw
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he_ne)]
  set Pe₀ : H →L[ℂ] H := rankOne ℂ e₀ e₀
  have hPe₀ : IsStarProjection Pe₀ := isStarProjection_rankOne_self he₀
  have hPe₀0 : Pe₀ ≠ 0 := rankOne_self_ne_zero he₀
  obtain ⟨f₀, hf₀, hΨe₀⟩ : ∃ v : H, ‖v‖ = 1 ∧ Ψ Pe₀ = rankOne ℂ v v := by
    rw [← isStarProjection_minimal_iff_rankOne (Ψ Pe₀) ((hproj Pe₀).mpr hPe₀)
      (fun h0 ↦ hPe₀0 (Ψ.injective (h0.trans (map_zero Ψ).symm)))]
    intro Q hQ hPQ; set R : H →L[ℂ] H := Ψ.symm Q; have hR_eq : Ψ R = Q := Ψ.apply_symm_apply Q
    have hRP : R ≤ Pe₀ := by
      rw [← sub_nonneg, ← hpos, map_sub, hR_eq, sub_nonneg]; exact hPQ
    rcases (isStarProjection_minimal_iff_rankOne Pe₀ hPe₀ hPe₀0).mpr ⟨e₀, he₀, rfl⟩ R
      ((hproj R).mp (hR_eq.symm ▸ hQ)) hRP with h0 | hPeq
    · left; rw [← hR_eq, h0, map_zero]
    · right; rw [← hR_eq, hPeq]
  set Pf₀ : H →L[ℂ] H := rankOne ℂ f₀ f₀
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
  have hf₀_inner : ⟪f₀, f₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf₀]; norm_num
  let vMap : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ (1 - Pf₀) (Ψ (rankOne ℂ x e₀) f₀)
      map_add' := fun _ _ ↦ by simp only [map_add, add_apply]
      map_smul' := fun _ _ ↦ by simp only [map_smul, hsmul, smul_apply, RingHom.id_apply] }
  let uMap : H →ₛₗ[starRingEnd ℂ] H :=
    { toFun := fun x ↦ (1 - Pf₀) ((Ψ (rankOne ℂ x e₀)).adjoint f₀)
      map_add' := fun _ _ ↦ by simp only [map_add, add_apply]
      map_smul' := fun _ _ ↦ by simp only [map_smul, hsmul, map_smulₛₗ, smul_apply] }
  have h1Pf₀_orth : ∀ z : H, ⟪f₀, (1 - Pf₀) z⟫_ℂ = 0 := fun z ↦ by
    simp only [sub_apply, one_def, id_apply, Pf₀, rankOne_apply, inner_sub_right,
      inner_smul_right, hf₀_inner, mul_one, sub_self]
  have h_decomp_Tx : ∀ x : H, ⟪e₀, x⟫_ℂ = 0 →
      Ψ (rankOne ℂ x e₀) = rankOne ℂ f₀ (uMap x) + rankOne ℂ (vMap x) f₀ ∧
      (uMap x = 0 ∨ vMap x = 0) ∧ ‖uMap x‖ ^ 2 + ‖vMap x‖ ^ 2 = ‖x‖ ^ 2 := fun x hx ↦ by
    set R : H →L[ℂ] H := rankOne ℂ x e₀; set T : H →L[ℂ] H := Ψ R
    have hPe₀_mul : Pe₀ * R = 0 := by rw [rankOne_mul_rankOne, hx, zero_smul]
    have hR_mul : R * Pe₀ = R := by rw [rankOne_mul_rankOne, he₀_inner, one_smul]
    have hT_eq : T = rankOne ℂ f₀ (uMap x) + rankOne ℂ (vMap x) f₀ := rankOne_offDiag_decomp T
      (by have := (hjord Pe₀ R).symm; rwa [hΨe₀, hPe₀_mul, hR_mul, zero_add] at this)
      (by have := (htriple Pe₀ R).symm; rwa [hΨe₀, hPe₀_mul, zero_mul, map_zero] at this)
    set u : H := uMap x; set v : H := vMap x
    have hu_orth : ⟪f₀, u⟫_ℂ = 0 := h1Pf₀_orth _; have hv_orth : ⟪f₀, v⟫_ℂ = 0 := h1Pf₀_orth _
    have hu_f₀ : ⟪u, f₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hu_orth, map_zero]
    have hv_f₀ : ⟪v, f₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hv_orth, map_zero]
    have hT2_exp : ⟪u, v⟫_ℂ • Pf₀ + rankOne ℂ v u = 0 := by
      rw [← show T * T = ⟪u, v⟫_ℂ • Pf₀ + rankOne ℂ v u by
          rw [hT_eq, mul_add, add_mul, add_mul, rankOne_mul_rankOne, rankOne_mul_rankOne,
            rankOne_mul_rankOne, rankOne_mul_rankOne, hu_f₀, hv_orth, hf₀_inner,
            zero_smul, zero_smul, one_smul, zero_add, add_zero, add_comm],
        ← hsq R, rankOne_mul_rankOne, hx, zero_smul, map_zero]
    have huv_or : u = 0 ∨ v = 0 := by
      have hTu := congrArg (fun S : H →L[ℂ] H ↦ S u) hT2_exp
      simp only [add_apply, smul_apply, Pf₀, rankOne_apply, hu_orth, zero_smul, smul_zero,
        zero_add, inner_self_eq_norm_sq_to_K, zero_apply] at hTu
      rcases smul_eq_zero.mp hTu with h | h
      · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp
          (by rw [Complex.ofReal_pow]; exact h))))
      · exact Or.inr h
    have hnorm_sum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
      have hRR : R.adjoint * R + R * R.adjoint = ((‖x‖ ^ 2 : ℝ) : ℂ) • Pe₀ + rankOne ℂ x x := by
        rw [adjoint_rankOne, rankOne_mul_rankOne, rankOne_mul_rankOne, he₀_inner, one_smul,
          inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      have hTT := hjord R.adjoint R; rw [hadj, hRR, map_add, hsmul, hΨe₀] at hTT
      have hTT_exp : T.adjoint * T + T * T.adjoint =
          ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) • Pf₀ + (rankOne ℂ u u + rankOne ℂ v v) := by
        rw [show T.adjoint = rankOne ℂ u f₀ + rankOne ℂ f₀ v by
          rw [hT_eq, map_add, adjoint_rankOne, adjoint_rankOne], hT_eq]
        simp only [mul_add, add_mul, rankOne_mul_rankOne, hu_orth, hv_orth, hu_f₀, hv_f₀,
          hf₀_inner, zero_smul, one_smul, inner_self_eq_norm_sq_to_K, Complex.ofReal_add,
          Complex.ofReal_pow, add_smul, Pf₀, zero_add, add_zero]
        module
      have hPx_orth : Pe₀ * rankOne ℂ x x = 0 := by rw [rankOne_mul_rankOne, hx, zero_smul]
      have hxP_orth : rankOne ℂ x x * Pe₀ = 0 := by
        have := congrArg star hPx_orth
        rwa [star_mul, hPe₀.isSelfAdjoint.star_eq,
          (isPositive_rankOne_self x).isSelfAdjoint.star_eq, star_zero] at this
      have hf₀_Ψx : ⟪f₀, Ψ (rankOne ℂ x x) f₀⟫_ℂ = 0 := by
        have hJ_x : Pf₀ * Ψ (rankOne ℂ x x) + Ψ (rankOne ℂ x x) * Pf₀ = 0 := by
          have := (hjord Pe₀ (rankOne ℂ x x)).symm
          rwa [hΨe₀, hPx_orth, hxP_orth, add_zero, map_zero] at this
        have hval := congrArg (fun S : H →L[ℂ] H ↦ ⟪f₀, S f₀⟫_ℂ) hJ_x
        rw [add_apply, mul_def, mul_def, comp_apply, comp_apply, rankOne_apply, rankOne_apply,
          hf₀_inner, one_smul, inner_add_right, inner_smul_right, hf₀_inner, mul_one, zero_apply,
          inner_zero_right] at hval
        exact (mul_eq_zero.mp (show (2 : ℂ) * ⟪f₀, Ψ (rankOne ℂ x x) f₀⟫_ℂ = 0 by
          linear_combination hval)).resolve_left (by norm_num)
      have hinner_eq := congrArg (fun S : H →L[ℂ] H ↦ ⟪f₀, S f₀⟫_ℂ) hTT.symm
      rw [hTT_exp] at hinner_eq
      simp only [add_apply, smul_apply, Pf₀, rankOne_apply, hu_f₀, hv_f₀, zero_smul, add_zero,
        hf₀_inner, one_smul, inner_add_right, inner_smul_right, mul_one, hf₀_Ψx] at hinner_eq
      exact Complex.ofReal_inj.mp hinner_eq
    exact ⟨hT_eq, huv_or, hnorm_sum⟩
  have hdich : (∀ x : H, ⟪e₀, x⟫_ℂ = 0 → uMap x = 0) ∨
      (∀ x : H, ⟪e₀, x⟫_ℂ = 0 → vMap x = 0) := by
    by_contra hnot; push Not at hnot
    obtain ⟨⟨x, hx_orth, hx_u⟩, ⟨y, hy_orth, hy_v⟩⟩ := hnot
    have hx_v : vMap x = 0 := ((h_decomp_Tx x hx_orth).2.1).resolve_left hx_u
    have hy_u : uMap y = 0 := ((h_decomp_Tx y hy_orth).2.1).resolve_right hy_v
    have hxy_or := (h_decomp_Tx (x + y) (by rw [inner_add_right, hx_orth, hy_orth, add_zero])).2.1
    rw [map_add, map_add, hy_u, add_zero, hx_v, zero_add] at hxy_or
    exact hxy_or.elim hx_u hy_v
  rcases hdich with hu0 | hv0
  · refine Or.inl (exists_unitary_conj_of_peirce_linear Ψ hsmul hadj hjord htriple he₀ hf₀ hΨe₀
      vMap (fun _ ↦ h1Pf₀_orth _) fun x hx ↦ ?_)
    obtain ⟨h1, -, h3⟩ := h_decomp_Tx x hx
    rw [hu0 x hx, map_zero, zero_add] at h1
    rw [hu0 x hx, norm_zero, sq, zero_mul, zero_add] at h3
    exact ⟨h1, h3⟩
  · refine Or.inr (exists_antiunitary_adjoint_conj_of_peirce_antilinear Ψ hsmul hadj hjord htriple
      he₀ hf₀ hΨe₀ uMap (fun _ ↦ h1Pf₀_orth _) fun x hx ↦ ?_)
    obtain ⟨h1, -, h3⟩ := h_decomp_Tx x hx
    rw [hv0 x hx, map_zero, zero_apply, add_zero] at h1
    rw [hv0 x hx, norm_zero, zero_pow two_ne_zero, add_zero] at h3
    exact ⟨h1, h3⟩

/-- **Classification of unital order isomorphisms on self-adjoint operators**: every continuous
`ℝ`-linear bijection `Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H)` fixing `1` and
preserving and reflecting the Loewner positive cone (`0 ≤ (Φ A : H →L[ℂ] H) ↔ 0 ≤ (A : H →L[ℂ] H)`)
is implemented by either a unitary `V : H ≃ₗᵢ[ℂ] H` or an antiunitary `U : H ≃ₗᵢ⋆[ℂ] H`. -/
theorem selfAdjoint_orderIso_classification
    (Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H))
    (h1 : Φ 1 = 1)
    (hord : ∀ A : selfAdjoint (H →L[ℂ] H), 0 ≤ (Φ A : H →L[ℂ] H) ↔ 0 ≤ (A : H →L[ℂ] H)) :
    (∃ V : H ≃ₗᵢ[ℂ] H, ∀ A : selfAdjoint (H →L[ℂ] H),
      (Φ A : H →L[ℂ] H) = (V : H →L[ℂ] H).comp ((A : H →L[ℂ] H).comp (V.symm : H →L[ℂ] H))) ∨
    (∃ U : H ≃ₗᵢ⋆[ℂ] H, ∀ A : selfAdjoint (H →L[ℂ] H),
      (Φ A : H →L[ℂ] H) = (U : H →L⋆[ℂ] H).comp ((A : H →L[ℂ] H).comp (U.symm : H →L⋆[ℂ] H))) := by
  by_cases hH : Subsingleton H
  · exact Or.inl ⟨LinearIsometryEquiv.refl ℂ H, fun _ ↦ Subsingleton.elim _ _⟩
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
  obtain ⟨Ψ, hΨ_sa, hΨ_smul, hΨ_adj, hΨ_pos, hproj, hjord⟩ :=
    exists_jordan_star_aut_of_selfAdjoint_orderIso Φ h1 hord
  rcases unitary_or_antiunitary_of_jordan_star_aut Ψ hΨ_smul hΨ_adj hΨ_pos hproj hjord with
    ⟨V, hV⟩ | ⟨U, hU⟩
  · refine Or.inl ⟨V, fun A ↦ ?_⟩
    rw [← hΨ_sa A]; exact hV (A : H →L[ℂ] H)
  · refine Or.inr ⟨U, fun A ↦ ?_⟩
    rw [← hΨ_sa A]; have h := hU (A : H →L[ℂ] H); rwa [A.2.adjoint_eq] at h

end OrderIso

/-! ### Li–Rodman–Šemrl Classification Theorem -/

section LiRodmanSemrl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Build a continuous linear equivalence `H ≃L[ℂ] H` from a unit in `H →L[ℂ] H`. -/
private noncomputable def continuousLinearEquivOfIsUnit {S : H →L[ℂ] H} (hS : IsUnit S) :
    H ≃L[ℂ] H :=
  let u := hS.unit
  { toLinearEquiv :=
      { toFun := u.val, invFun := u.inv, map_add' := u.val.map_add, map_smul' := u.val.map_smul
        left_inv := fun x ↦ by
          have h := congrArg (fun T : H →L[ℂ] H ↦ T x) u.inv_mul
          rw [mul_def, comp_apply, one_def, id_apply] at h; exact h
        right_inv := fun x ↦ by
          have h := congrArg (fun T : H →L[ℂ] H ↦ T x) u.mul_inv
          rw [mul_def, comp_apply, one_def, id_apply] at h; exact h }
    continuous_toFun := u.val.continuous, continuous_invFun := u.inv.continuous }

/-- A unitary `V : H ≃ₗᵢ[ℂ] H` satisfies `(V : H →L[ℂ] H).adjoint = (V.symm : H →L[ℂ] H)`. -/
private lemma adjoint_coe_linearIsometryEquiv (V : H ≃ₗᵢ[ℂ] H) :
    (V : H →L[ℂ] H).adjoint = (V.symm : H →L[ℂ] H) := by
  ext y; refine ext_inner_left ℂ fun x ↦ ?_
  rw [adjoint_inner_right, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_coe'',
    ← V.inner_map_map x (V.symm y), V.apply_symm_apply]

/-- **Li–Rodman–Šemrl classification of invertibility-preserving maps on self-adjoint operators**:
on a complex Hilbert space `H`, every continuous `ℝ`-linear bijection
`Ψ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H)` preserving invertibility in the
forward direction (`IsUnit (A : H →L[ℂ] H) → IsUnit (Ψ A : H →L[ℂ] H)`) has the form
`Ψ A = ε • (T ∘ A ∘ T†)` or `Ψ A = ε • (T ∘ J ∘ A ∘ J ∘ T†)` for some sign `ε ∈ {1, -1}`,
bounded linear automorphism `T : H ≃L[ℂ] H`, and involutive Hilbert conjugation
`J : H ≃ₗᵢ⋆[ℂ] H`. -/
theorem selfAdjoint_invertibilityPreserver_classification
    (Ψ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H))
    (hΨ : ∀ A : selfAdjoint (H →L[ℂ] H),
      IsUnit (A : H →L[ℂ] H) → IsUnit (Ψ A : H →L[ℂ] H)) :
    ∃ (ε : ℝ) (T : H ≃L[ℂ] H), (ε = 1 ∨ ε = -1) ∧
      ((∀ A : selfAdjoint (H →L[ℂ] H),
          (Ψ A : H →L[ℂ] H) =
            ε • ((T : H →L[ℂ] H).comp ((A : H →L[ℂ] H).comp (T : H →L[ℂ] H).adjoint))) ∨
       (∃ J : H ≃ₗᵢ⋆[ℂ] H, (∀ x, J (J x) = x) ∧
          ∀ A : selfAdjoint (H →L[ℂ] H),
            (Ψ A : H →L[ℂ] H) =
              ε • ((T : H →L[ℂ] H).comp
                (((J : H →L⋆[ℂ] H).comp ((A : H →L[ℂ] H).comp (J : H →L⋆[ℂ] H))).comp
                  (T : H →L[ℂ] H).adjoint)))) := by
  obtain ⟨ε, hε, hC_sp⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      IsStrictlyPositive (ε • (Ψ 1 : H →L[ℂ] H)) := by
    rcases isStrictlyPositive_or_neg_of_invertibilityPreserver Ψ hΨ with hpos | hneg
    · exact ⟨1, Or.inl rfl, by rwa [one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rwa [neg_one_smul]⟩
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let C : H →L[ℂ] H := ε • (Ψ 1 : H →L[ℂ] H)
  let S : H →L[ℂ] H := C ^ ((1 / 2 : ℝ)); let Sinv : H →L[ℂ] H := C ^ (-(1 / 2 : ℝ))
  have hS_sp : IsStrictlyPositive S := IsStrictlyPositive.rpow C (1 / 2) hC_sp
  have hSinv_sp : IsStrictlyPositive Sinv := IsStrictlyPositive.rpow C (-(1 / 2)) hC_sp
  have hS_sa : IsSelfAdjoint S := hS_sp.isSelfAdjoint
  have hSinv_sa : IsSelfAdjoint Sinv := hSinv_sp.isSelfAdjoint
  have hS_Sinv : S * Sinv = 1 := by
    simpa [S, Sinv] using CFC.rpow_mul_rpow_neg (a := C) (1 / 2) hC_sp
  have hSinv_S : Sinv * S = 1 := by
    simpa [S, Sinv] using CFC.rpow_neg_mul_rpow (a := C) (1 / 2) hC_sp
  have hconj_sa : ∀ {P X : H →L[ℂ] H}, IsSelfAdjoint P → IsSelfAdjoint X →
      IsSelfAdjoint (P * X * P) := fun {P X} hP hX ↦ by
    change star (P * X * P) = P * X * P
    rw [star_mul, star_mul, hP.star_eq, hX.star_eq, ← mul_assoc]
  have hsmul_sa : ∀ (r : ℝ) {X : H →L[ℂ] H}, IsSelfAdjoint X → IsSelfAdjoint (r • X) :=
    fun r {X} hX ↦ by
      change star ((r : ℂ) • X) = (r : ℂ) • X
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, hX.star_eq]
  have hcancel : ∀ X : H →L[ℂ] H, ε • (S * (Sinv * (ε • X) * Sinv) * S) = X := fun X ↦ by
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hε_sq, one_smul]
    calc S * (Sinv * X * Sinv) * S = (S * Sinv) * X * (Sinv * S) := by simp only [mul_assoc]
      _ = X := by rw [hS_Sinv, hSinv_S, one_mul, mul_one]
  let Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H) :=
    { toFun := fun A ↦ ⟨Sinv * (ε • (Ψ A : H →L[ℂ] H)) * Sinv,
        hconj_sa hSinv_sa (hsmul_sa ε (Ψ A).2)⟩
      invFun := fun B ↦ Ψ.symm ⟨ε • (S * (B : H →L[ℂ] H) * S),
        hsmul_sa ε (hconj_sa hS_sa B.2)⟩
      map_add' := fun A B ↦ Subtype.ext <| by
        change Sinv * (ε • (Ψ (A + B) : H →L[ℂ] H)) * Sinv =
          Sinv * (ε • (Ψ A : H →L[ℂ] H)) * Sinv + Sinv * (ε • (Ψ B : H →L[ℂ] H)) * Sinv
        rw [Ψ.map_add, AddSubgroup.coe_add, smul_add, mul_add, add_mul]
      map_smul' := fun r A ↦ Subtype.ext <| by
        change Sinv * (ε • (Ψ (r • A) : H →L[ℂ] H)) * Sinv =
          r • (Sinv * (ε • (Ψ A : H →L[ℂ] H)) * Sinv)
        rw [Ψ.map_smul, selfAdjoint.val_smul, smul_comm ε r, mul_smul_comm, smul_mul_assoc]
      left_inv := fun A ↦ by
        apply Ψ.injective; rw [Ψ.apply_symm_apply]; exact Subtype.ext (hcancel _)
      right_inv := fun B ↦ Subtype.ext <| by
        change Sinv * (ε • (Ψ (Ψ.symm ⟨ε • (S * (B : H →L[ℂ] H) * S), _⟩) : H →L[ℂ] H)) * Sinv =
          (B : H →L[ℂ] H)
        rw [Ψ.apply_symm_apply]
        change Sinv * (ε • (ε • (S * (B : H →L[ℂ] H) * S))) * Sinv = (B : H →L[ℂ] H)
        rw [smul_smul, hε_sq, one_smul]
        calc Sinv * (S * (B : H →L[ℂ] H) * S) * Sinv
            = (Sinv * S) * (B : H →L[ℂ] H) * (S * Sinv) := by simp only [mul_assoc]
          _ = (B : H →L[ℂ] H) := by rw [hSinv_S, hS_Sinv, one_mul, mul_one]
      continuous_toFun := continuous_induced_rng.mpr <|
        (continuous_const.mul ((continuous_const (y := ε)).smul
          (continuous_subtype_val.comp Ψ.continuous))).mul continuous_const
      continuous_invFun := Ψ.symm.continuous.comp <| continuous_induced_rng.mpr <|
        (continuous_const (y := ε)).smul
          ((continuous_const.mul continuous_subtype_val).mul continuous_const) }
  have hΦ1 : Φ 1 = 1 := Subtype.ext (CFC.conjugate_rpow_neg_one_half C hC_sp)
  have hΦ_unit : ∀ A : selfAdjoint (H →L[ℂ] H),
      IsUnit (A : H →L[ℂ] H) → IsUnit (Φ A : H →L[ℂ] H) := fun A hA ↦ by
    change IsUnit (Sinv * (ε • (Ψ A : H →L[ℂ] H)) * Sinv)
    have hεA : IsUnit (ε • (Ψ A : H →L[ℂ] H)) := by
      rcases hε with rfl | rfl
      · rw [one_smul]; exact hΨ A hA
      · rw [neg_one_smul]; exact (hΨ A hA).neg
    exact (hSinv_sp.isUnit.mul hεA).mul hSinv_sp.isUnit
  have hΦ_ord := nonneg_iff_of_unital_invertibilityPreserver Φ hΦ1 hΦ_unit
  have hΨ_from_Φ : ∀ A : selfAdjoint (H →L[ℂ] H),
      (Ψ A : H →L[ℂ] H) = ε • (S * (Φ A : H →L[ℂ] H) * S) := fun A ↦ (hcancel _).symm
  let Se : H ≃L[ℂ] H := continuousLinearEquivOfIsUnit hS_sp.isUnit
  rcases selfAdjoint_orderIso_classification Φ hΦ1 hΦ_ord with ⟨V, hV⟩ | ⟨U, hU⟩
  · let T : H ≃L[ℂ] H := V.toContinuousLinearEquiv.trans Se
    have hT_coe : (T : H →L[ℂ] H) = S * (V : H →L[ℂ] H) := by ext x; rfl
    have hT_adj : (T : H →L[ℂ] H).adjoint = (V.symm : H →L[ℂ] H) * S := by
      rw [hT_coe, mul_def, adjoint_comp, hS_sa.adjoint_eq, adjoint_coe_linearIsometryEquiv, mul_def]
    refine ⟨ε, T, hε, Or.inl fun A ↦ ?_⟩
    rw [hΨ_from_Φ A, hV A]; congr 1; rw [hT_adj, hT_coe]; simp only [mul_def, comp_assoc]
  · obtain ⟨J, hJJ⟩ := exists_hilbertConjugation H
    let W : H ≃ₗᵢ[ℂ] H := J.trans U
    let T : H ≃L[ℂ] H := W.toContinuousLinearEquiv.trans Se
    have hT_coe : (T : H →L[ℂ] H) = S * (W : H →L[ℂ] H) := by ext x; rfl
    have hT_adj : (T : H →L[ℂ] H).adjoint = (W.symm : H →L[ℂ] H) * S := by
      rw [hT_coe, mul_def, adjoint_comp, hS_sa.adjoint_eq, adjoint_coe_linearIsometryEquiv, mul_def]
    refine ⟨ε, T, hε, Or.inr ⟨J, hJJ, fun A ↦ ?_⟩⟩
    rw [hΨ_from_Φ A, hU A]; congr 1; rw [hT_adj, hT_coe]
    ext x
    have hJW : ∀ y : H, J (W.symm y) = U.symm y := fun y ↦ by
      have h1 : W (W.symm y) = y := W.apply_symm_apply y
      have h2 : U (J (W.symm y)) = y := h1
      exact U.injective (h2.trans (U.apply_symm_apply y).symm)
    simp only [mul_def, comp_apply, LinearIsometryEquiv.coe_coe'', hJW, W,
      LinearIsometryEquiv.trans_apply, hJJ]

end LiRodmanSemrl

/-! ### Positive and Negative Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private noncomputable def conjFinTwo :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  invFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))‖ = ‖x‖
    simp only [PiLp.norm_eq_of_L2, RCLike.norm_conj]

/-- Positive witness: `EuclideanSpace ℂ (Fin 2)` has `Module.rank ℂ ≥ 2`, and antiunitary
conjugation `A ↦ J A J` induces a continuous `ℝ`-linear bijection on `selfAdjoint` preserving
invertibility (realizing the antiunitary branch of Li–Rodman–Šemrl's theorem). -/
theorem exists_antiunitary_selfAdjoint_invertibilityPreserver_finTwo :
    2 ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) ∧
    ∃ Ψ : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃L[ℝ]
        selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∀ A : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        IsUnit (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →
        IsUnit (Ψ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  have hrank : 2 ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hJJ : ∀ x : EuclideanSpace ℂ (Fin 2), conjFinTwo (conjFinTwo x) = x :=
    fun _ ↦ by ext i; simp [conjFinTwo]
  let Jclm : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) := conjFinTwo
  let conjOp : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := fun A ↦ Jclm.comp (A.comp Jclm)
  have hconj_sa : ∀ A : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint (conjOp A.1) := fun A ↦ by
    change star (conjOp A.1) = conjOp A.1; rw [star_eq_adjoint]
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [adjoint_inner_right]; simp only [conjOp, comp_apply, Jclm, LinearIsometryEquiv.coe_coe'']
    conv_lhs => rw [← hJJ y]
    conv_rhs => rw [← hJJ x]
    rw [inner_antilinearIsometryEquiv_map_map conjFinTwo,
      inner_antilinearIsometryEquiv_map_map conjFinTwo]
    exact (A.2.isSymmetric.apply_clm (conjFinTwo y) (conjFinTwo x)).symm
  have hconj_smul : ∀ (r : ℝ) (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      conjOp (r • A) = r • conjOp A := fun r A ↦ ContinuousLinearMap.ext fun x ↦ by
    change conjFinTwo ((r : ℂ) • A (conjFinTwo x)) = (r : ℂ) • conjFinTwo (A (conjFinTwo x))
    rw [map_smulₛₗ, Complex.conj_ofReal]
  have hconj_cont : Continuous conjOp := by
    let L : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℝ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      { toFun := conjOp, map_add' := fun _ _ ↦ by ext x; simp [conjOp]
        map_smul' := hconj_smul }
    exact AddMonoidHomClass.continuous_of_bound L 1 fun A ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
      change ‖conjFinTwo (A (conjFinTwo x))‖ ≤ ‖A‖ * ‖x‖
      rw [conjFinTwo.norm_map, ← conjFinTwo.norm_map x]; exact A.le_opNorm _
  let Ψ : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃L[ℝ]
      selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun A ↦ ⟨conjOp A.1, hconj_sa A⟩, invFun := fun A ↦ ⟨conjOp A.1, hconj_sa A⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext x; simp [conjOp]
      map_smul' := fun r A ↦ Subtype.ext (hconj_smul r A.1)
      left_inv := fun _ ↦ Subtype.ext <| by ext x; simp [conjOp, Jclm, hJJ]
      right_inv := fun _ ↦ Subtype.ext <| by ext x; simp [conjOp, Jclm, hJJ]
      continuous_toFun := Continuous.subtype_mk (hconj_cont.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (hconj_cont.comp continuous_subtype_val) _ }
  refine ⟨hrank, Ψ, fun A ⟨u, hu⟩ ↦ isUnit_iff_exists.mpr ⟨conjOp (↑u⁻¹ : _ →L[ℂ] _), ?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    change conjFinTwo (A.1 (conjFinTwo (conjFinTwo ((↑u⁻¹ : _ →L[ℂ] _) (conjFinTwo x))))) = x
    have h := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ ↦ T (conjFinTwo x)) u.mul_inv
    rw [mul_def, comp_apply, hu, one_def, id_apply] at h; rw [hJJ, h, hJJ]
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    change conjFinTwo ((↑u⁻¹ : _ →L[ℂ] _) (conjFinTwo (conjFinTwo (A.1 (conjFinTwo x))))) = x
    have h := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ ↦ T (conjFinTwo x)) u.inv_mul
    rw [mul_def, comp_apply, hu, one_def, id_apply] at h; rw [hJJ, h, hJJ]

/-- Negative/sharpness witness: on `EuclideanSpace ℂ (Fin 2)`, there exists a continuous
`ℝ`-linear bijection on `selfAdjoint` that fails to preserve invertibility (a transvection
sending `1` to a rank-one projection). -/
theorem exists_selfAdjoint_equiv_not_invertibilityPreserver_finTwo :
    ∃ Ψ : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃L[ℝ]
        selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ¬ ∀ A : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        IsUnit (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →
        IsUnit (Ψ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_in : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; norm_num
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e₀ e₀
  let Q₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 - P₀
  have hQ₀_sa : IsSelfAdjoint Q₀ :=
    (IsSelfAdjoint.one (R := _)).sub (isStarProjection_rankOne_self he₀_norm).isSelfAdjoint
  have hQ₀_e₀ : Q₀ e₀ = 0 := by
    change e₀ - ⟪e₀, e₀⟫_ℂ • e₀ = 0; rw [he₀_in, one_smul, sub_self]
  let f : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) → ℝ :=
    fun A ↦ (⟪e₀, A e₀⟫_ℂ).re
  have hf_cont : Continuous f := Complex.continuous_re.comp
    (continuous_const.inner (ContinuousLinearMap.apply ℂ _ e₀).continuous)
  have hf_Q₀ : f Q₀ = 0 := by simp [f, hQ₀_e₀]
  have hf_add : ∀ A B, f (A + B) = f A + f B := fun _ _ ↦ by
    simp only [f, add_apply, inner_add_right, Complex.add_re]
  have hf_smul : ∀ (r : ℝ) A, f (r • A) = r * f A := fun r A ↦ by
    change (⟪e₀, (r : ℂ) • A e₀⟫_ℂ).re = r * (⟪e₀, A e₀⟫_ℂ).re
    rw [inner_smul_right, Complex.re_ofReal_mul]
  have hsmul_sa : ∀ r : ℝ, IsSelfAdjoint (r • Q₀) := fun r ↦ by
    change star ((r : ℂ) • Q₀) = (r : ℂ) • Q₀
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hQ₀_sa.star_eq]
  let Ψ : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃L[ℝ]
      selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun A ↦ ⟨A.1 - f A.1 • Q₀, A.2.sub (hsmul_sa (f A.1))⟩
      invFun := fun B ↦ ⟨B.1 + f B.1 • Q₀, B.2.add (hsmul_sa (f B.1))⟩
      map_add' := fun A B ↦ Subtype.ext <| by
        change (A.1 + B.1) - f (A.1 + B.1) • Q₀ = (A.1 - f A.1 • Q₀) + (B.1 - f B.1 • Q₀)
        rw [hf_add, add_smul]; abel
      map_smul' := fun r A ↦ Subtype.ext <| by
        change r • A.1 - f (r • A.1) • Q₀ = r • (A.1 - f A.1 • Q₀)
        rw [hf_smul, mul_smul, ← smul_sub]
      left_inv := fun A ↦ Subtype.ext <| by
        change (A.1 - f A.1 • Q₀) + f (A.1 - f A.1 • Q₀) • Q₀ = A.1
        have hneg : f (-(f A.1 • Q₀)) = -f (f A.1 • Q₀) := by
          dsimp only [f]; rw [neg_apply, inner_neg_right, Complex.neg_re]
        rw [show f (A.1 - f A.1 • Q₀) = f A.1 by
          rw [sub_eq_add_neg, hf_add, hneg, hf_smul, hf_Q₀, mul_zero, neg_zero, add_zero],
          sub_add_cancel]
      right_inv := fun B ↦ Subtype.ext <| by
        change (B.1 + f B.1 • Q₀) - f (B.1 + f B.1 • Q₀) • Q₀ = B.1
        rw [show f (B.1 + f B.1 • Q₀) = f B.1 by rw [hf_add, hf_smul, hf_Q₀, mul_zero, add_zero],
          add_sub_cancel_right]
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.sub
          ((hf_cont.comp continuous_subtype_val).smul continuous_const)) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.add
          ((hf_cont.comp continuous_subtype_val).smul continuous_const)) _ }
  refine ⟨Ψ, fun h ↦ ?_⟩
  have h1_unit := h 1 isUnit_one
  have hΨ1 : (Ψ 1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = P₀ := by
    change (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) - f 1 • Q₀ = P₀
    rw [show f 1 = 1 by change (⟪e₀, e₀⟫_ℂ).re = 1; rw [he₀_in, Complex.one_re],
      one_smul, sub_sub_cancel]
  rw [hΨ1] at h1_unit
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) h0; simp [e₁] at this
  have hP₀e₁ : P₀ e₁ = 0 := by
    simp only [P₀, rankOne_apply, e₀, e₁]; rw [EuclideanSpace.inner_single_left]; simp
  obtain ⟨u, hu⟩ := h1_unit
  have hinv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ ↦ T e₁) u.inv_mul
  rw [mul_def, comp_apply, hu, hP₀e₁, map_zero, one_def, id_apply] at hinv
  exact he₁_ne hinv.symm

end Witnesses

end ContinuousLinearMap
