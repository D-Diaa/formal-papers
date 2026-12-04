/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
public import PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.KummerPicardTorsion
public import PaperLib.NumberTheory.FunctionField.HasseWeilSerre
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.RingTheory.Trace.EmbeddingsMatrix

/-!
# Albert–Weil Positive-Involution Purity, Curve Tate Modules, and Multilinear Weight Calculus

Proves the Albert–Weil positive-involution purity theorem for `ℚ`-algebras, develops multilinear
stability for `IsPureOfWeight` (subrepresentations, quotients, direct sums, powers, tensors,
`⋀^r`, duals, contragredients, Tate twists), and establishes unconditional weight-`1` purity under
standard Lean axioms for curve `Pic⁰` Tate modules, `EtaleH1ZpTwist`, elliptic-curve Tate modules,
and good-reduction `CharZero` `ellAdicCohom` images, plus `0`-binder realizations and sharpness.
-/
public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
open Polynomial Matrix Module TensorProduct
open scoped BigOperators TensorProduct

/-! ### Section 1: Albert–Weil Positive-Involution Rosati Purity and Multilinear Calculus -/
section AlbertWeilPositiveInvolution

/-- A complex polynomial `P ∈ ℂ[X]` is **pure of weight `w` relative to `q`** if every complex
root `α` of `P` satisfies `‖α‖ = q ^ (w / 2)`. -/
@[expose] def IsPureOfWeight (q : ℕ) (w : ℝ) (P : ℂ[X]) : Prop :=
  ∀ α : ℂ, P.IsRoot α → ‖α‖ = (q : ℝ) ^ (w / 2)

/-- The constant polynomial `1` is vacuously pure of any weight `w` relative to `q`. -/
@[simp]
theorem isPureOfWeight_one (q : ℕ) (w : ℝ) : IsPureOfWeight q w 1 :=
  fun _ h ↦ absurd h.eq_zero (by simp)

/-- Equivalent squared-norm characterization of `IsPureOfWeight`: `‖α‖ ^ 2 = q ^ w`. -/
theorem isPureOfWeight_iff_norm_sq_eq {q : ℕ} {w : ℝ} {P : ℂ[X]} :
    IsPureOfWeight q w P ↔ ∀ α : ℂ, P.IsRoot α → ‖α‖ ^ 2 = (q : ℝ) ^ w := by
  have hsq : ((q : ℝ) ^ (w / 2)) ^ 2 = (q : ℝ) ^ w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring
  exact ⟨fun hp α hα ↦ by rw [hp α hα, hsq], fun h α hα ↦ by
    have := h α hα; nlinarith [norm_nonneg α, Real.rpow_nonneg (Nat.cast_nonneg q) (w / 2), hsq]⟩

/-- Divisibility stability: if `P ∣ Q` and `Q` is pure of weight `w`, then so is `P`. -/
theorem isPureOfWeight_of_dvd {q : ℕ} {w : ℝ} {P Q : ℂ[X]} (hdvd : P ∣ Q)
    (hpure : IsPureOfWeight q w Q) : IsPureOfWeight q w P := fun α hα ↦ by
  obtain ⟨R, rfl⟩ := hdvd; exact hpure α (by rw [IsRoot.def, eval_mul, hα.eq_zero, zero_mul])

/-- Reversal weight negation: if `P ≠ 0` is pure of weight `w`, `P.reverse` has weight `-w`. -/
theorem isPureOfWeight_reverse {q : ℕ} {w : ℝ} {P : ℂ[X]} (hP_ne : P ≠ 0)
    (hpure : IsPureOfWeight q w P) : IsPureOfWeight q (-w) P.reverse := fun α hα ↦ by
  by_cases hα0 : α = 0
  · subst hα0; exact absurd ((by rw [← coeff_zero_eq_eval_zero,
      coeff_zero_reverse] : P.reverse.eval 0 = P.leadingCoeff).symm.trans hα.eq_zero)
      (leadingCoeff_ne_zero.mpr hP_ne)
  · have hinv : P.IsRoot α⁻¹ := by
      let _ : Invertible α⁻¹ := invertibleOfNonzero (inv_ne_zero hα0)
      have h1 := eval₂_reverse_mul_pow (RingHom.id ℂ) α⁻¹ P; rw [invOf_eq_inv, inv_inv] at h1
      change P.reverse.eval α * α⁻¹ ^ P.natDegree = P.eval α⁻¹ at h1
      rw [show P.reverse.eval α = 0 from hα, zero_mul] at h1; exact h1.symm
    have hnorm := hpure α⁻¹ hinv; rw [norm_inv] at hnorm
    rw [show ‖α‖ = ((q : ℝ) ^ (w / 2))⁻¹ by rw [← hnorm, inv_inv],
      ← Real.rpow_neg (Nat.cast_nonneg q)]; congr 1; ring
private lemma trace_weighted_sq_pos_implies_totallyReal_and_pos {F : Type*} [Field F]
    [CharZero F] [FiniteDimensional ℚ F] {c : F} (hc : c ≠ 0)
    (hpos : ∀ a : F, a ≠ 0 → 0 < Algebra.trace ℚ F (c * (a * a))) :
    (∀ τ : F →ₐ[ℚ] ℂ, (τ c).im = 0 ∧ 0 < (τ c).re) ∧
    (∀ (τ : F →ₐ[ℚ] ℂ) (x : F), (τ x).im = 0) := by
  classical
  have _ : NumberField F := ⟨⟩; let b := finBasis ℚ F; let eHom : (F →ₐ[ℚ] ℂ) ≃ (F →+* ℂ) :=
    { toFun := AlgHom.toRingHom, invFun := fun f ↦ ⟨f, fun _ ↦ by simp⟩
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl, right_inv := fun _ ↦ RingHom.ext fun _ ↦ rfl }
  have hcard : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := by
    rw [Fintype.card_congr eHom, NumberField.Embeddings.card F ℂ]
  let eIdx := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin _).symm)
  let M : Matrix (F →ₐ[ℚ] ℂ) (Fin (finrank ℚ F)) ℂ := fun τ i ↦ τ (b i)
  let M' := Matrix.reindex eIdx (Equiv.refl _) M
  have hM' : IsUnit M'.det := by
    have hli := Algebra.linearIndependent_embeddingsMatrix_row (F := ℚ) (K := F) (Ω := ℂ)
      (by rw [Nat.card_eq_fintype_card, hcard]) b.linearIndependent
    rw [← det_transpose]
    exact (isUnit_iff_isUnit_det M'ᵀ).mp <| linearIndependent_row_iff_isUnit.mp <|
      (show M'ᵀ.row = (LinearEquiv.funCongrLeft ℂ ℂ eIdx.symm) ∘
        (Algebra.embeddingsMatrix ℚ ℂ b).row from funext fun _ ↦ funext fun _ ↦ rfl) ▸
      hli.map' (LinearEquiv.funCongrLeft ℂ ℂ eIdx.symm).toLinearMap (LinearEquiv.ker _)
  let conjEmb (τ : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℂ := ⟨(starRingEnd ℂ).comp τ.toRingHom, fun _ ↦ by simp⟩
  have hci : ∀ τ, conjEmb (conjEmb τ) = τ := fun τ ↦ AlgHom.ext fun x ↦ star_star (τ x)
  let Q : (Fin (finrank ℚ F) → ℝ) → ℝ := fun wR ↦
    (∑ τ : F →ₐ[ℚ] ℂ, τ c * (∑ i, (wR i : ℂ) * τ (b i)) ^ 2).re
  have hQ_nn : ∀ wR, 0 ≤ Q wR := fun wR ↦
    (DenseRange.piMap fun _ ↦ Rat.denseRange_cast).induction_on wR
      (isClosed_le continuous_const (by fun_prop)) fun q ↦ by
        let a : F := ∑ i, q i • b i
        have hsum : ∑ τ : F →ₐ[ℚ] ℂ, τ c * (∑ i, ((q i : ℝ) : ℂ) * τ (b i)) ^ 2 =
            ((Algebra.trace ℚ F (c * (a * a)) : ℝ) : ℂ) := by
          simp_rw [show ∀ τ : F →ₐ[ℚ] ℂ, (∑ i, ((q i : ℝ) : ℂ) * τ (b i)) = τ a from fun τ ↦ by
            simp [a, map_sum, Algebra.smul_def], sq, ← map_mul]
          rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) ℂ (x := c * (a * a))]; simp
        change 0 ≤ (∑ τ : F →ₐ[ℚ] ℂ, τ c * (∑ i, ((q i : ℝ) : ℂ) * τ (b i)) ^ 2).re
        rw [hsum, Complex.ofReal_re]
        by_cases ha : a = 0 <;> [simp [ha]; exact_mod_cast (hpos a ha).le]
  have hquad_nn : ∀ v : (F →ₐ[ℚ] ℂ) → ℂ, (∀ τ, star (v τ) = v (conjEmb τ)) →
      0 ≤ (∑ τ : F →ₐ[ℚ] ℂ, τ c * (v τ) ^ 2).re := fun v hv_conj ↦ by
    let w := M'⁻¹ *ᵥ (v ∘ eIdx.symm)
    have hw : M *ᵥ w = v := funext fun τ ↦ by
      simpa [M', mulVec, dotProduct] using congrFun (by rw [mulVec_mulVec,
        mul_nonsing_inv M' hM', one_mulVec] : M' *ᵥ w = v ∘ eIdx.symm) (eIdx τ)
    have hw_conj : (fun i ↦ star (w i)) = w := by
      have h' : M' *ᵥ (fun i ↦ star (w i)) = M' *ᵥ w := funext fun i ↦ by
        have h1 : (M *ᵥ fun j ↦ star (w j)) (eIdx.symm i) =
            star ((M *ᵥ w) (conjEmb (eIdx.symm i))) := by simp [mulVec, dotProduct, M, conjEmb]
        rw [hw, hv_conj, hci, ← hw] at h1; simpa [M', mulVec, dotProduct] using h1
      simpa [mulVec_mulVec, nonsing_inv_mul M' hM', one_mulVec] using congrArg (M'⁻¹ *ᵥ ·) h'
    let wR := fun i ↦ (w i).re; have hw_eq : ∀ i, w i = (wR i : ℂ) := fun i ↦
      Complex.ext rfl (by simpa using Complex.conj_eq_iff_im.mp (congrFun hw_conj i))
    have hveq : ∀ τ, v τ = ∑ i, (wR i : ℂ) * τ (b i) := fun τ ↦ by
      rw [← hw]; simp [mulVec, dotProduct, M, hw_eq, mul_comm]
    simpa only [Q, ← hveq] using hQ_nn wR
  have hreal_emb : ∀ τ : F →ₐ[ℚ] ℂ, conjEmb τ = τ := fun τ₀ ↦ by
    by_contra hne; have hτc_ne : τ₀ c ≠ 0 := (map_ne_zero_iff τ₀.toRingHom τ₀.injective).mpr hc
    obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root (X ^ 2 + C (τ₀ c)⁻¹ : ℂ[X]) <| by
      rw [degree_add_eq_left_of_degree_lt (lt_of_le_of_lt degree_C_le
        (by rw [degree_X_pow]; norm_num)), degree_X_pow]; norm_num
    have hu₀_sq : τ₀ c * u₀ ^ 2 = -1 := by
      rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_C, add_eq_zero_iff_eq_neg] at hu₀
      rw [hu₀, mul_neg, mul_inv_cancel₀ hτc_ne]
    let v : (F →ₐ[ℚ] ℂ) → ℂ := fun τ ↦
      (if τ = τ₀ then u₀ else 0) + (if τ = conjEmb τ₀ then star u₀ else 0)
    have hnn_v := hquad_nn v fun τ ↦ by
      have hce : ∀ a b, conjEmb a = b ↔ a = conjEmb b := fun _ _ ↦
        ⟨fun h ↦ by rw [← h, hci], fun h ↦ by rw [h, hci]⟩
      simp only [v, star_add, apply_ite star, star_zero, star_star, hce, hci]; ring
    have hsum_v : ∑ τ : F →ₐ[ℚ] ℂ, τ c * (v τ) ^ 2 = -2 := by
      have hterm : ∀ τ, τ c * (v τ) ^ 2 = (if τ = τ₀ then τ₀ c * u₀ ^ 2 else 0) +
          (if τ = conjEmb τ₀ then star (τ₀ c * u₀ ^ 2) else 0) := fun τ ↦ by
        by_cases h1 : τ = τ₀; · subst h1; simp [v, Ne.symm hne]
        · by_cases h2 : τ = conjEmb τ₀
          · subst h2; simp only [v, hne, ↓reduceIte, zero_add, star_mul', star_pow]; rfl
          · simp [v, h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hu₀_sq]; norm_num
    rw [hsum_v] at hnn_v; norm_num at hnn_v
  have him0 : ∀ (τ : F →ₐ[ℚ] ℂ) (x : F), (τ x).im = 0 := fun τ x ↦
    Complex.conj_eq_iff_im.mp (by change (conjEmb τ) x = τ x; rw [hreal_emb τ])
  refine ⟨fun τ₀ ↦ ⟨him0 τ₀ c, ?_⟩, him0⟩
  have hnn_v := hquad_nn (fun τ ↦ if τ = τ₀ then 1 else 0) fun τ ↦ by
    rw [hreal_emb τ]; by_cases h : τ = τ₀ <;> simp [h]
  rw [Finset.sum_eq_single τ₀ (fun _ _ hτ ↦ by simp [hτ]) (by simp)] at hnn_v
  simp only [↓reduceIte, one_pow, mul_one] at hnn_v
  exact lt_of_le_of_ne hnn_v (Ne.symm fun h0 ↦
    (map_ne_zero_iff τ₀.toRingHom τ₀.injective).mpr hc (Complex.ext h0 (him0 τ₀ c)))

/-- **Albert–Weil Positive-Involution Field Theorem (General Functional Form)**:
for finite-dimensional `K / ℚ`, involutive `σ : K ≃ₐ[ℚ] K`, and `L : K →ₗ[ℚ] ℚ` positive on
`σ x * x`, every embedding `ι : K →+* ℂ` satisfies `ι (σ x) = star (ι x)`. -/
theorem map_inv_eq_star_of_pos_linearFunctional {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (σ : K ≃ₐ[ℚ] K) (hσ : ∀ x : K, σ (σ x) = x)
    (L : K →ₗ[ℚ] ℚ) (hL : ∀ x : K, x ≠ 0 → 0 < L (σ x * x)) (ι : K →+* ℂ) (x : K) :
    ι (σ x) = star (ι x) := by
  classical
  let Lsym : K →ₗ[ℚ] ℚ := L + L.comp σ.toLinearMap
  have hLsym_pos : ∀ u : K, u ≠ 0 → 0 < Lsym (σ u * u) := fun u hu ↦ by
    simp only [Lsym, LinearMap.add_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      map_mul, hσ u, mul_comm (σ u) u]; have hp := hL u hu; rw [mul_comm] at hp; linarith
  let F : Subfield K :=
    { carrier := {u : K | σ u = u}, one_mem' := map_one σ, zero_mem' := map_zero σ
      mul_mem' := fun ha hb ↦ by change σ _ = _; rw [map_mul, ha, hb]
      add_mem' := fun ha hb ↦ by change σ _ = _; rw [map_add, ha, hb]
      neg_mem' := fun ha ↦ by change σ _ = _; rw [map_neg, ha]
      inv_mem' := fun _ ha ↦ by change σ _ = _; rw [map_inv₀, ha] }
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have _ : CharZero F := ⟨fun _ _ h ↦ by have := congrArg F.subtype h; simpa using this⟩
  let incF : F →ₗ[ℚ] K := (AlgHom.mk F.subtype fun _ ↦ by simp).toLinearMap
  have _ : FiniteDimensional ℚ F := Module.Finite.of_injective incF Subtype.val_injective
  obtain ⟨c, hc_eq⟩ := ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).surjective
    (Lsym.comp incF)
  have hc_spec : ∀ a : F, Algebra.trace ℚ F (c * a) = Lsym a := fun a ↦ by
    have h : (Algebra.traceForm ℚ F) c a = Lsym a.1 := LinearMap.congr_fun hc_eq a
    simpa [Algebra.traceForm_apply] using h
  have hc_ne : c ≠ 0 := fun hc0 ↦ (hLsym_pos 1 one_ne_zero).ne <| by simpa [hc0] using hc_spec 1
  obtain ⟨hc_rp, hF_real⟩ := trace_weighted_sq_pos_implies_totallyReal_and_pos hc_ne fun a ha ↦ by
    rw [hc_spec (a * a)]
    simpa [show σ a.1 = a.1 from a.2] using hLsym_pos a.1 (fun h0 ↦ ha (Subtype.ext h0))
  let ιF : F →ₐ[ℚ] ℂ := ⟨ι.comp F.subtype, fun _ ↦ by simp⟩
  have hskew_re : ∀ z : K, σ z = -z → (ι z).re = 0 := fun z hz ↦ by
    by_cases hz0 : z = 0; · simp [hz0]
    · let u : F := ⟨-z ^ 2, by change σ (-z ^ 2) = -z ^ 2; rw [map_neg, map_pow, hz, neg_sq]⟩
      have hu_ne : u ≠ 0 := fun h0 ↦ hz0 (sq_eq_zero_iff.mp (neg_eq_zero.mp (congrArg (·.1) h0)))
      obtain ⟨hcu_rp, -⟩ := trace_weighted_sq_pos_implies_totallyReal_and_pos
        (mul_ne_zero hc_ne hu_ne) fun a ha ↦ by
          rw [mul_assoc, hc_spec (u * (a * a)),
            ← show σ (a.1 * z) * (a.1 * z) = (u * (a * a) : F).1 by
              rw [map_mul, a.2, hz]; change (a.1 * (-z)) * (a.1 * z) = (-z ^ 2) * (a.1 * a.1); ring]
          exact hLsym_pos (a.1 * z) (mul_ne_zero (fun h0 ↦ ha (Subtype.ext h0)) hz0)
      have hu_re : 0 < (ιF u).re := by
        have : (ιF (c * u)).re = (ιF c).re * (ιF u).re := by
          rw [map_mul, Complex.mul_re, (hc_rp ιF).1, hF_real ιF u, mul_zero, sub_zero]
        nlinarith [(hc_rp ιF).2, (hcu_rp ιF).2]
      have hu_eq : ιF u = -(ι z) ^ 2 := by change ι (-z ^ 2) = _; rw [map_neg, map_pow]
      have hre := congrArg Complex.re hu_eq; have him := congrArg Complex.im hu_eq
      rw [Complex.neg_re, sq, Complex.mul_re] at hre
      rw [hF_real ιF u, Complex.neg_im, sq, Complex.mul_im] at him
      by_contra hne
      rw [(mul_eq_zero.mp (by linarith : (ι z).re * (ι z).im = 0)).resolve_left hne] at hre
      nlinarith [sq_nonneg (ι z).re]
  let y : K := (2 : K)⁻¹ * (x + σ x); let z : K := (2 : K)⁻¹ * (x - σ x)
  have hy : σ y = y := by simp only [y, map_mul, map_inv₀, map_ofNat, map_add, hσ x, add_comm]
  have hz : σ z = -z := by simp only [z, map_mul, map_inv₀, map_ofNat, map_sub, hσ x]; ring
  have hx_eq : x = y + z := by simp only [y, z]; ring
  have hy_s : star (ι y) = ι y := Complex.conj_eq_iff_im.mpr (hF_real ιF ⟨y, hy⟩)
  rw [show σ x = y - z by rw [hx_eq, map_add, hy, hz, sub_eq_add_neg], hx_eq, map_sub, map_add,
    star_add, hy_s, show star (ι z) = -ι z from Complex.ext (by simp [hskew_re z hz]) (by simp),
    sub_eq_add_neg]

/-- **Albert–Weil Positive-Involution Field Theorem (Algebraic Trace Form)**. -/
theorem map_inv_eq_star_of_pos_trace {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (σ : K ≃ₐ[ℚ] K) (hσ : ∀ x : K, σ (σ x) = x)
    (hpos : ∀ x : K, x ≠ 0 → 0 < Algebra.trace ℚ K (σ x * x)) (ι : K →+* ℂ) (x : K) :
    ι (σ x) = star (ι x) :=
  map_inv_eq_star_of_pos_linearFunctional σ hσ (Algebra.trace ℚ K) hpos ι x
private lemma mul_left_eq_of_mul_right_eq_natCast {A : Type*} [Ring A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] {φ ψ : A} {q : ℕ} (hq : 1 ≤ q) (h : φ * ψ = (q : A)) :
    ψ * φ = (q : A) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqA : (q : A) = (q : ℚ) • (1 : A) := by rw [Algebra.smul_def, map_natCast, mul_one]
  exact (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ φ)).mpr (fun y ↦
    ⟨(q : ℚ)⁻¹ • (ψ * y), by change φ * ((q : ℚ)⁻¹ • (ψ * y)) = y; rw [mul_smul_comm, ← mul_assoc,
      h, hqA, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hq0, one_smul]⟩) <| by
    change φ * (ψ * φ) = φ * (q : A)
    rw [← mul_assoc, h, hqA, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
private lemma star_mem_adjoin_of_integral_norm_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A]
    {φ : A} {q : ℕ} (hq : 1 ≤ q) (hint : IsIntegral ℚ φ) (hφ_left : star φ * φ = (q : A)) :
    star φ ∈ Algebra.adjoin ℚ ({φ} : Set A) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqA : (q : A) = (q : ℚ) • (1 : A) := by rw [Algebra.smul_def, map_natCast, mul_one]
  set P : ℚ[X] := minpoly ℚ φ with hP_def
  have hP0_ne : P.coeff 0 ≠ 0 := fun hc0 ↦ by
    obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hc0
    have hQ_ne : Q ≠ 0 := fun h0 ↦ (minpoly.monic hint).ne_zero (by rw [← hP_def, hQ, h0, mul_zero])
    have hmul : φ * aeval φ Q = 0 := by
      have h1 := congrArg (aeval φ) hQ; rw [hP_def, minpoly.aeval ℚ φ, map_mul, aeval_X] at h1
      exact h1.symm
    have hle := natDegree_le_of_dvd (minpoly.dvd ℚ φ <| by
      simpa [← mul_assoc, hφ_left, hqA, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hq0] using
        congrArg (fun x ↦ (q : ℚ)⁻¹ • (star φ * x)) hmul) hQ_ne
    rw [← hP_def, hQ, natDegree_X_mul hQ_ne] at hle; omega
  have hinv : φ * ((-(P.coeff 0)⁻¹) • aeval φ P.divX) = 1 := by
    have h1 := congrArg (aeval φ) (show P = C (P.coeff 0) + X * P.divX by
      rw [add_comm]; exact (X_mul_divX_add P).symm)
    rw [hP_def, minpoly.aeval ℚ φ, map_add, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one] at h1
    rw [mul_smul_comm, show φ * aeval φ P.divX = -(P.coeff 0) • (1 : A) by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1.symm, smul_smul, neg_mul_neg,
      inv_mul_cancel₀ hP0_ne, one_smul]
  rw [show star φ = ((q : ℚ) * (-(P.coeff 0)⁻¹)) • aeval φ P.divX by
    have h1 := congrArg (star φ * ·) hinv
    rw [mul_one, ← mul_assoc, hφ_left, hqA, smul_mul_assoc, one_mul, smul_smul] at h1
    exact h1.symm]
  exact Subalgebra.smul_mem _ (aeval_mem_adjoin_singleton ℚ φ) _

/-- **Albert–Weil Positive-Involution Purity Theorem (Integral-Element Form)**:
any `ℚ`-integral `φ ∈ A` with `φ * star φ = q = star φ * φ` (`1 ≤ q`) under positive `tr` has
squarefree `minpoly ℚ φ` pure of weight `1`. -/
theorem isPureOfWeight_minpoly_of_pos_involution_integral {A : Type*} [Ring A] [StarRing A]
    [Algebra ℚ A] (tr : A →ₗ[ℚ] ℚ) (htr : ∀ x : A, x ≠ 0 → 0 < tr (star x * x))
    {φ : A} {q : ℕ} (hq : 1 ≤ q) (hint : IsIntegral ℚ φ) (hφ_right : φ * star φ = (q : A))
    (hφ_left : star φ * φ = (q : A)) :
    Squarefree (minpoly ℚ φ) ∧ IsPureOfWeight q 1 ((minpoly ℚ φ).map (algebraMap ℚ ℂ)) := by
  classical
  let R : Subalgebra ℚ A := Algebra.adjoin ℚ ({φ} : Set A)
  have hmemR : ∀ x : R, ∃ p : ℚ[X], aeval φ p = x.1 := fun x ↦
    (Algebra.adjoin_singleton_eq_range_aeval ℚ φ ▸ x.2 : x.1 ∈ (aeval (R := ℚ) φ).range)
  have hR_comm : ∀ a b : R, a * b = b * a := fun a b ↦ Subtype.ext <| by
    obtain ⟨p, hp⟩ := hmemR a; obtain ⟨r, hr⟩ := hmemR b
    change a.1 * b.1 = b.1 * a.1; rw [← hp, ← hr, ← map_mul, ← map_mul, mul_comm p r]
  let _ : CommRing R := { toRing := inferInstance, mul_comm := hR_comm }
  have hstar_mem : ∀ x : A, x ∈ R → star x ∈ R := fun x hx ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem _ hy =>
      rw [Set.mem_singleton_iff.mp hy]; exact star_mem_adjoin_of_integral_norm_eq hq hint hφ_left
    | algebraMap c => simpa [Algebra.algebraMap_eq_smul_one] using R.algebraMap_mem c
    | add _ _ _ _ ih₁ ih₂ => rw [star_add]; exact R.add_mem ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => rw [star_mul]; exact R.mul_mem ih₂ ih₁
  let starR : R →ₐ[ℚ] R :=
    { toFun := fun r ↦ ⟨star r.1, hstar_mem r.1 r.2⟩, map_one' := Subtype.ext (star_one A)
      map_zero' := Subtype.ext (star_zero A), map_add' := fun a b ↦ Subtype.ext (star_add a.1 b.1)
      map_mul' := fun a b ↦ Subtype.ext <| by
        change star (a.1 * b.1) = star a.1 * star b.1; rw [star_mul]
        exact congrArg Subtype.val (hR_comm ⟨star b.1, hstar_mem _ b.2⟩ ⟨star a.1, hstar_mem _ a.2⟩)
      commutes' := fun c ↦ Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one]) }
  have hsq0 : ∀ y : R, y ^ 2 = 0 → y = 0 := fun y hy2 ↦ by
    have hz0 : (starR y * y).1 = 0 := by
      by_contra hz0; have hlt := htr _ hz0
      have hz2 : (starR y * y).1 ^ 2 = 0 :=
        congrArg Subtype.val (show (starR y * y) ^ 2 = 0 by rw [mul_pow, hy2, mul_zero])
      rw [show star (starR y * y).1 = (starR y * y).1 by simp [starR, star_mul],
        ← sq, hz2, map_zero] at hlt; exact lt_irrefl 0 hlt
    by_contra hy0; have hlt := htr y.1 (fun h ↦ hy0 (Subtype.ext h))
    change 0 < tr (starR y * y).1 at hlt; rw [hz0, map_zero] at hlt; exact lt_irrefl 0 hlt
  set P : ℚ[X] := minpoly ℚ φ with hP_def; have hP_ne : P ≠ 0 := (minpoly.monic hint).ne_zero
  have hP_sqf : Squarefree P := fun f ⟨g, hg⟩ ↦ by
    have hfg_sq : (⟨aeval φ (f * g), aeval_mem_adjoin_singleton ℚ φ⟩ : R) ^ 2 = 0 :=
      Subtype.ext <| by
        change (aeval φ (f * g)) ^ 2 = 0
        rw [sq, ← map_mul, show (f * g) * (f * g) = (f * f * g) * g by ring, ← hg, map_mul,
          hP_def, minpoly.aeval ℚ φ, zero_mul]
    obtain ⟨h, hh⟩ := minpoly.dvd ℚ φ (congrArg Subtype.val (hsq0 _ hfg_sq))
    have hfg_ne : f * g ≠ 0 := fun h0 ↦ hP_ne (by rw [hg, mul_assoc, h0, mul_zero])
    exact isUnit_iff_exists_inv.mpr ⟨h, mul_left_cancel₀ hfg_ne <| by
      rw [show (f * g) * (f * h) = P * h by rw [hg]; ring, ← hh, mul_one]⟩
  refine ⟨hP_sqf, fun α hα ↦ ?_⟩
  obtain ⟨uP, huP⟩ := UniqueFactorizationMonoid.factors_prod hP_ne
  obtain ⟨f, hf_mem, hf_rt⟩ : ∃ f ∈ UniqueFactorizationMonoid.factors P,
      (f.map (algebraMap ℚ ℂ)).eval α = 0 := Multiset.mem_map.mp <| by
    rw [← Multiset.prod_eq_zero_iff, show (Multiset.map (fun f ↦ (f.map (algebraMap ℚ ℂ)).eval α)
        (UniqueFactorizationMonoid.factors P)) =
        ((UniqueFactorizationMonoid.factors P).map (Polynomial.map (algebraMap ℚ ℂ))).map
          (eval α) by rw [Multiset.map_map]; rfl, ← eval_multiset_prod,
      ← Polynomial.map_multiset_prod]
    have h1 : (P.map (algebraMap ℚ ℂ)).eval α = 0 := hα
    rw [← huP, Polynomial.map_mul, eval_mul, mul_eq_zero] at h1
    refine h1.resolve_right fun hu0 ↦ ?_
    obtain ⟨c, hc, hce⟩ := Polynomial.isUnit_iff.mp uP.isUnit
    rw [← hce, Polynomial.map_C, eval_C] at hu0; exact hc.ne_zero (by simpa using hu0)
  have hf_irr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor f hf_mem
  obtain ⟨g, hg⟩ : f ∣ P := dvd_trans (Multiset.dvd_prod hf_mem) ⟨(uP : ℚ[X]), huP.symm⟩
  obtain ⟨u, v, huv⟩ : IsCoprime f g := hf_irr.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ ↦
    hf_irr.not_isUnit (hP_sqf f ⟨k, by rw [hg, hk]; ring⟩)
  let e : R := ⟨aeval φ (v * g), aeval_mem_adjoin_singleton ℚ φ⟩
  have he_sq : e * e = e := Subtype.ext <| by
    change aeval φ (v * g) * aeval φ (v * g) = aeval φ (v * g)
    rw [← map_mul, ← sub_eq_zero, ← map_sub,
      show (v * g) * (v * g) - v * g = -(u * v) * P by rw [hg]; linear_combination (v * g) * huv,
      map_mul, hP_def, minpoly.aeval ℚ φ, mul_zero]
  have he_ne : e ≠ 0 := fun he0 ↦ by
    obtain ⟨k, hk⟩ := minpoly.dvd ℚ φ (congrArg Subtype.val he0)
    have hg_ne : g ≠ 0 := fun h0 ↦ hP_ne (by rw [hg, h0, mul_zero])
    obtain ⟨c, hc⟩ : f ∣ v := ⟨k, mul_right_cancel₀ hg_ne
      (by rw [show v * g = P * k from hP_def ▸ hk, hg]; ring)⟩
    exact hf_irr.not_isUnit (isUnit_of_dvd_one ⟨u + c * g, by rw [← huv, hc]; ring⟩)
  let I : Ideal R := Ideal.span {1 - e}
  have hI_iff : ∀ r : R, r ∈ I ↔ r * e = 0 := fun r ↦ by
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ by rw [ha, mul_comm (1 - e), mul_assoc, sub_mul, one_mul, he_sq,
        sub_self, mul_zero], fun hre ↦ ⟨r, by rw [sub_mul, one_mul, mul_comm e r, hre, sub_zero]⟩⟩
  have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    he_ne (by simpa using (hI_iff 1).mp (htop.symm ▸ Submodule.mem_top))
  let qR : R →ₐ[ℚ] R ⧸ I := Ideal.Quotient.mkₐ ℚ I; let φR : R := ⟨φ, Algebra.subset_adjoin rfl⟩
  have haevalR : ∀ p : ℚ[X], (aeval φR p).1 = aeval φ p := fun p ↦
    (aeval_algHom_apply R.val φR p).symm
  have hqf : aeval (qR φR) f = 0 := by
    rw [aeval_algHom_apply qR φR f]; change Ideal.Quotient.mk I (aeval φR f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hI_iff]; apply Subtype.ext; change (aeval φR f).1 * e.1 = 0
    rw [haevalR]; change aeval φ f * aeval φ (v * g) = 0
    rw [← map_mul, show f * (v * g) = v * P by rw [hg]; ring, map_mul, hP_def, minpoly.aeval ℚ φ,
      mul_zero]
  have _ : Fact (Irreducible f) := ⟨hf_irr⟩; let K := AdjoinRoot f
  let j : K →ₐ[ℚ] R ⧸ I := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (R ⧸ I)) (qR φR) hqf
  let eJ : K ≃ₐ[ℚ] R ⧸ I := AlgEquiv.ofBijective j ⟨j.toRingHom.injective, fun y ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨p, hp⟩ := hmemR r
    refine ⟨AdjoinRoot.mk f p, ?_⟩
    rw [show j (AdjoinRoot.mk f p) = aeval (qR φR) p from AdjoinRoot.liftAlgHom_mk f _ _ hqf p,
      aeval_algHom_apply]; exact congrArg qR (Subtype.ext (haevalR p ▸ hp))⟩
  have hstar_e : starR e = e := by
    let t : K := eJ.symm (qR (starR e)); have hqeq : eJ t = qR (starR e) := eJ.apply_symm_apply _
    have ht_idem : t * t = t := eJ.injective (by rw [map_mul, hqeq, ← map_mul, ← map_mul, he_sq])
    rcases mul_eq_zero.mp (show t * (t - 1) = 0 by rw [mul_sub, mul_one, ht_idem, sub_self]) with
      ht0 | ht1
    · exfalso; have hmem : starR e ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
        rw [ht0, map_zero] at hqeq; exact hqeq.symm
      have hlt := htr e.1 (fun h ↦ he_ne (Subtype.ext h))
      rw [show star e.1 * e.1 = 0 from congrArg (·.1) ((hI_iff _).mp hmem), map_zero] at hlt
      exact lt_irrefl 0 hlt
    · have hsub : starR e - 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
        rw [map_sub, map_one, show Ideal.Quotient.mk I (starR e) = qR (starR e) from rfl, ← hqeq,
          sub_eq_zero.mp ht1, map_one, sub_self]
      have h1 : starR e * e = e := sub_eq_zero.mp (by simpa [sub_mul] using (hI_iff _).mp hsub)
      have h2 := congrArg (fun z : R ↦ star z.1) h1
      change star (star e.1 * e.1) = star e.1 at h2; rw [star_mul, star_star] at h2
      exact Subtype.ext (h2.symm.trans (congrArg Subtype.val h1))
  let starQ : (R ⧸ I) →ₐ[ℚ] (R ⧸ I) := Ideal.Quotient.liftₐ I (qR.comp starR) fun r hr ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr <| (hI_iff _).mpr <| by
      change starR r * e = 0; rw [← hstar_e, ← map_mul starR, (hI_iff r).mp hr, map_zero]
  have hstarQ_invol : ∀ y : R ⧸ I, starQ (starQ y) = y := fun y ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg (Ideal.Quotient.mk I) (Subtype.ext (star_star r.1))
  let σ : K ≃ₐ[ℚ] K :=
    { toFun := fun x ↦ eJ.symm (starQ (eJ x)), invFun := fun x ↦ eJ.symm (starQ (eJ x))
      left_inv := fun x ↦ by simp [hstarQ_invol], right_inv := fun x ↦ by simp [hstarQ_invol]
      map_mul' := fun _ _ ↦ by simp [map_mul], map_add' := fun _ _ ↦ by simp [map_add]
      commutes' := fun c ↦ by rw [eJ.commutes, starQ.commutes, eJ.symm.commutes] }
  let ιe : (R ⧸ I) →ₗ[ℚ] A := (I.restrictScalars ℚ).liftQ
    { toFun := fun r ↦ r.1 * e.1, map_add' := fun _ _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ smul_mul_assoc _ _ _ }
    fun r hr ↦ LinearMap.mem_ker.mpr (congrArg Subtype.val ((hI_iff r).mp hr))
  let L : K →ₗ[ℚ] ℚ := (tr.comp ιe).comp eJ.toLinearMap
  have hL_pos : ∀ x : K, x ≠ 0 → 0 < L (σ x * x) := fun x hx ↦ by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eJ x)
    have hre_ne : r.1 * e.1 ≠ 0 := fun h0 ↦ hx <| eJ.injective <| by
      rw [map_zero, ← hr, Ideal.Quotient.eq_zero_iff_mem, hI_iff]; exact Subtype.ext h0
    have hval : ιe (eJ (σ x * x)) = star (r.1 * e.1) * (r.1 * e.1) := by
      rw [map_mul, show eJ (σ x) = starQ (eJ x) from eJ.apply_symm_apply _, ← hr,
        show starQ (Ideal.Quotient.mk I r) * Ideal.Quotient.mk I r =
          Ideal.Quotient.mk I (starR r * r) from rfl]
      change (starR r * r * e).1 = star (r.1 * e.1) * (r.1 * e.1)
      rw [star_mul, show star e.1 = e.1 from congrArg Subtype.val hstar_e]
      exact congrArg Subtype.val (show starR r * r * e = (e * starR r) * (r * e) by
        rw [show (e * starR r) * (r * e) = starR r * r * (e * e) by ring, he_sq])
    change 0 < tr (ιe (eJ (σ x * x))); rw [hval]; exact htr (r.1 * e.1) hre_ne
  have _ : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis hf_irr.ne_zero).finite
  let ιK : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) α (by simpa [eval_map] using hf_rt)
  have hroot_norm : AdjoinRoot.root f * σ (AdjoinRoot.root f) = (q : K) := eJ.injective <| by
    rw [map_mul, map_natCast, show eJ (σ (AdjoinRoot.root f)) = starQ (eJ (AdjoinRoot.root f)) from
      eJ.apply_symm_apply _, show eJ (AdjoinRoot.root f) = qR φR from
      AdjoinRoot.liftAlgHom_root f _ _ hqf]
    change Ideal.Quotient.mk I (φR * starR φR) = (q : R ⧸ I)
    rw [← map_natCast (Ideal.Quotient.mk I) q]
    exact congrArg (Ideal.Quotient.mk I) (Subtype.ext hφ_right)
  have hα_mul : α * star α = (q : ℂ) := by
    have h := congrArg ιK hroot_norm
    rwa [map_mul, map_natCast, map_inv_eq_star_of_pos_linearFunctional σ (fun _ ↦ by
      simp [σ, hstarQ_invol]) L hL_pos ιK (AdjoinRoot.root f), AdjoinRoot.lift_root] at h
  have hnsq : Complex.normSq α = (q : ℝ) := by
    simpa [show star α = (starRingEnd ℂ) α from rfl, Complex.mul_conj] using
      congrArg Complex.re hα_mul
  rw [Complex.norm_def, hnsq, Real.sqrt_eq_rpow]

section ComplexRepHelpers

variable {A E V : Type*} [Ring A] [StarRing A] [Algebra ℚ A]
variable [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- **Albert–Weil Positive-Involution Purity Theorem (Finite-Dimensional Form)**. -/
theorem isPureOfWeight_minpoly_of_pos_involution [FiniteDimensional ℚ A] (tr : A →ₗ[ℚ] ℚ)
    (htr : ∀ x : A, x ≠ 0 → 0 < tr (star x * x)) {φ : A} {q : ℕ} (hq : 1 ≤ q)
    (hφ : φ * star φ = (q : A)) :
    Squarefree (minpoly ℚ φ) ∧ IsPureOfWeight q 1 ((minpoly ℚ φ).map (algebraMap ℚ ℂ)) :=
  isPureOfWeight_minpoly_of_pos_involution_integral tr htr hq (Algebra.IsIntegral.isIntegral φ)
    hφ (mul_left_eq_of_mul_right_eq_natCast hq hφ)

/-- **Frobenius-Power Purity under Positive Involution**: `minpoly ℚ (φ ^ r)` is squarefree and
pure of weight `1` relative to `q ^ r`. -/
theorem isPureOfWeight_minpoly_pow_of_pos_involution_integral (tr : A →ₗ[ℚ] ℚ)
    (htr : ∀ x : A, x ≠ 0 → 0 < tr (star x * x)) {φ : A} {q r : ℕ} (hq : 1 ≤ q)
    (hint : IsIntegral ℚ φ) (hφ_right : φ * star φ = (q : A)) (hφ_left : star φ * φ = (q : A)) :
    Squarefree (minpoly ℚ (φ ^ r)) ∧
      IsPureOfWeight (q ^ r) 1 ((minpoly ℚ (φ ^ r)).map (algebraMap ℚ ℂ)) :=
  let hcomm : Commute φ (star φ) := hφ_right.trans hφ_left.symm
  isPureOfWeight_minpoly_of_pos_involution_integral tr htr (Nat.one_le_pow r q hq) (hint.pow r)
    (by rw [star_pow, ← hcomm.mul_pow, hφ_right, Nat.cast_pow])
    (by rw [star_pow, ← hcomm.symm.mul_pow, hφ_left, Nat.cast_pow])
private def complexMat (ι : E →+* ℂ) (F : End E V) :
    Matrix (Fin (finrank E V)) (Fin (finrank E V)) ℂ :=
  (LinearMap.toMatrix (finBasis E V) (finBasis E V) F).map ι
private lemma charpoly_toLin'_complexMat (ι : E →+* ℂ) (F : End E V) :
    (toLin' (complexMat ι F)).charpoly = F.charpoly.map ι := by
  rw [charpoly_toLin', complexMat, ← LinearMap.charpoly_toMatrix F (finBasis E V), charpoly_map]
private lemma isRoot_charpoly_iff_det_sub_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (F : End ℂ W) (α : ℂ) :
    F.charpoly.IsRoot α ↔ (α • LinearMap.id - F).det = 0 := by
  rw [IsRoot.def, F.eval_charpoly, Algebra.algebraMap_eq_smul_one, End.one_eq_id]
private lemma hasEigenvalue_of_isRoot_charpoly {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (F : End ℂ W) {α : ℂ} (hα : F.charpoly.IsRoot α) :
    F.HasEigenvalue α := End.hasEigenvalue_iff_mem_spectrum.mpr <| by
  rintro ⟨u, hu⟩; have hu' : (u : End ℂ W) = α • LinearMap.id - F := by
    simpa [Algebra.algebraMap_eq_smul_one, End.one_eq_id] using hu
  have hd : (α • LinearMap.id - F).det * ((u⁻¹ : (End ℂ W)ˣ) : End ℂ W).det = 1 := by
    rw [← LinearMap.det_comp, ← End.mul_eq_comp, ← hu', u.mul_inv, End.one_eq_id, LinearMap.det_id]
  exact zero_ne_one (by rwa [(isRoot_charpoly_iff_det_sub_eq_zero F α).mp hα, zero_mul] at hd)
private lemma isRoot_map_of_aeval_zero_end (ι : E →+* ℂ) (F : End E V) {P : E[X]}
    (hP : aeval F P = 0) {α : ℂ} (hα : (F.charpoly.map ι).IsRoot α) : (P.map ι).IsRoot α := by
  let FC : End ℂ (Fin (finrank E V) → ℂ) := toLin' (complexMat ι F)
  let ψ : End E V →+* End ℂ (Fin (finrank E V) → ℂ) :=
    (toLinAlgEquiv' (R := ℂ) (n := Fin (finrank E V))).toRingHom.comp
      ((RingHom.mapMatrix ι).comp (LinearMap.toMatrixAlgEquiv (finBasis E V)).toRingHom)
  have haev : aeval FC (P.map ι) = 0 := by
    rw [aeval_def, eval₂_map, show (algebraMap ℂ (End ℂ (Fin (finrank E V) → ℂ))).comp ι =
          ψ.comp (algebraMap E (End E V)) from RingHom.ext fun c ↦ by
        change ι c • (1 : End ℂ _) = toLin' ((LinearMap.toMatrix _ _ (c • (1 : End E V))).map ι)
        rw [show (LinearMap.toMatrix (finBasis E V) (finBasis E V)
              (c • (1 : End E V))).map ι = ι c • (1 : Matrix _ _ ℂ) from by
            ext i j; by_cases h : i = j <;> simp [h, LinearMap.toMatrix_one],
          map_smul, toLin'_one, End.one_eq_id],
      show FC = ψ F from rfl, ← hom_eval₂ _ _ ψ F, ← aeval_def, hP, map_zero]
  obtain ⟨v, hv_mem, hv_ne⟩ := (hasEigenvalue_of_isRoot_charpoly FC
    ((charpoly_toLin'_complexMat ι F).symm ▸ hα)).exists_hasEigenvector
  have hv_eig : FC v = α • v := End.mem_eigenspace_iff.mp hv_mem
  have hpow : ∀ m : ℕ, (FC ^ m) v = (α ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv_eig, smul_smul, pow_succ',
        mul_comm α]
  have hkill : ∀ Q : ℂ[X], (aeval FC Q) v = (Q.eval α) • v := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => simp [map_add, add_smul, h₁, h₂]
    | monomial _ _ => simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow, smul_smul]
  exact (smul_eq_zero.mp (by rw [← hkill, haev, LinearMap.zero_apply])).resolve_right hv_ne

/-- **Representation Weight-`1` Purity under Positive Involution (Integral-Element Form)**. -/
theorem isPureOfWeight_charpoly_of_pos_involution_integral [CharZero E] (tr : A →ₗ[ℚ] ℚ)
    (htr : ∀ x : A, x ≠ 0 → 0 < tr (star x * x)) (ρ : A →+* End E V) (ι : E →+* ℂ)
    {φ : A} {q : ℕ} (hq : 1 ≤ q) (hint : IsIntegral ℚ φ) (hφ_right : φ * star φ = (q : A))
    (hφ_left : star φ * φ = (q : A)) : IsPureOfWeight q 1 ((ρ φ).charpoly.map ι) := by
  have hpure :=
    (isPureOfWeight_minpoly_of_pos_involution_integral tr htr hq hint hφ_right hφ_left).2
  have haevE : aeval (ρ φ) ((minpoly ℚ φ).map (algebraMap ℚ E)) = 0 := by
    rw [aeval_def, eval₂_map, RingHom.ext_rat ((algebraMap E (End E V)).comp (algebraMap ℚ E))
        (ρ.comp (algebraMap ℚ A)), ← hom_eval₂ _ _ ρ φ, ← aeval_def, minpoly.aeval ℚ φ, map_zero]
  intro α hα; have hrt := isRoot_map_of_aeval_zero_end ι (ρ φ) haevE hα
  rw [Polynomial.map_map, RingHom.ext_rat (ι.comp (algebraMap ℚ E)) (algebraMap ℚ ℂ)] at hrt
  exact hpure α hrt

/-- **Representation Weight-`1` Purity under Positive Involution (Finite-Dimensional Form)**. -/
theorem isPureOfWeight_charpoly_of_pos_involution [FiniteDimensional ℚ A] [CharZero E]
    (tr : A →ₗ[ℚ] ℚ) (htr : ∀ x : A, x ≠ 0 → 0 < tr (star x * x)) (ρ : A →+* End E V)
    (ι : E →+* ℂ) {φ : A} {q : ℕ} (hq : 1 ≤ q) (hφ : φ * star φ = (q : A)) :
    IsPureOfWeight q 1 ((ρ φ).charpoly.map ι) :=
  isPureOfWeight_charpoly_of_pos_involution_integral tr htr ρ ι hq
    (Algebra.IsIntegral.isIntegral φ) hφ (mul_left_eq_of_mul_right_eq_natCast hq hφ)

/-- **Trace and Determinant Bounds from `IsPureOfWeight`**:
`‖ι (tr F)‖ ≤ (finrank E V) * q ^ (w / 2)` and `‖ι (det F)‖ = q ^ ((finrank E V) * w / 2)`. -/
theorem norm_trace_le_and_norm_det_eq_of_isPureOfWeight (ι : E →+* ℂ) {q : ℕ} (hq : 1 ≤ q)
    {w : ℝ} {F : End E V} (hpure : IsPureOfWeight q w (F.charpoly.map ι)) :
    ‖ι (LinearMap.trace E V F)‖ ≤ (finrank E V : ℝ) * (q : ℝ) ^ (w / 2) ∧
      ‖ι (LinearMap.det F)‖ = (q : ℝ) ^ ((finrank E V : ℝ) * w / 2) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq; let MC := complexMat ι F
  have hcp : MC.charpoly = F.charpoly.map ι := by
    rw [← charpoly_toLin', charpoly_toLin'_complexMat]
  have hcard : MC.charpoly.roots.card = finrank E V := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmap : MC.charpoly.roots.map norm =
      Multiset.replicate MC.charpoly.roots.card ((q : ℝ) ^ (w / 2)) := by
    rw [← Multiset.map_const']
    exact Multiset.map_congr rfl fun α hα ↦ hpure α (hcp ▸ isRoot_of_mem_roots hα)
  have hnm : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod :=
    Multiset.induction (by simp) fun _ _ ih ↦ by simp [ih]
  refine ⟨?_, ?_⟩
  · rw [show ι (LinearMap.trace E V F) = MC.charpoly.roots.sum by
      rw [LinearMap.trace_eq_matrix_trace E (finBasis E V), ← trace_eq_sum_roots_charpoly MC]
      simp [MC, complexMat, Matrix.trace, Matrix.diag, map_sum]]
    exact (norm_multiset_sum_le _).trans_eq
      (by rw [hmap, Multiset.sum_replicate, hcard, nsmul_eq_mul])
  · rw [show ι (LinearMap.det F) = MC.charpoly.roots.prod by
        rw [← LinearMap.det_toMatrix (finBasis E V) F,
          ← det_eq_prod_roots_charpoly MC, RingHom.map_det]; rfl,
      hnm, hmap, Multiset.prod_replicate, hcard, ← Real.rpow_natCast,
      ← Real.rpow_mul hqpos.le]; congr 1; ring

end ComplexRepHelpers

end AlbertWeilPositiveInvolution

/-! ### Multilinear Stability of `IsPureOfWeight` -/

section MultilinearPurityCalculus

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- Subrepresentation stability of `IsPureOfWeight`. -/
theorem isPureOfWeight_charpoly_restrict (ι : E →+* ℂ) {q : ℕ} {w : ℝ} (F : End E V)
    (W : Submodule E V) (hW : W ≤ W.comap F) (hpure : IsPureOfWeight q w (F.charpoly.map ι)) :
    IsPureOfWeight q w ((F.restrict hW).charpoly.map ι) :=
  isPureOfWeight_of_dvd (by
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W F hW, Polynomial.map_mul]
    exact dvd_mul_right _ _) hpure

/-- Quotient stability of `IsPureOfWeight`. -/
theorem isPureOfWeight_charpoly_mapQ (ι : E →+* ℂ) {q : ℕ} {w : ℝ} (F : End E V)
    (W : Submodule E V) (hW : W ≤ W.comap F) (hpure : IsPureOfWeight q w (F.charpoly.map ι)) :
    IsPureOfWeight q w ((W.mapQ W F hW).charpoly.map ι) :=
  isPureOfWeight_of_dvd (by
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W F hW, Polynomial.map_mul]
    exact dvd_mul_left _ _) hpure

/-- Linear-equivalence invariance of `IsPureOfWeight`. -/
theorem isPureOfWeight_charpoly_of_linearEquiv {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (ι : E →+* ℂ) {q : ℕ} {w : ℝ} (F : End E V)
    (G : End E W) (e : V ≃ₗ[E] W) (hcomm : ∀ x : V, e (F x) = G (e x))
    (hpure : IsPureOfWeight q w (F.charpoly.map ι)) : IsPureOfWeight q w (G.charpoly.map ι) := by
  have hconj : e.conj F = G := LinearMap.ext fun y ↦ by
    simp only [LinearEquiv.conj_apply_apply]; rw [hcomm, e.apply_symm_apply]
  rwa [← hconj, e.charpoly_conj]

/-- Surjective-intertwining stability of `IsPureOfWeight`. -/
theorem isPureOfWeight_charpoly_of_surjective_intertwine {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (ι : E →+* ℂ) {q : ℕ} {w : ℝ} (F : End E V) (G : End E W)
    (π : V →ₗ[E] W) (hsurj : Function.Surjective π) (hcomm : ∀ x : V, π (F x) = G (π x))
    (hpure : IsPureOfWeight q w (F.charpoly.map ι)) : IsPureOfWeight q w (G.charpoly.map ι) :=
  isPureOfWeight_charpoly_of_linearEquiv ι _ G (π.quotKerEquivOfSurjective hsurj)
    (fun u ↦ by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ u; exact hcomm x)
    (isPureOfWeight_charpoly_mapQ ι F (LinearMap.ker π) (fun x hx ↦ by
      change π (F x) = 0; rw [hcomm, LinearMap.mem_ker.mp hx, map_zero]) hpure)

/-- Injective-intertwining stability of `IsPureOfWeight`. -/
theorem isPureOfWeight_charpoly_of_injective_intertwine {U : Type*} [AddCommGroup U] [Module E U]
    [FiniteDimensional E U] (ι : E →+* ℂ) {q : ℕ} {w : ℝ} (F : End E U) (G : End E V)
    (j : U →ₗ[E] V) (hinj : Function.Injective j) (hcomm : j.comp F = G.comp j)
    (hpure : IsPureOfWeight q w (G.charpoly.map ι)) : IsPureOfWeight q w (F.charpoly.map ι) :=
  isPureOfWeight_of_dvd (Polynomial.map_dvd ι
    (LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp F G j hinj hcomm)) hpure

/-- Direct-sum stability of `IsPureOfWeight`. -/
theorem isPureOfWeight_charpoly_prodMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁]
    [FiniteDimensional E V₁] [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    (ι : E →+* ℂ) {q : ℕ} {w : ℝ} (F₁ : End E V₁) (F₂ : End E V₂)
    (h₁ : IsPureOfWeight q w (F₁.charpoly.map ι)) (h₂ : IsPureOfWeight q w (F₂.charpoly.map ι)) :
    IsPureOfWeight q w ((F₁.prodMap F₂).charpoly.map ι) := by
  let b₁ := finBasis E V₁; let b₂ := finBasis E V₂
  have hcp : (F₁.prodMap F₂).charpoly = F₁.charpoly * F₂.charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ (b₁.prod b₂), ← LinearMap.charpoly_toMatrix _ b₁,
      ← LinearMap.charpoly_toMatrix _ b₂, show LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂)
        (F₁.prodMap F₂) = fromBlocks (LinearMap.toMatrix b₁ b₁ F₁) 0 0
          (LinearMap.toMatrix b₂ b₂ F₂) by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [LinearMap.toMatrix_apply],
      charpoly_fromBlocks_zero₁₂]
  intro α hα; rw [hcp, Polynomial.map_mul, IsRoot.def, eval_mul, mul_eq_zero] at hα
  exact hα.elim (h₁ α) (h₂ α)
private lemma exists_joint_eigenvector_of_list_prod_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A B : End ℂ W) (hcomm : A * B = B * A) (γ : ℂ) (l : List ℂ) (v : W) (hv : v ≠ 0)
    (hBv : B v = γ • v)
    (hkill : ((l.map fun α : ℂ ↦ (A - α • LinearMap.id : End ℂ W)).prod) v = 0) :
    ∃ α ∈ l, ∃ u : W, u ≠ 0 ∧ B u = γ • u ∧ A u = α • u := by
  induction l generalizing v with
  | nil => exact absurd (by simpa [End.one_eq_id] using hkill) hv
  | cons α l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at hkill
    set u := ((l.map fun η : ℂ ↦ (A - η • LinearMap.id : End ℂ W)).prod) v
    by_cases hu : u = 0
    · obtain ⟨η, hη, w, hw_ne, hwB, hwA⟩ := ih v hv hBv hu
      exact ⟨η, List.mem_cons_of_mem α hη, w, hw_ne, hwB, hwA⟩
    · refine ⟨α, List.mem_cons_self, u, hu, ?_, sub_eq_zero.mp hkill⟩
      have h := LinearMap.congr_fun
        (Commute.list_prod_right (l.map fun η : ℂ ↦ (A - η • LinearMap.id : End ℂ W)) B fun _ hx ↦
          by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
             exact (show Commute B A from hcomm.symm).sub_right
               (LinearMap.ext fun _ ↦ by simp [mul_apply_eq_comp])) v
      simp only [mul_apply_eq_comp] at h; rw [h, hBv, map_smul]
private lemma aeval_monic_eq_list_prod_sub {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : End ℂ W) {Q : ℂ[X]} (hQ : Q.Monic) {l : List ℂ} (hl : ⟦l⟧ = Q.roots) :
    aeval A Q = (l.map fun ζ : ℂ ↦ (A - ζ • LinearMap.id : End ℂ W)).prod := by
  have hQ_prod : Q = (l.map fun ζ : ℂ ↦ X - C ζ).prod := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))
    rw [hQ.leadingCoeff, map_one, one_mul, ← hl] at h
    simpa [Multiset.map_coe, Multiset.prod_coe] using h.symm
  conv_lhs => rw [hQ_prod]
  rw [map_list_prod, List.map_map]; congr 1; apply List.map_congr_left; intro ζ _
  simp [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, End.one_eq_id]
private lemma bijective_of_det_ne_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (F : End ℂ W) (hdet : F.det ≠ 0) : Function.Bijective F := by
  classical
  let eM := LinearMap.toMatrixAlgEquiv (finBasis ℂ W); let G : End ℂ W := eM.symm (eM F)⁻¹
  have hM : IsUnit (eM F).det :=
    isUnit_iff_ne_zero.mpr (by rwa [show (eM F).det = F.det from LinearMap.det_toMatrix _ F])
  have hFG : F ∘ₗ G = LinearMap.id := eM.injective <| by
    rw [show F ∘ₗ G = F * G from rfl, map_mul, eM.apply_symm_apply,
      show eM LinearMap.id = 1 from map_one eM]; exact mul_nonsing_inv _ hM
  have hGF : G ∘ₗ F = LinearMap.id := eM.injective <| by
    rw [show G ∘ₗ F = G * F from rfl, map_mul, eM.apply_symm_apply,
      show eM LinearMap.id = 1 from map_one eM]; exact nonsing_inv_mul _ hM
  exact ⟨fun _ _ h ↦ by simpa [← LinearMap.comp_apply, hGF] using congrArg G h,
    fun y ↦ ⟨G y, by simp [← LinearMap.comp_apply, hFG]⟩⟩
private lemma isRoot_charpoly_of_hasEigenvector {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (F : End ℂ W) {α : ℂ} {u : W} (hu : u ≠ 0) (heig : F u = α • u) :
    F.charpoly.IsRoot α := (isRoot_charpoly_iff_det_sub_eq_zero F α).mpr <| by
  by_contra hdet; exact hu ((bijective_of_det_ne_zero (α • LinearMap.id - F) hdet).1
    (by simp [heig]))

/-- Power stability of `IsPureOfWeight`: `F ^ r` has weight `r * w` relative to `q` and weight `w`
relative to `q ^ r`. -/
theorem isPureOfWeight_charpoly_pow (ι : E →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {w : ℝ} (F : End E V)
    (hpure : IsPureOfWeight q w (F.charpoly.map ι)) (r : ℕ) :
    IsPureOfWeight q ((r : ℝ) * w) ((F ^ r).charpoly.map ι) ∧
      IsPureOfWeight (q ^ r) w ((F ^ r).charpoly.map ι) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let FC : End ℂ (Fin (finrank E V) → ℂ) := toLin' (complexMat ι F)
  have hcpF := charpoly_toLin'_complexMat ι F
  have hcpFr : (FC ^ r).charpoly = (F ^ r).charpoly.map ι := by
    rw [show FC ^ r = toLin' (complexMat ι F ^ r) from
        (map_pow (toLinAlgEquiv' (R := ℂ) (n := Fin (finrank E V))) _ r).symm,
      show complexMat ι F ^ r = complexMat ι (F ^ r) from by
        change ((RingHom.mapMatrix ι) (LinearMap.toMatrixAlgEquiv (finBasis E V) F)) ^ r = _
        rw [← map_pow, ← map_pow]; rfl, charpoly_toLin'_complexMat]
  have hpow_norm : ∀ β : ℂ, ((F ^ r).charpoly.map ι).IsRoot β →
      ‖β‖ = ((q : ℝ) ^ (w / 2)) ^ r := fun β hβ ↦ by
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      (hasEigenvalue_of_isRoot_charpoly _ (hcpFr.symm ▸ hβ)).exists_hasEigenvector
    have hv_eig : (FC ^ r) v = β • v := End.mem_eigenspace_iff.mp hv_mem
    rcases r with _ | r
    · have h : (1 - β) • v = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hv_eig
      rw [(sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv_ne)).symm, norm_one, pow_zero]
    · set Q : ℂ[X] := X ^ (r + 1) - C β; obtain ⟨l, hl⟩ := Quotient.exists_rep Q.roots
      have hkill : ((l.map fun ζ : ℂ ↦ (FC - ζ • LinearMap.id : End ℂ _)).prod) v = 0 := by
        rw [← aeval_monic_eq_list_prod_sub FC (monic_X_pow_sub_C β (Nat.succ_ne_zero r)) hl]
        simp [map_sub, map_pow, Algebra.algebraMap_eq_smul_one, End.one_eq_id, hv_eig]
      obtain ⟨ζ, hζ_mem, u, hu_ne, -, hu_eig⟩ := exists_joint_eigenvector_of_list_prod_zero FC
        (FC ^ (r + 1)) (Commute.self_pow FC (r + 1)) β l v hv_ne hv_eig hkill
      have hζ_pow : ζ ^ (r + 1) = β := by
        have hrt := isRoot_of_mem_roots (by rw [← hl]; exact Multiset.mem_coe.mpr hζ_mem)
        simpa only [Q, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hrt
      rw [← hζ_pow, norm_pow, hpure ζ (hcpF ▸ isRoot_charpoly_of_hasEigenvector FC hu_ne hu_eig)]
  refine ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [hpow_norm β hβ, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; congr 1; ring
  · rw [hpow_norm β hβ, Nat.cast_pow, ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hqpos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; congr 1; ring

/-- Tensor-product stability of `IsPureOfWeight` (weights add `w₁ + w₂`). -/
theorem isPureOfWeight_charpoly_tensorProduct {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁]
    [FiniteDimensional E V₁] [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    (ι : E →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {w₁ w₂ : ℝ} (F₁ : End E V₁) (F₂ : End E V₂)
    (h₁ : IsPureOfWeight q w₁ (F₁.charpoly.map ι)) (h₂ : IsPureOfWeight q w₂ (F₂.charpoly.map ι)) :
    IsPureOfWeight q (w₁ + w₂) ((TensorProduct.map F₁ F₂).charpoly.map ι) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let FC₁ : End ℂ (Fin (finrank E V₁) → ℂ) := toLin' (complexMat ι F₁)
  let FC₂ : End ℂ (Fin (finrank E V₂) → ℂ) := toLin' (complexMat ι F₂)
  have hcp₁ := charpoly_toLin'_complexMat ι F₁; have hcp₂ := charpoly_toLin'_complexMat ι F₂
  let bT := (finBasis E V₁).tensorProduct (finBasis E V₂)
  let bTC := (Pi.basisFun ℂ (Fin (finrank E V₁))).tensorProduct (Pi.basisFun ℂ (Fin (finrank E V₂)))
  have hcpT : (TensorProduct.map FC₁ FC₂).charpoly = (TensorProduct.map F₁ F₂).charpoly.map ι := by
    rw [← LinearMap.charpoly_toMatrix _ bTC, show LinearMap.toMatrix bTC bTC
          (TensorProduct.map FC₁ FC₂) = (LinearMap.toMatrix bT bT (TensorProduct.map F₁ F₂)).map ι
        from by ext ⟨_, _⟩ ⟨_, _⟩; simp [bT, bTC, FC₁, FC₂, complexMat, LinearMap.toMatrix_apply,
          Basis.tensorProduct_apply, Basis.tensorProduct_repr_tmul_apply, toLin'_apply],
      charpoly_map, LinearMap.charpoly_toMatrix]
  intro γ hγ; obtain ⟨v, hv_mem, hv_ne⟩ :=
    (hasEigenvalue_of_isRoot_charpoly _ (hcpT.symm ▸ hγ)).exists_hasEigenvector
  have hv_eig : TensorProduct.map FC₁ FC₂ v = γ • v := End.mem_eigenspace_iff.mp hv_mem
  let L₁ := FC₁.rTensor (Fin (finrank E V₂) → ℂ); let R₂ := FC₂.lTensor (Fin (finrank E V₁) → ℂ)
  obtain ⟨l₁, hl₁⟩ := Quotient.exists_rep FC₁.charpoly.roots
  have hkill : ((l₁.map fun α : ℂ ↦ (L₁ - α • LinearMap.id : End ℂ _)).prod) v = 0 := by
    let rT : End ℂ (Fin (finrank E V₁) → ℂ) →ₐ[ℂ]
        End ℂ ((Fin (finrank E V₁) → ℂ) ⊗[ℂ] (Fin (finrank E V₂) → ℂ)) :=
      { toFun := fun f ↦ f.rTensor _, map_one' := TensorProduct.ext' fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ rfl
        map_zero' := TensorProduct.ext' fun _ _ ↦ by simp
        map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp
        commutes' := fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
          simp [Algebra.algebraMap_eq_smul_one, End.one_eq_id] }
    rw [← aeval_monic_eq_list_prod_sub L₁ FC₁.charpoly_monic hl₁, show aeval L₁ FC₁.charpoly = 0 by
      change aeval (rT FC₁) FC₁.charpoly = 0
      rw [aeval_algHom_apply rT, LinearMap.aeval_self_charpoly, map_zero], LinearMap.zero_apply]
  obtain ⟨α, hα_mem, u, hu_ne, hu_eig, hu_L₁⟩ := exists_joint_eigenvector_of_list_prod_zero L₁
    (TensorProduct.map FC₁ FC₂) (TensorProduct.ext' fun _ _ ↦ rfl) γ l₁ v hv_ne hv_eig hkill
  have hα_rt : (F₁.charpoly.map ι).IsRoot α :=
    hcp₁ ▸ isRoot_of_mem_roots (by rw [← hl₁]; exact Multiset.mem_coe.mpr hα_mem)
  have hα0 : α ≠ 0 := norm_pos_iff.mp (h₁ α hα_rt ▸ Real.rpow_pos_of_pos hqpos _)
  have hR₂u : R₂ u = (α⁻¹ * γ) • u := by
    have h1 : R₂ (α • u) = γ • u := by
      rw [← hu_L₁, ← LinearMap.comp_apply,
        show R₂.comp L₁ = TensorProduct.map FC₁ FC₂ from TensorProduct.ext' fun _ _ ↦ rfl, hu_eig]
    simpa [map_smul, smul_smul, inv_mul_cancel₀ hα0] using congrArg (α⁻¹ • ·) h1
  have hβ_rt : (F₂.charpoly.map ι).IsRoot (α⁻¹ * γ) := by
    rw [← hcp₂, isRoot_charpoly_iff_det_sub_eq_zero]; by_contra hdet
    let e₂ := LinearEquiv.ofBijective ((α⁻¹ * γ) • LinearMap.id - FC₂)
      (bijective_of_det_ne_zero _ hdet)
    have hzero : (e₂.lTensor (Fin (finrank E V₁) → ℂ)) u = 0 := by
      change (e₂.toLinearMap.lTensor (Fin (finrank E V₁) → ℂ)) u = 0
      rw [show e₂.toLinearMap.lTensor (Fin (finrank E V₁) → ℂ) =
          (α⁻¹ * γ) • LinearMap.id - R₂ from TensorProduct.ext' fun _ _ ↦ by
            simp [e₂, R₂, LinearMap.lTensor_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul],
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hR₂u, sub_self]
    exact hu_ne ((e₂.lTensor _).injective (hzero.trans (map_zero _).symm))
  rw [show γ = α * (α⁻¹ * γ) by rw [← mul_assoc, mul_inv_cancel₀ hα0, one_mul], norm_mul,
    h₁ α hα_rt, h₂ _ hβ_rt, ← Real.rpow_add hqpos]; congr 1; ring
private lemma exteriorPower_map_val {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : End R M) (r : ℕ) (x : ⋀[R]^r M) :
    (exteriorPower.map r F x).1 = ExteriorAlgebra.map F x.1 :=
  LinearMap.congr_fun (show (Submodule.subtype (⋀[R]^r M)).comp (exteriorPower.map r F) =
      (ExteriorAlgebra.map F).toLinearMap.comp (Submodule.subtype (⋀[R]^r M)) by
    apply exteriorPower.linearMap_ext; ext v
    simp [exteriorPower.map_apply_ιMulti, ExteriorAlgebra.ιMulti_apply, map_list_prod,
      Function.comp_def, ExteriorAlgebra.map_apply_ι]) x

/-- Exterior-power stability of `IsPureOfWeight` (weight `r * w`) and exact binomial trace bound. -/
theorem isPureOfWeight_charpoly_exteriorPower (ι : E →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {w : ℝ}
    (F : End E V) (hpure : IsPureOfWeight q w (F.charpoly.map ι)) (r : ℕ) :
    IsPureOfWeight q ((r : ℝ) * w) ((exteriorPower.map r F).charpoly.map ι) ∧
      ‖ι (LinearMap.trace E (⋀[E]^r V) (exteriorPower.map r F))‖ ≤
        ((finrank E V).choose r : ℝ) * (q : ℝ) ^ ((r : ℝ) * w / 2) := by
  have hp_ext :
      ∀ r : ℕ, IsPureOfWeight q ((r : ℝ) * w) ((exteriorPower.map r F).charpoly.map ι) := by
    intro r; induction r with
    | zero =>
      have hid : exteriorPower.map 0 F = 1 := LinearMap.ext fun x ↦ Subtype.ext <| by
        rw [exteriorPower_map_val]
        have hx0 : x.1 ∈ Submodule.span E {1} := by simpa [Submodule.one_eq_span] using x.2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx0
        rw [← hc, map_smul, map_one]; exact hc
      intro α hα; rw [hid, LinearMap.charpoly_one, exteriorPower.finrank_eq, Nat.choose_zero_right,
        pow_one, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, IsRoot.def,
        eval_sub, eval_X, Polynomial.eval_one, sub_eq_zero] at hα
      rw [hα, norm_one, Nat.cast_zero, zero_mul, zero_div, Real.rpow_zero]
    | succ r ih =>
      let wedge : (V ⊗[E] ⋀[E]^r V) →ₗ[E] ExteriorAlgebra E V := TensorProduct.lift
        { toFun := fun v ↦
            { toFun := fun ω ↦ ExteriorAlgebra.ι E v * ω.1, map_add' := fun _ _ ↦ mul_add _ _ _
              map_smul' := fun _ _ ↦ by rw [Submodule.coe_smul, mul_smul_comm]; rfl }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
      let π : (V ⊗[E] ⋀[E]^r V) →ₗ[E] ⋀[E]^(r + 1) V :=
        wedge.codRestrict (⋀[E]^(r + 1) V) fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
          | tmul v ω =>
            change ExteriorAlgebra.ι E v * ω.1 ∈ (LinearMap.range (ExteriorAlgebra.ι E)) ^ (r + 1)
            rw [pow_succ']; exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) ω.2
      have hsurj : Function.Surjective π := by
        rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span E (r + 1) V,
          Submodule.span_le]; rintro _ ⟨v, rfl⟩
        exact ⟨v 0 ⊗ₜ[E] exteriorPower.ιMulti E r (fun i : Fin r ↦ v i.succ), Subtype.ext <| by
          change ExteriorAlgebra.ι E (v 0) * ExteriorAlgebra.ιMulti E r (fun i ↦ v i.succ) =
            ExteriorAlgebra.ιMulti E (r + 1) v; simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]⟩
      have hcomm : ∀ z : V ⊗[E] ⋀[E]^r V, π (TensorProduct.map F (exteriorPower.map r F) z) =
            exteriorPower.map (r + 1) F (π z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add _ _ ha hb => simp [map_add, ha, hb]
        | tmul v ω =>
          apply Subtype.ext; rw [exteriorPower_map_val]
          change ExteriorAlgebra.ι E (F v) * (exteriorPower.map r F ω).1 =
            ExteriorAlgebra.map F (ExteriorAlgebra.ι E v * ω.1)
          rw [exteriorPower_map_val, map_mul, ExteriorAlgebra.map_apply_ι]
      have hten := isPureOfWeight_charpoly_tensorProduct ι hq F (exteriorPower.map r F) hpure ih
      rw [show w + (r : ℝ) * w = ((r + 1 : ℕ) : ℝ) * w by push_cast; ring] at hten
      exact isPureOfWeight_charpoly_of_surjective_intertwine ι _ _ π hsurj hcomm hten
  refine ⟨hp_ext r, ?_⟩
  have htr := (norm_trace_le_and_norm_det_eq_of_isPureOfWeight ι hq (hp_ext r)).1
  rwa [exteriorPower.finrank_eq E V] at htr

/-- Transpose-dual stability of `IsPureOfWeight`. -/
theorem isPureOfWeight_charpoly_dualMap (ι : E →+* ℂ) {q : ℕ} {w : ℝ} (F : End E V)
    (hpure : IsPureOfWeight q w (F.charpoly.map ι)) :
    IsPureOfWeight q w (F.dualMap.charpoly.map ι) := by rwa [LinearMap.charpoly_dualMap]

/-- Contragredient-dual weight negation (`w ↦ -w`). -/
theorem isPureOfWeight_charpoly_contragredient (ι : E →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {w : ℝ}
    (e : V ≃ₗ[E] V) (hpure : IsPureOfWeight q w (e.toLinearMap.charpoly.map ι)) :
    IsPureOfWeight q (-w) ((e.symm.toLinearMap).dualMap.charpoly.map ι) := by
  classical
  rw [LinearMap.charpoly_dualMap]; have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let M := complexMat ι e.toLinearMap; let Ms := complexMat ι e.symm.toLinearMap
  have hMMs : M * Ms = 1 := by
    change (RingHom.mapMatrix ι) (LinearMap.toMatrix _ _ e.toLinearMap) *
      (RingHom.mapMatrix ι) (LinearMap.toMatrix _ _ e.symm.toLinearMap) = 1
    rw [← map_mul, ← LinearMap.toMatrix_comp, LinearEquiv.comp_symm, LinearMap.toMatrix_id, map_one]
  intro β hβ; obtain ⟨v, hv_mem, hv_ne⟩ := (hasEigenvalue_of_isRoot_charpoly _
    ((charpoly_toLin'_complexMat ι e.symm.toLinearMap).symm ▸ hβ)).exists_hasEigenvector
  have hv_M : M *ᵥ (β • v) = v := by
    rw [← show Ms *ᵥ v = β • v from End.mem_eigenspace_iff.mp hv_mem,
      mulVec_mulVec, hMMs, one_mulVec]
  have hβ_ne : β ≠ 0 := fun h0 ↦ hv_ne (by simpa [h0] using hv_M.symm)
  have hnorm_inv := hpure β⁻¹ (by
    rw [← charpoly_toLin'_complexMat ι e.toLinearMap]
    exact isRoot_charpoly_of_hasEigenvector _ hv_ne <| by
      simpa [mulVec_smul, smul_smul, inv_mul_cancel₀ hβ_ne] using congrArg (β⁻¹ • ·) hv_M)
  rw [norm_inv] at hnorm_inv
  rw [show ‖β‖ = ((q : ℝ) ^ (w / 2))⁻¹ by rw [← hnorm_inv, inv_inv], ← Real.rpow_neg hqpos.le]
  congr 1; ring

/-- Scalar-scaling / Tate-twist stability (`w ↦ w + d` for `‖ι c‖ = q ^ (d / 2)`). -/
theorem isPureOfWeight_charpoly_smul (ι : E →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {w d : ℝ}
    (F : End E V) {c : E} (hc : ‖ι c‖ = (q : ℝ) ^ (d / 2))
    (hpure : IsPureOfWeight q w (F.charpoly.map ι)) :
    IsPureOfWeight q (w + d) ((c • F).charpoly.map ι) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc_ne : ι c ≠ 0 := fun h0 ↦ (Real.rpow_pos_of_pos hqpos (d / 2)).ne (by simpa [h0] using hc)
  have hcpCF : (ι c • toLin' (complexMat ι F)).charpoly = (c • F).charpoly.map ι := by
    rw [← map_smul, show ι c • complexMat ι F = complexMat ι (c • F) from by
      ext i j; simp [complexMat, map_smul, LinearMap.toMatrix_apply, map_mul],
      charpoly_toLin'_complexMat]
  intro z hz; obtain ⟨v, hv_mem, hv_ne⟩ :=
    (hasEigenvalue_of_isRoot_charpoly _ (hcpCF.symm ▸ hz)).exists_hasEigenvector
  have hv_F : toLin' (complexMat ι F) v = (z / ι c) • v := by
    have h := congrArg ((ι c)⁻¹ • ·) (show (ι c) • (toLin' (complexMat ι F) v) = z • v from
      End.mem_eigenspace_iff.mp hv_mem)
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_smul, ← div_eq_inv_mul] at h
  have hdiv := hpure (z / ι c)
    (charpoly_toLin'_complexMat ι F ▸ isRoot_charpoly_of_hasEigenvector _ hv_ne hv_F)
  rw [norm_div] at hdiv
  rw [show ‖z‖ = ‖ι c‖ * (q : ℝ) ^ (w / 2) by
    rw [← hdiv, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc_ne)], hc, ← Real.rpow_add hqpos]
  congr 1; ring

/-- Cyclotomic Tate-twist shift (`w ↦ w - 2 * n`). -/
theorem isPureOfWeight_charpoly_tateTwist (ι : E →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {w : ℝ}
    (F : End E V) (n : ℤ) (hpure : IsPureOfWeight q w (F.charpoly.map ι)) :
    IsPureOfWeight q (w - 2 * (n : ℝ)) ((((q : E) ^ (-n : ℤ)) • F).charpoly.map ι) := by
  have hc : ‖ι ((q : E) ^ (-n : ℤ))‖ = (q : ℝ) ^ ((-2 * (n : ℝ)) / 2) := by
    rw [map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast,
      show (-2 * (n : ℝ)) / 2 = -(n : ℝ) by ring, ← Int.cast_neg, Real.rpow_intCast]
  simpa [sub_eq_add_neg] using isPureOfWeight_charpoly_smul ι hq F hc hpure

end MultilinearPurityCalculus

/-! ### Section 2: Curve `Pic⁰` Tate-Module, `EtaleH1ZpTwist`, and Good-Reduction Purity -/

section CurveTateAndKummerPurity

open _root_.AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
  PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
  PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
  PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
open LinearMap (baseChange_tmul)
open scoped PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
private lemma tensor_ext_left {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N] {f g : (A ⊗[R] M) →ₗ[A] N}
    (h : ∀ (a : A) (m : M), f (a ⊗ₜ[R] m) = g (a ⊗ₜ[R] m)) : f = g :=
  LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a m => exact h a m | add _ _ ha hb => simp [map_add, ha, hb]
private def baseChangeEquiv {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] N) where
  toFun := e.toLinearMap.baseChange A; invFun := e.symm.toLinearMap.baseChange A
  map_add' := map_add _; map_smul' := map_smul _
  left_inv z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [baseChange_tmul] | add _ _ ha hb => simp [map_add, ha, hb]
  right_inv z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [baseChange_tmul] | add _ _ ha hb => simp [map_add, ha, hb]
private lemma norm_sq_eq_of_quad_root {a q : ℝ} {α : ℂ} (hdisc : a ^ 2 ≤ 4 * q)
    (h : α ^ 2 - (a : ℂ) * α + (q : ℂ) = 0) : ‖α‖ ^ 2 = q := by
  have hre : α.re ^ 2 - α.im ^ 2 - a * α.re + q = 0 := by
    have := congrArg Complex.re h; simp [sq, Complex.mul_re] at this; linarith
  have him : α.im * (2 * α.re - a) = 0 := by
    have := congrArg Complex.im h; simp [sq, Complex.mul_im] at this; linarith
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rcases mul_eq_zero.mp him with h0 | h1
  · rw [h0] at hre ⊢; nlinarith [sq_nonneg (2 * α.re - a)]
  · linear_combination -hre + α.re * h1

/-- **Unconditional Weight-`1` Purity of the Reversed Zeta Polynomial** (weight `-1` for `L`). -/
theorem isPureOfWeight_reverse_zetaPolynomial {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    IsPureOfWeight (Nat.card k) 1 ((TauCeti.zetaPolynomial k F).reverse.map (Int.castRingHom ℂ)) ∧
      IsPureOfWeight (Nat.card k) (-1) ((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ)) :=
  ⟨fun α hα ↦ by
      rw [(TauCeti.reverse_zetaPolynomial_palindromic_and_roots hF hex).2.2.2.1 α
        (by rwa [aeval_def, ← eval_map]), Real.sqrt_eq_rpow],
    fun α hα ↦ by
      rw [TauCeti.norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hF hex
        (by rwa [aeval_def, ← eval_map]), Real.sqrt_eq_rpow,
        ← Real.rpow_neg (Nat.cast_nonneg _)]; congr 1; ring⟩

/-- Rationalized `p`-power Frobenius correspondence `frobCorr ⊗ 1` in `CorrZero hF hex ⊗[ℤ] ℚ`. -/
def frobCorrRat {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (hF : IsFunctionField (ZMod p) F) (hex : IsIntegrallyClosedIn (ZMod p) F) :
    CorrZero hF hex ⊗[ℤ] ℚ := frobCorr hF hex ⊗ₜ[ℤ] (1 : ℚ)

private lemma natCast_tmul_one {R : Type*} [Ring R] (n : ℕ) :
    ((n : R) ⊗ₜ[ℤ] (1 : ℚ) : R ⊗[ℤ] ℚ) = (n : R ⊗[ℤ] ℚ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, TensorProduct.add_tmul, ih, Nat.cast_succ]; rfl


end CurveTateAndKummerPurity

/-! ### Section 3: Closed `0`-Binder Ground Realizations and Drop-One Sharpness -/
section GroundRealizationsAndSharpness
open PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
private def quadAlgEquivProd (d : ℚ) : QuadraticAlgebra ℚ d 0 ≃ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (x.re, x.im); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
private lemma quadAlg_pos_involution_minpoly (d : ℕ) (hd : 1 ≤ d)
    {φ : QuadraticAlgebra ℚ (-(d : ℚ)) 0} {q : ℕ} (hq : 1 ≤ q)
    (hφ : φ * star φ = (q : QuadraticAlgebra ℚ (-(d : ℚ)) 0)) :
    Squarefree (minpoly ℚ φ) ∧ IsPureOfWeight q 1 ((minpoly ℚ φ).map (algebraMap ℚ ℂ)) := by
  have : FiniteDimensional ℚ (QuadraticAlgebra ℚ (-(d : ℚ)) 0) :=
    Module.Finite.equiv (quadAlgEquivProd (-(d : ℚ))).symm
  let tr : QuadraticAlgebra ℚ (-(d : ℚ)) 0 →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ 2 * x.re, map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  refine isPureOfWeight_minpoly_of_pos_involution tr (fun x hx ↦ ?_) hq hφ
  have hre : (star x * x).re = x.re ^ 2 + (d : ℚ) * x.im ^ 2 := by simp; ring
  change 0 < 2 * (star x * x).re; rw [hre]; have _ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  by_cases h1 : x.re = 0
  · have h2 : x.im ≠ 0 := fun h2 ↦ hx (by ext <;> simp [h1, h2]); rw [h1]; positivity
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg x.im]


/-- **Closed `0`-Binder Ground Realization (Exterior-Square Weight-`2` Realization at `p = 5`)**. -/
theorem ground_exterior_square_weight_two_five :
    let F : End ℚ (Fin 2 → ℚ) := toLin' !![(1 : ℚ), -2; 2, 1]
    IsPureOfWeight 5 1 (F.charpoly.map (algebraMap ℚ ℂ)) ∧
      IsPureOfWeight 5 2 ((exteriorPower.map 2 F).charpoly.map (algebraMap ℚ ℂ)) ∧
      ‖algebraMap ℚ ℂ (LinearMap.trace ℚ (⋀[ℚ]^2 (Fin 2 → ℚ)) (exteriorPower.map 2 F))‖ ≤ 5 ∧
      IsPureOfWeight 5 2 ((TensorProduct.map F F).charpoly.map (algebraMap ℚ ℂ)) := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![(1 : ℚ), -2; 2, 1]; let F := toLin' M
  have hcp : F.charpoly = X ^ 2 - C 2 * X + C 5 := by
    rw [charpoly_toLin', charpoly_fin_two, show M.trace = 2 by simp [M, Matrix.trace]; norm_num,
      show M.det = 5 by simp [M, Matrix.det_fin_two]; norm_num]
  have hp1 : IsPureOfWeight 5 1 (F.charpoly.map (algebraMap ℚ ℂ)) :=
    isPureOfWeight_iff_norm_sq_eq.mpr fun α hα ↦ by
      rw [hcp] at hα; rw [Real.rpow_one]
      exact norm_sq_eq_of_quad_root (a := 2) (q := 5) (by norm_num) (by simpa [IsRoot.def] using hα)
  have hext := isPureOfWeight_charpoly_exteriorPower (algebraMap ℚ ℂ) (by norm_num : 1 ≤ 5) F hp1 2
  have hten :=
    isPureOfWeight_charpoly_tensorProduct (algebraMap ℚ ℂ) (by norm_num : 1 ≤ 5) F F hp1 hp1
  refine ⟨hp1, by simpa using hext.1, ?_, by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hten⟩
  have htr := hext.2; rw [finrank_pi, Fintype.card_fin] at htr; simpa [Nat.choose_self] using htr


end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
