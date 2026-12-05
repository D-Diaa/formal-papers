/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib

public section

/-!
# Vandermonde scaling identities and safe-`α` grid extraction

This file provides multivariate polynomial and Vandermonde determinant identities used in
`PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.SchurLocalTerm`:

* `PaperLib.ArithmeticGeometry.schurWeight`: the total degree `∑_{h < a} k(h) · h` attached to
  column counts `k : ℕ → ℕ`.
* `PaperLib.ArithmeticGeometry.det_vandermonde_single_scale`: scaling the `j`-th entry of
  `r : Fin a ↪ ℂ` by `X` multiplies the Vandermonde determinant by the Lagrange basis polynomial
  `(Lagrange.basis Finset.univ r j).comp (X * C (r j))`.
* `PaperLib.ArithmeticGeometry.sum_det_single_scale`: the Leibniz–Vandermonde sum identity pulling
  out the power-sum generating polynomial `∑ m, X ^ t m` from the sum of single-variable
  `X`-scalings of an alternating determinant.
* `PaperLib.ArithmeticGeometry.exists_safe_monomial_dual` and
  `PaperLib.ArithmeticGeometry.prod_one_sub_C_mul_eq_sum_esymm`: existence of a dual basis on
  monomial evaluations at safe algebraic integers (`∀ σ, 1 < ‖σ(β_r)‖`) and expansion of
  `∏_{η ∈ M} (1 - C u * η)` in terms of elementary symmetric polynomials `M.esymm`.
* `PaperLib.ArithmeticGeometry.exists_safe_alpha_extraction`: extracts any multivariate polynomial
  in the elementary symmetric polynomials of `a`-element multisets at all complex embeddings of `E`
  as a finite linear combination of `ν`-fold products
  `∏ i, ∏ σ, ∏_{η ∈ M σ} (1 - C (σ (α r i)) * η)` using safe algebraic integers `α r i`
  (`α r i = 0` or `∀ σ, 1 < ‖σ (α r i)‖`).

## Relation to the literature

This algebraic reduction of elementary symmetric polynomials to products of characteristic-style
factors at scaled algebraic integers supports the trace-formula methods of Kottwitz (1992),
Harris–Taylor (2001, §III.2), Shin (2011), and Caraiani (2012).
-/

noncomputable section

namespace PaperLib.ArithmeticGeometry

open scoped Matrix Polynomial
open NumberField Matrix Polynomial Finset

/-! ## Algebraic preliminaries -/


/-! ### Schur weights and Vandermonde scaling identities -/

section SchurPolynomials

/-- The total degree `∑_{h < a} h · k(h)` of the Schur polynomial attached to column counts `k`. -/
@[expose] def schurWeight (a : ℕ) (k : ℕ → ℕ) : ℕ :=
  ∑ h : Fin a, k h * h.val

@[simp] lemma schurWeight_zero (a : ℕ) : schurWeight a 0 = 0 := by
  simp [schurWeight]


/-- Scaling the `j`-th entry of `r : Fin a ↪ ℂ` by `X` multiplies the Vandermonde determinant by
`(Lagrange.basis Finset.univ r j).comp (X * C (r j))`. -/
lemma det_vandermonde_single_scale {a : ℕ} (r : Fin a ↪ ℂ) (j : Fin a) :
    (Matrix.vandermonde fun i : Fin a ↦ (if i = j then X else 1) * C (r i)).det =
      (Lagrange.basis Finset.univ r j).comp (X * C (r j)) * C (Matrix.vandermonde r).det := by
  let r' : Fin a → ℂ[X] := fun i ↦ (if i = j then X else 1) * C (r i)
  change (Matrix.vandermonde r').det = _
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Lagrange.basis, Polynomial.prod_comp,
    map_prod]
  have h_factor (i k : Fin a) (hik : i < k) :
      r' k - r' i =
        (if k = j then (Lagrange.basisDivisor (r j) (r i)).comp (X * C (r j))
         else if i = j then (Lagrange.basisDivisor (r j) (r k)).comp (X * C (r j))
         else 1) * C (r k - r i) := by
    by_cases hkj : k = j
    · subst hkj
      have hij : i ≠ k := hik.ne
      have hne : r k - r i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (r.injective h.symm)
      simp only [r', ↓reduceIte, hij, one_mul, Lagrange.basisDivisor, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp]
      rw [mul_assoc, mul_comm (X * C (r k) - C (r i)), ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hne, C_1, one_mul]
    · by_cases hij : i = j
      · subst hij
        have hne : r i - r k ≠ 0 := sub_ne_zero.mpr fun h ↦ hik.ne (r.injective h)
        simp only [r', hkj, ↓reduceIte, one_mul, Lagrange.basisDivisor, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp]
        have h_neg : r k - r i = -(r i - r k) := by ring
        rw [h_neg, C_neg, mul_neg, mul_assoc, mul_comm (X * C (r i) - C (r k)), ← mul_assoc,
          ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]
        ring
      · simp [r', hkj, hij, map_sub]
  have h_prod_eq :
      ∏ i : Fin a, ∏ k ∈ Finset.Ioi i, (r' k - r' i) =
      (∏ i : Fin a, ∏ k ∈ Finset.Ioi i,
        (if k = j then (Lagrange.basisDivisor (r j) (r i)).comp (X * C (r j))
         else if i = j then (Lagrange.basisDivisor (r j) (r k)).comp (X * C (r j))
         else 1)) *
      ∏ i : Fin a, ∏ k ∈ Finset.Ioi i, C (r k - r i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ h_factor i k (Finset.mem_Ioi.mp hk)
  rw [h_prod_eq]
  congr 1
  · let f : Fin a → ℂ[X] := fun l ↦ (Lagrange.basisDivisor (r j) (r l)).comp (X * C (r j))
    have h_split :
        ∏ l ∈ Finset.univ.erase j, f l =
          (∏ l ∈ Finset.Iio j, f l) * (∏ l ∈ Finset.Ioi j, f l) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (lt_asymm (Finset.mem_Iio.mp hx1) (Finset.mem_Ioi.mp hx2)))]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, ne_iff_lt_or_gt]
    rw [h_split]
    have h_inner (i : Fin a) :
        ∏ k ∈ Finset.Ioi i, (if k = j then f i else if i = j then f k else 1) =
          if i < j then f i else if i = j then ∏ k ∈ Finset.Ioi j, f k else 1 := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [hij, ↓reduceIte]
        rw [Finset.prod_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj, hij.ne]
        · intro hj
          exact absurd (Finset.mem_Ioi.mpr hij) hj
      · simp only [lt_irrefl, ↓reduceIte]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ i := (Finset.mem_Ioi.mp hk).ne'
        simp [hkj]
      · simp only [not_lt.mpr hji.le, hji.ne', ↓reduceIte]
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (hji.trans (Finset.mem_Ioi.mp hk)).ne'
        rw [ite_eq_right_iff]
        intro h_eq
        exact absurd h_eq hkj
    change ∏ i : Fin a, ∏ k ∈ Finset.Ioi i,
        (if k = j then f i else if i = j then f k else 1) = _
    simp_rw [h_inner]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [lt_irrefl, ↓reduceIte]
    rw [mul_comm]
    congr 1
    have h_zero_out :
        ∏ i ∈ Finset.univ.erase j,
            (if i < j then f i else if i = j then ∏ k ∈ Finset.Ioi j, f k else 1) =
          ∏ i ∈ (Finset.univ.erase j).filter (· < j), f i := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      by_cases hlt : i < j <;> simp [hlt, hij]
    rw [h_zero_out]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio,
      and_iff_right_iff_imp]
    exact ne_of_lt
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]

/-- **Leibniz–Vandermonde sum identity**: summing the alternating determinant over single-variable
`X`-scalings pulls out the power-sum generating polynomial `∑ m, X ^ t m`. -/
lemma sum_det_single_scale {a : ℕ} (r : Fin a → ℂ) (t : Fin a → ℕ) :
    ∑ j : Fin a,
        (Matrix.of fun i m : Fin a ↦ ((if i = j then X else 1) * C (r i)) ^ t m).det =
      (∑ m : Fin a, X ^ t m) * C (Matrix.of fun i m : Fin a ↦ r i ^ t m).det := by
  simp_rw [Matrix.det_apply]
  rw [Finset.sum_comm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h_term (j : Fin a) :
      ∏ i : Fin a, ((if σ i = j then X else 1) * C (r (σ i))) ^ t i =
        X ^ t (σ⁻¹ j) * C (∏ i : Fin a, r (σ i) ^ t i) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
    congr 1
    rw [Finset.prod_eq_single (σ⁻¹ j)]
    · simp
    · intro i _ hi
      have hne : σ i ≠ j := fun h ↦ hi (by simp [← h])
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [Matrix.of_apply, h_term]
  have h_smul :
      ∑ j : Fin a, Equiv.Perm.sign σ • (X ^ t (σ⁻¹ j) * C (∏ i : Fin a, r (σ i) ^ t i)) =
        (∑ j : Fin a, X ^ t (σ⁻¹ j)) *
          (Equiv.Perm.sign σ • C (∏ i : Fin a, r (σ i) ^ t i)) := by
    rw [← Finset.smul_sum, ← Finset.sum_mul, mul_smul_comm]
  rw [h_smul, Equiv.sum_comp σ⁻¹ (fun m : Fin a ↦ X ^ t m)]
  simp [Units.smul_def, zsmul_eq_mul]


end SchurPolynomials

/-! ## Safe-`α` multivariate grid extraction -/

section SafeAlphaGrid

/-- A multivariate polynomial of total degree `≤ D` in `N` variables vanishing on `{0, ..., D}^N`
is identically zero. -/
private lemma mvPoly_eq_zero_of_eval_fin {N D : ℕ} {p : MvPolynomial (Fin N) ℂ}
    (hdeg : p.totalDegree ≤ D)
    (h : ∀ x : Fin N → Fin (D + 1), MvPolynomial.eval (fun i ↦ ((x i).val : ℂ)) p = 0) :
    p = 0 := by
  classical
  by_contra hp
  let S : Finset ℂ := Finset.univ.image fun r : Fin (D + 1) ↦ (r.val : ℂ)
  have hS_card : S.card = D + 1 := by
    rw [Finset.card_image_of_injective _ fun r₁ r₂ h12 ↦ Fin.ext (Nat.cast_injective h12)]
    simp
  have h_sz := MvPolynomial.schwartz_zippel_totalDegree hp S
  have h_all :
      (Fintype.piFinset fun _ : Fin N ↦ S).filter (fun f ↦ MvPolynomial.eval f p = 0) =
        Fintype.piFinset fun _ : Fin N ↦ S := by
    rw [Finset.filter_eq_self]
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    have h_ex (i : Fin N) : ∃ r : Fin (D + 1), (r.val : ℂ) = f i := by
      simpa [S] using hf i
    choose x hx using h_ex
    have hf_eq : f = fun i ↦ ((x i).val : ℂ) := funext fun i ↦ (hx i).symm
    rw [hf_eq]
    exact h x
  rw [h_all, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h_sz
  have hS_pos : (0 : NNRat) < (S.card : NNRat) := by rw [hS_card]; positivity
  have h_pow_ne : ((S.card : NNRat) ^ N) ≠ 0 := pow_ne_zero N hS_pos.ne'
  rw [Nat.cast_pow, div_self h_pow_ne] at h_sz
  have h_lt : (p.totalDegree : NNRat) / (S.card : NNRat) < 1 := by
    rw [div_lt_one hS_pos, hS_card]
    exact_mod_cast Nat.lt_succ_of_le hdeg
  exact not_lt_of_ge h_sz h_lt

/-- For any number field `E` and rank `a`, there exists a finite family of algebraic integers
`β : Fin m₁ → 𝓞 E`, each satisfying `1 < ‖σ (β r : E)‖` for every complex embedding `σ`, whose
monomial evaluations `d ↦ ∏ σ, (σ (β r)) ^ (d σ)` admit a dual basis `w`. -/
lemma exists_safe_monomial_dual {E : Type} [Field E] [NumberField E] (a : ℕ) :
    ∃ (m₁ : ℕ) (β : Fin m₁ → 𝓞 E) (w : ((E →+* ℂ) → Fin (a + 1)) → Fin m₁ → ℂ),
      (∀ (r : Fin m₁) (σ : E →+* ℂ), 1 < ‖σ (β r : E)‖) ∧
      (∀ d₀ d : (E →+* ℂ) → Fin (a + 1),
        ∑ r : Fin m₁, w d₀ r * ∏ σ : E →+* ℂ, (σ (β r : E)) ^ (d σ).val =
          if d = d₀ then 1 else 0) := by
  classical
  let N : ℕ := Module.finrank ℚ E
  have h_card_emb : Fintype.card (E →+* ℂ) = N := by
    have h_eqv : (E →+* ℂ) ≃ (E →ₐ[ℚ] ℂ) :=
      { toFun := RingHom.toRatAlgHom
        invFun := AlgHom.toRingHom
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr h_eqv]
    exact AlgHom.card ℚ E ℂ
  have h_card_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) = N := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]
  let e_idx : Fin N ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 E) :=
    (Fintype.equivFinOfCardEq h_card_idx).symm
  let e_emb : Fin N ≃ (E →+* ℂ) := (Fintype.equivFinOfCardEq h_card_emb).symm
  let b : Fin N → 𝓞 E := fun k ↦ NumberField.RingOfIntegers.basis E (e_idx k)
  let bQ : Module.Basis (Fin N) ℚ E := (NumberField.integralBasis E).reindex e_idx.symm
  have hbQ (k : Fin N) : bQ k = (b k : E) := by
    simp [bQ, b, NumberField.integralBasis_apply]
  let A : Matrix (E →+* ℂ) (Fin N) ℂ := Matrix.of fun σ k ↦ σ (b k : E)
  have hA_rows : LinearIndependent ℂ (fun σ : E →+* ℂ ↦ fun k : Fin N ↦ A σ k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_all (x : E) : ∑ σ : E →+* ℂ, c σ * σ x = 0 := by
      have hx := bQ.sum_repr x
      rw [← hx]
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : ∑ σ : E →+* ℂ, c σ * σ (b k : E) = 0 := by
        simpa [A, smul_eq_mul] using congrFun hc k
      have h_pull :
          ∑ σ : E →+* ℂ, c σ * σ ((bQ.repr x k) • bQ k) =
            (bQ.repr x k : ℂ) * ∑ σ : E →+* ℂ, c σ * σ (b k : E) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have h_rat : σ (algebraMap ℚ E (bQ.repr x k)) = (bQ.repr x k : ℂ) := by
          simp
        rw [Algebra.smul_def, map_mul, h_rat, hbQ]
        ring
      rw [h_pull, hk, mul_zero]
    have h_ind := linearIndependent_monoidHom E ℂ
    have h_comp := h_ind.comp (fun σ : E →+* ℂ ↦ (σ : E →* ℂ))
      (fun σ₁ σ₂ h ↦ RingHom.ext fun x ↦ congrFun (congrArg DFunLike.coe h) x)
    have h_sum_zero : ∑ σ : E →+* ℂ, c σ • (fun x : E ↦ (σ : E →* ℂ) x) = 0 := by
      funext x
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h_all x
    exact Fintype.linearIndependent_iff.mp h_comp c h_sum_zero
  let A_sq : Matrix (Fin N) (Fin N) ℂ := A.submatrix e_emb id
  have hA_sq_inj : Function.Injective (Matrix.vecMulLinear A_sq) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h_li : LinearIndependent ℂ A_sq := hA_rows.comp e_emb e_emb.injective
    have hv' : ∑ i : Fin N, v i • A_sq i = 0 := by
      funext j
      simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using congrFun hv j
    funext i
    exact Fintype.linearIndependent_iff.mp h_li v hv' i
  have hA_sq_surj : Function.Surjective (Matrix.vecMulLinear A_sq) :=
    LinearMap.injective_iff_surjective.mp hA_sq_inj
  have hA_sq_unit : IsUnit A_sq := by
    choose row hrow using fun j : Fin N ↦ hA_sq_surj (Pi.single j (1 : ℂ))
    let B : Matrix (Fin N) (Fin N) ℂ := Matrix.of row
    have hBA : B * A_sq = 1 := by
      ext i j
      simpa [B, Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
        Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hrow i) j
    exact ⟨⟨A_sq, B, mul_eq_one_comm.mp hBA, hBA⟩, rfl⟩
  obtain ⟨A_inv_u, hA_inv_u⟩ := hA_sq_unit
  let A_inv : Matrix (Fin N) (E →+* ℂ) ℂ := A_inv_u⁻¹.1.submatrix id e_emb.symm
  have hA_mul_inv : A * A_inv = 1 := by
    ext σ₁ σ₂
    have hmul : A_sq * A_inv_u⁻¹.1 = 1 := by rw [← hA_inv_u]; exact Units.mul_inv A_inv_u
    have h1 := congrFun₂ hmul (e_emb.symm σ₁) (e_emb.symm σ₂)
    simpa [A_sq, A_inv, Matrix.mul_apply, Matrix.one_apply, e_emb.symm.injective.eq_iff] using h1
  let D : ℕ := a * N
  let M : ℕ := ⌈∑ k : Fin N, ∑ σ : E →+* ℂ, (D : ℝ) * ‖σ (b k : E)‖⌉₊ + 2
  let Grid := Fin N → Fin (D + 1)
  let xGrid (n : Grid) : 𝓞 E := (M : 𝓞 E) + ∑ k : Fin N, (n k : 𝓞 E) * b k
  have hx_norm (n : Grid) (σ : E →+* ℂ) : 1 < ‖σ (xGrid n : E)‖ := by
    have h_tri : ‖∑ k : Fin N, ((n k).val : ℂ) * σ (b k : E)‖ ≤
        ∑ k : Fin N, ∑ τ : E →+* ℂ, (D : ℝ) * ‖τ (b k : E)‖ := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : ‖((n k).val : ℂ) * σ (b k : E)‖ ≤ (D : ℝ) * ‖σ (b k : E)‖ := by
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (n k).isLt)
          (norm_nonneg _)
      have h2 : (D : ℝ) * ‖σ (b k : E)‖ ≤ ∑ τ : E →+* ℂ, (D : ℝ) * ‖τ (b k : E)‖ :=
        Finset.single_le_sum (f := fun τ : E →+* ℂ ↦ (D : ℝ) * ‖τ (b k : E)‖)
          (fun τ _ ↦ mul_nonneg (Nat.cast_nonneg D) (norm_nonneg _)) (Finset.mem_univ σ)
      exact h1.trans h2
    have h_M : (∑ k : Fin N, ∑ τ : E →+* ℂ, (D : ℝ) * ‖τ (b k : E)‖) + 1 < (M : ℝ) := by
      have hceil := Nat.le_ceil (∑ k : Fin N, ∑ τ : E →+* ℂ, (D : ℝ) * ‖τ (b k : E)‖)
      push_cast [M]
      linarith
    have h_eq : σ (xGrid n : E) = (M : ℂ) + ∑ k : Fin N, ((n k).val : ℂ) * σ (b k : E) := by
      simp [xGrid, map_add, map_sum, map_mul]
    rw [h_eq]
    have h_rev := norm_sub_norm_le (M : ℂ) (-(∑ k : Fin N, ((n k).val : ℂ) * σ (b k : E)))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at h_rev
    linarith
  let Idx := (E →+* ℂ) → Fin (a + 1)
  let Φ_vec (n : Grid) : Idx → ℂ := fun d ↦ ∏ σ : E →+* ℂ, (σ (xGrid n : E)) ^ (d σ).val
  have h_span : Submodule.span ℂ (Set.range Φ_vec) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
    by_contra hv
    obtain ⟨L, hLv, hL_zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    let c : Idx → ℂ := fun d ↦ L (Pi.single d 1)
    have hL_eval (u : Idx → ℂ) : L u = ∑ d : Idx, c d * u d := by
      have hu : u = ∑ d : Idx, u d • Pi.single d (1 : ℂ) := by
        ext d; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hc_orth (n : Grid) : ∑ d : Idx, c d * Φ_vec n d = 0 := by
      rw [← hL_eval]
      have hmem : L (Φ_vec n) ∈ Submodule.map L (Submodule.span ℂ (Set.range Φ_vec)) :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨n, rfl⟩)
      rw [hL_zero, Submodule.mem_bot] at hmem
      exact hmem
    let P : MvPolynomial (E →+* ℂ) ℂ :=
      ∑ d : Idx, MvPolynomial.C (c d) * ∏ σ : E →+* ℂ, MvPolynomial.X σ ^ (d σ).val
    let f : MvPolynomial (E →+* ℂ) ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ :=
      MvPolynomial.aeval fun σ : E →+* ℂ ↦
        MvPolynomial.C (M : ℂ) + ∑ k : Fin N, MvPolynomial.C (A σ k) * MvPolynomial.X k
    let g : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (E →+* ℂ) ℂ :=
      MvPolynomial.aeval fun k : Fin N ↦
        ∑ σ : E →+* ℂ, MvPolynomial.C (A_inv k σ) * (MvPolynomial.X σ - MvPolynomial.C (M : ℂ))
    have hgf : g.comp f = AlgHom.id ℂ _ := by
      refine MvPolynomial.algHom_ext fun σ ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_add, map_sum, map_mul]
      have h_lin :
          ∑ k : Fin N, MvPolynomial.C (A σ k) *
            ∑ τ : E →+* ℂ, MvPolynomial.C (A_inv k τ) *
              (MvPolynomial.X τ - MvPolynomial.C (M : ℂ)) =
          MvPolynomial.X σ - MvPolynomial.C (M : ℂ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have h_term (τ : E →+* ℂ) :
            ∑ k : Fin N, MvPolynomial.C (A σ k) *
              (MvPolynomial.C (A_inv k τ) * (MvPolynomial.X τ - MvPolynomial.C (M : ℂ))) =
            MvPolynomial.C ((A * A_inv) σ τ) * (MvPolynomial.X τ - MvPolynomial.C (M : ℂ)) := by
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul]
        simp_rw [h_term, hA_mul_inv, Matrix.one_apply]
        rw [Finset.sum_eq_single σ]
        · simp
        · intro τ _ hτσ; simp [hτσ.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h_lin]
      ring
    have hf_deg : (f P).totalDegree ≤ D := by
      rw [map_sum]
      refine MvPolynomial.totalDegree_finsetSum_le fun d _ ↦ ?_
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have h_each (σ : E →+* ℂ) : (f (MvPolynomial.X σ ^ (d σ).val)).totalDegree ≤ a := by
        rw [map_pow]
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        have h1 : (f (MvPolynomial.X σ)).totalDegree ≤ 1 := by
          simp only [f, MvPolynomial.aeval_X]
          refine (MvPolynomial.totalDegree_add _ _).trans
            (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1) ?_)
          refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp [MvPolynomial.totalDegree_X]
        have hd : (d σ).val ≤ a := Nat.le_of_lt_succ (d σ).isLt
        nlinarith
      calc ∑ σ : E →+* ℂ, (f (MvPolynomial.X σ ^ (d σ).val)).totalDegree
          ≤ ∑ _σ : E →+* ℂ, a := Finset.sum_le_sum fun σ _ ↦ h_each σ
        _ = Fintype.card (E →+* ℂ) * a := by simp
        _ = D := by rw [h_card_emb, mul_comm]
    have hf_zero (n : Grid) : MvPolynomial.eval (fun k ↦ ((n k).val : ℂ)) (f P) = 0 := by
      have h_ev : MvPolynomial.eval (fun k ↦ ((n k).val : ℂ)) (f P) =
          MvPolynomial.eval (fun σ : E →+* ℂ ↦ σ (xGrid n : E)) P := by
        change MvPolynomial.aeval (fun k ↦ ((n k).val : ℂ)) (MvPolynomial.bind₁ _ P) =
          MvPolynomial.aeval (fun σ : E →+* ℂ ↦ σ (xGrid n : E)) P
        rw [MvPolynomial.aeval_bind₁]
        have h_hom :
            MvPolynomial.aeval (R := ℂ) (fun σ : E →+* ℂ ↦
                MvPolynomial.aeval (R := ℂ) (fun k ↦ ((n k).val : ℂ))
                  (MvPolynomial.C (M : ℂ) +
                    ∑ k : Fin N, MvPolynomial.C (A σ k) * MvPolynomial.X k)) =
              MvPolynomial.aeval (R := ℂ) (fun σ : E →+* ℂ ↦ σ (xGrid n : E)) := by
          refine MvPolynomial.algHom_ext fun σ ↦ ?_
          simp [xGrid, A, map_add, map_sum, map_mul, mul_comm]
        exact congrFun (congrArg DFunLike.coe h_hom) P
      rw [h_ev]
      simpa [P, Φ_vec, map_sum, map_mul, map_prod] using hc_orth n
    have hP_zero : P = 0 := by
      have hf0 := mvPoly_eq_zero_of_eval_fin hf_deg hf_zero
      have := congrArg g hf0
      rw [map_zero] at this
      simpa [← AlgHom.comp_apply, hgf] using this
    have hc_zero (d : Idx) : c d = 0 := by
      let m : (E →+* ℂ) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun σ ↦ (d σ).val)
      have h_coeff := congrArg (fun q : MvPolynomial (E →+* ℂ) ℂ ↦ q.coeff m) hP_zero
      rw [AddMonoidAlgebra.coeff_zero] at h_coeff
      have h_eq : P.coeff m = c d := by
        simp only [P, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single d]
        · have h_mon : (∏ σ : E →+* ℂ, MvPolynomial.X σ ^ (d σ).val : MvPolynomial (E →+* ℂ) ℂ) =
              MvPolynomial.monomial m 1 := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
              (Finset.subset_univ _)]
            · refine Finset.prod_congr rfl fun σ _ ↦ rfl
            · intro _ _; simp
          rw [h_mon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp
        · intro d' _ hd'
          let m' : (E →+* ℂ) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun σ ↦ (d' σ).val)
          have h_mon :
              (∏ σ : E →+* ℂ, MvPolynomial.X σ ^ (d' σ).val : MvPolynomial (E →+* ℂ) ℂ) =
                MvPolynomial.monomial m' 1 := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
              (Finset.subset_univ _)]
            · refine Finset.prod_congr rfl fun σ _ ↦ rfl
            · intro _ _; simp
          have hm_ne : m' ≠ m := by
            intro hm
            apply hd'
            ext σ
            exact congrFun (congrArg DFunLike.coe hm) σ
          rw [h_mon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp [hm_ne]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact h_eq.symm.trans h_coeff
    exact hLv (by rw [hL_eval]; simp [hc_zero])
  let e_grid : Fin (Fintype.card Grid) ≃ Grid := (Fintype.equivFin Grid).symm
  have h_coeff (d₀ : Idx) : ∃ w : Fin (Fintype.card Grid) → ℂ,
      ∑ r : Fin (Fintype.card Grid), w r • Φ_vec (e_grid r) = Pi.single d₀ (1 : ℂ) := by
    have h_mem : Pi.single d₀ (1 : ℂ) ∈ Submodule.span ℂ (Set.range (Φ_vec ∘ e_grid)) := by
      have h_eq : Set.range (Φ_vec ∘ e_grid) = Set.range Φ_vec := by
        ext y; simp [Set.mem_range, e_grid.surjective.exists]
      rw [h_eq, h_span]
      trivial
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp h_mem
  choose w hw using h_coeff
  refine ⟨Fintype.card Grid, fun r ↦ xGrid (e_grid r), w,
    fun r σ ↦ hx_norm (e_grid r) σ, fun d₀ d ↦ ?_⟩
  have h_ev := congrFun (hw d₀) d
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Φ_vec, Pi.single_apply] using h_ev

/-- Expanding `∏_{η ∈ M} (1 - C u * η)` in terms of `M.esymm`. -/
lemma prod_one_sub_C_mul_eq_sum_esymm {R : Type*} [CommRing R] (u : R) {a : ℕ}
    (M : Multiset R[X]) (hM : M.card = a) :
    (M.map fun η : R[X] ↦ 1 - C u * η).prod =
      ∑ d : Fin (a + 1), C ((-1 : R) ^ d.val * u ^ d.val) * M.esymm d.val := by
  classical
  induction a generalizing M with
  | zero =>
    rw [Multiset.card_eq_zero.mp hM]
    simp [Multiset.esymm]
  | succ a ih =>
    have hne : M ≠ 0 := by intro h0; simp [h0] at hM
    obtain ⟨η, hη⟩ := Multiset.exists_mem_of_ne_zero hne
    set M' : Multiset R[X] := M.erase η
    have h_cons : η ::ₘ M' = M := Multiset.cons_erase hη
    rw [← h_cons] at hM ⊢
    have hM' : M'.card = a := by simpa using hM
    rw [Multiset.map_cons, Multiset.prod_cons, ih M' hM', sub_mul, one_mul, Finset.mul_sum]
    have h_esymm_cons (k : ℕ) :
        (η ::ₘ M').esymm (k + 1) = M'.esymm (k + 1) + η * M'.esymm k := by
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map]
      congr 1
      rw [← Multiset.sum_map_mul_left]
      congr 1
      refine Multiset.map_congr rfl fun s _ ↦ ?_
      simp [Multiset.prod_cons]
    have h_zero : (η ::ₘ M').esymm 0 = 1 := by simp [Multiset.esymm]
    have h_top : M'.esymm (a + 1) = 0 := by
      simp only [Multiset.esymm]
      have h_card0 : (M'.powersetCard (a + 1)).card = 0 := by
        rw [Multiset.card_powersetCard, hM']
        exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)
      rw [Multiset.card_eq_zero.mp h_card0]
      simp
    have h_rhs :
        ∑ d : Fin (a + 2), C ((-1 : R) ^ d.val * u ^ d.val) * (η ::ₘ M').esymm d.val =
          1 + ∑ i : Fin (a + 1), C ((-1 : R) ^ (i.val + 1) * u ^ (i.val + 1)) * M'.esymm (i.val + 1)
            + ∑ i : Fin (a + 1),
                C ((-1 : R) ^ (i.val + 1) * u ^ (i.val + 1)) * (η * M'.esymm i.val) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, h_zero, pow_zero, mul_one, C_1, Fin.val_succ, h_esymm_cons, mul_add,
        Finset.sum_add_distrib, add_assoc]
    rw [h_rhs, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, C_1, Fin.val_succ]
    have h_shift :
        ∑ i : Fin a, C ((-1 : R) ^ (i.val + 1) * u ^ (i.val + 1)) * M'.esymm (i.val + 1) =
          ∑ i : Fin (a + 1),
            C ((-1 : R) ^ (i.val + 1) * u ^ (i.val + 1)) * M'.esymm (i.val + 1) := by
      rw [Fin.sum_univ_castSucc]
      simp [h_top]
    have h_second :
        ∑ i : Fin (a + 1), C u * η * (C ((-1 : R) ^ i.val * u ^ i.val) * M'.esymm i.val) =
          -∑ i : Fin (a + 1),
            C ((-1 : R) ^ (i.val + 1) * u ^ (i.val + 1)) * (η * M'.esymm i.val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [pow_succ, C_mul, C_neg, C_1]
      ring
    rw [h_second, ← h_shift]
    have h0 : M'.esymm 0 = 1 := by simp [Multiset.esymm]
    rw [h0]
    ring

/-- Every multivariate polynomial `F` in `((E →+* ℂ) × Fin a)` can be extracted as a finite
`ℂ`-linear combination of `ν`-fold products `∏ i : Fin ν, ∏ σ, ∏_{η ∈ M σ} (1 - C (σ (α r i)) η)`
using safe scaling tuples `α r i` (`α r i = 0 ∨ ∀ σ, 1 < ‖σ (α r i : E)‖`). -/
lemma exists_safe_alpha_extraction {E : Type} [Field E] [NumberField E] (a : ℕ)
    (F : MvPolynomial ((E →+* ℂ) × Fin a) ℂ) :
    ∃ (ν : ℕ) (_ : NeZero ν) (m : ℕ) (α : Fin m → Fin ν → 𝓞 E) (c_comb : Fin m → ℂ),
      (∀ (r : Fin m) (i : Fin ν), α r i = 0 ∨ ∀ σ : E →+* ℂ, 1 < ‖σ (α r i : E)‖) ∧
      (∀ (M : (E →+* ℂ) → Multiset ℂ[X]),
        (∀ σ : E →+* ℂ, (M σ).card = a) →
        ∑ r : Fin m, c_comb r •
            ∏ i : Fin ν, ∏ σ : E →+* ℂ,
              ((M σ).map fun η : ℂ[X] ↦ 1 - C (σ (α r i : E)) * η).prod =
          MvPolynomial.aeval (fun p : (E →+* ℂ) × Fin a ↦ (M p.1).esymm (p.2.val + 1)) F) := by
  classical
  obtain ⟨m₁, β, w, hβ_norm, hw_dual⟩ := exists_safe_monomial_dual (E := E) a
  let Idx := (E →+* ℂ) → Fin (a + 1)
  let singleVal (p : (E →+* ℂ) × Fin a) : Idx :=
    fun σ ↦ if σ = p.1 then ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩ else 0
  have h_extract_single (p : (E →+* ℂ) × Fin a) (M : (E →+* ℂ) → Multiset ℂ[X])
      (hM : ∀ σ, (M σ).card = a) :
      ∑ r : Fin m₁, ((-1 : ℂ) ^ (p.2.val + 1) * w (singleVal p) r) •
          ∏ σ : E →+* ℂ, ((M σ).map fun η : ℂ[X] ↦ 1 - C (σ (β r : E)) * η).prod =
        (M p.1).esymm (p.2.val + 1) := by
    have h_exp (r : Fin m₁) :
        ∏ σ : E →+* ℂ, ((M σ).map fun η : ℂ[X] ↦ 1 - C (σ (β r : E)) * η).prod =
          ∑ d : Idx,
            C ((-1 : ℂ) ^ (∑ σ : E →+* ℂ, (d σ).val) *
              ∏ σ : E →+* ℂ, (σ (β r : E)) ^ (d σ).val) *
            ∏ σ : E →+* ℂ, (M σ).esymm (d σ).val := by
      simp_rw [prod_one_sub_C_mul_eq_sum_esymm _ _ (hM _)]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp_rw [h_exp, Algebra.smul_def, Polynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_inner (d : Idx) :
        ∑ r : Fin m₁,
          C ((-1 : ℂ) ^ (p.2.val + 1) * w (singleVal p) r) *
            (C ((-1 : ℂ) ^ (∑ σ : E →+* ℂ, (d σ).val) *
              ∏ σ : E →+* ℂ, (σ (β r : E)) ^ (d σ).val) *
            ∏ σ : E →+* ℂ, (M σ).esymm (d σ).val) =
          (if d = singleVal p then 1 else 0) * ∏ σ : E →+* ℂ, (M σ).esymm (d σ).val := by
      have h_pull :
          ∑ r : Fin m₁,
            C ((-1 : ℂ) ^ (p.2.val + 1) * w (singleVal p) r) *
              (C ((-1 : ℂ) ^ (∑ σ : E →+* ℂ, (d σ).val) *
                ∏ σ : E →+* ℂ, (σ (β r : E)) ^ (d σ).val) *
              ∏ σ : E →+* ℂ, (M σ).esymm (d σ).val) =
          C ((-1 : ℂ) ^ (p.2.val + 1) * (-1 : ℂ) ^ (∑ σ : E →+* ℂ, (d σ).val) *
              ∑ r : Fin m₁, w (singleVal p) r * ∏ σ : E →+* ℂ, (σ (β r : E)) ^ (d σ).val) *
            ∏ σ : E →+* ℂ, (M σ).esymm (d σ).val := by
        rw [Finset.mul_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by simp only [map_mul]; ring
      rw [h_pull, hw_dual (singleVal p) d]
      split_ifs with hd
      · subst hd
        have h_sum_sv : ∑ σ : E →+* ℂ, (singleVal p σ).val = p.2.val + 1 := by
          rw [Finset.sum_eq_single p.1]
          · simp [singleVal]
          · intro σ _ hσ; simp [singleVal, hσ]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h_sum_sv, mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, C_1]
      · simp
    simp_rw [h_inner]
    rw [Finset.sum_eq_single (singleVal p)]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.prod_eq_single p.1]
      · simp [singleVal]
      · intro σ _ hσ; simp [singleVal, hσ, Multiset.esymm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  let ν : ℕ := max 1 F.totalDegree
  have hν_inst : NeZero ν := ⟨Nat.ne_of_gt (lt_of_lt_of_le one_pos (le_max_left 1 F.totalDegree))⟩
  let A_set : Set (Fin ν → 𝓞 E) :=
    {α | ∀ i : Fin ν, α i = 0 ∨ ∀ σ : E →+* ℂ, 1 < ‖σ (α i : E)‖}
  let genFn (α : Fin ν → 𝓞 E) (M : (E →+* ℂ) → Multiset ℂ[X]) : ℂ[X] :=
    ∏ i : Fin ν, ∏ σ : E →+* ℂ, ((M σ).map fun η : ℂ[X] ↦ 1 - C (σ (α i : E)) * η).prod
  have h_monomial (d : ((E →+* ℂ) × Fin a) →₀ ℕ) (hd : d.sum (fun _ k ↦ k) ≤ ν) :
      ∃ (S : Finset (Fin ν → 𝓞 E)) (c : (Fin ν → 𝓞 E) → ℂ),
        (∀ α ∈ S, α ∈ A_set) ∧
        ∀ (M : (E →+* ℂ) → Multiset ℂ[X]), (∀ σ, (M σ).card = a) →
          ∑ α ∈ S, c α • genFn α M =
            d.prod fun p k ↦ ((M p.1).esymm (p.2.val + 1)) ^ k := by
    let L : List ((E →+* ℂ) × Fin a) :=
      d.support.toList.flatMap fun p ↦ List.replicate (d p) p
    have hL_len : L.length = d.sum (fun _ k ↦ k) := by
      simp only [L, List.length_flatMap, List.length_replicate, Finsupp.sum]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hL_le : L.length ≤ ν := hL_len ▸ hd
    have h_prod_L (M : (E →+* ℂ) → Multiset ℂ[X]) :
        d.prod (fun p k ↦ ((M p.1).esymm (p.2.val + 1)) ^ k) =
          ∏ i : Fin L.length, (M (L.get i).1).esymm ((L.get i).2.val + 1) := by
      have h1 : (L.map fun p ↦ (M p.1).esymm (p.2.val + 1)).prod =
          ∏ i : Fin L.length, (M (L.get i).1).esymm ((L.get i).2.val + 1) := by
        rw [← List.prod_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (by intro i _ _; simp)
      have h_flatMap_prod (l : List ((E →+* ℂ) × Fin a))
          (g : ((E →+* ℂ) × Fin a) → List ℂ[X]) :
          (l.flatMap g).prod = (l.map fun x ↦ (g x).prod).prod := by
        induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]
      rw [← h1]
      dsimp only [L]
      rw [List.map_flatMap, h_flatMap_prod d.support.toList]
      simp only [List.map_replicate, List.prod_replicate, Finsupp.prod]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    by_cases hL0 : L.length = 0
    · refine ⟨{0}, fun _ ↦ 1, ?_, fun M _ ↦ ?_⟩
      · intro α hα
        rw [Finset.mem_singleton.mp hα]
        intro _; exact Or.inl rfl
      · rw [h_prod_L M]
        have h_emp : IsEmpty (Fin L.length) := by rw [hL0]; infer_instance
        simp [genFn]
    · let α_of (f : Fin L.length → Fin m₁) : Fin ν → 𝓞 E := fun i ↦
        if h : i.val < L.length then β (f ⟨i.val, h⟩) else 0
      let c_of (f : Fin L.length → Fin m₁) : ℂ :=
        ∏ i : Fin L.length,
          (-1 : ℂ) ^ ((L.get i).2.val + 1) * w (singleVal (L.get i)) (f i)
      let S : Finset (Fin ν → 𝓞 E) := Finset.univ.image α_of
      let c (α : Fin ν → 𝓞 E) : ℂ :=
        ∑ f ∈ Finset.univ.filter (fun f ↦ α_of f = α), c_of f
      refine ⟨S, c, ?_, fun M hM ↦ ?_⟩
      · rintro α hα
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hα
        intro i
        by_cases hi : i.val < L.length
        · exact Or.inr fun σ ↦ by simpa [α_of, hi] using hβ_norm (f ⟨i.val, hi⟩) σ
        · exact Or.inl (by simp [α_of, hi])
      · rw [h_prod_L M]
        have h_fiber :
            ∑ α ∈ S, c α • genFn α M =
              ∑ f : Fin L.length → Fin m₁, c_of f • genFn (α_of f) M := by
          simp only [c, Finset.sum_smul]
          rw [← Finset.sum_fiberwise_of_maps_to (g := α_of) (fun f _ ↦ Finset.mem_image_of_mem _
            (Finset.mem_univ f))]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun f hf ↦ ?_
          rw [(Finset.mem_filter.mp hf).2]
        rw [h_fiber]
        have h_gen (f : Fin L.length → Fin m₁) :
            genFn (α_of f) M =
              ∏ i : Fin L.length,
                ∏ σ : E →+* ℂ, ((M σ).map fun η : ℂ[X] ↦ 1 - C (σ (β (f i) : E)) * η).prod := by
          unfold genFn
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun i : Fin ν ↦ i.val < L.length)]
          have h_tail :
              ∏ i ∈ Finset.univ.filter (fun i : Fin ν ↦ ¬i.val < L.length),
                ∏ σ : E →+* ℂ,
                  ((M σ).map fun η : ℂ[X] ↦ 1 - C (σ (α_of f i : E)) * η).prod = 1 := by
            refine Finset.prod_eq_one fun i hi ↦ Finset.prod_eq_one fun σ _ ↦ ?_
            have hni : ¬i.val < L.length := (Finset.mem_filter.mp hi).2
            simp [α_of, hni]
          rw [h_tail, mul_one]
          refine Finset.prod_nbij' (fun i ↦ if h : i.val < L.length then ⟨i.val, h⟩ else
              ⟨0, Nat.pos_of_ne_zero hL0⟩)
            (fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hL_le⟩) ?_ ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_univ _
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          · intro i hi
            have hlt : i.val < L.length := (Finset.mem_filter.mp hi).2
            simp [hlt]
          · intro j _
            simp [j.isLt]
          · intro i hi
            have hlt : i.val < L.length := (Finset.mem_filter.mp hi).2
            simp [α_of, hlt]
        simp_rw [h_gen]
        have h_prod_sum :
            ∏ i : Fin L.length, (M (L.get i).1).esymm ((L.get i).2.val + 1) =
              ∏ i : Fin L.length,
                ∑ r : Fin m₁,
                  ((-1 : ℂ) ^ ((L.get i).2.val + 1) * w (singleVal (L.get i)) r) •
                    ∏ σ : E →+* ℂ,
                      ((M σ).map fun η : ℂ[X] ↦ 1 - C (σ (β r : E)) * η).prod :=
          Finset.prod_congr rfl fun i _ ↦ (h_extract_single (L.get i) M hM).symm
        rw [h_prod_sum, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        simp only [c_of, Algebra.smul_def, Polynomial.algebraMap_eq]
        rw [map_prod, ← Finset.prod_mul_distrib]
  choose S_d c_d hS_d h_eq_d using fun d : F.support ↦
    h_monomial d.1 ((MvPolynomial.le_totalDegree d.2).trans (le_max_right 1 F.totalDegree))
  let S_all : Finset (Fin ν → 𝓞 E) := Finset.univ.biUnion S_d
  let c_all (α : Fin ν → 𝓞 E) : ℂ :=
    ∑ d : F.support, F.coeff d.1 * if α ∈ S_d d then c_d d α else 0
  let e_all : Fin S_all.card ≃ S_all := (Fintype.equivFinOfCardEq (Fintype.card_coe S_all)).symm
  refine ⟨ν, hν_inst, S_all.card, fun r ↦ (e_all r).1, fun r ↦ c_all (e_all r).1, ?_,
    fun M hM ↦ ?_⟩
  · intro r
    obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.mp (e_all r).2
    exact hS_d d (e_all r).1 hd
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have h_sum_all :
        ∑ r : Fin S_all.card, c_all (e_all r).1 • genFn (e_all r).1 M =
          ∑ α ∈ S_all, c_all α • genFn α M := by
      rw [Equiv.sum_comp e_all (fun α : S_all ↦ c_all α.1 • genFn α.1 M)]
      exact Finset.sum_coe_sort S_all fun α ↦ c_all α • genFn α M
    rw [h_sum_all]
    simp only [c_all, Finset.sum_smul]
    rw [Finset.sum_comm]
    rw [← Finset.sum_coe_sort F.support]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have h_sub : S_d d ⊆ S_all := Finset.subset_biUnion_of_mem S_d (Finset.mem_univ d)
    rw [← Finset.sum_subset h_sub]
    · simp_rw [mul_smul, ← Finset.smul_sum]
      have h_inner : ∑ α ∈ S_d d, (if α ∈ S_d d then c_d d α else 0) • genFn α M =
          d.1.prod fun p k ↦ ((M p.1).esymm (p.2.val + 1)) ^ k := by
        rw [← h_eq_d d M hM]
        refine Finset.sum_congr rfl fun α hα ↦ by simp [hα]
      rw [h_inner, Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    · intro α _ hα; simp [hα]

end SafeAlphaGrid

end PaperLib.ArithmeticGeometry

end
