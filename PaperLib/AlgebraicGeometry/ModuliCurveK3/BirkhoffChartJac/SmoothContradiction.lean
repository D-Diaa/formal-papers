module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombAffineCover.SmoothCover

import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianIdealGluing.TruncLocalization
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Gluing
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Jacobian
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Presentation

/-!
# Smooth-Open Jacobian Contradiction for Rational Combs

Establishes the smooth-open Jacobian contradiction `not_smoothOpen_of_jac_zero`: any field-valued
ring homomorphism `χ : MvPolynomial (Fin r) k →+* E` annihilating the affine comb ideal
`I = ⨅ β, RingHom.ker (evChartComp C β row0)` together with all of its `(r - 1) × (r - 1)`
Jacobian minors must vanish on every smooth principal open denominator `smoothOpenElem C row0 u`.

## Main declarations

* `AlgebraicGeometry.not_smoothOpen_of_jac_zero`: vanishing of `χ` on `I` and all
  `(r - 1) × (r - 1)` Jacobian minors forces `χ (smoothOpenElem C row0 u) = 0`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section SmoothContradiction

private theorem pderiv_linForm {k : Type*} [Field k] {r : ℕ}
    (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (row0 m : Fin (r + 1)) (n : Fin r) :
    MvPolynomial.pderiv n (linForm G row0 m) = MvPolynomial.C (G⁻¹ m (row0.succAbove n)) := by
  rw [linForm_def, map_sum, Fin.sum_univ_succAbove _ row0]
  have hrow0 :
      MvPolynomial.pderiv n (MvPolynomial.C (G⁻¹ m row0) * homCoord r row0 row0) = 0 := by
    rw [homCoord_self, mul_one, MvPolynomial.pderiv_C]
  rw [hrow0, zero_add, Finset.sum_eq_single n]
  · rw [homCoord_succAbove, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      MvPolynomial.pderiv_X_self, mul_one]
  · intro j _ hjn
    rw [homCoord_succAbove, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      MvPolynomial.pderiv_X_of_ne hjn, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ n) hnot

private theorem map_linForm_eq {k E : Type*} [Field k] [Field E] {r : ℕ}
    (χ : MvPolynomial (Fin r) k →+* E)
    (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (row0 m : Fin (r + 1)) :
    χ (linForm G row0 m) = χ (MvPolynomial.C (G⁻¹ m row0)) +
      ∑ n : Fin r, χ (MvPolynomial.C (G⁻¹ m (row0.succAbove n))) * χ (MvPolynomial.X n) := by
  rw [linForm_def, map_sum, Fin.sum_univ_succAbove _ row0]
  congr 1
  · rw [homCoord_self, mul_one]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [homCoord_succAbove, map_mul]

private theorem veroneseRegSeqRev_eq {k : Type*} [Field k] {r : ℕ} (hr : 2 ≤ r)
    (j : Fin (r - 1)) :
    veroneseRegSeqRev (k := k) hr j =
      MvPolynomial.X (Fin.rev ⟨j.val + 1, by have := j.isLt; omega⟩) -
        MvPolynomial.X (Fin.rev ⟨0, by omega⟩) ^ (j.val + 2) := by
  have h0 : veroneseRegSeqRev (k := k) hr j =
      MvPolynomial.rename Fin.rev
        (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩ -
          MvPolynomial.X ⟨0, by omega⟩ ^ (j.val + 2)) := rfl
  rw [h0, map_sub, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X]

/-- **Smooth-open Jacobian contradiction**: if `χ : MvPolynomial (Fin r) k →+* E` into a field
annihilates `combIdeal` and all its `(r - 1) × (r - 1)` Jacobian minors, then `χ` must vanish on
every smooth open element `smoothOpenElem C row0 u`. -/
theorem not_smoothOpen_of_jac_zero {k E : Type*} [Field k] [Field E]
    {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (χ : MvPolynomial (Fin r) k →+* E)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    (hχ_I : ∀ f ∈ I, χ f = 0)
    (hχ_jac : ∀ (f : Fin (r - 1) → MvPolynomial (Fin r) k), (∀ a, f a ∈ I) →
      ∀ (cols : Fin (r - 1) → Fin r),
        (Matrix.of fun a b ↦ χ (MvPolynomial.pderiv (cols b) (f a))).det = 0)
    (u : SmoothOpenIdx r s) (hχ_u : χ (smoothOpenElem C row0 u) ≠ 0) : False := by
  classical
  rcases u with ⟨α, b, f_idx⟩
  let P := MvPolynomial (Fin r) k
  let s_el : P := smoothOpenElem C row0 (α, b, f_idx)
  let G : Matrix (Fin (r + 1)) (Fin (r + 1)) k := C.comp α
  have hG : G.det ≠ 0 := C.comp_det_ne_zero α
  let col0 : Fin (r + 1) := if b then Fin.last r else 0
  let L : Fin (r + 1) → P := fun m ↦ linForm G row0 m
  let L0 : P := L col0
  have hdvd : L0 ∣ s_el := by
    have h := smoothOpenElem_lin_dvd C row0 (α, b, f_idx)
    cases b
    · simpa only [L0, L, col0, G, s_el, compLin_def, Bool.false_eq_true, ↓reduceIte] using h
    · simpa only [L0, L, col0, G, s_el, compLin_def, ↓reduceIte] using h
  have hχ_L0 : χ L0 ≠ 0 := fun h0 ↦ hχ_u (by
    change χ s_el = 0
    obtain ⟨c, hc⟩ := hdvd; rw [hc, map_mul, h0, zero_mul])
  let σ : Fin r ≃ Fin r := if b then Fin.revPerm else Equiv.refl (Fin r)
  let uIdx : Fin r → Fin (r + 1) := fun i ↦ col0.succAbove (σ i)
  let Q : Fin (r - 1) → P := fun j ↦
    L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩) * L0 ^ (j.val + 1) -
      L (uIdx ⟨0, by omega⟩) ^ (j.val + 2)
  have hQ_mem_loc : ∀ j : Fin (r - 1),
      algebraMap P (Localization.Away s_el) (Q j) ∈
        Ideal.map (algebraMap P (Localization.Away s_el)) I := by
    intro j
    rw [hI, map_combIdeal_smoothOpenElem hr C row0 hrow (α, b, f_idx)]
    have hgen_mem : smoothOpenGen hr C row0 (α, b, f_idx) j ∈
        Ideal.span (Set.range (smoothOpenGen hr C row0 (α, b, f_idx))) :=
      Ideal.subset_span ⟨j, rfl⟩
    have hQ_eq : algebraMap P (Localization.Away s_el) (Q j) =
        algebraMap P (Localization.Away s_el) L0 ^ (j.val + 2) *
          smoothOpenGen hr C row0 (α, b, f_idx) j := by
      have hloc_L0 : algebraMap P (Localization.Away L0) (Q j) =
          algebraMap P (Localization.Away L0) L0 ^ (j.val + 2) *
            (veroneseChartEquiv G hG row0 col0).symm
              (algebraMap P (Localization.Away (chartDenom G row0 col0))
                (MvPolynomial.X (σ ⟨j.val + 1, by have := j.isLt; omega⟩) -
                  MvPolynomial.X (σ ⟨0, by omega⟩) ^ (j.val + 2))) := by
        simp only [map_sub, map_pow]
        dsimp only [P]
        rw [veroneseChartEquiv_symm_X, veroneseChartEquiv_symm_X]
        change algebraMap P (Localization.Away L0) (Q j) =
          algebraMap P (Localization.Away L0) L0 ^ (j.val + 2) *
            (algebraMap P (Localization.Away L0)
              (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) *
                IsLocalization.Away.invSelf L0 -
              (algebraMap P (Localization.Away L0) (L (uIdx ⟨0, by omega⟩)) *
                IsLocalization.Away.invSelf L0) ^ (j.val + 2))
        rw [mul_pow, mul_sub]
        have hinv : algebraMap P (Localization.Away L0) L0 *
            IsLocalization.Away.invSelf L0 = 1 := IsLocalization.Away.mul_invSelf L0
        have h1 : algebraMap P (Localization.Away L0) L0 ^ (j.val + 2) *
              (algebraMap P (Localization.Away L0)
                (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) *
                IsLocalization.Away.invSelf L0) =
            algebraMap P (Localization.Away L0)
              (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩) * L0 ^ (j.val + 1)) := by
          rw [map_mul, map_pow, pow_succ]
          calc algebraMap P (Localization.Away L0) L0 ^ (j.val + 1) *
                  algebraMap P (Localization.Away L0) L0 *
                (algebraMap P (Localization.Away L0)
                  (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) *
                  IsLocalization.Away.invSelf L0)
              = algebraMap P (Localization.Away L0)
                  (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) *
                algebraMap P (Localization.Away L0) L0 ^ (j.val + 1) *
                (algebraMap P (Localization.Away L0) L0 * IsLocalization.Away.invSelf L0) := by ring
            _ = _ := by rw [hinv, mul_one]
        have h2 : algebraMap P (Localization.Away L0) L0 ^ (j.val + 2) *
              (algebraMap P (Localization.Away L0) (L (uIdx ⟨0, by omega⟩)) ^ (j.val + 2) *
                IsLocalization.Away.invSelf L0 ^ (j.val + 2)) =
            algebraMap P (Localization.Away L0) (L (uIdx ⟨0, by omega⟩) ^ (j.val + 2)) := by
          rw [map_pow]
          calc algebraMap P (Localization.Away L0) L0 ^ (j.val + 2) *
                (algebraMap P (Localization.Away L0) (L (uIdx ⟨0, by omega⟩)) ^ (j.val + 2) *
                  IsLocalization.Away.invSelf L0 ^ (j.val + 2))
              = algebraMap P (Localization.Away L0) (L (uIdx ⟨0, by omega⟩)) ^ (j.val + 2) *
                (algebraMap P (Localization.Away L0) L0 *
                  IsLocalization.Away.invSelf L0) ^ (j.val + 2) := by rw [mul_pow]; ring
            _ = _ := by rw [hinv, one_pow, mul_one]
        rw [h1, h2, ← map_sub]
      have hlift_eq := congrArg (locAwayLiftOfDvd hdvd) hloc_L0
      rw [locAwayLiftOfDvd_algebraMap, map_mul, map_pow, locAwayLiftOfDvd_algebraMap] at hlift_eq
      rw [hlift_eq]
      congr 1
      cases b
      · rfl
      · have hver : (MvPolynomial.X (σ ⟨j.val + 1, by have := j.isLt; omega⟩) -
            MvPolynomial.X (σ ⟨0, by omega⟩) ^ (j.val + 2) : P) =
              veroneseRegSeqRev hr j := by
          rw [veroneseRegSeqRev_eq hr j]
          rfl
        rw [hver]
        rfl
    rw [hQ_eq]
    exact Ideal.mul_mem_left _ _ hgen_mem
  have hclear : ∀ j : Fin (r - 1), ∃ K : ℕ, s_el ^ K * Q j ∈ I := fun j ↦
    (mem_map_away_iff_of_isLoc s_el I (Q j)).mp (hQ_mem_loc j)
  choose K hK using hclear
  have hχ_Q : ∀ j : Fin (r - 1), χ (Q j) = 0 := fun j ↦ by
    have h0 : χ (s_el ^ K j * Q j) = 0 := hχ_I _ (hK j)
    rw [map_mul, map_pow] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero (K j) hχ_u)
  let ι : k →+* E := χ.comp MvPolynomial.C
  let z : Fin r → E := fun i ↦ χ (L (uIdx i)) * (χ L0)⁻¹
  let M : Matrix (Fin r) (Fin r) E := Matrix.of fun i n ↦
    ι (G⁻¹ (uIdx i) (row0.succAbove n)) - z i * ι (G⁻¹ col0 (row0.succAbove n))
  have hM_det : M.det ≠ 0 := by
    let mkSuccEquiv : Fin (r + 1) → (Unit ⊕ Fin r ≃ Fin (r + 1)) := fun p ↦
      Equiv.ofBijective (Sum.elim (fun _ ↦ p) p.succAbove)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b hab ↦ by
            rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
            · rfl
            · exact absurd hab.symm (p.succAbove_ne j)
            · exact absurd hab (p.succAbove_ne i)
            · exact congrArg Sum.inr (p.succAbove_right_injective hab),
          by simp [add_comm]⟩)
    let eRow : Unit ⊕ Fin r ≃ Fin (r + 1) :=
      (Equiv.sumCongr (Equiv.refl Unit) σ).trans (mkSuccEquiv col0)
    let eCol : Unit ⊕ Fin r ≃ Fin (r + 1) := mkSuccEquiv row0
    have heRow_inl : eRow (Sum.inl ()) = col0 := rfl
    have heRow_inr : ∀ i : Fin r, eRow (Sum.inr i) = uIdx i := fun _ ↦ rfl
    have heCol_inl : eCol (Sum.inl ()) = row0 := rfl
    have heCol_inr : ∀ n : Fin r, eCol (Sum.inr n) = row0.succAbove n := fun _ ↦ rfl
    let PG : Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) E :=
      Matrix.of fun a c ↦ ι (G⁻¹ (eRow a) (eCol c))
    let QG : Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) E :=
      Matrix.of fun c b ↦ ι (G (eCol c) (eRow b))
    have hPG_mul_QG : PG * QG = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : ∑ c : Unit ⊕ Fin r, ι (G⁻¹ (eRow a) (eCol c)) * ι (G (eCol c) (eRow b)) =
          ι ((G⁻¹ * G) (eRow a) (eRow b)) := by
        rw [Matrix.mul_apply, map_sum, ← eCol.sum_comp]
        refine Finset.sum_congr rfl fun c _ ↦ (map_mul ι _ _).symm
      change ∑ c : Unit ⊕ Fin r, ι (G⁻¹ (eRow a) (eCol c)) * ι (G (eCol c) (eRow b)) = _
      rw [hsum, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG), Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, eRow.injective.ne hab]
    have hPG_det : PG.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hPG_mul_QG
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    let Ucol : Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) E :=
      Matrix.fromBlocks 1 0 (Matrix.of fun n _ ↦ χ (MvPolynomial.X n)) 1
    let Urow : Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) E :=
      Matrix.fromBlocks 1 0 (Matrix.of fun i _ ↦ -z i) 1
    have hUcol_det : Ucol.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hUrow_det : Urow.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hPU_col : ∀ a : Unit ⊕ Fin r,
        (PG * Ucol) a (Sum.inl ()) = χ (L (eRow a)) := fun a ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      simp only [PG, Ucol, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq, mul_one, heCol_inl, heCol_inr]
      exact (map_linForm_eq χ G row0 (eRow a)).symm
    have hPU_inr : ∀ (a : Unit ⊕ Fin r) (n : Fin r),
        (PG * Ucol) a (Sum.inr n) = ι (G⁻¹ (eRow a) (row0.succAbove n)) := fun a n ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      simp only [PG, Ucol, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_add,
        Matrix.one_apply, heCol_inr]
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [hjn]
      · intro hnot; exact absurd (Finset.mem_univ n) hnot
    let Btop : Matrix Unit (Fin r) E := Matrix.of fun _ n ↦ ι (G⁻¹ col0 (row0.succAbove n))
    have hprod_block : Urow * (PG * Ucol) =
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ χ L0) Btop 0 M := by
      ext a c
      rcases a with ⟨⟩ | i <;> rcases c with ⟨⟩ | n
      · rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        simp only [Urow, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.one_apply_eq, Matrix.zero_apply, one_mul, zero_mul, Finset.sum_const_zero,
          add_zero, hPU_col, heRow_inl, Matrix.of_apply, L0]
      · rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        simp only [Urow, Btop, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.one_apply_eq, Matrix.zero_apply, one_mul, zero_mul, Finset.sum_const_zero,
          add_zero, hPU_inr, heRow_inl, Matrix.of_apply]
      · rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        simp only [Urow, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply, hPU_col, heRow_inl]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, heRow_inr]
          dsimp only [z]
          change -(χ (L (uIdx i)) * (χ L0)⁻¹) * χ L0 + χ (L (uIdx i)) = 0
          rw [neg_mul, mul_assoc, inv_mul_cancel₀ hχ_L0, mul_one, neg_add_cancel]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      · rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        simp only [Urow, M, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.one_apply, hPU_inr, heRow_inl]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, heRow_inr]; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hdet_eq := congrArg Matrix.det hprod_block
    rw [Matrix.det_mul, Matrix.det_mul, hUrow_det, hUcol_det, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_unique (Matrix.of fun (_ _ : Unit) ↦ χ L0)] at hdet_eq
    intro hM0
    rw [hM0, mul_zero] at hdet_eq
    exact hPG_det hdet_eq
  -- Express the Jacobian matrix of `s_el ^ K j * Q j` as `Cmat * M`.
  let JQ : Matrix (Fin (r - 1)) (Fin r) E :=
    Matrix.of fun j n ↦ χ (MvPolynomial.pderiv n (s_el ^ K j * Q j))
  let Cmat : Matrix (Fin (r - 1)) (Fin r) E := Matrix.of fun j i ↦
    if i.val = 0 then
      -(χ s_el ^ K j * χ L0 ^ (j.val + 1) * ((j.val + 2 : ℕ) : E) *
        z ⟨0, by omega⟩ ^ (j.val + 1))
    else if i.val = j.val + 1 then
      χ s_el ^ K j * χ L0 ^ (j.val + 1)
    else 0
  have hJQ_eq : JQ = Cmat * M := by
    ext j n
    rw [Matrix.mul_apply]
    have hQ0 : χ (L (uIdx ⟨0, by omega⟩)) ^ (j.val + 2) =
        χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) * χ L0 ^ (j.val + 1) := by
      have h := hχ_Q j
      dsimp only [Q] at h
      rw [map_sub, map_mul, map_pow, map_pow, sub_eq_zero] at h
      exact h.symm
    have hLHS : JQ j n = χ s_el ^ K j *
        (ι (G⁻¹ (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩) (row0.succAbove n)) *
            χ L0 ^ (j.val + 1) +
          χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) *
            (((j.val + 1 : ℕ) : E) * χ L0 ^ j.val * ι (G⁻¹ col0 (row0.succAbove n))) -
          ((j.val + 2 : ℕ) : E) * χ (L (uIdx ⟨0, by omega⟩)) ^ (j.val + 1) *
            ι (G⁻¹ (uIdx ⟨0, by omega⟩) (row0.succAbove n))) := by
      dsimp only [JQ, Q, ι]
      rw [Matrix.of_apply, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hχ_Q j,
        mul_zero, zero_add, map_pow, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_pow, pderiv_linForm, pderiv_linForm, pderiv_linForm]
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast, Nat.add_sub_cancel,
        show j.val + 2 - 1 = j.val + 1 by omega, RingHom.comp_apply]
    have hRHS : (∑ i : Fin r, Cmat j i * M i n) =
        -(χ s_el ^ K j * χ L0 ^ (j.val + 1) * ((j.val + 2 : ℕ) : E) *
            z ⟨0, by omega⟩ ^ (j.val + 1)) * M ⟨0, by omega⟩ n +
          (χ s_el ^ K j * χ L0 ^ (j.val + 1)) *
            M ⟨j.val + 1, by have := j.isLt; omega⟩ n := by
      let i0 : Fin r := ⟨0, by omega⟩
      let i1 : Fin r := ⟨j.val + 1, by have := j.isLt; omega⟩
      have h01 : i0 ≠ i1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase (Finset.univ.erase i0) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, Cmat j i * M i n = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hv0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hv1 : i.val ≠ j.val + 1 := fun h ↦ hi1 (Fin.ext h)
        simp [Cmat, hv0, hv1]
      rw [hrest, add_zero]
      simp only [Cmat, Matrix.of_apply, i0, i1, ↓reduceIte,
        show ¬ (j.val + 1 = 0) by omega]
    rw [hLHS, hRHS]
    dsimp only [M, z]
    simp only [Matrix.of_apply]
    have hpow_z : χ L0 ^ (j.val + 1) *
        (χ (L (uIdx ⟨0, by omega⟩)) * (χ L0)⁻¹) ^ (j.val + 1) =
        χ (L (uIdx ⟨0, by omega⟩)) ^ (j.val + 1) := by
      rw [mul_pow, ← mul_assoc, mul_comm (χ L0 ^ (j.val + 1)), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hχ_L0, one_pow, mul_one]
    have hpow_z2 : χ L0 ^ (j.val + 1) *
        (χ (L (uIdx ⟨0, by omega⟩)) * (χ L0)⁻¹) ^ (j.val + 1) *
        (χ (L (uIdx ⟨0, by omega⟩)) * (χ L0)⁻¹) =
        χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) * χ L0 ^ j.val := by
      rw [hpow_z, ← mul_assoc, ← pow_succ, hQ0, mul_assoc, pow_succ, mul_assoc,
        mul_inv_cancel₀ hχ_L0, mul_one]
    have hpow_L : χ L0 ^ (j.val + 1) *
        (χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) * (χ L0)⁻¹) =
        χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) * χ L0 ^ j.val := by
      rw [pow_succ]
      calc χ L0 ^ j.val * χ L0 *
            (χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) * (χ L0)⁻¹)
          = χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) * χ L0 ^ j.val *
              (χ L0 * (χ L0)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hχ_L0, mul_one]
    have hcast : ((j.val + 2 : ℕ) : E) - 1 = ((j.val + 1 : ℕ) : E) := by
      push_cast; ring
    calc χ s_el ^ K j *
          (ι (G⁻¹ (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩) (row0.succAbove n)) *
              χ L0 ^ (j.val + 1) +
            χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) *
              (((j.val + 1 : ℕ) : E) * χ L0 ^ j.val * ι (G⁻¹ col0 (row0.succAbove n))) -
            ((j.val + 2 : ℕ) : E) * χ (L (uIdx ⟨0, by omega⟩)) ^ (j.val + 1) *
              ι (G⁻¹ (uIdx ⟨0, by omega⟩) (row0.succAbove n)))
        = χ s_el ^ K j *
            (ι (G⁻¹ (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩) (row0.succAbove n)) *
                χ L0 ^ (j.val + 1) +
              (((j.val + 2 : ℕ) : E) - 1) *
                (χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) * χ L0 ^ j.val) *
                ι (G⁻¹ col0 (row0.succAbove n)) -
              ((j.val + 2 : ℕ) : E) * χ (L (uIdx ⟨0, by omega⟩)) ^ (j.val + 1) *
                ι (G⁻¹ (uIdx ⟨0, by omega⟩) (row0.succAbove n))) := by rw [hcast]; ring
      _ = χ s_el ^ K j *
            (ι (G⁻¹ (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩) (row0.succAbove n)) *
                χ L0 ^ (j.val + 1) +
              ((j.val + 2 : ℕ) : E) *
                (χ L0 ^ (j.val + 1) *
                  (χ (L (uIdx ⟨0, by omega⟩)) * (χ L0)⁻¹) ^ (j.val + 1) *
                  (χ (L (uIdx ⟨0, by omega⟩)) * (χ L0)⁻¹)) *
                ι (G⁻¹ col0 (row0.succAbove n)) -
              (χ L0 ^ (j.val + 1) *
                (χ (L (uIdx ⟨j.val + 1, by have := j.isLt; omega⟩)) * (χ L0)⁻¹)) *
                ι (G⁻¹ col0 (row0.succAbove n)) -
              ((j.val + 2 : ℕ) : E) *
                (χ L0 ^ (j.val + 1) *
                  (χ (L (uIdx ⟨0, by omega⟩)) * (χ L0)⁻¹) ^ (j.val + 1)) *
                ι (G⁻¹ (uIdx ⟨0, by omega⟩) (row0.succAbove n))) := by
            rw [hpow_z2, hpow_z, hpow_L]; ring
      _ = _ := by ring
  -- Right-multiply `JQ = Cmat * M` by `M⁻¹` and evaluate the `(r - 1) × (r - 1)` minor.
  have hCmat_eq : Cmat = JQ * M⁻¹ := by
    rw [hJQ_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det),
      Matrix.mul_one]
  let subCols : Fin (r - 1) → Fin r := fun j ↦ ⟨j.val + 1, by have := j.isLt; omega⟩
  have hsub_zero : (Cmat.submatrix id subCols).det = 0 := by
    rw [hCmat_eq]
    have hmat : (JQ * M⁻¹).submatrix id subCols =
        Matrix.of fun a b ↦ ∑ n : Fin r, JQ a n * M⁻¹ n (subCols b) := by
      ext a b; rfl
    rw [hmat]
    exact Ideal.mem_bot.mp
      (det_mul_col_mem_span_minors (K := (⊥ : Ideal E)) (fun a n ↦ JQ a n)
        (fun n b ↦ M⁻¹ n (subCols b)) fun cols ↦
        Ideal.mem_bot.mpr (hχ_jac (fun j ↦ s_el ^ K j * Q j) hK cols))
  have hsub_diag : Cmat.submatrix id subCols =
      Matrix.diagonal (fun j : Fin (r - 1) ↦ χ s_el ^ K j * χ L0 ^ (j.val + 1)) := by
    ext j j'
    simp only [Matrix.submatrix_apply, id_eq, subCols, Cmat, Matrix.of_apply,
      Matrix.diagonal_apply, show ¬ (j'.val + 1 = 0) by omega, ↓reduceIte]
    by_cases hjj : j = j'
    · subst hjj; simp
    · have hne : j'.val ≠ j.val := fun h ↦ hjj (Fin.ext h.symm)
      simp [hjj, hne]
  rw [hsub_diag, Matrix.det_diagonal] at hsub_zero
  exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦
    mul_ne_zero (pow_ne_zero (K j) hχ_u) (pow_ne_zero (j.val + 1) hχ_L0)) hsub_zero

end SmoothContradiction

end AlgebraicGeometry
