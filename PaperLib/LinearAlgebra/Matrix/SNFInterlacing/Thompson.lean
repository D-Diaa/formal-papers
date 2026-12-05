/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.SNFInterlacing.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ENat.Lattice
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Thompson's Smith Normal Form Submatrix Interlacing Theorem

This module proves Thompson's Smith normal form submatrix interlacing theorem for arbitrary
rectangular integer matrices: deleting `m - m'` rows and `n - n'` columns from
`A : Matrix (Fin m) (Fin n) ℤ` yields invariant factors satisfying
`A.invFactor i ∣ (A.submatrix r c).invFactor i ∣ A.invFactor (i + (m - m') + (n - n'))`. It
also provides the one-row interlacing step, the symmetric principal-submatrix specialization, and
concrete `3 × 3` interlacing and shift-bound sharpness witnesses over `ℤ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Matrix.invFactor_castSucc_interlacing`: one-row Smith normal form interlacing for
  `A.submatrix Fin.castSucc id`.
* `Matrix.invFactor_dvd_submatrix_castSucc`, `Matrix.submatrix_castSucc_invFactor_dvd_succ`:
  split divisibility bounds for deleting the last row.
* `Matrix.invFactor_interlacing`: Thompson's Smith normal form submatrix interlacing theorem
  `A.invFactor i ∣ (A.submatrix r c).invFactor i ∣ A.invFactor (i + (m - m') + (n - n'))`.
* `Matrix.invFactor_symm_interlacing`: symmetric principal-submatrix specialization with shift
  `2 * (m - m')`.
* `Matrix.snf_interlacing_witness_three_by_three`,
  `Matrix.snf_interlacing_shift_sharpness_witness`: concrete `3 × 3` interlacing, `ZMod 2` rank,
  and shift-bound sharpness witnesses over `ℤ`.

## References

* Robert C. Thompson, *Interlacing inequalities for invariant factors*, Linear Algebra and its
  Applications 24 (1979), 1–31, doi:10.1016/0024-3795(79)90144-7.
* Serge Lang, *Algebra*, Revised 3rd ed., Springer, 2002, doi:10.1007/978-1-4613-0041-0.
-/

public section

namespace Matrix

/-! ### 1. Thompson's Smith Normal Form interlacing theorem -/

section ThompsonInterlacing

private def extendUnitRowMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < m then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0

private lemma extendUnitRowMat_mul {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℤ) :
    extendUnitRowMat (M * N) = extendUnitRowMat M * extendUnitRowMat N := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < m
  · by_cases hj : (j : ℕ) < m
    · simp only [extendUnitRowMat, of_apply, hi, hj, dite_true, Matrix.mul_apply,
        Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, Fin.val_last, lt_self_iff_false,
        dite_false, zero_mul, add_zero]
    · have hjlt : (j : ℕ) < m + 1 := j.isLt
      have heq_j : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      subst heq_j
      simp only [extendUnitRowMat, of_apply, hi, Fin.val_last, lt_self_iff_false, dite_false,
        dite_true, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, mul_zero, zero_mul, add_zero]
      exact (Finset.sum_eq_zero fun _ _ ↦ rfl).symm
  · have hilt : (i : ℕ) < m + 1 := i.isLt
    have heq_i : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
    subst heq_i
    simp only [extendUnitRowMat, of_apply, Fin.val_last, lt_self_iff_false, dite_false]
    rw [Finset.sum_eq_single (Fin.last m)]
    · by_cases hj : Fin.last m = j
      · subst hj; simp [Fin.val_last]
      · simp [hj]
    · intro k _ hk
      have hk' : (k : ℕ) < m := by
        have hlt : (k : ℕ) < m + 1 := k.isLt
        have hne : (k : ℕ) ≠ m := fun h ↦ hk (Fin.ext h)
        omega
      simp [hk.symm, hk']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

private lemma extendUnitRowMat_one (m : ℕ) :
    extendUnitRowMat (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
  ext i j
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
  · simp [extendUnitRowMat, Matrix.one_apply, hi, hj, Fin.ext_iff]
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [extendUnitRowMat, Matrix.one_apply, hi, hj, hij]
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [extendUnitRowMat, Matrix.one_apply, hi, hij]
  · simp [extendUnitRowMat, Matrix.one_apply, hi]

private def extendUnitRowGL {m : ℕ} (U : GL (Fin m) ℤ) : GL (Fin (m + 1)) ℤ :=
  ⟨extendUnitRowMat (U : Matrix _ _ ℤ), extendUnitRowMat (↑U⁻¹ : Matrix _ _ ℤ),
    by rw [← extendUnitRowMat_mul, Units.mul_inv, extendUnitRowMat_one],
    by rw [← extendUnitRowMat_mul, Units.inv_mul, extendUnitRowMat_one]⟩

private lemma extendUnitRowGL_submatrix_castSucc {m n : ℕ} (U : GL (Fin m) ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) :
    ((extendUnitRowGL U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) * A).submatrix Fin.castSucc id =
      (U : Matrix (Fin m) (Fin m) ℤ) * A.submatrix Fin.castSucc id := by
  ext i j
  simp only [submatrix_apply, id_eq, Matrix.mul_apply, extendUnitRowGL, extendUnitRowMat,
    of_apply, Fin.sum_univ_castSucc, Fin.val_castSucc, i.isLt, dite_true, Fin.is_lt,
    Fin.val_last, lt_self_iff_false, dite_false, zero_mul, add_zero]

private lemma det_eq_prod_diag_of_rows_diag_except {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin k) (Fin k) R) (t₀ : Fin k)
    (hdiag : ∀ t : Fin k, t ≠ t₀ → ∀ s : Fin k, s ≠ t → M t s = 0) :
    M.det = ∏ t : Fin k, M t t := by
  rw [det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp
  · intro σ _ hσ1
    have hne : ∃ t : Fin k, t ≠ t₀ ∧ σ t ≠ t := by
      by_contra hall
      push Not at hall
      have hfix : ∀ t : Fin k, σ t = t := by
        intro t
        by_cases ht : t = t₀
        · subst ht
          by_contra hne0
          exact hne0 (σ.injective (hall (σ t) hne0))
        · exact hall t ht
      exact hσ1 (Equiv.Perm.ext hfix)
    obtain ⟨t, ht0, hσt⟩ := hne
    have hzero : ∏ i : Fin k, M (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm t)) ?_
      rw [Equiv.apply_symm_apply]
      refine hdiag t ht0 (σ.symm t) (fun heq ↦ hσt ?_)
      simpa using (congrArg σ heq).symm
    simp [hzero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private noncomputable def vp (p : ℕ) (x : ℤ) : ℕ∞ :=
  if x = 0 then ⊤ else (x.natAbs.factorization p : ℕ∞)

private lemma vp_zero (p : ℕ) : vp p 0 = ⊤ := by simp [vp]

private lemma vp_one (p : ℕ) : vp p 1 = 0 := by simp [vp]

private lemma vp_neg (p : ℕ) (x : ℤ) : vp p (-x) = vp p x := by
  by_cases hx : x = 0 <;> simp [vp, hx, Int.natAbs_neg]

private lemma vp_mul (p : ℕ) (x y : ℤ) : vp p (x * y) = vp p x + vp p y := by
  by_cases hx : x = 0
  · subst hx; simp [vp_zero]
  · by_cases hy : y = 0
    · subst hy; simp [vp_zero]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [vp, hx, hy, hxy, ↓reduceIte, Int.natAbs_mul,
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy),
        Finsupp.coe_add, Pi.add_apply, Nat.cast_add]

private lemma vp_finset_prod {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → ℤ) :
    vp p (∏ i ∈ s, f i) = ∑ i ∈ s, vp p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vp_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, vp_mul, ih]

private lemma vp_le_iff_pow_dvd {p : ℕ} (hp : p.Prime) (e : ℕ) (x : ℤ) :
    (e : ℕ∞) ≤ vp p x ↔ (p : ℤ) ^ e ∣ x := by
  by_cases hx : x = 0
  · subst hx; simp [vp_zero]
  · simp only [vp, hx, ↓reduceIte, Nat.cast_le]
    rw [← Nat.cast_pow, Int.natCast_dvd,
      ← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)]

private lemma dvd_iff_forall_vp_le (x y : ℤ) :
    x ∣ y ↔ ∀ p : ℕ, p.Prime → vp p x ≤ vp p y := by
  constructor
  · intro ⟨k, hk⟩ p _
    subst hk
    rw [vp_mul]
    exact le_self_add
  · intro h
    by_cases hy : y = 0
    · subst hy; exact dvd_zero _
    · by_cases hx : x = 0
      · subst hx
        have htop : vp 2 y = ⊤ := top_unique (vp_zero 2 ▸ h 2 Nat.prime_two)
        simp [vp, hy] at htop
      · rw [← Int.natAbs_dvd_natAbs,
          ← Nat.factorization_prime_le_iff_dvd (Int.natAbs_ne_zero.mpr hx)
            (Int.natAbs_ne_zero.mpr hy)]
        intro p hp
        simpa [vp, hx, hy] using h p hp

private lemma vp_finset_gcd {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℤ) :
    vp p (s.gcd f) = s.inf (fun i ↦ vp p (f i)) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf fun i hi ↦ (dvd_iff_forall_vp_le _ _).mp (Finset.gcd_dvd hi) p hp
  · cases hinf : s.inf (fun i ↦ vp p (f i)) with
    | top =>
      have hgcd0 : s.gcd f = 0 := Finset.gcd_eq_zero_iff.mpr fun i hi ↦ by
        have hi_top : vp p (f i) = ⊤ := top_unique (hinf ▸ Finset.inf_le hi)
        by_contra hne
        simp [vp, hne] at hi_top
      rw [hgcd0, vp_zero]
    | coe e =>
      rw [vp_le_iff_pow_dvd hp, Finset.dvd_gcd_iff]
      intro i hi
      rw [← vp_le_iff_pow_dvd hp, ← hinf]
      exact Finset.inf_le hi

private lemma enat_add_inf {ι : Type*} (a : ℕ∞) (s : Finset ι) (f : ι → ℕ∞) :
    a + s.inf f = s.inf (fun x ↦ a + f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih => rw [Finset.inf_insert, Finset.inf_insert, ← ih, ← add_min]

private lemma sum_nat_fin_le_sum_embedding_monotone {r k : ℕ}
    {bNat : ℕ → ℕ} (hb : ∀ ⦃i j : ℕ⦄, i ≤ j → j < r → bNat i ≤ bNat j) (e : Fin k ↪ Fin r) :
    (∑ i : Fin k, bNat i.val) ≤ ∑ i : Fin k, bNat (e i).val := by
  classical
  let S : Finset (Fin r) := Finset.univ.image e
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  let g : Fin k ≃o S := S.orderIsoOfFin hcard
  have hS_sum : ∑ i : Fin k, bNat (e i).val = ∑ i : Fin k, bNat (g i).1.val := by
    rw [← Finset.sum_image (f := fun x : Fin r ↦ bNat x.val) (fun _ _ _ _ h ↦ e.injective h)]
    change ∑ x ∈ S, bNat x.val = _
    rw [← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv g.toEquiv (fun i : Fin k ↦ bNat (g i).1.val)
      (fun x : S ↦ bNat x.1.val) (fun _ ↦ rfl)).symm
  rw [hS_sum]
  exact Finset.sum_le_sum fun i _ ↦ hb (fin_val_le_orderIsoOfFin S hcard i) (g i).1.isLt

private lemma minor_castSucc_decomp {m n r k : ℕ} (hrm : r ≤ m)
    (dB : Fin r → ℤ) (w : Fin n → ℤ)
    (A' : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (hA'_top : A'.submatrix Fin.castSucc id = rectDiagonal m n dB)
    (hA'_bot : ∀ j : Fin n, A' (Fin.last m) j = w j)
    (p : Fin (k + 1) ↪ Fin (m + 1)) (q : Fin (k + 1) ↪ Fin n) :
    (A'.submatrix p q).det = 0 ∨
      (k + 1 ≤ r ∧ ∃ R : Fin (k + 1) ↪ Fin r,
        (A'.submatrix p q).det = ∏ i : Fin (k + 1), dB (R i) ∨
        (A'.submatrix p q).det = -(∏ i : Fin (k + 1), dB (R i))) ∨
      (∃ (R' : Fin k ↪ Fin r) (c : Fin n),
        (∀ i : Fin k, (R' i : ℕ) ≠ (c : ℕ)) ∧
        ((A'.submatrix p q).det = w c * ∏ i : Fin k, dB (R' i) ∨
          (A'.submatrix p q).det = -(w c * ∏ i : Fin k, dB (R' i)))) := by
  classical
  have hrow_top (i : Fin m) (j : Fin n) : A' (Fin.castSucc i) j = rectDiagonal m n dB i j := by
    simpa [submatrix_apply] using congrFun (congrFun hA'_top i) j
  by_cases hbad : ∃ t : Fin (k + 1), r ≤ (p t : ℕ) ∧ p t ≠ Fin.last m
  · obtain ⟨t, hrt, hnt⟩ := hbad
    left
    refine det_eq_zero_of_row_eq_zero t fun s ↦ ?_
    have hltm : (p t : ℕ) < m :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (p t).isLt) fun h ↦ hnt (Fin.ext h)
    rw [submatrix_apply, show p t = Fin.castSucc ⟨p t, hltm⟩ from Fin.ext rfl, hrow_top]
    exact rectDiagonal_apply_of_ge m n dB hrt
  · push Not at hbad
    by_cases hlast : ∃ t₀ : Fin (k + 1), p t₀ = Fin.last m
    · obtain ⟨t₀, ht₀⟩ := hlast
      have hp_lt (t : Fin (k + 1)) (ht : t ≠ t₀) : (p t : ℕ) < r := by
        by_contra hge
        exact ht (p.injective ((hbad t (not_lt.mp hge)).trans ht₀.symm))
      by_cases hmatch : ∀ t : Fin (k + 1), t ≠ t₀ → ∃ s : Fin (k + 1), (p t : ℕ) = (q s : ℕ)
      · choose f hf using fun t : {t : Fin (k + 1) // t ≠ t₀} ↦ hmatch t.1 t.2
        have hf_inj : Function.Injective f := fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq ↦ Subtype.ext
          (p.injective (Fin.ext (by rw [hf ⟨t₁, ht₁⟩, hf ⟨t₂, ht₂⟩, heq])))
        let S : Finset (Fin (k + 1)) := Finset.univ \ Finset.univ.image f
        have hS_card : S.card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          omega
        obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hS_card
        have hs₀_not : ∀ t : {t : Fin (k + 1) // t ≠ t₀}, f t ≠ s₀ := by
          intro t heq
          have hmem : s₀ ∈ S := hs₀ ▸ Finset.mem_singleton_self s₀
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, heq⟩)
        let gfn : Fin (k + 1) → Fin (k + 1) := fun t ↦ if ht : t = t₀ then s₀ else f ⟨t, ht⟩
        have hgfn_inj : Function.Injective gfn := by
          intro t₁ t₂ heq
          by_cases h1 : t₁ = t₀ <;> by_cases h2 : t₂ = t₀
          · exact h1.trans h2.symm
          · simp only [gfn, h1, h2, ↓reduceDIte] at heq
            exact False.elim (hs₀_not ⟨t₂, h2⟩ heq.symm)
          · simp only [gfn, h1, h2, ↓reduceDIte] at heq
            exact False.elim (hs₀_not ⟨t₁, h1⟩ heq)
          · simp only [gfn, h1, h2, ↓reduceDIte] at heq
            exact congrArg Subtype.val (hf_inj heq)
        let σ : Equiv.Perm (Fin (k + 1)) :=
          Equiv.ofBijective gfn (Finite.injective_iff_bijective.mp hgfn_inj)
        let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := (A'.submatrix p q).submatrix id σ
        have hM_diag : ∀ t : Fin (k + 1), t ≠ t₀ → ∀ s : Fin (k + 1), s ≠ t → M t s = 0 := by
          intro t ht s hst
          have hltm : (p t : ℕ) < m := lt_of_lt_of_le (hp_lt t ht) hrm
          have hne_pq : (p t : ℕ) ≠ (q (σ s) : ℕ) := by
            intro heq
            have hσ_eq : σ s = f ⟨t, ht⟩ := q.injective (Fin.ext (heq.symm.trans (hf ⟨t, ht⟩)))
            have hσt : σ t = f ⟨t, ht⟩ := by
              change gfn t = f ⟨t, ht⟩
              simp [gfn, ht]
            exact hst (σ.injective (hσ_eq.trans hσt.symm))
          dsimp only [M, submatrix_apply, id_eq]
          rw [show p t = Fin.castSucc ⟨p t, hltm⟩ from Fin.ext rfl, hrow_top]
          exact rectDiagonal_apply_ne m n dB hne_pq
        have hM_det : M.det = ∏ t : Fin (k + 1), M t t :=
          det_eq_prod_diag_of_rows_diag_except M t₀ hM_diag
        have hdet_sub : (A'.submatrix p q).det = Equiv.Perm.sign σ * M.det := by
          have hM_eq : (A'.submatrix p q) =
              M.submatrix id (σ.symm : Fin (k + 1) → Fin (k + 1)) := by
            ext i j; simp [M]
          rw [← det_transpose, hM_eq, transpose_submatrix, det_permute, det_transpose]
          simp [Equiv.Perm.sign_symm]
        let R' : Fin k ↪ Fin r :=
          ⟨fun i ↦ ⟨p (t₀.succAbove i), hp_lt _ (Fin.succAbove_ne t₀ i)⟩, fun i₁ i₂ h ↦
            Fin.succAbove_right_injective
              (p.injective (Fin.ext (by simpa [Fin.ext_iff] using h)))⟩
        let c : Fin n := q s₀
        have hc_not : ∀ i : Fin k, (R' i : ℕ) ≠ (c : ℕ) := fun i heq ↦
          hs₀_not ⟨t₀.succAbove i, Fin.succAbove_ne t₀ i⟩
            (q.injective (Fin.ext ((hf ⟨t₀.succAbove i, Fin.succAbove_ne t₀ i⟩).symm.trans heq)))
        have hprod_eq : ∏ t : Fin (k + 1), M t t = w c * ∏ i : Fin k, dB (R' i) := by
          rw [Fin.prod_univ_succAbove (fun t ↦ M t t) t₀]
          have hMt₀ : M t₀ t₀ = w c := by
            have hσt₀ : σ t₀ = s₀ := by simp [σ, gfn]
            simp [M, submatrix_apply, ht₀, hA'_bot, hσt₀, c]
          rw [hMt₀]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hne_i : t₀.succAbove i ≠ t₀ := Fin.succAbove_ne t₀ i
          have hx_ltm : (p (t₀.succAbove i) : ℕ) < m := lt_of_lt_of_le (hp_lt _ hne_i) hrm
          have hσx : σ (t₀.succAbove i) = f ⟨t₀.succAbove i, hne_i⟩ := by
            simp [σ, gfn, hne_i]
          dsimp only [M, submatrix_apply, id_eq]
          rw [show p (t₀.succAbove i) = Fin.castSucc ⟨p (t₀.succAbove i), hx_ltm⟩ from Fin.ext rfl,
            hrow_top, hσx,
            rectDiagonal_apply_same m n dB _ _ (hf ⟨t₀.succAbove i, hne_i⟩) (hp_lt _ hne_i)]
          rfl
        right; right
        refine ⟨R', c, hc_not, ?_⟩
        rw [hdet_sub, hM_det, hprod_eq]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      · push Not at hmatch
        obtain ⟨t, ht0, ht_no⟩ := hmatch
        left
        refine det_eq_zero_of_row_eq_zero t fun s ↦ ?_
        have hltm : (p t : ℕ) < m := lt_of_lt_of_le (hp_lt t ht0) hrm
        rw [submatrix_apply, show p t = Fin.castSucc ⟨p t, hltm⟩ from Fin.ext rfl, hrow_top]
        exact rectDiagonal_apply_ne m n dB (ht_no s)
    · push Not at hlast
      have hp_lt (t : Fin (k + 1)) : (p t : ℕ) < r := by
        by_contra hge
        exact hlast t (hbad t (not_lt.mp hge))
      let R : Fin (k + 1) ↪ Fin r :=
        ⟨fun t ↦ ⟨p t, hp_lt t⟩, fun t₁ t₂ h ↦
          p.injective (Fin.ext (by simpa [Fin.ext_iff] using h))⟩
      have hkr : k + 1 ≤ r := by simpa using Fintype.card_le_of_injective R R.injective
      by_cases hmatch : ∀ t : Fin (k + 1), ∃ s : Fin (k + 1), (p t : ℕ) = (q s : ℕ)
      · choose f hf using hmatch
        have hf_inj : Function.Injective f := fun t₁ t₂ heq ↦
          p.injective (Fin.ext ((hf t₁).trans (by rw [heq, hf t₂])))
        let σ : Equiv.Perm (Fin (k + 1)) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hsub : A'.submatrix p q =
            (diagonal (fun t ↦ dB (R t))).submatrix id (σ.symm : Fin (k + 1) → Fin (k + 1)) := by
          ext t s
          simp only [submatrix_apply, id_eq]
          have hltm : (p t : ℕ) < m := lt_of_lt_of_le (hp_lt t) hrm
          rw [show p t = Fin.castSucc ⟨p t, hltm⟩ from Fin.ext rfl, hrow_top]
          by_cases h : (p t : ℕ) = (q s : ℕ)
          · have hσ : σ t = s := q.injective (Fin.ext ((hf t).symm.trans h))
            have hidx : t = σ.symm s := by rw [← hσ, Equiv.symm_apply_apply]
            rw [rectDiagonal_apply_same m n dB _ _ h (hp_lt t), ← hidx, diagonal_apply_eq]
            rfl
          · have hne : t ≠ σ.symm s := fun hidx ↦ h (by
              have hσ : σ t = s := by rw [hidx, Equiv.apply_symm_apply]
              rw [← hσ]; exact hf t)
            rw [rectDiagonal_apply_ne m n dB h, diagonal_apply_ne _ hne]
        right; left
        refine ⟨hkr, R, ?_⟩
        rw [hsub, ← det_transpose, transpose_submatrix, diagonal_transpose, det_permute,
          det_diagonal]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h1 | h1 <;> simp [h1]
      · push Not at hmatch
        obtain ⟨t, ht_no⟩ := hmatch
        left
        refine det_eq_zero_of_row_eq_zero t fun s ↦ ?_
        have hltm : (p t : ℕ) < m := lt_of_lt_of_le (hp_lt t) hrm
        rw [submatrix_apply, show p t = Fin.castSucc ⟨p t, hltm⟩ from Fin.ext rfl, hrow_top]
        exact rectDiagonal_apply_ne m n dB (ht_no s)

private lemma det_submatrix_castSucc_snoc {m n r k : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (dB : Fin r → ℤ) (w : Fin n → ℤ)
    (A' : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (hA'_top : A'.submatrix Fin.castSucc id = rectDiagonal m n dB)
    (hA'_bot : ∀ j : Fin n, A' (Fin.last m) j = w j)
    (R' : Fin k ↪ Fin r) (c : Fin n) (hc_not : ∀ i : Fin k, (R' i : ℕ) ≠ (c : ℕ)) :
    ∃ (p : Fin (k + 1) ↪ Fin (m + 1)) (q : Fin (k + 1) ↪ Fin n),
      (A'.submatrix p q).det = w c * ∏ i : Fin k, dB (R' i) := by
  have hrow_top (i : Fin m) (j : Fin n) : A' (Fin.castSucc i) j = rectDiagonal m n dB i j := by
    simpa [submatrix_apply] using congrFun (congrFun hA'_top i) j
  let pfn : Fin (k + 1) → Fin (m + 1) :=
    Fin.snoc (fun i : Fin k ↦ Fin.castLE (by omega) (R' i)) (Fin.last m)
  let p : Fin (k + 1) ↪ Fin (m + 1) := ⟨pfn, by
    intro i₁ i₂ h
    induction i₁ using Fin.lastCases with
    | last =>
      induction i₂ using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [pfn, Fin.snoc_last, Fin.snoc_castSucc, Fin.ext_iff, Fin.val_last,
          Fin.val_castLE] at h
        exact absurd h (Nat.ne_of_gt (lt_of_lt_of_le (R' j).isLt hrm))
    | cast i =>
      induction i₂ using Fin.lastCases with
      | last =>
        simp only [pfn, Fin.snoc_last, Fin.snoc_castSucc, Fin.ext_iff, Fin.val_last,
          Fin.val_castLE] at h
        exact absurd h (Nat.ne_of_lt (lt_of_lt_of_le (R' i).isLt hrm))
      | cast j =>
        simp only [pfn, Fin.snoc_castSucc, Fin.ext_iff, Fin.val_castLE] at h
        exact congrArg Fin.castSucc (R'.injective (Fin.ext h))⟩
  let qfn : Fin (k + 1) → Fin n :=
    Fin.snoc (fun i : Fin k ↦ Fin.castLE hrn (R' i)) c
  let q : Fin (k + 1) ↪ Fin n := ⟨qfn, by
    intro i₁ i₂ h
    induction i₁ using Fin.lastCases <;> induction i₂ using Fin.lastCases
    · rfl
    · simp only [qfn, Fin.snoc_last, Fin.snoc_castSucc, Fin.ext_iff, Fin.val_castLE] at h
      exact False.elim (hc_not _ h.symm)
    · simp only [qfn, Fin.snoc_last, Fin.snoc_castSucc, Fin.ext_iff, Fin.val_castLE] at h
      exact False.elim (hc_not _ h)
    · simp only [qfn, Fin.snoc_castSucc, Fin.ext_iff, Fin.val_castLE] at h
      exact congrArg Fin.castSucc (R'.injective (Fin.ext h))⟩
  refine ⟨p, q, ?_⟩
  have hp_cast (i : Fin k) : (p (Fin.castSucc i) : ℕ) = (R' i : ℕ) := by
    change (pfn (Fin.castSucc i) : ℕ) = (R' i : ℕ)
    simp [pfn]
  have hp_last : p (Fin.last k) = Fin.last m := by
    change pfn (Fin.last k) = Fin.last m
    simp [pfn]
  have hq_cast (i : Fin k) : (q (Fin.castSucc i) : ℕ) = (R' i : ℕ) := by
    change (qfn (Fin.castSucc i) : ℕ) = (R' i : ℕ)
    simp [qfn]
  have hq_last : q (Fin.last k) = c := by
    change qfn (Fin.last k) = c
    simp [qfn]
  let M := A'.submatrix p q
  have hM_diag : ∀ t : Fin (k + 1), t ≠ Fin.last k → ∀ s : Fin (k + 1), s ≠ t → M t s = 0 := by
    intro t ht s hst
    obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
    have hltm : (p (Fin.castSucc t') : ℕ) < m := by
      rw [hp_cast]
      exact lt_of_lt_of_le (R' t').isLt hrm
    rw [show M (Fin.castSucc t') s = A' (p (Fin.castSucc t')) (q s) from rfl,
      show p (Fin.castSucc t') = Fin.castSucc ⟨p (Fin.castSucc t'), hltm⟩ from Fin.ext rfl,
      hrow_top]
    refine rectDiagonal_apply_ne m n dB ?_
    induction s using Fin.lastCases with
    | last =>
      rw [hp_cast, hq_last]
      exact hc_not t'
    | cast s' =>
      rw [hp_cast, hq_cast]
      intro heq
      exact hst (congrArg Fin.castSucc (R'.injective (Fin.ext heq.symm)))
  rw [show (A'.submatrix p q).det = M.det from rfl,
    det_eq_prod_diag_of_rows_diag_except M (Fin.last k) hM_diag,
    Fin.prod_univ_castSucc, mul_comm, show M (Fin.last k) (Fin.last k) = w c by
      change A' (p (Fin.last k)) (q (Fin.last k)) = w c
      rw [hp_last, hq_last]
      exact hA'_bot c]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hltm : (p (Fin.castSucc i) : ℕ) < m := by
    rw [hp_cast]
    exact lt_of_lt_of_le (R' i).isLt hrm
  change A' (p (Fin.castSucc i)) (q (Fin.castSucc i)) = dB (R' i)
  have hpq : (p (Fin.castSucc i) : ℕ) = (q (Fin.castSucc i) : ℕ) := by
    rw [hp_cast, hq_cast]
  have hrl : (⟨↑(p i.castSucc), hltm⟩ : Fin m).val < r := by
    change (p i.castSucc : ℕ) < r
    rw [hp_cast]
    exact (R' i).isLt
  rw [show p (Fin.castSucc i) = Fin.castSucc ⟨p (Fin.castSucc i), hltm⟩ from Fin.ext rfl,
    hrow_top, rectDiagonal_apply_same m n dB _ _ hpq hrl]
  congr 1
  exact Fin.ext (hp_cast i)

private noncomputable def alphaVal (n rB : ℕ) (bNat : ℕ → ℕ) (u : Fin n → ℕ∞) (i : ℕ) : ℕ∞ :=
  min (if i < rB then (bNat i : ℕ∞) else ⊤)
    (min (Finset.univ.inf fun c : Fin n ↦ if i ≤ (c : ℕ) then u c else ⊤)
      (Finset.univ.inf fun c : Fin n ↦
        if (c : ℕ) < i ∧ i < rB then u c + ((bNat i - bNat c : ℕ) : ℕ∞) else ⊤))

private lemma alphaVal_lt_top {n rB i : ℕ} (bNat : ℕ → ℕ) (u : Fin n → ℕ∞) (hi : i < rB) :
    alphaVal n rB bNat u i < ⊤ :=
  lt_of_le_of_lt (min_le_left _ _) (by simp [hi])

private lemma alphaVal_mono {n rB i : ℕ} {bNat : ℕ → ℕ}
    (hb : ∀ ⦃a b : ℕ⦄, a ≤ b → b < rB → bNat a ≤ bNat b) (u : Fin n → ℕ∞) (hi : i < rB) :
    alphaVal n rB bNat u i ≤ alphaVal n rB bNat u (i + 1) := by
  refine le_min ?_ (le_min (Finset.le_inf fun c _ ↦ ?_) (Finset.le_inf fun c _ ↦ ?_))
  · by_cases hi1 : i + 1 < rB
    · simp only [hi1, ↓reduceIte]
      exact le_trans (min_le_left _ _) (by simpa [hi] using hb (Nat.le_succ i) hi1)
    · simp only [hi1, ↓reduceIte]; exact le_top
  · by_cases hic : i + 1 ≤ (c : ℕ)
    · simp only [hic, ↓reduceIte]
      refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
      have hic' : i ≤ (c : ℕ) := Nat.le_of_succ_le hic
      simpa [hic'] using Finset.inf_le (f := fun c : Fin n ↦ if i ≤ (c : ℕ) then u c else ⊤)
        (Finset.mem_univ c)
    · simp only [hic, ↓reduceIte]; exact le_top
  · by_cases hci : (c : ℕ) < i + 1 ∧ i + 1 < rB
    · simp only [hci]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hci.1 with hlt | heq
      · refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
        have hle : u c + ((bNat i - bNat c : ℕ) : ℕ∞) ≤
            u c + ((bNat (i + 1) - bNat c : ℕ) : ℕ∞) :=
          add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le_sub_right (hb (Nat.le_succ i) hci.2) _))
        refine le_trans ?_ hle
        simpa [hlt, hi] using Finset.inf_le (f := fun c : Fin n ↦
          if (c : ℕ) < i ∧ i < rB then u c + ((bNat i - bNat c : ℕ) : ℕ∞) else ⊤)
          (Finset.mem_univ c)
      · refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
        refine le_trans ?_ le_self_add
        simpa [heq] using Finset.inf_le (f := fun c : Fin n ↦ if i ≤ (c : ℕ) then u c else ⊤)
          (Finset.mem_univ c)
    · simp only [hci, ↓reduceIte]; exact le_top

private lemma alphaVal_succ_le {n rB i : ℕ} (hrn : rB ≤ n) {bNat : ℕ → ℕ}
    (hb : ∀ ⦃a b : ℕ⦄, a ≤ b → b < rB → bNat a ≤ bNat b) (u : Fin n → ℕ∞) (hi1 : i + 1 < rB) :
    alphaVal n rB bNat u (i + 1) ≤
      alphaVal n rB bNat u i + ((bNat (i + 1) - bNat i : ℕ) : ℕ∞) := by
  have hi : i < rB := Nat.lt_of_succ_lt hi1
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let f2 := fun c : Fin n ↦ if i ≤ (c : ℕ) then u c else ⊤
  let f3 := fun c : Fin n ↦
    if (c : ℕ) < i ∧ i < rB then u c + ((bNat i - bNat c : ℕ) : ℕ∞) else ⊤
  obtain ⟨c2, -, hc2⟩ := Finset.exists_mem_eq_inf Finset.univ hne f2
  obtain ⟨c3, -, hc3⟩ := Finset.exists_mem_eq_inf Finset.univ hne f3
  have ha_eq : alphaVal n rB bNat u i = min (bNat i : ℕ∞) (min (f2 c2) (f3 c3)) := by
    rw [alphaVal]
    have hite : (if i < rB then (bNat i : ℕ∞) else ⊤) = bNat i := by simp [hi]
    rw [hite, ← hc2, ← hc3]
  rw [ha_eq]
  rcases le_total (bNat i : ℕ∞) (min (f2 c2) (f3 c3)) with h1 | h1
  · rw [min_eq_left h1]
    have hle : (bNat i : ℕ∞) + ((bNat (i + 1) - bNat i : ℕ) : ℕ∞) = (bNat (i + 1) : ℕ∞) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (hb (Nat.le_succ i) hi1)]
    rw [hle]
    exact le_trans (min_le_left _ _) (by simp [hi1])
  · rw [min_eq_right h1]
    rcases le_total (f2 c2) (f3 c3) with h2 | h2
    · rw [min_eq_left h2]
      by_cases hic : i ≤ (c2 : ℕ)
      · rw [show f2 c2 = u c2 by simp [f2, hic]]
        rcases eq_or_lt_of_le hic with heq | hlt
        · refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
          have hmem := Finset.inf_le (f := fun c : Fin n ↦
            if (c : ℕ) < i + 1 ∧ i + 1 < rB then
              u c + ((bNat (i + 1) - bNat c : ℕ) : ℕ∞) else ⊤) (Finset.mem_univ c2)
          simpa [← heq, hi1] using hmem
        · refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
          refine le_trans ?_ le_self_add
          simpa [hlt] using Finset.inf_le (f := fun c : Fin n ↦ if i + 1 ≤ (c : ℕ) then u c else ⊤)
            (Finset.mem_univ c2)
      · simp [f2, hic]
    · rw [min_eq_right h2]
      by_cases hci : (c3 : ℕ) < i ∧ i < rB
      · rw [show f3 c3 = u c3 + ((bNat i - bNat c3 : ℕ) : ℕ∞) by simp [f3, hci]]
        have hadd : u c3 + ((bNat i - bNat c3 : ℕ) : ℕ∞) + ((bNat (i + 1) - bNat i : ℕ) : ℕ∞) =
            u c3 + ((bNat (i + 1) - bNat c3 : ℕ) : ℕ∞) := by
          have hb1 : bNat c3 ≤ bNat i := hb hci.1.le hi
          have hb2 : bNat i ≤ bNat (i + 1) := hb (Nat.le_succ i) hi1
          rw [add_assoc, ← Nat.cast_add, show bNat i - bNat c3 + (bNat (i + 1) - bNat i) =
            bNat (i + 1) - bNat c3 by omega]
        rw [hadd]
        refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
        have hmem := Finset.inf_le (f := fun c : Fin n ↦
          if (c : ℕ) < i + 1 ∧ i + 1 < rB then
            u c + ((bNat (i + 1) - bNat c : ℕ) : ℕ∞) else ⊤) (Finset.mem_univ c3)
        simpa [Nat.lt_succ_of_lt hci.1, hi1] using hmem
      · simp [f3, hci]

private lemma vp_minorGcdK_castSucc_eq {m n rB k : ℕ} (hrm : rB ≤ m) (hrn : rB ≤ n)
    (hk : k ≤ rB) (dB : Fin rB → ℤ) (hd_pos : ∀ j, 0 < dB j)
    (hd_dvd : ∀ ⦃j₁ j₂ : Fin rB⦄, j₁ ≤ j₂ → dB j₁ ∣ dB j₂)
    (w : Fin n → ℤ) (A' : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (hA'_top : A'.submatrix Fin.castSucc id = rectDiagonal m n dB)
    (hA'_bot : ∀ j : Fin n, A' (Fin.last m) j = w j)
    (p_prime : ℕ) (hp : p_prime.Prime) :
    let bNat : ℕ → ℕ := fun j ↦
      if hj : j < rB then (dB ⟨j, hj⟩).natAbs.factorization p_prime else 0
    let u : Fin n → ℕ∞ := fun c ↦ vp p_prime (w c)
    vp p_prime (A'.minorGcdK (k + 1)) =
      (∑ j : Fin k, (bNat j.val : ℕ∞)) + alphaVal n rB bNat u k := by
  intro bNat u
  have hbNat_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j < rB → bNat i ≤ bNat j := by
    intro i j hij hj
    have hi : i < rB := lt_of_le_of_lt hij hj
    simp only [bNat, hi, hj, ↓reduceDIte]
    have hv := (dvd_iff_forall_vp_le _ _).mp
      (hd_dvd (show (⟨i, hi⟩ : Fin rB) ≤ ⟨j, hj⟩ from hij)) p_prime hp
    simpa [vp, (hd_pos ⟨i, hi⟩).ne', (hd_pos ⟨j, hj⟩).ne'] using hv
  have hb_eq_vp (j : Fin rB) : (bNat j.val : ℕ∞) = vp p_prime (dB j) := by
    simp [bNat, j.isLt, vp, (hd_pos j).ne']
  have hrow_top (i : Fin m) (j : Fin n) : A' (Fin.castSucc i) j = rectDiagonal m n dB i j := by
    simpa [submatrix_apply] using congrFun (congrFun hA'_top i) j
  rw [minorGcdK_def, vp_finset_gcd hp]
  refine le_antisymm ?_ ?_
  · rw [alphaVal, add_min, add_min]
    refine le_min ?_ (le_min ?_ ?_)
    · by_cases hkr : k + 1 ≤ rB
      · let p₀ : Fin (k + 1) ↪ Fin (m + 1) := Fin.castLEEmb (by omega)
        let q₀ : Fin (k + 1) ↪ Fin n := Fin.castLEEmb (by omega)
        have hdet : (A'.submatrix p₀ q₀).det = ∏ j : Fin (k + 1), dB (Fin.castLE hkr j) := by
          have hsub : A'.submatrix p₀ q₀ = diagonal (fun j ↦ dB (Fin.castLE hkr j)) := by
            ext i j
            have hi : (p₀ i : ℕ) < m := lt_of_lt_of_le (lt_of_lt_of_le i.isLt hkr) hrm
            rw [submatrix_apply, show p₀ i = Fin.castSucc ⟨p₀ i, hi⟩ from Fin.ext rfl, hrow_top]
            by_cases hij : i = j
            · subst hij
              rw [rectDiagonal_apply_same m n dB ⟨↑(p₀ i), hi⟩ (q₀ i) rfl
                (lt_of_lt_of_le i.isLt hkr), diagonal_apply_eq]
              rfl
            · rw [rectDiagonal_apply_ne m n dB (Fin.val_ne_of_ne hij), diagonal_apply_ne _ hij]
          rw [hsub, det_diagonal]
        have hle := Finset.inf_le
          (f := fun pq : (Fin (k + 1) ↪ Fin (m + 1)) × (Fin (k + 1) ↪ Fin n) ↦
            vp p_prime (A'.submatrix pq.1 pq.2).det) (Finset.mem_univ (p₀, q₀))
        rw [hdet, vp_finset_prod] at hle
        have hsum_eq : (∑ j : Fin (k + 1), vp p_prime (dB (Fin.castLE hkr j))) =
            (∑ j : Fin k, (bNat j.val : ℕ∞)) + (if k < rB then (bNat k : ℕ∞) else ⊤) := by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ (hb_eq_vp (Fin.castLE hkr j.castSucc)).symm
          · have hlt : k < rB := hkr
            simp only [hlt, ↓reduceIte]
            exact (hb_eq_vp (Fin.castLE hkr (Fin.last k))).symm
        exact hsum_eq ▸ hle
      · have hkr_eq : rB = k := by omega
        simp [hkr_eq]
    · rw [enat_add_inf]
      refine Finset.le_inf fun c _ ↦ ?_
      by_cases hic : k ≤ (c : ℕ)
      · simp only [hic, ↓reduceIte]
        let R' : Fin k ↪ Fin rB := Fin.castLEEmb hk
        have hc_not : ∀ i : Fin k, (R' i : ℕ) ≠ (c : ℕ) := fun i heq ↦ by
          simp only [R', Fin.castLEEmb_apply, Fin.val_castLE] at heq
          exact absurd heq (ne_of_lt (lt_of_lt_of_le i.isLt hic))
        obtain ⟨p₀, q₀, hdet⟩ :=
          det_submatrix_castSucc_snoc hrm hrn dB w A' hA'_top hA'_bot R' c hc_not
        have hle := Finset.inf_le
          (f := fun pq : (Fin (k + 1) ↪ Fin (m + 1)) × (Fin (k + 1) ↪ Fin n) ↦
            vp p_prime (A'.submatrix pq.1 pq.2).det) (Finset.mem_univ (p₀, q₀))
        rw [hdet, vp_mul, vp_finset_prod, add_comm (u c)] at hle
        have hsum_eq : (∑ i : Fin k, vp p_prime (dB (R' i))) =
            ∑ j : Fin k, (bNat j.val : ℕ∞) :=
          Finset.sum_congr rfl fun j _ ↦ (hb_eq_vp (R' j)).symm
        exact hsum_eq ▸ hle
      · simp only [hic, ↓reduceIte, add_top]; exact le_top
    · rw [enat_add_inf]
      refine Finset.le_inf fun c _ ↦ ?_
      by_cases hci : (c : ℕ) < k ∧ k < rB
      · simp only [hci, and_self, ↓reduceIte]
        let fR : Fin k → Fin rB :=
          fun i ↦ if (i : ℕ) = (c : ℕ) then ⟨k, hci.2⟩ else ⟨i, lt_trans i.isLt hci.2⟩
        let R' : Fin k ↪ Fin rB := ⟨fR, by
          intro i₁ i₂ heq
          by_cases h1 : (i₁ : ℕ) = (c : ℕ) <;> by_cases h2 : (i₂ : ℕ) = (c : ℕ)
          · exact Fin.ext (h1.trans h2.symm)
          · simp only [fR, h1, h2, ↓reduceIte, Fin.ext_iff] at heq; omega
          · simp only [fR, h1, h2, ↓reduceIte, Fin.ext_iff] at heq; omega
          · simp only [fR, h1, h2, ↓reduceIte, Fin.ext_iff] at heq; exact Fin.ext heq⟩
        have hc_not : ∀ i : Fin k, (R' i : ℕ) ≠ (c : ℕ) := by
          intro i
          change (fR i : ℕ) ≠ (c : ℕ)
          by_cases hi : (i : ℕ) = (c : ℕ)
          · simp only [fR, hi, ↓reduceIte]; omega
          · simp only [fR, hi, ↓reduceIte]; exact hi
        obtain ⟨p₀, q₀, hdet⟩ :=
          det_submatrix_castSucc_snoc hrm hrn dB w A' hA'_top hA'_bot R' c hc_not
        have hle := Finset.inf_le
          (f := fun pq : (Fin (k + 1) ↪ Fin (m + 1)) × (Fin (k + 1) ↪ Fin n) ↦
            vp p_prime (A'.submatrix pq.1 pq.2).det) (Finset.mem_univ (p₀, q₀))
        rw [hdet, vp_mul, vp_finset_prod] at hle
        have hsum_nat : (∑ j : Fin k, bNat j.val) + (bNat k - bNat c) =
            ∑ i : Fin k, bNat (R' i).val := by
          let c₀ : Fin k := ⟨c, hci.1⟩
          have hmem : c₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
          rw [← Finset.sum_erase_add _ _ hmem,
            ← Finset.sum_erase_add _ (fun i ↦ bNat (R' i).val) hmem]
          have hcongr : ∑ x ∈ Finset.univ.erase c₀, bNat x.val =
              ∑ x ∈ Finset.univ.erase c₀, bNat (R' x).val := Finset.sum_congr rfl fun x hx ↦ by
            have hx_ne : (x : ℕ) ≠ (c : ℕ) := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
            change bNat x.val = bNat (fR x).val
            simp [fR, hx_ne]
          have hRc : (R' c₀).val = k := by
            change (fR c₀).val = k
            simp [fR, c₀]
          have hcle : bNat c ≤ bNat k := hbNat_mono hci.1.le hci.2
          rw [hcongr, hRc]
          change _ + bNat c + (bNat k - bNat c) = _ + bNat k
          omega
        have hsum_enat : (∑ i : Fin k, vp p_prime (dB (R' i))) =
            (∑ j : Fin k, (bNat j.val : ℕ∞)) + ((bNat k - bNat c : ℕ) : ℕ∞) := by
          have hL : (∑ i : Fin k, vp p_prime (dB (R' i))) =
              ((∑ i : Fin k, bNat (R' i).val : ℕ) : ℕ∞) := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (hb_eq_vp (R' i)).symm
          rw [hL, ← hsum_nat, Nat.cast_add, Nat.cast_sum]
        rw [hsum_enat] at hle
        simpa [add_assoc, add_left_comm, add_comm] using hle
      · simp only [hci, ↓reduceIte, add_top]; exact le_top
  · refine Finset.le_inf fun pq _ ↦ ?_
    rcases minor_castSucc_decomp hrm dB w A' hA'_top hA'_bot pq.1 pq.2 with
      hzero | ⟨hkr, R, hR⟩ | ⟨R', c, hc_not, hRc⟩
    · rw [hzero, vp_zero]; exact le_top
    · have hdet_vp : vp p_prime (A'.submatrix pq.1 pq.2).det =
          ((∑ i : Fin (k + 1), bNat (R i).val : ℕ) : ℕ∞) := by
        have hprod : vp p_prime (∏ i : Fin (k + 1), dB (R i)) =
            ((∑ i : Fin (k + 1), bNat (R i).val : ℕ) : ℕ∞) := by
          rw [vp_finset_prod, Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (hb_eq_vp (R i)).symm
        rcases hR with hR | hR <;> rw [hR]
        · exact hprod
        · rw [vp_neg]; exact hprod
      rw [hdet_vp]
      have hle_nat := sum_nat_fin_le_sum_embedding_monotone hbNat_mono R
      have hle_cast : ((∑ j : Fin k, bNat j.val : ℕ) : ℕ∞) + (bNat k : ℕ∞) ≤
          ((∑ i : Fin (k + 1), bNat (R i).val : ℕ) : ℕ∞) := by
        rw [← Nat.cast_add, Nat.cast_le]
        have hsum_k : (∑ j : Fin k, bNat j.val) + bNat k = ∑ i : Fin (k + 1), bNat i.val := by
          rw [Fin.sum_univ_castSucc, Fin.val_last]
          rfl
        exact hsum_k ▸ hle_nat
      have ha : alphaVal n rB bNat u k ≤ (bNat k : ℕ∞) := by
        have hkr' : k < rB := hkr
        rw [alphaVal]
        exact le_trans (min_le_left _ _) (by simp [hkr'])
      calc (∑ j : Fin k, (bNat j.val : ℕ∞)) + alphaVal n rB bNat u k
          ≤ (∑ j : Fin k, (bNat j.val : ℕ∞)) + (bNat k : ℕ∞) := add_le_add_right ha _
        _ = ((∑ j : Fin k, bNat j.val : ℕ) : ℕ∞) + (bNat k : ℕ∞) := by rw [Nat.cast_sum]
        _ ≤ ((∑ i : Fin (k + 1), bNat (R i).val : ℕ) : ℕ∞) := hle_cast
    · have hdet_vp : vp p_prime (A'.submatrix pq.1 pq.2).det =
          u c + ((∑ i : Fin k, bNat (R' i).val : ℕ) : ℕ∞) := by
        have hprod : vp p_prime (w c * ∏ i : Fin k, dB (R' i)) =
            u c + ((∑ i : Fin k, bNat (R' i).val : ℕ) : ℕ∞) := by
          rw [vp_mul, vp_finset_prod, Nat.cast_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (hb_eq_vp (R' i)).symm
        rcases hRc with hRc | hRc <;> rw [hRc]
        · exact hprod
        · rw [vp_neg]; exact hprod
      rw [hdet_vp]
      by_cases hic : k ≤ (c : ℕ)
      · have hle_nat := sum_nat_fin_le_sum_embedding_monotone hbNat_mono R'
        have hle_enat : (∑ j : Fin k, (bNat j.val : ℕ∞)) ≤
            ((∑ i : Fin k, bNat (R' i).val : ℕ) : ℕ∞) := by
          rw [← Nat.cast_sum, Nat.cast_le]; exact hle_nat
        have hinf_le := Finset.inf_le
          (f := fun c : Fin n ↦ if k ≤ (c : ℕ) then u c else ⊤) (Finset.mem_univ c)
        have ha : alphaVal n rB bNat u k ≤ u c :=
          le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simpa [hic] using hinf_le))
        rw [add_comm (u c)]
        exact add_le_add hle_enat ha
      · have hck : (c : ℕ) < k := Nat.lt_of_not_ge hic
        by_cases hkr_eq : k = rB
        · subst hkr_eq
          let e := Equiv.ofBijective R' (Finite.injective_iff_bijective.mp R'.injective)
          exact False.elim (hc_not (e.symm ⟨c, hck⟩) (by
            have := e.apply_symm_apply ⟨c, hck⟩
            exact congrArg Fin.val this))
        · have hkr : k < rB := lt_of_le_of_ne hk hkr_eq
          let c' : Fin rB := ⟨c, lt_trans hck hkr⟩
          let fR'' : Fin (k + 1) → Fin rB := Fin.snoc R' c'
          let R'' : Fin (k + 1) ↪ Fin rB := ⟨fR'', by
            intro i₁ i₂ h
            induction i₁ using Fin.lastCases <;> induction i₂ using Fin.lastCases
            · rfl
            · simp only [fR'', Fin.snoc_last, Fin.snoc_castSucc] at h
              exact False.elim (hc_not _ (congrArg Fin.val h.symm))
            · simp only [fR'', Fin.snoc_last, Fin.snoc_castSucc] at h
              exact False.elim (hc_not _ (congrArg Fin.val h))
            · simp only [fR'', Fin.snoc_castSucc] at h
              exact congrArg Fin.castSucc (R'.injective h)⟩
          have hle_nat := sum_nat_fin_le_sum_embedding_monotone hbNat_mono R''
          have hsum_R'' : ∑ i : Fin (k + 1), bNat (R'' i).val =
              (∑ i : Fin k, bNat (R' i).val) + bNat c := by
            change ∑ i : Fin (k + 1), bNat (fR'' i).val = _
            rw [Fin.sum_univ_castSucc]
            simp only [fR'', Fin.snoc_castSucc, Fin.snoc_last, c']
          have hsum_k : ∑ i : Fin (k + 1), bNat i.val =
              (∑ j : Fin k, bNat j.val) + bNat k := by
            rw [Fin.sum_univ_castSucc, Fin.val_last]
            rfl
          have hcle : bNat c ≤ bNat k := hbNat_mono hck.le hkr
          have hle_diff : (∑ j : Fin k, bNat j.val) + (bNat k - bNat c) ≤
              ∑ i : Fin k, bNat (R' i).val := by omega
          have hle_enat : (∑ j : Fin k, (bNat j.val : ℕ∞)) + ((bNat k - bNat c : ℕ) : ℕ∞) ≤
              ((∑ i : Fin k, bNat (R' i).val : ℕ) : ℕ∞) := by
            rw [← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le]; exact hle_diff
          have hinf_le := Finset.inf_le (f := fun c : Fin n ↦
            if (c : ℕ) < k ∧ k < rB then u c + ((bNat k - bNat c : ℕ) : ℕ∞) else ⊤)
            (Finset.mem_univ c)
          have ha : alphaVal n rB bNat u k ≤ u c + ((bNat k - bNat c : ℕ) : ℕ∞) :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (by simpa [hck, hkr] using hinf_le))
          calc (∑ j : Fin k, (bNat j.val : ℕ∞)) + alphaVal n rB bNat u k
              ≤ (∑ j : Fin k, (bNat j.val : ℕ∞)) + (u c + ((bNat k - bNat c : ℕ) : ℕ∞)) :=
                add_le_add_right ha _
            _ = u c + ((∑ j : Fin k, (bNat j.val : ℕ∞)) + ((bNat k - bNat c : ℕ) : ℕ∞)) := by
                ac_rfl
            _ ≤ u c + ((∑ i : Fin k, bNat (R' i).val : ℕ) : ℕ∞) :=
                add_le_add_right hle_enat _

private lemma vp_invFactor_succ_add_alphaVal {m n rB : ℕ} {A : Matrix (Fin (m + 1)) (Fin n) ℤ}
    {p_prime k : ℕ} {bNat : ℕ → ℕ} {u : Fin n → ℕ∞}
    (h1 : ∑ j : Fin (k + 1), vp p_prime (A.invFactor j.val) =
      (∑ j : Fin k, (bNat j.val : ℕ∞)) + alphaVal n rB bNat u k)
    (h2 : ∑ j : Fin (k + 2), vp p_prime (A.invFactor j.val) =
      (∑ j : Fin (k + 1), (bNat j.val : ℕ∞)) + alphaVal n rB bNat u (k + 1)) :
    vp p_prime (A.invFactor (k + 1)) + alphaVal n rB bNat u k =
      (bNat k : ℕ∞) + alphaVal n rB bNat u (k + 1) := by
  rw [Fin.sum_univ_castSucc] at h2
  simp only [Fin.val_castSucc, Fin.val_last] at h2
  have hsplit : (∑ j : Fin (k + 1), vp p_prime (A.invFactor j.val)) +
      vp p_prime (A.invFactor (k + 1)) =
      (∑ j : Fin k, (bNat j.val : ℕ∞)) + (bNat k : ℕ∞) + alphaVal n rB bNat u (k + 1) := by
    rw [h2, Fin.sum_univ_castSucc]
    simp [Fin.val_castSucc, Fin.val_last, add_assoc]
  rw [h1] at hsplit
  have hsum_eq : (∑ j : Fin k, (bNat j.val : ℕ∞)) +
      (vp p_prime (A.invFactor (k + 1)) + alphaVal n rB bNat u k) =
      (∑ j : Fin k, (bNat j.val : ℕ∞)) +
      ((bNat k : ℕ∞) + alphaVal n rB bNat u (k + 1)) := by
    simpa [add_assoc, add_left_comm, add_comm] using hsplit
  have hsum_b_fin : (∑ j : Fin k, (bNat j.val : ℕ∞)) ≠ ⊤ := by
    rw [← Nat.cast_sum]
    exact WithTop.coe_ne_top
  exact le_antisymm
    ((WithTop.add_le_add_iff_left hsum_b_fin).mp hsum_eq.le)
    ((WithTop.add_le_add_iff_left hsum_b_fin).mp hsum_eq.symm.le)

/-- **One-row Smith normal form interlacing.** Deleting the last row from
`A : Matrix (Fin (m + 1)) (Fin n) ℤ` gives invariant factors satisfying
`A.invFactor i ∣ (A.submatrix Fin.castSucc id).invFactor i` and
`(A.submatrix Fin.castSucc id).invFactor i ∣ A.invFactor (i + 1)`. -/
theorem invFactor_castSucc_interlacing {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (i : ℕ) :
    A.invFactor i ∣ (A.submatrix Fin.castSucc id).invFactor i ∧
      (A.submatrix Fin.castSucc id).invFactor i ∣ A.invFactor (i + 1) := by
  -- Step 1: Put the top `m` rows `B` into rectangular SNF and handle `rB ≤ i`.
  let B := A.submatrix Fin.castSucc id
  obtain ⟨rB, hrm, hrn, UB, V, dB, hd_pos, hd_dvd, hSNF⟩ := exists_rect_smith_normal_form B
  obtain ⟨hrB, hdB_eq⟩ := snfRank_and_invFactor_eq_of_rect_snf hrm hrn hd_pos
    (fun _ _ h ↦ hd_dvd _ _ h) hSNF
  have hrank_le : A.snfRank ≤ rB + 1 := by
    have h := snfRank_le_snfRank_submatrix_add A Fin.castSuccEmb (Equiv.refl (Fin n)).toEmbedding
    change A.snfRank ≤ B.snfRank + (m + 1 - m) + (n - n) at h
    omega
  have hrank_ge : rB ≤ A.snfRank := by
    rw [← hrB]
    exact snfRank_submatrix_le A Fin.castSuccEmb (Equiv.refl (Fin n)).toEmbedding
  by_cases hi : rB ≤ i
  · have hB0 : B.invFactor i = 0 := invFactor_of_ge B (hrB.symm ▸ hi)
    have hA0 : A.invFactor (i + 1) = 0 := invFactor_of_ge A (by omega)
    rw [hB0, hA0]
    exact ⟨dvd_zero _, dvd_zero _⟩
  · -- Step 2: Reduce to prime-by-prime `p`-adic valuation inequalities on `(UB ⊕ 1) * A * V`.
    have hirB : i < rB := Nat.lt_of_not_ge hi
    let A' : Matrix (Fin (m + 1)) (Fin n) ℤ :=
      (extendUnitRowGL UB : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) * A *
        (V : Matrix (Fin n) (Fin n) ℤ)
    have hA'_top : A'.submatrix Fin.castSucc id = rectDiagonal m n dB := by
      have hsub : A'.submatrix Fin.castSucc id =
          ((extendUnitRowGL UB : Matrix _ _ ℤ) * A).submatrix Fin.castSucc id *
            (V : Matrix _ _ ℤ) := by
        ext r s; simp [A', Matrix.mul_apply]
      rw [hsub, extendUnitRowGL_submatrix_castSucc, hSNF]
    let w : Fin n → ℤ := fun j ↦ A' (Fin.last m) j
    have hA'_gcd (k : ℕ) : A'.minorGcdK k = A.minorGcdK k := minorGcdK_unit_mul_unit _ A V k
    rw [dvd_iff_forall_vp_le, dvd_iff_forall_vp_le]
    suffices h : ∀ p_prime : ℕ, p_prime.Prime →
        vp p_prime (A.invFactor i) ≤ vp p_prime (B.invFactor i) ∧
        vp p_prime (B.invFactor i) ≤ vp p_prime (A.invFactor (i + 1)) by
      exact ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩
    intro p_prime hp
    let bNat : ℕ → ℕ := fun j ↦
      if hj : j < rB then (dB ⟨j, hj⟩).natAbs.factorization p_prime else 0
    let u : Fin n → ℕ∞ := fun c ↦ vp p_prime (w c)
    have hb_vp (j : ℕ) (hj : j < rB) : vp p_prime (B.invFactor j) = (bNat j : ℕ∞) := by
      have hB : B.invFactor j = dB ⟨j, hj⟩ := hdB_eq ⟨j, hj⟩
      rw [hB]
      simp [bNat, hj, vp, (hd_pos ⟨j, hj⟩).ne']
    have hbNat_mono : ∀ ⦃x y : ℕ⦄, x ≤ y → y < rB → bNat x ≤ bNat y := by
      intro x y hxy hy
      have hx := lt_of_le_of_lt hxy hy
      simp only [bNat, hx, hy, ↓reduceDIte]
      have hv := (dvd_iff_forall_vp_le _ _).mp (hd_dvd ⟨x, hx⟩ ⟨y, hy⟩ hxy) p_prime hp
      simpa [vp, (hd_pos ⟨x, hx⟩).ne', (hd_pos ⟨y, hy⟩).ne'] using hv
    have hvp_gcd (k : ℕ) (hk : k ≤ rB) :
        ∑ j : Fin (k + 1), vp p_prime (A.invFactor j.val) =
          (∑ j : Fin k, (bNat j.val : ℕ∞)) + alphaVal n rB bNat u k := by
      rw [← vp_finset_prod, prod_invFactor_eq_minorGcdK, ← hA'_gcd]
      exact vp_minorGcdK_castSucc_eq hrm hrn hk dB hd_pos (fun _ _ h ↦ hd_dvd _ _ h) w A'
        hA'_top (fun _ ↦ rfl) p_prime hp
    -- Step 3: Upper interlacing `vp p (B.invFactor i) ≤ vp p (A.invFactor (i + 1))`.
    have hright : vp p_prime (B.invFactor i) ≤ vp p_prime (A.invFactor (i + 1)) := by
      have hcancel := vp_invFactor_succ_add_alphaVal (hvp_gcd i hirB.le) (hvp_gcd (i + 1) hirB)
      have hfin_alpha : alphaVal n rB bNat u i ≠ ⊤ := (alphaVal_lt_top bNat u hirB).ne
      have hmono := alphaVal_mono hbNat_mono u hirB
      rw [hb_vp i hirB]
      have hstep : (bNat i : ℕ∞) + alphaVal n rB bNat u i ≤
          vp p_prime (A.invFactor (i + 1)) + alphaVal n rB bNat u i := by
        rw [hcancel]
        gcongr
      exact (WithTop.add_le_add_iff_right hfin_alpha).mp hstep
    -- Step 4: Lower interlacing `vp p (A.invFactor i) ≤ vp p (B.invFactor i)`.
    have hleft : vp p_prime (A.invFactor i) ≤ vp p_prime (B.invFactor i) := by
      cases i with
      | zero =>
        have h0 := hvp_gcd 0 (Nat.zero_le _)
        rw [Fin.sum_univ_one] at h0
        simp only [Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h0
        rw [h0, hb_vp 0 hirB, alphaVal]
        exact le_trans (min_le_left _ _) (by simp [hirB])
      | succ k =>
        have hkrB : k + 1 < rB := hirB
        have hk_lt : k < rB := Nat.lt_of_succ_lt hkrB
        have hcancel :=
          vp_invFactor_succ_add_alphaVal (hvp_gcd k hk_lt.le) (hvp_gcd (k + 1) hkrB.le)
        have hsucc_le := alphaVal_succ_le hrn hbNat_mono u hkrB
        have hfin_alpha : alphaVal n rB bNat u k ≠ ⊤ := (alphaVal_lt_top bNat u hk_lt).ne
        have hstep : vp p_prime (A.invFactor (k + 1)) + alphaVal n rB bNat u k ≤
            (bNat (k + 1) : ℕ∞) + alphaVal n rB bNat u k := by
          rw [hcancel]
          calc (bNat k : ℕ∞) + alphaVal n rB bNat u (k + 1)
              ≤ (bNat k : ℕ∞) +
                  (alphaVal n rB bNat u k + ((bNat (k + 1) - bNat k : ℕ) : ℕ∞)) := by
                gcongr
            _ = (bNat k : ℕ∞) + ((bNat (k + 1) - bNat k : ℕ) : ℕ∞) + alphaVal n rB bNat u k := by
                ac_rfl
            _ = (bNat (k + 1) : ℕ∞) + alphaVal n rB bNat u k := by
                rw [← Nat.cast_add, Nat.add_sub_cancel' (hbNat_mono (Nat.le_succ k) hkrB)]
        rw [hb_vp (k + 1) hkrB]
        exact (WithTop.add_le_add_iff_right hfin_alpha).mp hstep
    exact ⟨hleft, hright⟩

/-- Deleting `1` row preserves `A.invFactor i ∣ (A.submatrix Fin.castSucc id).invFactor i`. -/
theorem invFactor_dvd_submatrix_castSucc {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (i : ℕ) :
    A.invFactor i ∣ (A.submatrix Fin.castSucc id).invFactor i :=
  (invFactor_castSucc_interlacing A i).1

/-- Deleting `1` row satisfies `(A.submatrix Fin.castSucc id).invFactor i ∣ A.invFactor (i + 1)`. -/
theorem submatrix_castSucc_invFactor_dvd_succ {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (i : ℕ) :
    (A.submatrix Fin.castSucc id).invFactor i ∣ A.invFactor (i + 1) :=
  (invFactor_castSucc_interlacing A i).2

private lemma invFactor_submatrix_rows_interlacing :
    ∀ {d m' n : ℕ} {m : ℕ}, m' + d = m → (A : Matrix (Fin m) (Fin n) ℤ) →
      (r : Fin m' ↪ Fin m) → (i : ℕ) →
      A.invFactor i ∣ (A.submatrix r id).invFactor i ∧
        (A.submatrix r id).invFactor i ∣ A.invFactor (i + d)
  | 0, m', n, m, hm, A, r, i => by
    have hcard : Fintype.card (Fin m') = Fintype.card (Fin m) := by simp [← hm]
    let σ : Fin m' ≃ Fin m := Equiv.ofBijective r
      ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, hcard⟩)
    have hsub : A.submatrix r id = A.submatrix σ (Equiv.refl (Fin n)) := rfl
    rw [hsub, invFactor_submatrix_equiv, add_zero]
    exact ⟨dvd_rfl, dvd_rfl⟩
  | d + 1, m', n, m, hm, A, r, i => by
    obtain ⟨hmle, σ, hσ⟩ := exists_perm_submatrix_castSucc r
    let Aσ : Matrix (Fin m) (Fin n) ℤ := A.submatrix σ id
    have hA_eq : ∀ j, Aσ.invFactor j = A.invFactor j := fun j ↦
      invFactor_submatrix_equiv A σ (Equiv.refl (Fin n)) j
    let e_m : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
    let A' : Matrix (Fin ((m - 1) + 1)) (Fin n) ℤ := Aσ.submatrix e_m id
    have hA'_eq : ∀ j, A'.invFactor j = Aσ.invFactor j := fun j ↦
      invFactor_submatrix_equiv Aσ e_m (Equiv.refl (Fin n)) j
    have hstep := invFactor_castSucc_interlacing A' i
    have hhm : m' + d = m - 1 := by omega
    let r' : Fin m' ↪ Fin (m - 1) := Fin.castLEEmb (by omega)
    have hsub_r' : (A'.submatrix Fin.castSucc id).submatrix r' id = A.submatrix r id := by
      ext x j
      dsimp only [submatrix_apply, id_eq, A', Aσ, r']
      rw [Fin.castLEEmb_apply]
      have heq : Fin.castLE hmle x = e_m (Fin.castSucc (Fin.castLE (by omega) x)) := by
        ext
        simp [e_m]
      rw [← heq, ← hσ]
    have hih := invFactor_submatrix_rows_interlacing hhm (A'.submatrix Fin.castSucc id) r' i
    rw [hsub_r'] at hih
    refine ⟨?_, ?_⟩
    · exact dvd_trans (by rw [← hA_eq i, ← hA'_eq i]; exact hstep.1) hih.1
    · rw [show i + (d + 1) = (i + d) + 1 by omega]
      exact dvd_trans hih.2 (by
        have hstep' := invFactor_castSucc_interlacing A' (i + d)
        rw [hA'_eq (i + d + 1), hA_eq (i + d + 1)] at hstep'
        exact hstep'.2)

/-- **Thompson's Smith normal form submatrix interlacing theorem.** If `B = A.submatrix r c` is
obtained by selecting `m'` rows and `n'` columns from `A : Matrix (Fin m) (Fin n) ℤ`, then for
every `i : ℕ`,
`A.invFactor i ∣ B.invFactor i ∧ B.invFactor i ∣ A.invFactor (i + (m - m') + (n - n'))`. -/
theorem invFactor_interlacing {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin m' ↪ Fin m) (c : Fin n' ↪ Fin n) (i : ℕ) :
    A.invFactor i ∣ (A.submatrix r c).invFactor i ∧
      (A.submatrix r c).invFactor i ∣ A.invFactor (i + (m - m') + (n - n')) := by
  have hm : m' ≤ m := by simpa using Fintype.card_le_of_injective r r.injective
  have hn : n' ≤ n := by simpa using Fintype.card_le_of_injective c c.injective
  have h1 := invFactor_submatrix_rows_interlacing (Nat.add_sub_of_le hm) A r i
  have h2 := invFactor_submatrix_rows_interlacing (Nat.add_sub_of_le hn) (A.submatrix r id)ᵀ c i
  simp_rw [invFactor_transpose] at h2
  have htr : ((A.submatrix r id)ᵀ.submatrix c id).invFactor i = (A.submatrix r c).invFactor i := by
    rw [← invFactor_transpose]; congr 1
  rw [htr] at h2
  have h1' := invFactor_submatrix_rows_interlacing (Nat.add_sub_of_le hm) A r (i + (n - n'))
  refine ⟨dvd_trans h1.1 h2.1, ?_⟩
  rw [show i + (m - m') + (n - n') = (i + (n - n')) + (m - m') by omega]
  exact dvd_trans h2.2 h1'.2

/-- Symmetric principal-submatrix specialization of Thompson's SNF interlacing theorem: deleting
`m - m'` rows and the corresponding `m - m'` columns via `e : Fin m' ↪ Fin m` satisfies
`A.invFactor i ∣ (A.submatrix e e).invFactor i ∣ A.invFactor (i + 2 * (m - m'))`. -/
theorem invFactor_symm_interlacing {m m' : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (e : Fin m' ↪ Fin m) (i : ℕ) :
    A.invFactor i ∣ (A.submatrix e e).invFactor i ∧
      (A.submatrix e e).invFactor i ∣ A.invFactor (i + 2 * (m - m')) := by
  simpa [two_mul, add_assoc] using invFactor_interlacing A e e i

end ThompsonInterlacing

/-! ### 2. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `3 × 3` interlacing and `ZMod 2` rank witness: `A = diagonal ![2, 6, 12]` and its
top-left `2 × 2` submatrix `B = diagonal ![2, 6]` satisfy `A.invFactor = [2, 6, 12]`,
`B.invFactor = [2, 6]`, the Thompson interlacing bounds, and `(A mod 2).rank = 0`. -/
theorem snf_interlacing_witness_three_by_three :
    let A : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![(2 : ℤ), 6, 12]
    let B : Matrix (Fin 2) (Fin 2) ℤ := A.submatrix Fin.castSucc Fin.castSucc
    A.invFactor 0 = 2 ∧ A.invFactor 1 = 6 ∧ A.invFactor 2 = 12 ∧
      B.invFactor 0 = 2 ∧ B.invFactor 1 = 6 ∧
      (∀ i : ℕ, A.invFactor i ∣ B.invFactor i ∧ B.invFactor i ∣ A.invFactor (i + 2)) ∧
      (A.map (Int.castRingHom (ZMod 2))).rank = 0 := by
  intro A B
  have hA_eq : A = rectDiagonal 3 3 ![(2 : ℤ), 6, 12] := (rectDiagonal_eq_diagonal _).symm
  have hB_eq : B = rectDiagonal 2 2 ![(2 : ℤ), 6] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, rectDiagonal_def]
  have hdA_pos : ∀ i : Fin 3, 0 < ![(2 : ℤ), 6, 12] i := fun i ↦ by fin_cases i <;> decide
  have hdA_dvd : ∀ ⦃i j : Fin 3⦄, i ≤ j → ![(2 : ℤ), 6, 12] i ∣ ![(2 : ℤ), 6, 12] j :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> decide
  have hdB_pos : ∀ i : Fin 2, 0 < ![(2 : ℤ), 6] i := fun i ↦ by fin_cases i <;> decide
  have hdB_dvd : ∀ ⦃i j : Fin 2⦄, i ≤ j → ![(2 : ℤ), 6] i ∣ ![(2 : ℤ), 6] j :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> decide
  have hA0 : A.invFactor 0 = 2 := by
    rw [hA_eq, invFactor_rectDiagonal le_rfl le_rfl hdA_pos hdA_dvd]; rfl
  have hA1 : A.invFactor 1 = 6 := by
    rw [hA_eq, invFactor_rectDiagonal le_rfl le_rfl hdA_pos hdA_dvd]; rfl
  have hA2 : A.invFactor 2 = 12 := by
    rw [hA_eq, invFactor_rectDiagonal le_rfl le_rfl hdA_pos hdA_dvd]; rfl
  have hB0 : B.invFactor 0 = 2 := by
    rw [hB_eq, invFactor_rectDiagonal le_rfl le_rfl hdB_pos hdB_dvd]; rfl
  have hB1 : B.invFactor 1 = 6 := by
    rw [hB_eq, invFactor_rectDiagonal le_rfl le_rfl hdB_pos hdB_dvd]; rfl
  have hint := fun i ↦ invFactor_symm_interlacing A Fin.castSuccEmb i
  have hrank : (A.map (Int.castRingHom (ZMod 2))).rank = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← Nat.le_zero, ← not_lt, ← not_prime_dvd_invFactor_iff_lt_rank_zmod, not_not, hA0]
    decide
  exact ⟨hA0, hA1, hA2, hB0, hB1, by simpa using hint, hrank⟩

/-- Shift-bound sharpness witness: for `A` with rows `![6, 0, 1]`, `![0, 6, 1]`, `![1, 1, 1]`
and its `2 × 2` leading principal submatrix `B = diagonal ![6, 6]`, the invariant factors are
`A.invFactor = [1, 1, 24]` and `B.invFactor = [6, 6]`, so `B.invFactor 0 = 6 ∤ 1 = A.invFactor 1`
(the 1-step shift fails when both a row and a column are deleted), whereas
`6 ∣ 24 = A.invFactor 2`. -/
theorem snf_interlacing_shift_sharpness_witness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 6 | 0, 2 => 1 | 1, 1 => 6 | 1, 2 => 1 | 2, _ => 1 | _, _ => 0
    let B : Matrix (Fin 2) (Fin 2) ℤ := A.submatrix Fin.castSucc Fin.castSucc
    B.invFactor 0 = 6 ∧ A.invFactor 1 = 1 ∧ A.invFactor 2 = 24 ∧
      ¬ (B.invFactor 0 ∣ A.invFactor 1) ∧ B.invFactor 0 ∣ A.invFactor 2 := by
  intro A B
  have hB_eq : B = rectDiagonal 2 2 ![(6 : ℤ), 6] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, rectDiagonal_def]
  have hB0 : B.invFactor 0 = 6 := by
    rw [hB_eq, invFactor_rectDiagonal le_rfl le_rfl
      (fun i ↦ by fin_cases i <;> decide) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> decide)]
    rfl
  have hAdet : A.det = 24 := by
    rw [det_fin_three]
    decide
  have hA_gcd1 : A.minorGcdK 1 = 1 := by
    refine Int.eq_one_of_dvd_one (minorGcdK_nonneg A 1) ?_
    let p : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 2, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hdet1 : (A.submatrix p p).det = 1 := by rw [det_unique]; decide
    exact hdet1 ▸ minorGcdK_dvd A p p
  have hA_gcd2 : A.minorGcdK 2 = 1 := by
    refine Int.eq_one_of_dvd_one (minorGcdK_nonneg A 2) ?_
    let p : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
    let q : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩
    have hdet2 : (A.submatrix p q).det = -1 := by rw [det_fin_two]; decide
    have hdvd := minorGcdK_dvd A p q
    rw [hdet2] at hdvd
    exact hdvd.neg_right
  have hA_gcd3 : A.minorGcdK 3 = 24 := by
    refine dvd_antisymm_of_normalize_eq (normalize_minorGcdK A 3)
      (by decide : normalize (24 : ℤ) = 24) ?_ ?_
    · have hdvd := minorGcdK_dvd A (Equiv.refl (Fin 3)).toEmbedding
        (Equiv.refl (Fin 3)).toEmbedding
      have hsub3 : A.submatrix (Equiv.refl (Fin 3)).toEmbedding
          (Equiv.refl (Fin 3)).toEmbedding = A := rfl
      rw [hsub3, hAdet] at hdvd
      exact hdvd
    · rw [dvd_minorGcdK_iff]
      intro p q
      let σp : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨p.injective, rfl⟩)
      let σq : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).mpr ⟨q.injective, rfl⟩)
      have hsub : A.submatrix p q = (A.submatrix σp id).submatrix id σq := rfl
      rw [hsub, ← det_transpose, transpose_submatrix, det_permute, det_transpose, det_permute,
        hAdet]
      exact (dvd_mul_left _ _).mul_left _
  have hrank : A.snfRank = 3 := by
    refine le_antisymm (snfRank_le_left A) ?_
    rw [le_snfRank_iff_minorGcdK_ne_zero, hA_gcd3]
    decide
  have hA1 : A.invFactor 1 = 1 := by
    rw [invFactor_def]; simp [hrank, hA_gcd2, hA_gcd1]
  have hA2 : A.invFactor 2 = 24 := by
    rw [invFactor_def]; simp [hrank, hA_gcd3, hA_gcd2]
  refine ⟨hB0, hA1, hA2, ?_, ?_⟩
  · rw [hB0, hA1]; decide
  · rw [hB0, hA2]; decide

end Witnesses

end Matrix
