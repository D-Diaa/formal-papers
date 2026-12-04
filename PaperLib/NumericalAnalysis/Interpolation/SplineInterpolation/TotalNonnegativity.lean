module

public import PaperLib.NumericalAnalysis.Interpolation.SplineInterpolation.Basis

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.NumericalAnalysis.Approximation.BSplineInsertion

/-!
# Total Nonnegativity of Clamped B-Spline Collocation Matrices

This module proves total nonnegativity and strict minor positivity (Karlin / de Boor–Pinkus) for
univariate clamped B-spline collocation matrices via Böhm knot insertion and the Cauchy–Binet
formula:

1. **Lower-bidiagonal minor formula**: determinant of any ordered submatrix of a nonnegative
   lower-bidiagonal matrix (`det_submatrix_of_isLowerBidiagNonneg`).
2. **Böhm knot-insertion matrix identity**: factorization of the clamped B-spline basis under
   single-knot insertion as a product with a nonnegative lower-bidiagonal refinement matrix.
3. **Total nonnegativity and strict minor positivity**:
   `PaperLib.BSpline.det_submatrix_basisFun_nonneg` and
   `PaperLib.BSpline.det_submatrix_basisFun_pos_of_diag_pos` by induction on the knot-multiplicity
   deficit `∑_i (p - knotMult (x i))`.

## Main declarations

* `PaperLib.BSpline.det_submatrix_basisFun_nonneg`,
  `PaperLib.BSpline.det_submatrix_basisFun_pos_of_diag_pos`.

## References

* I. J. Schoenberg and Anne Whitney, *On Polya frequency function. III. The positivity of
  translation determinants with an application to the interpolation problem by spline curves*,
  Trans. Amer. Math. Soc. **74** (1953), 246–259, `doi:10.1090/s0002-9947-1953-0053177-x`.
* Carl de Boor and Allan M. Pinkus, *Backward error analysis for totally positive linear
  systems*, Numer. Math. **27** (1976), 485–490, `doi:10.1007/bf01399609`.
* Carl de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  New York, 1978, `doi:10.1007/978-1-4612-6333-3`.
* Larry L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press,
  Cambridge, 2007, `doi:10.1017/cbo9780511618994`.
* Allan Pinkus, *Totally Positive Matrices*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511691713`.
-/

public section

namespace PaperLib.BSpline

open _root_.BSpline

private def IsLowerBidiagNonneg {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ E i j) ∧ (∀ i j, i.val ≠ j.val → i.val ≠ j.val + 1 → E i j = 0)

private lemma perm_eq_one_of_forall_mem_pair {q : ℕ} {I J : Fin q → ℕ}
    (hI : StrictMono I) (hJ : StrictMono J) (σ : Equiv.Perm (Fin q))
    (hpair : ∀ r : Fin q, I (σ r) = J r ∨ I (σ r) = J r + 1) :
    σ = 1 := by
  suffices h : ∀ k : ℕ, ∀ r : Fin q, r.val = k → σ r = r from
    Equiv.ext fun r ↦ h r.val r rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hr
    have hprev : ∀ s : Fin q, s < r → σ s = s := fun s hs ↦ ih s.val (hr ▸ hs) s rfl
    have hle : r ≤ σ r := by
      by_contra hlt
      push Not at hlt
      exact (ne_of_lt hlt) (σ.injective (hprev (σ r) hlt))
    have hprev_inv : ∀ s : Fin q, s < r → σ.symm s = s := fun s hs ↦ by
      rw [Equiv.symm_apply_eq]; exact (hprev s hs).symm
    have hle_inv : r ≤ σ.symm r := by
      by_contra hlt
      push Not at hlt
      exact (ne_of_lt hlt) (σ.symm.injective (hprev_inv (σ.symm r) hlt))
    by_contra hne
    have hlt_r : r < σ r := lt_of_le_of_ne hle (Ne.symm hne)
    have hlt_inv : r < σ.symm r := lt_of_le_of_ne hle_inv fun heq ↦
      hne (by simpa using congrArg σ heq)
    have hI_lt : I r < I (σ r) := hI hlt_r
    have hJ_lt : J r < J (σ.symm r) := hJ hlt_inv
    have h2 := hpair (σ.symm r)
    simp only [σ.apply_symm_apply] at h2
    rcases hpair r with h0 | h1 <;> rcases h2 with h2' | h2' <;> omega

private lemma det_submatrix_of_isLowerBidiagNonneg {m n q : ℕ} {E : Matrix (Fin m) (Fin n) ℝ}
    (hE : IsLowerBidiagNonneg E) {I : Fin q → Fin m} {J : Fin q → Fin n}
    (hI : StrictMono I) (hJ : StrictMono J) :
    (E.submatrix I J).det = ∏ r : Fin q, E (I r) (J r) ∧
      0 ≤ (E.submatrix I J).det := by
  have hdet_eq : (E.submatrix I J).det = ∏ r : Fin q, E (I r) (J r) := by
    rw [Matrix.det_apply]
    refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin q)) (fun σ _ hσ ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
    suffices hprod : ∏ r : Fin q, (E.submatrix I J) (σ r) r = 0 by
      rw [hprod, smul_zero]
    by_cases hIJ : ∀ r : Fin q, (I (σ r)).val = (J r).val ∨ (I (σ r)).val = (J r).val + 1
    · exfalso
      exact hσ (perm_eq_one_of_forall_mem_pair (fun _ _ hab ↦ hI hab) (fun _ _ hab ↦ hJ hab) σ hIJ)
    · push Not at hIJ
      obtain ⟨r, hr1, hr2⟩ := hIJ
      exact Finset.prod_eq_zero (Finset.mem_univ r) (hE.2 (I (σ r)) (J r) hr1 hr2)
  exact ⟨hdet_eq, hdet_eq.symm ▸ Finset.prod_nonneg fun r _ ↦ hE.1 (I r) (J r)⟩

private lemma clamped_basis_eq_insertKnot_matrix {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {k : ℤ} (z : ℝ)
    (_hk0 : 0 ≤ k) (_hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) :
    let E : Matrix (Fin (N + 1)) (Fin N) ℝ := Matrix.of fun j' j ↦
      if j'.val = j.val then boehmWeight t p k z ((1 - (p : ℤ)) + (j'.val : ℤ))
      else if j'.val = j.val + 1 then
        1 - boehmWeight t p k z ((1 - (p : ℤ)) + (j'.val : ℤ))
      else 0
    IsLowerBidiagNonneg E ∧
      (∀ (j : Fin N) (y : ℝ), y ∈ Set.Icc a b →
        (if y = b then (if j.val = N - 1 then (1 : ℝ) else 0)
         else zBasis t p ((1 - (p : ℤ)) + (j.val : ℤ)) y) =
          ∑ j' : Fin (N + 1),
            (if y = b then (if j'.val = N then (1 : ℝ) else 0)
             else zBasis (insertKnot t k z) p ((1 - (p : ℤ)) + (j'.val : ℤ)) y) * E j' j) := by
  intro E
  have hE : IsLowerBidiagNonneg E := by
    refine ⟨fun j' j ↦ ?_, fun j' j h1 h2 ↦ by simp [E, h1, h2]⟩
    change 0 ≤ if j'.val = j.val then boehmWeight t p k z ((1 - (p : ℤ)) + (j'.val : ℤ))
      else if j'.val = j.val + 1 then 1 - boehmWeight t p k z ((1 - (p : ℤ)) + (j'.val : ℤ))
      else 0
    split_ifs with h1 h2
    · exact boehmWeight_nonneg ht.monotone p k z hleft hright _
    · exact sub_nonneg.mpr (boehmWeight_le_one ht.monotone p k z hleft hright _)
    · exact le_rfl
  refine ⟨hE, fun j y _ ↦ ?_⟩
  let j₀ : Fin (N + 1) := ⟨j.val, by omega⟩
  let j₁ : Fin (N + 1) := ⟨j.val + 1, by omega⟩
  have hj_ne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
  have hE0 : E j₀ j = boehmWeight t p k z ((1 - (p : ℤ)) + (j.val : ℤ)) := by
    simp [E, j₀]
  have hE1 : E j₁ j = 1 - boehmWeight t p k z ((1 - (p : ℤ)) + (j.val : ℤ) + 1) := by
    simp only [E, Matrix.of_apply, j₁, show j.val + 1 ≠ j.val by omega, ite_false, ite_true]
    congr 2; omega
  by_cases hyb : y = b
  · rw [ite_eq_left hyb]
    simp_rw [ite_eq_left hyb]
    rw [Finset.sum_eq_single ⟨N, Nat.lt_succ_self N⟩
      (fun j' _ hj' ↦ by rw [ite_eq_right (fun h ↦ hj' (Fin.ext h)), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul]
    by_cases hj : j.val = N - 1
    · rw [ite_eq_left hj]
      have hN_eq : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = j₁ := Fin.ext (by dsimp [j₁]; omega)
      rw [hN_eq, hE1, boehmWeight_of_gt t p z (by omega), sub_zero]
    · rw [ite_eq_right hj]
      exact (hE.2 ⟨N, Nat.lt_succ_self N⟩ j (by dsimp; omega) (by dsimp; omega)).symm
  · rw [ite_eq_right hyb]
    simp_rw [ite_eq_right hyb]
    rw [zBasis_eq_boehm_comb ht.monotone hleft hright p ((1 - (p : ℤ)) + (j.val : ℤ)) y]
    have hsum_zero : ∑ j' ∈ (Finset.univ.erase j₀).erase j₁,
        zBasis (insertKnot t k z) p ((1 - (p : ℤ)) + (j'.val : ℤ)) y * E j' j = 0 := by
      refine Finset.sum_eq_zero fun j' hj' ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj'
      have h1 : j'.val ≠ j.val := fun h ↦ hj'.2.1 (Fin.ext h)
      have h2 : j'.val ≠ j.val + 1 := fun h ↦ hj'.1 (Fin.ext h)
      rw [hE.2 j' j h1 h2, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₁⟩),
      hsum_zero, add_zero, hE0, hE1]
    simp only [j₀, j₁, Nat.cast_add, Nat.cast_one]
    have hadd : (1 - (p : ℤ) + ((j.val : ℤ) + 1)) = (1 - (p : ℤ) + (j.val : ℤ) + 1) := by ring
    rw [hadd]
    ring

private lemma exists_insertKnot_index {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {z : ℝ} (hz : z ∈ Set.Ioo a b) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (N : ℤ) - (p : ℤ) - 1 ∧ t k ≤ z ∧ z < t (k + 1) := by
  have hmem : z ∈ Set.Ico (t 0) (t ((N : ℤ) - (p : ℤ))) := by
    rw [ht.eval_zero, ht.eval_N_sub_p]
    exact ⟨hz.1.le, hz.2⟩
  obtain ⟨m, hm_Icc, hxm⟩ := exists_mem_Ico_knot_span ht.monotone hmem
  rw [Finset.mem_Icc] at hm_Icc
  exact ⟨m - 1, by omega, by omega, hxm.1, by simpa using hxm.2⟩

private lemma knotMult_insertKnot_eq {t : ℤ → ℝ} (N : ℕ) {k : ℤ} (z : ℝ)
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ)) (y : ℝ) :
    knotMult (insertKnot t k z) 0 ((N + 1 : ℕ) : ℤ) y =
      knotMult t 0 (N : ℤ) y + if y = z then 1 else 0 := by
  rw [knotMult_apply, knotMult_apply]
  let f : ℤ → ℤ := fun i ↦ if i ≤ k then i else i + 1
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    dsimp [f] at h; split_ifs at h <;> omega
  have hsplit : Finset.Icc (0 : ℤ) ((N + 1 : ℕ) : ℤ) =
      insert (k + 1) ((Finset.Icc (0 : ℤ) (N : ℤ)).image f) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hj0, hjN⟩
      rcases lt_trichotomy j (k + 1) with hlt | rfl | hgt
      · exact Or.inr ⟨j, ⟨hj0, by omega⟩, by simp [f, show j ≤ k by omega]⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by simp [f, show ¬ (j - 1 ≤ k) by omega]⟩
    · rintro (rfl | ⟨i, ⟨hi0, hiN⟩, rfl⟩)
      · omega
      · dsimp [f]; split_ifs <;> omega
  have hnot_mem : k + 1 ∉ (Finset.Icc (0 : ℤ) (N : ℤ)).image f := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    dsimp [f] at hi; split_ifs at hi <;> omega
  rw [hsplit, Finset.filter_insert, insertKnot_succ]
  have hfilt_img : ((Finset.Icc (0 : ℤ) (N : ℤ)).image f).filter
      (fun i ↦ insertKnot t k z i = y) =
      ((Finset.Icc (0 : ℤ) (N : ℤ)).filter (fun i ↦ t i = y)).image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hy⟩
      refine ⟨i, ⟨hi, ?_⟩, rfl⟩
      dsimp only [f] at hy ⊢
      split_ifs at hy with hik
      · rw [insertKnot_of_le t z hik] at hy; exact hy
      · rw [insertKnot_of_gt_succ t z (by omega), add_sub_cancel_right] at hy; exact hy
    · rintro ⟨i, ⟨hi, hy⟩, rfl⟩
      refine ⟨⟨i, hi, rfl⟩, ?_⟩
      dsimp only [f]
      split_ifs with hik
      · rw [insertKnot_of_le t z hik]; exact hy
      · rw [insertKnot_of_gt_succ t z (by omega), add_sub_cancel_right]; exact hy
  have hnot_mem' : k + 1 ∉ ((Finset.Icc (0 : ℤ) (N : ℤ)).image f).filter
      (fun i ↦ insertKnot t k z i = y) := fun h ↦
    hnot_mem (Finset.mem_filter.mp h).1
  by_cases hzy : y = z
  · rw [ite_eq_left hzy.symm, ite_eq_left hzy, Finset.card_insert_of_notMem hnot_mem', hfilt_img,
      Finset.card_image_of_injective _ hf_inj]
  · have hzy' : z ≠ y := Ne.symm hzy
    rw [ite_eq_right hzy', ite_eq_right hzy, hfilt_img, Finset.card_image_of_injective _ hf_inj,
      add_zero]

private lemma zBasis_eval_at_node_of_knotMult_eq {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) (hp : 1 ≤ p)
    {y : ℝ} (hy_mem : y ∈ Set.Icc a b)
    (hy_mult : y ∈ Set.Ioo a b → knotMult t 0 (N : ℤ) y = p) :
    ∃ r₀ : Fin N,
      (y = a → r₀.val = 0) ∧
      (y ∈ Set.Ioo a b → 0 < r₀.val ∧ r₀.val < N - 1 ∧ t (r₀.val : ℤ) = y) ∧
      (y = b → r₀.val = N - 1) ∧
      (∀ r : Fin N,
        (if y = b then (if r.val = N - 1 then (1 : ℝ) else 0)
         else zBasis t p ((1 - (p : ℤ)) + (r.val : ℤ)) y) =
        if r = r₀ then 1 else 0) := by
  have hpN := ht.add_one_le
  rcases eq_or_lt_of_le hy_mem.2 with rfl | hy_lt_b
  · refine ⟨⟨N - 1, by omega⟩, fun ha ↦ absurd ha (ne_of_gt ht.lt_endpoints),
      fun hy_int ↦ absurd hy_int.2 (lt_irrefl _), fun _ ↦ rfl, fun r ↦ ?_⟩
    rw [ite_eq_left rfl]
    by_cases hr : r = ⟨N - 1, by omega⟩
    · rw [ite_eq_left hr, ite_eq_left (congrArg Fin.val hr)]
    · rw [ite_eq_right hr, ite_eq_right (fun h ↦ hr (Fin.ext h))]
  · rcases eq_or_lt_of_le hy_mem.1 with rfl | hy_gt_a
    · refine ⟨⟨0, by omega⟩, fun _ ↦ rfl, fun hy_int ↦ absurd hy_int.1 (lt_irrefl _),
        fun hb ↦ absurd hb (ne_of_lt ht.lt_endpoints), fun r ↦ ?_⟩
      rw [ite_eq_right (ne_of_lt ht.lt_endpoints)]
      by_cases hr : r = ⟨0, by omega⟩
      · rw [ite_eq_left hr, hr]
        simpa using zBasis_clamped_left_endpoint ht
      · rw [ite_eq_right hr]
        exact zBasis_clamped_left_endpoint_eq_zero_of_ne ht
          (by have : r.val ≠ 0 := fun h ↦ hr (Fin.ext h); omega)
    · have hy_int : y ∈ Set.Ioo a b := ⟨hy_gt_a, hy_lt_b⟩
      have hmult_eq : knotMult t 0 (N : ℤ) y = p := hy_mult hy_int
      let S : Finset ℤ := (Finset.Icc (0 : ℤ) (N : ℤ)).filter fun k ↦ t k = y
      have hS_card : S.card = p := hmult_eq
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      let i₀ : ℤ := S.min' hS_ne
      let j₀ : ℤ := S.max' hS_ne
      have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS_ne
      have hj₀_mem : j₀ ∈ S := Finset.max'_mem S hS_ne
      have hi₀_Icc : i₀ ∈ Finset.Icc (0 : ℤ) (N : ℤ) := (Finset.mem_filter.mp hi₀_mem).1
      have hj₀_Icc : j₀ ∈ Finset.Icc (0 : ℤ) (N : ℤ) := (Finset.mem_filter.mp hj₀_mem).1
      have hi₀_eq : t i₀ = y := (Finset.mem_filter.mp hi₀_mem).2
      have hj₀_eq : t j₀ = y := (Finset.mem_filter.mp hj₀_mem).2
      have hi₀_pos : 0 < i₀ := by
        by_contra h0
        have : i₀ = 0 := by rw [Finset.mem_Icc] at hi₀_Icc; omega
        rw [this, ht.eval_zero] at hi₀_eq
        linarith [hy_int.1]
      have hj₀_lt_last : j₀ < (N : ℤ) - (p : ℤ) := by
        by_contra hge
        have hle' : t ((N : ℤ) - (p : ℤ)) ≤ t j₀ := ht.monotone (not_lt.mp hge)
        rw [ht.eval_N_sub_p, hj₀_eq] at hle'
        linarith [hy_int.2]
      have hS_eq_Icc : S = Finset.Icc i₀ j₀ := by
        ext k
        refine ⟨fun hk ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩,
          fun hk ↦ ?_⟩
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Icc] at hi₀_Icc hj₀_Icc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, le_antisymm
          ((ht.monotone hk.2).trans hj₀_eq.le) (hi₀_eq.symm.le.trans (ht.monotone hk.1))⟩
      have hj₀_eq_add : j₀ = i₀ + (p : ℤ) - 1 := by
        have hcard := congrArg Finset.card hS_eq_Icc
        rw [hS_card, Int.card_Icc] at hcard
        omega
      have hi₀_lt : t (i₀ - 1) < y := by
        have hm1 : i₀ - 1 ∉ S := fun hm ↦ not_lt_of_ge (Finset.min'_le S _ hm) (by omega)
        rw [Finset.mem_filter] at hm1
        push Not at hm1
        rw [Finset.mem_Icc] at hi₀_Icc
        exact lt_of_le_of_ne (hi₀_eq ▸ ht.monotone (by omega))
          (hm1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      have hj₀_gt : y < t (i₀ + (p : ℤ)) := by
        have hp1 : j₀ + 1 ∉ S := fun hm ↦ not_lt_of_ge (Finset.le_max' S _ hm) (by omega)
        rw [Finset.mem_filter] at hp1
        push Not at hp1
        rw [Finset.mem_Icc] at hj₀_Icc
        have hne : t (j₀ + 1) ≠ y := hp1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [show i₀ + (p : ℤ) = j₀ + 1 by omega]
        exact lt_of_le_of_ne (hj₀_eq ▸ ht.monotone (by omega)) hne.symm
      have hj₀_rng : 0 < j₀ ∧ j₀ < (N : ℤ) - 1 := by omega
      let r₀ : Fin N := ⟨j₀.toNat, by omega⟩
      refine ⟨r₀, fun ha ↦ absurd ha (ne_of_gt hy_gt_a),
        fun _ ↦ ⟨by dsimp [r₀]; omega, by dsimp [r₀]; omega,
          by rw [show (r₀.val : ℤ) = j₀ by dsimp [r₀]; omega]; exact hj₀_eq⟩,
        fun hb ↦ absurd hb (ne_of_lt hy_lt_b), fun r ↦ ?_⟩
      rw [ite_eq_right (ne_of_lt hy_lt_b)]
      have hmult_blk : ∀ k ∈ Finset.Icc i₀ (i₀ + (p : ℤ) - 1), t k = y := fun k hk ↦ by
        have hkS : k ∈ S := by rw [hS_eq_Icc, hj₀_eq_add]; exact hk
        exact (Finset.mem_filter.mp hkS).2
      by_cases hr : r = r₀
      · rw [ite_eq_left hr, hr]
        have hr_eq : (1 - (p : ℤ)) + (r₀.val : ℤ) = i₀ := by dsimp [r₀]; omega
        rw [hr_eq]
        exact zBasis_eval_knot_of_mult_eq_one ht.monotone p i₀ y hi₀_lt.le hmult_blk hj₀_gt
      · rw [ite_eq_right hr]
        have hr_ne : (1 - (p : ℤ)) + (r.val : ℤ) ≠ i₀ := by
          intro heq
          apply hr; ext; dsimp [r₀]; omega
        exact zBasis_eval_knot_eq_zero_of_ne ht.monotone p y hi₀_lt.le hmult_blk hj₀_gt hr_ne

private lemma mem_Ioo_of_zBasis_pos_of_mult_le {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, knotMult t 0 (N : ℤ) τ ≤ p)
    {j : Fin N} {y : ℝ} (hy : y ∈ Set.Ioo a b)
    (hpos : 0 < zBasis t p ((1 - (p : ℤ)) + (j.val : ℤ)) y) :
    y ∈ Set.Ioo (t ((j.val : ℤ) - (p : ℤ))) (t ((j.val : ℤ) + 1)) := by
  have hmem := mem_Ico_of_zBasis_ne_zero ht.monotone (ne_of_gt hpos)
  rw [show (1 - (p : ℤ)) + (j.val : ℤ) - 1 = (j.val : ℤ) - (p : ℤ) by omega,
    show (1 - (p : ℤ)) + (j.val : ℤ) + (p : ℤ) = (j.val : ℤ) + 1 by omega] at hmem
  refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, hmem.2⟩
  have hshift := zBasis_eq_basis_shift t ((1 - (p : ℤ)) + (j.val : ℤ)) p 0 y
  simp only [Nat.cast_zero, add_zero] at hshift
  have hmono_shift : Monotone (fun j₁ : ℕ ↦ t ((1 - (p : ℤ)) + (j.val : ℤ) + (j₁ : ℤ) - 1)) :=
    fun a₁ a₂ h ↦ ht.monotone (by omega)
  have hne_0 : basis (fun j₁ : ℕ ↦ t ((1 - (p : ℤ)) + (j.val : ℤ) + (j₁ : ℤ) - 1)) p 0 y ≠ 0 := by
    rw [← hshift]
    exact ne_of_gt hpos
  have h0_eq : (fun j₁ : ℕ ↦ t ((1 - (p : ℤ)) + (j.val : ℤ) + (j₁ : ℤ) - 1)) 0 = y := by
    change t ((1 - (p : ℤ)) + (j.val : ℤ) + ((0 : ℕ) : ℤ) - 1) = y
    rw [show (1 - (p : ℤ)) + (j.val : ℤ) + ((0 : ℕ) : ℤ) - 1 = (j.val : ℤ) - (p : ℤ) by omega]
    exact heq
  have hkeq := knot_add_eq_of_basis_left_ne_zero hmono_shift (h0_eq.symm ▸ hne_0)
  simp only [zero_add] at hkeq
  change t ((1 - (p : ℤ)) + (j.val : ℤ) + (p : ℤ) - 1) =
      t ((1 - (p : ℤ)) + (j.val : ℤ) + ((0 : ℕ) : ℤ) - 1) at hkeq
  rw [show (1 - (p : ℤ)) + (j.val : ℤ) + (p : ℤ) - 1 = (j.val : ℤ) by omega,
    show (1 - (p : ℤ)) + (j.val : ℤ) + ((0 : ℕ) : ℤ) - 1 = (j.val : ℤ) - (p : ℤ) by omega] at hkeq
  have hj_gt : (0 : ℤ) < (j.val : ℤ) - (p : ℤ) := by
    by_contra hle
    have hle' : t ((j.val : ℤ) - (p : ℤ)) ≤ a := by
      rw [← ht.eval_zero]; exact ht.monotone (not_lt.mp hle)
    linarith [hy.1]
  have hcard := Finset.card_le_card
    (s := Finset.Icc ((j.val : ℤ) - (p : ℤ)) (j.val : ℤ))
    (t := (Finset.Icc (0 : ℤ) (N : ℤ)).filter fun u ↦ t u = y) fun u hu ↦ by
      rw [Finset.mem_Icc] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        le_antisymm ((ht.monotone hu.2).trans (hkeq.trans heq).le)
          (heq.symm.le.trans (ht.monotone hu.1))⟩
  rw [Int.card_Icc] at hcard
  have hm := hmult y hy
  rw [knotMult_apply] at hm
  omega

private lemma zBasis_pos_of_mem_Ioo_clamped {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {j : Fin N} {y : ℝ}
    (hy : y ∈ Set.Ioo (t ((j.val : ℤ) - (p : ℤ))) (t ((j.val : ℤ) + 1))) :
    0 < zBasis t p ((1 - (p : ℤ)) + (j.val : ℤ)) y := by
  have hshift := zBasis_eq_basis_shift t (1 - (p : ℤ)) p j.val y
  rw [hshift]
  refine basis_pos_of_monotone_mem_Ioo (fun _ _ h ↦ ht.monotone (by omega)) p j.val ?_
  rw [show (1 - (p : ℤ)) + (j.val : ℤ) - 1 = (j.val : ℤ) - (p : ℤ) by omega,
    show (1 - (p : ℤ)) + ((j.val + p + 1 : ℕ) : ℤ) - 1 = (j.val : ℤ) + 1 by omega]
  exact hy

private lemma clamped_collocation_minor_aux {p q : ℕ} {a b : ℝ} (hp : 1 ≤ p)
    (D : ℕ) :
    ∀ (N : ℕ) (t : ℤ → ℝ) (_ht : IsClampedKnotVector t p N a b)
      (_hmult : ∀ τ ∈ Set.Ioo a b, knotMult t 0 (N : ℤ) τ ≤ p)
      (x : Fin q → ℝ) (_hx_mem : ∀ i, x i ∈ Set.Icc a b) (_hx_mono : StrictMono x)
      (_hdef : (∑ i : Fin q, if x i ∈ Set.Ioo a b then p - knotMult t 0 (N : ℤ) (x i) else 0) = D)
      (J : Fin q → Fin N) (_hJ : StrictMono J),
      let B : Matrix (Fin q) (Fin N) ℝ := Matrix.of fun i j ↦
        if x i = b then (if j.val = N - 1 then 1 else 0)
        else zBasis t p ((1 - (p : ℤ)) + (j.val : ℤ)) (x i)
      0 ≤ (B.submatrix id J).det ∧
        ((∀ r : Fin q, 0 < B r (J r)) → 0 < (B.submatrix id J).det) := by
  induction D with
  | zero =>
    intro N t ht hmult x hx_mem hx_mono hdef J hJ B
    have hpN := ht.add_one_le
    have hzero_def : ∀ i : Fin q, x i ∈ Set.Ioo a b → knotMult t 0 (N : ℤ) (x i) = p := by
      intro i hi
      have hle := hmult (x i) hi
      have hterm_le : (if x i ∈ Set.Ioo a b then p - knotMult t 0 (N : ℤ) (x i) else 0) ≤ 0 := by
        calc (if x i ∈ Set.Ioo a b then p - knotMult t 0 (N : ℤ) (x i) else 0)
            ≤ ∑ j : Fin q, if x j ∈ Set.Ioo a b then p - knotMult t 0 (N : ℤ) (x j) else 0 :=
              Finset.single_le_sum (f := fun j ↦ if x j ∈ Set.Ioo a b then
                p - knotMult t 0 (N : ℤ) (x j) else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          _ = 0 := hdef
      rw [ite_eq_left hi] at hterm_le
      omega
    have hex_r₀ : ∀ i : Fin q, ∃ r₀ : Fin N,
        (x i = a → r₀.val = 0) ∧
        (x i ∈ Set.Ioo a b → 0 < r₀.val ∧ r₀.val < N - 1 ∧ t (r₀.val : ℤ) = x i) ∧
        (x i = b → r₀.val = N - 1) ∧
        (∀ r : Fin N, B i r = if r = r₀ then 1 else 0) :=
      fun i ↦ zBasis_eval_at_node_of_knotMult_eq ht hp (hx_mem i) (hzero_def i)
    choose r₀ hr₀_a hr₀_int hr₀_b hr₀_eq using hex_r₀
    have hr₀_mono : StrictMono r₀ := by
      intro i₁ i₂ hi
      have hx_lt : x i₁ < x i₂ := hx_mono hi
      rcases eq_or_lt_of_le (hx_mem i₁).1 with h1a | h1_gt_a
      · have h1_val := hr₀_a i₁ h1a.symm
        rcases eq_or_lt_of_le (hx_mem i₂).2 with h2b | h2_lt_b
        · have h2_val := hr₀_b i₂ h2b
          exact Fin.lt_def.mpr (by omega)
        · have h2_int : x i₂ ∈ Set.Ioo a b := ⟨h1a ▸ hx_lt, h2_lt_b⟩
          have h2_val := (hr₀_int i₂ h2_int).1
          exact Fin.lt_def.mpr (by omega)
      · have h1_lt_b : x i₁ < b := lt_of_lt_of_le hx_lt (hx_mem i₂).2
        have h1_int : x i₁ ∈ Set.Ioo a b := ⟨h1_gt_a, h1_lt_b⟩
        have h1_prop := hr₀_int i₁ h1_int
        rcases eq_or_lt_of_le (hx_mem i₂).2 with h2b | h2_lt_b
        · have h2_val := hr₀_b i₂ h2b
          exact Fin.lt_def.mpr (by omega)
        · have h2_int : x i₂ ∈ Set.Ioo a b := ⟨h1_gt_a.trans hx_lt, h2_lt_b⟩
          have h2_prop := hr₀_int i₂ h2_int
          refine Fin.lt_def.mpr (lt_of_not_ge fun hle ↦ ?_)
          have htle : t (r₀ i₂ : ℤ) ≤ t (r₀ i₁ : ℤ) := ht.monotone (by omega)
          rw [h1_prop.2.2, h2_prop.2.2] at htle
          linarith
    by_cases hJr : J = r₀
    · have hsub_one : B.submatrix id J = 1 := by
        ext i r
        rw [Matrix.submatrix_apply, id_eq, hJr, hr₀_eq i (r₀ r), Matrix.one_apply]
        by_cases hir : i = r
        · rw [ite_eq_left (congrArg r₀ hir.symm), ite_eq_left hir]
        · rw [ite_eq_right (fun h ↦ hir (hr₀_mono.injective h.symm)), ite_eq_right hir]
      rw [hsub_one, Matrix.det_one]
      exact ⟨zero_le_one, fun _ ↦ zero_lt_one⟩
    · have hdet_zero : (B.submatrix id J).det = 0 := by
        rw [Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        suffices hprod : ∏ i : Fin q, (B.submatrix id J) (σ i) i = 0 by
          rw [hprod, smul_zero]
        by_contra hne
        have hall : ∀ i : Fin q, J i = r₀ (σ i) := fun i ↦ by
          have hmem := Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
          rw [Matrix.submatrix_apply, id_eq, hr₀_eq (σ i) (J i)] at hmem
          by_contra hne'
          rw [ite_eq_right hne'] at hmem
          exact hmem rfl
        have hperm : σ = 1 := by
          have hmono_comp : StrictMono (r₀ ∘ σ) := fun a b hab ↦ by
            simpa only [Function.comp_apply, ← hall a, ← hall b] using hJ hab
          have hσ_mono : StrictMono σ := fun a b hab ↦
            lt_of_not_ge fun hle ↦ not_lt_of_ge (hr₀_mono.monotone hle) (hmono_comp hab)
          exact Equiv.ext fun i ↦ (hσ_mono.id_le i).antisymm' (by
            by_contra hlt
            have hlt' : i.val < (σ i).val := Fin.lt_def.mp (not_le.mp hlt)
            have hle_sum : ∑ j : Fin q, j.val < ∑ j : Fin q, (σ j).val :=
              Finset.sum_lt_sum (fun j _ ↦ Fin.le_def.mp (hσ_mono.id_le j))
                ⟨i, Finset.mem_univ _, hlt'⟩
            have heq_sum := Equiv.sum_comp σ (fun j : Fin q ↦ j.val)
            omega)
        have hall1 : ∀ i : Fin q, J i = r₀ i := fun i ↦ by
          have hi := hall i
          rwa [hperm, Equiv.Perm.coe_one, id_eq] at hi
        exact hJr (funext hall1)
      rw [hdet_zero]
      refine ⟨le_rfl, fun hpos ↦ ?_⟩
      have heq_r₀ : ∀ r : Fin q, J r = r₀ r := fun r ↦ by
        have hpr := hpos r
        rw [hr₀_eq r (J r)] at hpr
        by_contra hne
        rw [ite_eq_right hne] at hpr
        exact (lt_irrefl 0) hpr
      exact False.elim (hJr (funext heq_r₀))
  | succ D ih =>
    intro N t ht hmult x hx_mem hx_mono hdef J hJ B
    have hex_node : ∃ i₀ : Fin q, x i₀ ∈ Set.Ioo a b ∧ knotMult t 0 (N : ℤ) (x i₀) < p := by
      by_contra hno
      push Not at hno
      have hsum0 : (∑ i : Fin q,
          if x i ∈ Set.Ioo a b then p - knotMult t 0 (N : ℤ) (x i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · exact Nat.sub_eq_zero_of_le (hno i hi)
        · rfl
      omega
    obtain ⟨i₀, hi₀_int, hi₀_mult⟩ := hex_node
    let z : ℝ := x i₀
    obtain ⟨k, hk0, hkN, hk_le, hk_lt⟩ := exists_insertKnot_index ht hi₀_int
    let t' : ℤ → ℝ := insertKnot t k z
    have ht' : IsClampedKnotVector t' p (N + 1) a b :=
      isClampedKnotVector_insertKnot ht z hk0 hkN hk_le hk_lt.le hi₀_int.1 hi₀_int.2
    have hmult' : ∀ τ ∈ Set.Ioo a b, knotMult t' 0 ((N + 1 : ℕ) : ℤ) τ ≤ p := fun τ hτ ↦ by
      rw [knotMult_insertKnot_eq N z hk0 (by omega) τ]
      split_ifs with hτz
      · have hm_lt := hi₀_mult
        change knotMult t 0 (N : ℤ) z < p at hm_lt
        rw [hτz]
        omega
      · exact hmult τ hτ
    have hdef' : (∑ i : Fin q,
        if x i ∈ Set.Ioo a b then p - knotMult t' 0 ((N + 1 : ℕ) : ℤ) (x i) else 0) = D := by
      have hterm : ∀ i : Fin q,
          (if x i ∈ Set.Ioo a b then p - knotMult t' 0 ((N + 1 : ℕ) : ℤ) (x i) else 0) =
          (if x i ∈ Set.Ioo a b then p - knotMult t 0 (N : ℤ) (x i) else 0) -
            (if i = i₀ then 1 else 0) := fun i ↦ by
        rw [knotMult_insertKnot_eq N z hk0 (by omega) (x i)]
        by_cases hii₀ : i = i₀
        · subst hii₀
          rw [ite_eq_left hi₀_int, ite_eq_left hi₀_int, ite_eq_left (rfl : x i = z),
            ite_eq_left (rfl : i = i)]
          omega
        · have hne_z : x i ≠ z := fun h ↦ hii₀ (hx_mono.injective h)
          rw [ite_eq_right hii₀, Nat.sub_zero, ite_eq_right hne_z, add_zero]
      have hsum_sub :
          (∑ i : Fin q, if x i ∈ Set.Ioo a b then p - knotMult t 0 (N : ℤ) (x i) else 0) =
            (∑ i : Fin q,
                if x i ∈ Set.Ioo a b then p - knotMult t' 0 ((N + 1 : ℕ) : ℤ) (x i) else 0) +
              ∑ i : Fin q, (if i = i₀ then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hterm i]
        by_cases hii₀ : i = i₀
        · rw [ite_eq_left hii₀]; subst hii₀; rw [ite_eq_left hi₀_int]; omega
        · rw [ite_eq_right hii₀, add_zero, Nat.sub_zero]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ ite_eq_right hi)
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, hdef] at hsum_sub
      omega
    have hcb := clamped_basis_eq_insertKnot_matrix ht z hk0 hkN hk_le hk_lt.le
    set E := Matrix.of fun (j' : Fin (N + 1)) (j : Fin N) ↦
      if j'.val = j.val then boehmWeight t p k z ((1 - (p : ℤ)) + (j'.val : ℤ))
      else if j'.val = j.val + 1 then
        1 - boehmWeight t p k z ((1 - (p : ℤ)) + (j'.val : ℤ))
      else 0
    obtain ⟨hE_bidiag, hB_eq⟩ := hcb
    let B' : Matrix (Fin q) (Fin (N + 1)) ℝ := Matrix.of fun i j' ↦
      if x i = b then (if j'.val = (N + 1) - 1 then 1 else 0)
      else zBasis t' p ((1 - (p : ℤ)) + (j'.val : ℤ)) (x i)
    have hmul_B : B.submatrix id J = B' * E.submatrix id J := by
      ext i r
      rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      simp only [B, B', Matrix.of_apply, Matrix.submatrix_apply, id_eq]
      exact hB_eq (J r) (x i) (hx_mem i)
    have hcb_det : (B.submatrix id J).det =
        ∑ J' : Fin q ↪o Fin (N + 1), (B'.submatrix id J').det * (E.submatrix J' J).det := by
      rw [hmul_B, Matrix.det_mul_eq_sum_orderEmb]
      refine Finset.sum_congr rfl fun J' _ ↦ ?_
      congr 1
    have hminor_nonneg : ∀ J' : Fin q ↪o Fin (N + 1),
        0 ≤ (B'.submatrix id J').det * (E.submatrix J' J).det := fun J' ↦ by
      have hB' := (ih (N + 1) t' ht' hmult' x hx_mem hx_mono hdef' J' J'.strictMono).1
      have hE' := (det_submatrix_of_isLowerBidiagNonneg hE_bidiag J'.strictMono hJ).2
      exact mul_nonneg hB' hE'
    refine ⟨hcb_det ▸ Finset.sum_nonneg fun J' _ ↦ hminor_nonneg J', fun hpos ↦ ?_⟩
    have hB'_nn : ∀ r j', 0 ≤ B' r j' := fun r j' ↦ by
      change 0 ≤ if x r = b then (if j'.val = (N + 1) - 1 then (1 : ℝ) else 0)
        else zBasis t' p ((1 - (p : ℤ)) + (j'.val : ℤ)) (x r)
      split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact zBasis_nonneg ht'.monotone p _ _
    have hex_j' : ∀ r : Fin q, ∃ j' : Fin (N + 1),
        (if r < i₀ then j'.val = (J r).val
         else if i₀ < r then j'.val = (J r).val + 1
         else j'.val = (J r).val ∨ j'.val = (J r).val + 1) ∧
        0 < B' r j' ∧ 0 < E j' (J r) := by
      intro r
      let j₀ : Fin (N + 1) := ⟨(J r).val, by omega⟩
      let j₁ : Fin (N + 1) := ⟨(J r).val + 1, by omega⟩
      have hpos_r : 0 < B r (J r) := hpos r
      by_cases hlt_r : r < i₀
      · have hxr_lt : x r < z := hx_mono hlt_r
        have hxr_lt_b : x r < b := hxr_lt.trans hi₀_int.2
        have hB_eq_z : B r (J r) = zBasis t p ((1 - (p : ℤ)) + ((J r).val : ℤ)) (x r) := by
          dsimp [B]; exact ite_eq_right (ne_of_lt hxr_lt_b)
        rw [hB_eq_z] at hpos_r
        have hmem_r := mem_Ico_of_zBasis_ne_zero ht.monotone (ne_of_gt hpos_r)
        rw [show (1 - (p : ℤ)) + ((J r).val : ℤ) - 1 = ((J r).val : ℤ) - (p : ℤ) by omega,
          show (1 - (p : ℤ)) + ((J r).val : ℤ) + (p : ℤ) = ((J r).val : ℤ) + 1 by omega] at hmem_r
        have hJ_le_kp : ((J r).val : ℤ) - (p : ℤ) ≤ k := by
          by_contra hgt
          have hle' : t (k + 1) ≤ t (((J r).val : ℤ) - (p : ℤ)) := ht.monotone (by omega)
          linarith [hk_lt, hxr_lt, hmem_r.1]
        have hE0_pos : 0 < E j₀ (J r) := by
          have hw : E j₀ (J r) = boehmWeight t p k z ((1 - (p : ℤ)) + ((J r).val : ℤ)) := by
            simp [E, j₀]
          rw [hw, boehmWeight_apply]
          split_ifs with h1 h2
          · exact zero_lt_one
          · have h_num : 0 < z - t (((J r).val : ℤ) - (p : ℤ)) := by
              have hle1 := hmem_r.1
              linarith
            have h_den : 0 < t (((J r).val : ℤ)) - t (((J r).val : ℤ) - (p : ℤ)) := by
              have h2' : t (((J r).val : ℤ)) ≥ t (k + 1) := ht.monotone (by omega)
              linarith [hk_lt]
            rw [boehmRatio_apply, show (1 - (p : ℤ)) + ((J r).val : ℤ) - 1 =
                ((J r).val : ℤ) - (p : ℤ) by omega,
              show (1 - (p : ℤ)) + ((J r).val : ℤ) + (p : ℤ) - 1 = ((J r).val : ℤ) by omega]
            exact div_pos h_num h_den
          · exfalso; omega
        have hB'0_pos : 0 < B' r j₀ := by
          change 0 < if x r = b then (if j₀.val = (N + 1) - 1 then (1 : ℝ) else 0)
            else zBasis t' p ((1 - (p : ℤ)) + (j₀.val : ℤ)) (x r)
          rw [ite_eq_right (ne_of_lt hxr_lt_b)]
          rcases eq_or_lt_of_le (hx_mem r).1 with hxa | hxa_lt
          · have hJ0 : (J r).val = 0 := by
              by_contra hne0
              have hz0 := zBasis_clamped_left_endpoint_eq_zero_of_ne ht (j := (1 - (p : ℤ)) +
                ((J r).val : ℤ)) (by omega)
              rw [← hxa] at hpos_r
              linarith
            have h0_eq : (1 - (p : ℤ)) + (j₀.val : ℤ) = 1 - (p : ℤ) := by
              dsimp [j₀]; rw [hJ0]; simp
            rw [← hxa, h0_eq, zBasis_clamped_left_endpoint ht']
            exact zero_lt_one
          · have hxr_int : x r ∈ Set.Ioo a b := ⟨hxa_lt, hxr_lt_b⟩
            have hsup := mem_Ioo_of_zBasis_pos_of_mult_le ht hmult hxr_int hpos_r
            have htl' : t' ((j₀.val : ℤ) - (p : ℤ)) = t (((J r).val : ℤ) - (p : ℤ)) := by
              dsimp [j₀, t']; exact insertKnot_of_le t z hJ_le_kp
            have htr' : x r < t' ((j₀.val : ℤ) + 1) := by
              change x r < insertKnot t k z (((J r).val : ℤ) + 1)
              rw [insertKnot_apply]
              split_ifs with c1 c2
              · exact hsup.2
              · exact hxr_lt
              · have : t (((J r).val : ℤ) + 1 - 1) ≥ t (k + 1) := ht.monotone (by omega)
                linarith [hk_lt, hxr_lt]
            exact zBasis_pos_of_mem_Ioo_clamped ht' ⟨htl'.symm ▸ hsup.1, htr'⟩
        exact ⟨j₀, by rw [ite_eq_left hlt_r], hB'0_pos, hE0_pos⟩
      · by_cases hgt_r : i₀ < r
        · have hzx_lt : z < x r := hx_mono hgt_r
          have hxr_gt_a : a < x r := hi₀_int.1.trans hzx_lt
          have hJ_ge : k + 1 ≤ ((J r).val : ℤ) + 1 := by
            by_contra hlt
            rcases eq_or_lt_of_le (hx_mem r).2 with hxb | hxb_lt
            · rw [show B r (J r) = if (J r).val = N - 1 then 1 else 0 from by
                dsimp [B]; rw [ite_eq_left hxb]] at hpos_r
              have hJ_last : (J r).val = N - 1 := by
                by_contra hne
                rw [ite_eq_right hne] at hpos_r
                exact (lt_irrefl 0) hpos_r
              omega
            · have hB_eq_z : B r (J r) = zBasis t p ((1 - (p : ℤ)) + ((J r).val : ℤ)) (x r) := by
                dsimp [B]; exact ite_eq_right (ne_of_lt hxb_lt)
              rw [hB_eq_z] at hpos_r
              have hmem_r := mem_Ico_of_zBasis_ne_zero ht.monotone (ne_of_gt hpos_r)
              rw [show (1 - (p : ℤ)) + ((J r).val : ℤ) + (p : ℤ) =
                  ((J r).val : ℤ) + 1 by omega] at hmem_r
              have hle' : t (((J r).val : ℤ) + 1) ≤ t k := ht.monotone (by omega)
              linarith [hk_le, hzx_lt, hmem_r.2]
          have hzt_lt : z < t (((J r).val : ℤ) + 1) := by
            rcases eq_or_lt_of_le (hx_mem r).2 with hxb | hxb_lt
            · rw [show B r (J r) = if (J r).val = N - 1 then 1 else 0 from by
                dsimp [B]; rw [ite_eq_left hxb]] at hpos_r
              have hJ_last : (J r).val = N - 1 := by
                by_contra hne
                rw [ite_eq_right hne] at hpos_r
                exact (lt_irrefl 0) hpos_r
              have htb : t (((J r).val : ℤ) + 1) = b :=
                ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              rw [htb]; exact hi₀_int.2
            · have hB_eq_z : B r (J r) = zBasis t p ((1 - (p : ℤ)) + ((J r).val : ℤ)) (x r) := by
                dsimp [B]; exact ite_eq_right (ne_of_lt hxb_lt)
              rw [hB_eq_z] at hpos_r
              have hmem_r := mem_Ico_of_zBasis_ne_zero ht.monotone (ne_of_gt hpos_r)
              rw [show (1 - (p : ℤ)) + ((J r).val : ℤ) + (p : ℤ) =
                  ((J r).val : ℤ) + 1 by omega] at hmem_r
              exact hzx_lt.trans hmem_r.2
          have hE1_pos : 0 < E j₁ (J r) := by
            have hw : E j₁ (J r) =
                1 - boehmWeight t p k z ((1 - (p : ℤ)) + ((J r).val : ℤ) + 1) := by
              simp only [E, Matrix.of_apply, j₁, show (J r).val + 1 ≠ (J r).val by omega,
                ite_false, ite_true]
              congr 2; omega
            rw [hw, boehmWeight_apply]
            split_ifs with h1 h2
            · exfalso
              linarith [hk_le, hzt_lt]
            · rw [boehmRatio_apply, show (1 - (p : ℤ)) + ((J r).val : ℤ) + 1 - 1 =
                  ((J r).val : ℤ) + 1 - (p : ℤ) by omega,
                show (1 - (p : ℤ)) + ((J r).val : ℤ) + 1 + (p : ℤ) - 1 =
                  ((J r).val : ℤ) + 1 by omega]
              have hden_pos : 0 < t (((J r).val : ℤ) + 1) - t (((J r).val : ℤ) + 1 - (p : ℤ)) := by
                have hle' : t (((J r).val : ℤ) + 1 - (p : ℤ)) ≤ t k := ht.monotone (by omega)
                linarith [hk_le, hzt_lt]
              have hnum_lt : z - t (((J r).val : ℤ) + 1 - (p : ℤ)) <
                  t (((J r).val : ℤ) + 1) - t (((J r).val : ℤ) + 1 - (p : ℤ)) :=
                sub_lt_sub_right hzt_lt _
              exact sub_pos.mpr ((div_lt_one hden_pos).mpr hnum_lt)
            · norm_num
          have hB'1_pos : 0 < B' r j₁ := by
            rcases eq_or_lt_of_le (hx_mem r).2 with hxb | hxb_lt
            · rw [show B r (J r) = if (J r).val = N - 1 then 1 else 0 from by
                dsimp [B]; rw [ite_eq_left hxb]] at hpos_r
              have hJ_last : (J r).val = N - 1 := by
                by_contra hne
                rw [ite_eq_right hne] at hpos_r
                exact (lt_irrefl 0) hpos_r
              change 0 < if x r = b then (if j₁.val = (N + 1) - 1 then (1 : ℝ) else 0)
                else zBasis t' p ((1 - (p : ℤ)) + (j₁.val : ℤ)) (x r)
              rw [ite_eq_left hxb, ite_eq_left (by dsimp [j₁]; omega)]
              exact zero_lt_one
            · have hB_eq_z : B r (J r) = zBasis t p ((1 - (p : ℤ)) + ((J r).val : ℤ)) (x r) := by
                dsimp [B]; exact ite_eq_right (ne_of_lt hxb_lt)
              rw [hB_eq_z] at hpos_r
              have hsup := mem_Ioo_of_zBasis_pos_of_mult_le ht hmult ⟨hxr_gt_a, hxb_lt⟩ hpos_r
              have htl' : t' ((j₁.val : ℤ) - (p : ℤ)) < x r := by
                change insertKnot t k z (((J r).val : ℤ) + 1 - (p : ℤ)) < x r
                rw [insertKnot_apply]
                split_ifs with c1 c2
                · exact ((ht.monotone (by omega)).trans hk_le).trans_lt hzx_lt
                · exact hzx_lt
                · rw [show ((J r).val : ℤ) + 1 - (p : ℤ) - 1 = ((J r).val : ℤ) - (p : ℤ) by omega]
                  exact hsup.1
              have htr' : x r < t' ((j₁.val : ℤ) + 1) := by
                change x r < insertKnot t k z (((J r).val : ℤ) + 1 + 1)
                rw [insertKnot_of_gt_succ t z (by omega),
                  show ((J r).val : ℤ) + 1 + 1 - 1 = ((J r).val : ℤ) + 1 by omega]
                exact hsup.2
              change 0 < if x r = b then (if j₁.val = (N + 1) - 1 then (1 : ℝ) else 0)
                else zBasis t' p ((1 - (p : ℤ)) + (j₁.val : ℤ)) (x r)
              rw [ite_eq_right (ne_of_lt hxb_lt)]
              exact zBasis_pos_of_mem_Ioo_clamped ht' ⟨htl', htr'⟩
          exact ⟨j₁, by rw [ite_eq_right hlt_r, ite_eq_left hgt_r], hB'1_pos, hE1_pos⟩
        · have hri₀ : r = i₀ := le_antisymm (not_lt.mp hgt_r) (not_lt.mp hlt_r)
          subst hri₀
          have hB_eq_r : B r (J r) = ∑ j' : Fin (N + 1), B' r j' * E j' (J r) := by
            simpa [B, B', Matrix.of_apply] using hB_eq (J r) (x r) (hx_mem r)
          rw [hB_eq_r] at hpos_r
          have hj_ne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
          have hsum_two :
              (∑ j' : Fin (N + 1), B' r j' * E j' (J r)) =
                B' r j₀ * E j₀ (J r) + B' r j₁ * E j₁ (J r) := by
            have hzero : ∑ j' ∈ (Finset.univ.erase j₀).erase j₁,
                B' r j' * E j' (J r) = 0 := by
              refine Finset.sum_eq_zero fun j' hj' ↦ ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hj'
              rw [hE_bidiag.2 j' (J r) (fun h ↦ hj'.2.1 (Fin.ext h)) (fun h ↦ hj'.1 (Fin.ext h)),
                mul_zero]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₁⟩),
              hzero, add_zero]
          rw [hsum_two] at hpos_r
          have hsplit : 0 < B' r j₀ * E j₀ (J r) ∨ 0 < B' r j₁ * E j₁ (J r) := by
            by_contra hno
            push Not at hno
            linarith
          have hterm_pos : ∀ j', 0 < B' r j' * E j' (J r) →
              0 < B' r j' ∧ 0 < E j' (J r) := fun j' hmul ↦ by
            rcases lt_or_eq_of_le (hB'_nn r j') with hb | hb
            · rcases lt_or_eq_of_le (hE_bidiag.1 j' (J r)) with he | he
              · exact ⟨hb, he⟩
              · rw [← he, mul_zero] at hmul; exact absurd hmul (lt_irrefl 0)
            · rw [← hb, zero_mul] at hmul; exact absurd hmul (lt_irrefl 0)
          rcases hsplit with h0 | h1
          · obtain ⟨hb, he⟩ := hterm_pos j₀ h0
            exact ⟨j₀, by rw [ite_eq_right hlt_r, ite_eq_right hgt_r]; exact Or.inl rfl, hb, he⟩
          · obtain ⟨hb, he⟩ := hterm_pos j₁ h1
            exact ⟨j₁, by rw [ite_eq_right hlt_r, ite_eq_right hgt_r]; exact Or.inr rfl, hb, he⟩
    choose j' hj'_cond hj'_B hj'_E using hex_j'
    have hj'_mono : StrictMono j' := by
      intro r₁ r₂ hr
      have hJ_lt : (J r₁).val < (J r₂).val := hJ hr
      have hc1 := hj'_cond r₁
      have hc2 := hj'_cond r₂
      refine Fin.lt_def.mpr ?_
      split_ifs at hc1 hc2 <;> omega
    let J' : Fin q ↪o Fin (N + 1) := OrderEmbedding.ofStrictMono j' hj'_mono
    have hJ'_pos : 0 < (B'.submatrix id J').det * (E.submatrix J' J).det := by
      have hB' : 0 < (B'.submatrix id J').det :=
        (ih (N + 1) t' ht' hmult' x hx_mem hx_mono hdef' J' J'.strictMono).2
          (fun r ↦ hj'_B r)
      have hE' : 0 < (E.submatrix J' J).det := by
        rw [(det_submatrix_of_isLowerBidiagNonneg hE_bidiag J'.strictMono hJ).1]
        exact Finset.prod_pos fun r _ ↦ hj'_E r
      exact mul_pos hB' hE'
    rw [hcb_det]
    exact Finset.sum_pos' (fun K _ ↦ hminor_nonneg K) ⟨J', Finset.mem_univ _, hJ'_pos⟩

private lemma knotMult_zKnot_le {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo Ξ.firstKnot Ξ.lastKnot) :
    knotMult (KnotVector.zKnot Ξ) 0 (Ξ.numBasis : ℤ) τ ≤ Ξ.degree := by
  rw [knotMult_apply]
  by_cases hex : ∃ k ∈ Finset.Icc (0 : ℤ) (Ξ.numBasis : ℤ), KnotVector.zKnot Ξ k = τ
  · obtain ⟨k, _, hzk⟩ := hex
    have hlt_b : ∃ b : Fin (Ξ.numIntervals + 1),
        0 < b.val ∧ b.val < Ξ.numIntervals ∧ Ξ.knot b = τ := by
      let idx := (k + (Ξ.degree : ℤ)).toNat
      have hidx_eq : Ξ.expandedKnot idx = τ := by
        rw [KnotVector.zKnot_def] at hzk
        exact hzk
      have hidx_lt : idx < Ξ.totalKnots := by
        by_contra hge
        rw [Ξ.expandedKnot_eq_last_of_ge (not_lt.mp hge), ← KnotVector.lastKnot_def] at hidx_eq
        linarith [hτ.2, hidx_eq]
      let S := Finset.univ.filter fun b : Fin (Ξ.numIntervals + 1) ↦ idx < Ξ.cumMult b
      have hS : S.Nonempty := ⟨Fin.last Ξ.numIntervals, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [KnotVector.cumMult_last] using hidx_lt⟩⟩
      let b := S.min' hS
      have hb_hi : idx < Ξ.cumMult b := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hb_lo : Ξ.prevCumMult b ≤ idx := by
        by_cases hb0 : b.val = 0
        · rw [show b = 0 from Fin.ext hb0, KnotVector.prevCumMult_zero]; exact Nat.zero_le _
        · let e : Fin Ξ.numIntervals := ⟨b.val - 1, by omega⟩
          have he_succ : e.succ = b := by ext; simp [e]; omega
          have he_lt : e.castSucc < b := he_succ ▸ Fin.castSucc_lt_succ
          have hnot : e.castSucc ∉ S := fun hm ↦ not_le_of_gt he_lt (Finset.min'_le S _ hm)
          rw [← he_succ, Ξ.prevCumMult_succ]
          exact Nat.le_of_not_lt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hkb := Ξ.expandedKnot_eq_of_mem_block hb_lo hb_hi
      rw [hidx_eq] at hkb
      have hb0 : 0 < b.val := by
        by_contra h0
        have hb_eq : b = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
        rw [hb_eq, ← KnotVector.firstKnot_def] at hkb
        linarith [hτ.1, hkb]
      have hb_last : b.val < Ξ.numIntervals := by
        by_contra hge
        have hb_eq : b = Fin.last Ξ.numIntervals :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ b.isLt) (not_lt.mp hge))
        rw [hb_eq, ← KnotVector.lastKnot_def] at hkb
        linarith [hτ.2, hkb]
      exact ⟨b, hb0, hb_last, hkb.symm⟩
    obtain ⟨b, hb0, hb_last, hkb⟩ := hlt_b
    have hsub :
        ((Finset.Icc (0 : ℤ) (Ξ.numBasis : ℤ)).filter fun k ↦ KnotVector.zKnot Ξ k = τ) ⊆
          Finset.Icc ((Ξ.prevCumMult b : ℤ) - (Ξ.degree : ℤ))
            ((Ξ.cumMult b : ℤ) - 1 - (Ξ.degree : ℤ)) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hj_nn : 0 ≤ j + (Ξ.degree : ℤ) := by omega
      have hblk := (Ξ.expandedKnot_eq_knot_iff hΞ.isAdmissible
        (Fin.lt_def.mpr (by simpa using hb_last)) (j + (Ξ.degree : ℤ)).toNat).mp
        (hj.2.trans hkb.symm)
      rw [Finset.mem_Icc]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    have hm_le := hΞ.mult_interior_le hb0 hb_last
    have hsum := Ξ.prevCumMult_add_mult b
    omega
  · push Not at hex
    rw [Finset.filter_eq_empty_iff.mpr hex, Finset.card_empty]
    exact Nat.zero_le _

private lemma basisFun_matrix_eq_clamped_submatrix {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {q : ℕ}
    (x : Fin q → ℝ) (J : Fin q → Fin Ξ.numBasis) :
    (Matrix.of fun i r ↦ KnotVector.basisFun Ξ (J r) (x i)) =
      (Matrix.of fun i (j : Fin Ξ.numBasis) ↦
        if x i = Ξ.lastKnot then (if j.val = Ξ.numBasis - 1 then (1 : ℝ) else 0)
        else zBasis (KnotVector.zKnot Ξ) Ξ.degree ((1 - (Ξ.degree : ℤ)) + (j.val : ℤ))
          (x i)).submatrix id J := by
  ext i r
  rw [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
  by_cases hxb : x i = Ξ.lastKnot
  · rw [ite_eq_left hxb, hxb, KnotVector.basisFun_lastKnot hΞ (J r)]
  · rw [ite_eq_right hxb]
    exact KnotVector.basisFun_eq_zBasis_of_ne_last hΞ (J r) hxb

/-- **Generalized total nonnegativity for open knot vector B-spline matrices**: every ordered
`q × q` minor `det (KnotVector.basisFun Ξ (J r) (x i))` with `StrictMono x` in
`Ξ.paramInterval` and `StrictMono J` is nonnegative (`≥ 0`), for any `Ξ.IsOpen` and
`1 ≤ Ξ.degree`. -/
theorem det_submatrix_basisFun_nonneg {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {q : ℕ} {x : Fin q → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x)
    {J : Fin q → Fin Ξ.numBasis} (hJ : StrictMono J) :
    0 ≤ (Matrix.of fun i r ↦ KnotVector.basisFun Ξ (J r) (x i)).det := by
  have hcl := KnotVector.isClampedKnotVector_zKnot hΞ
  let D := ∑ i : Fin q, if x i ∈ Set.Ioo Ξ.firstKnot Ξ.lastKnot then
    Ξ.degree - knotMult (KnotVector.zKnot Ξ) 0 (Ξ.numBasis : ℤ) (x i) else 0
  have haux := clamped_collocation_minor_aux hp D Ξ.numBasis (KnotVector.zKnot Ξ) hcl
    (fun _ hτ ↦ knotMult_zKnot_le hΞ hτ) x
    (fun i ↦ by simpa [KnotVector.paramInterval_def] using hx_mem i) hx_mono rfl J hJ
  rw [basisFun_matrix_eq_clamped_submatrix hΞ x J]
  exact haux.1

/-- Strict positivity of an ordered `q × q` minor `det (KnotVector.basisFun Ξ (J r) (x i))` when
`∀ r, 0 < KnotVector.basisFun Ξ (J r) (x r)`. -/
theorem det_submatrix_basisFun_pos_of_diag_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {q : ℕ} {x : Fin q → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x)
    {J : Fin q → Fin Ξ.numBasis} (hJ : StrictMono J)
    (hdiag : ∀ r : Fin q, 0 < KnotVector.basisFun Ξ (J r) (x r)) :
    0 < (Matrix.of fun i r ↦ KnotVector.basisFun Ξ (J r) (x i)).det := by
  have hcl := KnotVector.isClampedKnotVector_zKnot hΞ
  let D := ∑ i : Fin q, if x i ∈ Set.Ioo Ξ.firstKnot Ξ.lastKnot then
    Ξ.degree - knotMult (KnotVector.zKnot Ξ) 0 (Ξ.numBasis : ℤ) (x i) else 0
  have haux := clamped_collocation_minor_aux hp D Ξ.numBasis (KnotVector.zKnot Ξ) hcl
    (fun _ hτ ↦ knotMult_zKnot_le hΞ hτ) x
    (fun i ↦ by simpa [KnotVector.paramInterval_def] using hx_mem i) hx_mono rfl J hJ
  rw [basisFun_matrix_eq_clamped_submatrix hΞ x J]
  refine haux.2 fun r ↦ ?_
  have hr := hdiag r
  by_cases hxb : x r = Ξ.lastKnot
  · change 0 < if x r = Ξ.lastKnot then (if (J r).val = Ξ.numBasis - 1 then (1 : ℝ) else 0)
      else zBasis (KnotVector.zKnot Ξ) Ξ.degree ((1 - (Ξ.degree : ℤ)) + ((J r).val : ℤ)) (x r)
    rw [ite_eq_left hxb]
    simpa [hxb, KnotVector.basisFun_lastKnot hΞ (J r)] using hr
  · change 0 < if x r = Ξ.lastKnot then (if (J r).val = Ξ.numBasis - 1 then (1 : ℝ) else 0)
      else zBasis (KnotVector.zKnot Ξ) Ξ.degree ((1 - (Ξ.degree : ℤ)) + ((J r).val : ℤ)) (x r)
    rw [ite_eq_right hxb, ← KnotVector.basisFun_eq_zBasis_of_ne_last hΞ (J r) hxb]
    exact hr

end PaperLib.BSpline
