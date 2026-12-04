module

public import PaperLib.NumberTheory.SiegelShidlovsky.Defs
public import PaperLib.NumberTheory.SiegelShidlovsky.DiffEq
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import PaperLib.NumberTheory.SiegelShidlovsky.DiffChain
import PaperLib.NumberTheory.SiegelShidlovsky.EFunctionFamily
import PaperLib.NumberTheory.SiegelShidlovsky.PadeBounds
import PaperLib.NumberTheory.SiegelShidlovsky.PadeForms
import PaperLib.NumberTheory.SiegelShidlovsky.ShidlovskyLemma
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.NumberTheory.Height.House

/-!
# Proof of the Siegel–Shidlovsky Theorem

This module completes the proof of the Siegel–Shidlovsky theorem
(`SiegelShidlovsky.algebraicIndependent_eval_main`), combining:

1. Common number field descent and monomial prolongation to a homogeneous degree-$\le N$
   $E$-function system (`PaperLib.NumberTheory.SiegelShidlovsky.EFunctionFamily`),
2. Padé approximating linear forms via Siegel's lemma
   (`PaperLib.NumberTheory.SiegelShidlovsky.PadeForms`),
3. Shidlovsky's multiplicity lemma and full-rank numerical row extraction at $\alpha$
   (`PaperLib.NumberTheory.SiegelShidlovsky.ShidlovskyLemma`),
4. Integrality, house, and analytic smallness bounds along `diffChain`
   (`PaperLib.NumberTheory.SiegelShidlovsky.PadeBounds`), and
5. Liouville's inequality (`NumberField.one_le_norm_mul_house_pow`) applied to the nonzero
   algebraic integer determinant $\det W$ obtained by extending the polynomial-relation rows
   with full-rank Padé evaluation rows.

## Main declaration

* `SiegelShidlovsky.algebraicIndependent_eval_main`: core proof of algebraic independence of
  $(f_i(\alpha))_{i \in \iota}$ over $\mathbb{Q}$ for any finite family of functionally
  algebraically independent Siegel $E$-functions solving a cleared linear differential system
  $(T, A, b)$ at a nonsingular nonzero algebraic point $\alpha$.
-/

namespace SiegelShidlovsky

open NumberField

/-! ### Algebraic Integer Clearing and Determinant / Adjugate House Bounds -/

/-- Any finite subset of a number field admits a positive natural number clearing denominators
into algebraic integers over $\mathbb{Z}$. -/
private lemma exists_nat_pos_mul_isIntegral {K : Type*} [Field K] [NumberField K]
    (S : Finset K) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, IsIntegral ℤ ((d : K) * x) := by
  have hAlgZ : Algebra.IsAlgebraic ℤ K := ⟨fun x ↦ by
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℚ) x
    let Dp : ℕ := ∏ k ∈ p.support, (p.coeff k).den
    have hDp_ne : (Dp : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (p.coeff k).den_ne_zero)
    let qZ : Polynomial ℤ := ∑ k ∈ p.support,
      Polynomial.monomial k ((p.coeff k).num * ((Dp / (p.coeff k).den : ℕ) : ℤ))
    have hqZ_map : qZ.map (algebraMap ℤ ℚ) = Polynomial.C (Dp : ℚ) * p := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      simp only [qZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, map_sum]
      by_cases hk : k ∈ p.support
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
          have hdvd : (p.coeff k).den ∣ Dp := Finset.dvd_prod_of_mem _ hk
          have hmul :
              ((Dp / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (Dp : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have hrat : (p.coeff k) * ((p.coeff k).den : ℚ) = ((p.coeff k).num : ℚ) :=
            Rat.mul_den_eq_num (p.coeff k)
          calc ((p.coeff k).num : ℚ) * ((Dp / (p.coeff k).den : ℕ) : ℚ)
            _ = ((p.coeff k) * ((p.coeff k).den : ℚ)) *
                  ((Dp / (p.coeff k).den : ℕ) : ℚ) := by rw [hrat]
            _ = (p.coeff k) *
                  (((Dp / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) := by ring
            _ = (Dp : ℚ) * p.coeff k := by rw [hmul, mul_comm]
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd hk h
      · have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]
    refine ⟨qZ, ?_, ?_⟩
    · intro h0
      have : Polynomial.C (Dp : ℚ) * p = 0 := by rw [← hqZ_map, h0, Polynomial.map_zero]
      have hC0 : Polynomial.C (Dp : ℚ) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (by exact_mod_cast hDp_ne)
      exact hp_monic.ne_zero ((mul_eq_zero.mp this).resolve_left hC0)
    · rw [← Polynomial.aeval_map_algebraMap ℚ, hqZ_map, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_def, hp_eval, mul_zero]⟩
  obtain ⟨dZ, hdZ_ne, hdZ_int⟩ :=
    @Algebra.IsAlgebraic.exists_integral_multiples ℤ K _ _ _ _ hAlgZ S
  let D : ℕ := dZ.natAbs
  have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr hdZ_ne
  refine ⟨D, hD_pos, fun x hx ↦ ?_⟩
  have h1 := hdZ_int x hx
  rw [zsmul_eq_mul] at h1
  rcases Int.natAbs_eq dZ with heq | heq
  · have hcast : (D : K) = (dZ : K) := by
      dsimp only [D]
      have h : (dZ : K) = ((dZ.natAbs : ℕ) : K) := by
        conv_lhs => rw [heq]
        exact Int.cast_natCast _
      exact h.symm
    rwa [hcast]
  · have hcast : (D : K) = -(dZ : K) := by
      dsimp only [D]
      have h : (dZ : K) = -((dZ.natAbs : ℕ) : K) := by
        conv_lhs => rw [heq]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [h, neg_neg]
    rw [hcast, neg_mul]
    exact h1.neg

/-- Submultiplicativity of `NumberField.house` over finite products. -/
private lemma house_prod_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (s : Finset ι) (f : ι → K) :
    NumberField.house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, NumberField.house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : NumberField.house (1 : K) = 1 := by
      simpa using NumberField.house_intCast (K := K) 1
    simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (NumberField.house_nonneg _))

/-- House bound for the determinant of a matrix with uniform row-wise house bounds. -/
private lemma house_det_le_of_row_bounds {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (W : Matrix (Fin m) (Fin m) K) (B : Fin m → ℝ)
    (hW : ∀ i j, NumberField.house (W i j) ≤ B i) :
    NumberField.house W.det ≤ (m.factorial : ℝ) * ∏ i : Fin m, B i := by
  rw [Matrix.det_apply]
  refine (NumberField.house_sum_le_sum_house _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin m),
          NumberField.house (Equiv.Perm.sign σ • ∏ j : Fin m, W (σ j) j)
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ i : Fin m, B i := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : NumberField.house (Equiv.Perm.sign σ • ∏ j : Fin m, W (σ j) j) ≤
            NumberField.house (∏ j : Fin m, W (σ j) j) := by
          rw [Units.smul_def, zsmul_eq_mul]
          refine (NumberField.house_mul_le _ _).trans ?_
          rw [NumberField.house_intCast]
          have h1 : (|(Equiv.Perm.sign σ : ℤ)| : ℤ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [h1, Int.cast_one, one_mul]
        refine hsign.trans ((house_prod_le _ _).trans ?_)
        calc ∏ j : Fin m, NumberField.house (W (σ j) j)
          _ ≤ ∏ j : Fin m, B (σ j) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _)
                (fun j _ ↦ hW (σ j) j)
          _ = ∏ i : Fin m, B i := Equiv.prod_comp σ B
    _ = (m.factorial : ℝ) * ∏ i : Fin m, B i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- House bound for entries of the adjugate matrix `W.adjugate j₀ i` given row-wise house bounds
on `W`, obtained via `Matrix.adjugate_apply`. -/
private lemma house_adjugate_le_of_row_bounds {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (W : Matrix (Fin m) (Fin m) K) (B : Fin m → ℝ)
    (hW : ∀ i j, NumberField.house (W i j) ≤ B i) (j₀ i : Fin m) :
    NumberField.house (W.adjugate j₀ i) ≤
      (m.factorial : ℝ) * ∏ k ∈ Finset.univ.erase i, B k := by
  classical
  rw [Matrix.adjugate_apply]
  let B' : Fin m → ℝ := fun k ↦ if k = i then 1 else B k
  have hW' : ∀ k j, NumberField.house ((W.updateRow i (Pi.single j₀ 1)) k j) ≤ B' k := by
    intro k j
    dsimp only [B']
    by_cases hk : k = i
    · subst hk
      simp only [Matrix.updateRow_self, ↓reduceIte, Pi.single_apply]
      split_ifs
      · have h1 : NumberField.house (1 : K) = 1 := by
          simpa using NumberField.house_intCast (K := K) 1
        rw [h1]
      · have h0 : NumberField.house (0 : K) = 0 := by
          simpa using NumberField.house_intCast (K := K) 0
        rw [h0]
        exact zero_le_one
    · rw [Matrix.updateRow_ne hk]
      simp only [hk, ↓reduceIte]
      exact hW k j
  refine (house_det_le_of_row_bounds _ B' hW').trans_eq ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ B' (Finset.mem_univ i)]
  have hBi : B' i = 1 := by simp [B']
  rw [hBi, one_mul]
  refine Finset.prod_congr rfl fun k hk ↦ by
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [B', hne]

/-- Integrality of the determinant of a matrix with algebraic integer entries. -/
private lemma isIntegral_det {K : Type*} [CommRing K] {m : ℕ}
    (W : Matrix (Fin m) (Fin m) K) (hW : ∀ i j, IsIntegral ℤ (W i j)) :
    IsIntegral ℤ W.det := by
  rw [Matrix.det_apply]
  refine IsIntegral.sum (fun σ : Equiv.Perm (Fin m) ↦
    Equiv.Perm.sign σ • ∏ j : Fin m, W (σ j) j) fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact IsIntegral.mul (isIntegral_intCast _)
    (IsIntegral.prod (fun j : Fin m ↦ W (σ j) j) fun j _ ↦ hW (σ j) j)

/-! ### Full-Rank Row Extension Lemma -/

/-- Extending a linearly independent family of `k` rows in `K^m` to an `m × m` matrix with
nonzero determinant by selecting `m - k` rows from a nonsingular `m × m` matrix `Q`. -/
private lemma exists_linearIndependent_extend_rows {K : Type*} [Field K] {m : ℕ}
    (Q : Matrix (Fin m) (Fin m) K) (hQ : Q.det ≠ 0) :
    ∀ (t k : ℕ) (hk : k + t = m) (u : Fin k → Fin m → K),
      LinearIndependent K u →
      ∃ idx : Fin t → Fin m,
        LinearIndependent K (fun i : Fin m ↦
          if h : i.1 < k then u ⟨i.1, h⟩ else Q (idx ⟨i.1 - k, by omega⟩)) := by
  intro t
  induction t with
  | zero =>
    intro k hk u hu
    refine ⟨Fin.elim0, ?_⟩
    have hfun : (fun i : Fin m ↦
        if h : i.1 < k then u ⟨i.1, h⟩ else Q (Fin.elim0 ⟨i.1 - k, by omega⟩)) =
        u ∘ Fin.cast (by omega : m = k) := by
      funext i
      have hi : i.1 < k := by omega
      simp only [hi, ↓reduceDIte, Function.comp_apply]
      rfl
    rw [hfun]
    exact hu.comp (Fin.cast (by omega : m = k)) (Fin.cast_injective _)
  | succ t ih =>
    intro k hk u hu
    have hQ_li : LinearIndependent K Q.row :=
      Matrix.linearIndependent_row_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ))
    have hQ_span : Submodule.span K (Set.range Q.row) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hQ_li, Fintype.card_fin, Module.finrank_fin_fun]
    have hu_span_ne : Submodule.span K (Set.range u) ≠ ⊤ := by
      intro htop
      have hcard := finrank_span_eq_card hu
      rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hcard
      omega
    have hex : ∃ a : Fin m, Q a ∉ Submodule.span K (Set.range u) := by
      by_contra hall
      push Not at hall
      have hle : Submodule.span K (Set.range Q.row) ≤ Submodule.span K (Set.range u) := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact hall a
      rw [hQ_span] at hle
      exact hu_span_ne (top_unique hle)
    obtain ⟨a, ha_not⟩ := hex
    let u' : Fin (k + 1) → Fin m → K := fun j ↦
      if h : j.1 < k then u ⟨j.1, h⟩ else Q a
    have hu'_li : LinearIndependent K u' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsplit : ∑ j : Fin (k + 1), c j • u' j =
          (∑ j : Fin k, c ⟨j.1, by omega⟩ • u j) + c ⟨k, by omega⟩ • Q a := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [u', Fin.val_castSucc, j.2, ↓reduceDIte]
          rfl
        · simp only [u', Fin.val_last, lt_irrefl, ↓reduceDIte]
          rfl
      rw [hsplit] at hc
      have hck : c ⟨k, by omega⟩ = 0 := by
        by_contra hne
        have hQa_eq : Q a =
            (-(c ⟨k, by omega⟩)⁻¹) • ∑ j : Fin k, c ⟨j.1, by omega⟩ • u j := by
          have h1 : c ⟨k, by omega⟩ • Q a = -(∑ j : Fin k, c ⟨j.1, by omega⟩ • u j) :=
            eq_neg_of_add_eq_zero_right hc
          calc Q a = (c ⟨k, by omega⟩)⁻¹ • (c ⟨k, by omega⟩ • Q a) := by
                rw [inv_smul_smul₀ hne]
            _ = (c ⟨k, by omega⟩)⁻¹ • -(∑ j : Fin k, c ⟨j.1, by omega⟩ • u j) := by
                rw [h1]
            _ = (-(c ⟨k, by omega⟩)⁻¹) • ∑ j : Fin k, c ⟨j.1, by omega⟩ • u j := by
                rw [smul_neg, neg_smul]
        apply ha_not
        rw [hQa_eq]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hck, zero_smul, add_zero] at hc
      have hrest :=
        (Fintype.linearIndependent_iff.mp hu) (fun j : Fin k ↦ c ⟨j.1, by omega⟩) hc
      intro j
      by_cases hj : j.1 < k
      · exact hrest ⟨j.1, hj⟩
      · have hj_lt := j.2
        have hj_eq : j = ⟨k, by omega⟩ := Fin.ext (show j.1 = k by omega)
        rw [hj_eq]
        exact hck
    obtain ⟨idx', hidx'⟩ := ih (k + 1) (by omega) u' hu'_li
    let idx : Fin (t + 1) → Fin m := fun j ↦
      if h : j.1 = 0 then a else idx' ⟨j.1 - 1, by omega⟩
    refine ⟨idx, ?_⟩
    have hfun :
        (fun i : Fin m ↦
          if h : i.1 < k then u ⟨i.1, h⟩ else Q (idx ⟨i.1 - k, by omega⟩)) =
        (fun i : Fin m ↦
          if h : i.1 < k + 1 then u' ⟨i.1, h⟩ else Q (idx' ⟨i.1 - (k + 1), by omega⟩)) := by
      funext i
      by_cases h1 : i.1 < k
      · have h2 : i.1 < k + 1 := by omega
        simp [h1, h2, u']
      · by_cases h2 : i.1 < k + 1
        · have heq : i.1 - k = 0 := by omega
          simp [h1, h2, u', idx, heq]
        · have hne : i.1 - k ≠ 0 := by omega
          have hsub : i.1 - k - 1 = i.1 - (k + 1) := by omega
          simp [h1, h2, idx, hne, hsub]
    rw [hfun]
    exact hidx'

/-- Extending `m - s` linearly independent rows `w` by `s` rows of a nonsingular matrix `Q`
to form a nonsingular `m × m` matrix `W`. -/
private lemma exists_det_ne_zero_extend_rows {K : Type*} [Field K] {m s : ℕ} (hs : s ≤ m)
    (w : Fin (m - s) → Fin m → K) (hw : LinearIndependent K w)
    (Q : Matrix (Fin m) (Fin m) K) (hQ : Q.det ≠ 0) :
    ∃ idx : Fin s → Fin m,
      (Matrix.of fun i j : Fin m ↦
        if h : i.1 < m - s then w ⟨i.1, h⟩ j
        else Q (idx ⟨i.1 - (m - s), by omega⟩) j).det ≠ 0 := by
  obtain ⟨idx, hli⟩ := exists_linearIndependent_extend_rows Q hQ s (m - s) (by omega) w hw
  refine ⟨idx, ?_⟩
  let W : Matrix (Fin m) (Fin m) K := Matrix.of fun i j : Fin m ↦
    if h : i.1 < m - s then w ⟨i.1, h⟩ j else Q (idx ⟨i.1 - (m - s), by omega⟩) j
  have hW_row : W.row = fun i : Fin m ↦
      if h : i.1 < m - s then w ⟨i.1, h⟩ else Q (idx ⟨i.1 - (m - s), by omega⟩) := by
    funext i j
    change W i j = _
    dsimp only [W, Matrix.of_apply]
    split_ifs <;> rfl
  have hW_li : LinearIndependent K W.row := hW_row ▸ hli
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det W).mp (Matrix.linearIndependent_row_iff_isUnit.mp hW_li))

/-! ### Liouville Determinant Contradiction and Core Rank Contradiction -/

/-- Final Liouville contradiction on the nonsingular algebraic integer matrix `W` obtained by
combining `m - s` fixed integral relation rows `w` with `s` Padé evaluation rows from `Q_mat`. -/
private lemma liouville_matrix_contradiction {m s n : ℕ} (hm : 1 ≤ m) (hs_pos : 0 < s)
    (hs_le : s ≤ m) (hn2 : 2 ≤ n)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (hm_ge : 2 * Module.finrank ℚ K * s + 4 ≤ m)
    {M : Fin m → ℂ} (hM0 : M ⟨0, hm⟩ = 1)
    (w : Fin (m - s) → Fin m → K) (hw_int : ∀ i j, IsIntegral ℤ (w i j))
    (hw_rel : ∀ i : Fin (m - s), ∑ j : Fin m, (w i j : ℂ) * M j = 0)
    {C_fix : ℝ} (hCfix_one : 1 ≤ C_fix) (hw_house : ∀ i j, NumberField.house (w i j) ≤ C_fix)
    (Q_mat : Matrix (Fin m) (Fin m) K) (idx : Fin s → Fin m)
    {C_H C_A : ℝ} (hCH_one : 1 ≤ C_H) (hCA_one : 1 ≤ C_A)
    {d_α C_D : ℕ} (hdα_pos : 1 ≤ d_α)
    (hQ_int : ∀ a j, IsIntegral ℤ (Q_mat a j))
    (hQ_house : ∀ a j, NumberField.house (Q_mat a j) ≤
      C_H ^ (n + 1) * ((n + 1 : ℝ) ^ ((3 / 2 + 2 * (1 / (8 * (m : ℝ)))) * (n : ℝ))))
    (hQ_norm : ∀ a, ‖∑ j : Fin m, algebraMap K ℂ (Q_mat a j) * M j‖ ≤
      ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) *
        ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * (1 / (8 * (m : ℝ)))) * (n : ℝ))))
    (hW_det_ne :
      (Matrix.of fun i j : Fin m ↦
        if h : i.1 < m - s then w ⟨i.1, h⟩ j
        else Q_mat (idx ⟨i.1 - (m - s), by omega⟩) j).det ≠ 0)
    (hnceil : Nat.ceil
      (((m : ℝ) * ((m.factorial : ℝ) ^ Module.finrank ℚ K) *
          (C_fix ^ ((m - s) * Module.finrank ℚ K)) * ((d_α : ℝ) ^ C_D) * C_A *
          (C_H ^ (Module.finrank ℚ K * s - 1))) ^ 2) ≤ n) :
    False := by
  let h : ℕ := Module.finrank ℚ K
  have hh_pos : 1 ≤ h := Module.finrank_pos
  let δ : ℝ := 1 / (8 * (m : ℝ))
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by positivity
  let C_final : ℝ :=
    (m : ℝ) * ((m.factorial : ℝ) ^ h) * (C_fix ^ ((m - s) * h)) *
      ((d_α : ℝ) ^ C_D) * C_A * (C_H ^ (h * s - 1))
  have hCfinal_one : 1 ≤ C_final := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have h2 : (1 : ℝ) ≤ (m.factorial : ℝ) ^ h :=
      one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos m))
    have h3 : 1 ≤ C_fix ^ ((m - s) * h) := one_le_pow₀ hCfix_one
    have h4 : (1 : ℝ) ≤ (d_α : ℝ) ^ C_D := one_le_pow₀ (Nat.one_le_cast.mpr hdα_pos)
    have h5 : 1 ≤ C_H ^ (h * s - 1) := one_le_pow₀ hCH_one
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) hCA_one) h5
  let W : Matrix (Fin m) (Fin m) K := Matrix.of fun i j : Fin m ↦
    if h : i.1 < m - s then w ⟨i.1, h⟩ j else Q_mat (idx ⟨i.1 - (m - s), by omega⟩) j
  let H_Q : ℝ := C_H ^ (n + 1) * ((n + 1 : ℝ) ^ ((3 / 2 + 2 * δ) * (n : ℝ)))
  have hHQ_one : 1 ≤ H_Q := by
    have h1 : 1 ≤ C_H ^ (n + 1) := one_le_pow₀ hCH_one
    have h2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ ((3 / 2 + 2 * δ) * (n : ℝ)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hHQ_pos : 0 < H_Q := lt_of_lt_of_le zero_lt_one hHQ_one
  have hW_int : IsIntegral ℤ W.det := by
    refine isIntegral_det W fun i j ↦ ?_
    dsimp only [W, Matrix.of_apply]
    split_ifs
    · exact hw_int _ j
    · exact hQ_int _ j
  let B_row : Fin m → ℝ := fun i ↦ if i.1 < m - s then C_fix else H_Q
  have hW_house : ∀ i j, NumberField.house (W i j) ≤ B_row i := fun i j ↦ by
    dsimp only [W, B_row, Matrix.of_apply]
    split_ifs
    · exact hw_house _ j
    · exact hQ_house _ j
  have hprod_Brow : ∏ i : Fin m, B_row i = C_fix ^ (m - s) * H_Q ^ s := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
      (fun i : Fin m ↦ i.1 < m - s) B_row
    rw [← hsplit]
    have hcard_lt : (Finset.univ.filter fun i : Fin m ↦ i.1 < m - s).card = m - s := by
      have heq : (Finset.univ.filter fun i : Fin m ↦ i.1 < m - s) =
          Finset.univ.image (fun j : Fin (m - s) ↦ (⟨j.1, by omega⟩ : Fin m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨j, rfl⟩
        exact j.2
      rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)),
        Finset.card_univ, Fintype.card_fin]
    have hcard_ge : (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < m - s).card = s := by
      have heq : (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < m - s) =
          Finset.univ.image (fun j : Fin s ↦ (⟨m - s + j.1, by omega⟩ : Fin m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hi ↦ ⟨⟨i.1 - (m - s), by omega⟩, Fin.ext (by dsimp only; omega)⟩, ?_⟩
        rintro ⟨j, rfl⟩
        dsimp only
        omega
      rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
          have h := Fin.mk.inj hab; omega)), Finset.card_univ, Fintype.card_fin]
    have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m - s), B_row i =
        C_fix ^ (m - s) := by
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m - s), B_row i
        _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m - s), C_fix :=
            Finset.prod_congr rfl fun i hi ↦ by simp [B_row, (Finset.mem_filter.mp hi).2]
        _ = C_fix ^ (m - s) := by rw [Finset.prod_const, hcard_lt]
    have hp2 :
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < m - s), B_row i = H_Q ^ s := by
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < m - s), B_row i
        _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < m - s), H_Q :=
            Finset.prod_congr rfl fun i hi ↦ by simp [B_row, (Finset.mem_filter.mp hi).2]
        _ = H_Q ^ s := by rw [Finset.prod_const, hcard_ge]
    rw [hp1, hp2]
  have hdet_house :
      NumberField.house W.det ≤ (m.factorial : ℝ) * C_fix ^ (m - s) * H_Q ^ s := by
    have h1 := house_det_le_of_row_bounds W B_row hW_house
    rw [hprod_Brow] at h1
    linarith
  have hadj_house : ∀ i : Fin m, ¬ i.1 < m - s →
      NumberField.house (W.adjugate ⟨0, hm⟩ i) ≤
        (m.factorial : ℝ) * C_fix ^ (m - s) * H_Q ^ (s - 1) := by
    intro i hi
    have h1 := house_adjugate_le_of_row_bounds W B_row hW_house ⟨0, hm⟩ i
    have hprod_erase :
        ∏ k ∈ Finset.univ.erase i, B_row k = C_fix ^ (m - s) * H_Q ^ (s - 1) := by
      have hmul := Finset.mul_prod_erase Finset.univ B_row (Finset.mem_univ i)
      rw [hprod_Brow] at hmul
      have hBi : B_row i = H_Q := by simp [B_row, hi]
      rw [hBi] at hmul
      have hpow : H_Q ^ s = H_Q * H_Q ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega]
        rw [pow_succ']
      rw [hpow] at hmul
      exact mul_left_cancel₀ hHQ_pos.ne' (by linarith)
    rw [hprod_erase] at h1
    linarith
  have hdet_C_eq : algebraMap K ℂ W.det =
      ∑ i : Fin m, algebraMap K ℂ (W.adjugate ⟨0, hm⟩ i) *
        (∑ j : Fin m, algebraMap K ℂ (W i j) * M j) := by
    let WC : Matrix (Fin m) (Fin m) ℂ := W.map (algebraMap K ℂ)
    have h1 := congr_fun (congrArg (fun M' : Matrix (Fin m) (Fin m) ℂ ↦
      M'.mulVec M) (Matrix.adjugate_mul WC)) ⟨0, hm⟩
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hM0, mul_one,
      ← Matrix.mulVec_mulVec] at h1
    have hdet_map : WC.det = algebraMap K ℂ W.det := (RingHom.map_det (algebraMap K ℂ) W).symm
    have hadj_map : WC.adjugate = W.adjugate.map (algebraMap K ℂ) :=
      (RingHom.map_adjugate (algebraMap K ℂ) W).symm
    rw [hdet_map, hadj_map] at h1
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, WC]
  have hdet_norm : ‖algebraMap K ℂ W.det‖ ≤
      (m : ℝ) * ((m.factorial : ℝ) * C_fix ^ (m - s) * H_Q ^ (s - 1)) *
        ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) *
        ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))) := by
    rw [hdet_C_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin m, ‖algebraMap K ℂ (W.adjugate ⟨0, hm⟩ i) *
            (∑ j : Fin m, algebraMap K ℂ (W i j) * M j)‖
      _ ≤ ∑ _i : Fin m, ((m.factorial : ℝ) * C_fix ^ (m - s) * H_Q ^ (s - 1)) *
            (((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) *
              ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ)))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i.1 < m - s
          · have hrow0 : ∑ j : Fin m, algebraMap K ℂ (W i j) * M j = 0 := by
              have hsum : ∑ j : Fin m, algebraMap K ℂ (W i j) * M j =
                  ∑ j : Fin m, (w ⟨i.1, hi⟩ j : ℂ) * M j :=
                Finset.sum_congr rfl fun j _ ↦ by simp [W, hi]
              rw [hsum]
              exact hw_rel ⟨i.1, hi⟩
            rw [hrow0, mul_zero, norm_zero]
            positivity
          · rw [norm_mul]
            have hadj_norm : ‖algebraMap K ℂ (W.adjugate ⟨0, hm⟩ i)‖ ≤
                (m.factorial : ℝ) * C_fix ^ (m - s) * H_Q ^ (s - 1) :=
              (NumberField.norm_embedding_le_house _ (algebraMap K ℂ)).trans (hadj_house i hi)
            let a : Fin m := idx ⟨i.1 - (m - s), by omega⟩
            have hrow_eq : ∑ j : Fin m, algebraMap K ℂ (W i j) * M j =
                ∑ j : Fin m, algebraMap K ℂ (Q_mat a j) * M j :=
              Finset.sum_congr rfl fun j _ ↦ by
                dsimp only [W, Matrix.of_apply, a]
                simp only [hi, ↓reduceDIte]
            rw [hrow_eq]
            exact mul_le_mul hadj_norm (hQ_norm a) (norm_nonneg _) (by positivity)
      _ = (m : ℝ) * ((m.factorial : ℝ) * C_fix ^ (m - s) * H_Q ^ (s - 1)) *
            ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) *
            ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hliouv : (1 : ℝ) ≤ ‖algebraMap K ℂ W.det‖ * NumberField.house W.det ^ (h - 1) :=
    NumberField.one_le_norm_mul_house_pow hW_int hW_det_ne (algebraMap K ℂ)
  have hdet_house_pow :
      NumberField.house W.det ^ (h - 1) ≤
        ((m.factorial : ℝ) ^ (h - 1)) * (C_fix ^ ((m - s) * (h - 1))) *
          (H_Q ^ (s * (h - 1))) := by
    calc NumberField.house W.det ^ (h - 1)
      _ ≤ ((m.factorial : ℝ) * C_fix ^ (m - s) * H_Q ^ s) ^ (h - 1) :=
          pow_le_pow_left₀ (NumberField.house_nonneg _) hdet_house (h - 1)
      _ = ((m.factorial : ℝ) ^ (h - 1)) * (C_fix ^ ((m - s) * (h - 1))) *
            (H_Q ^ (s * (h - 1))) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hHQ_combine : H_Q ^ (s - 1) * H_Q ^ (s * (h - 1)) = H_Q ^ (h * s - 1) := by
    rw [← pow_add]
    congr 1
    have hmul : s * (h - 1) + s = h * s := by
      have : s * (h - 1) + s = s * (h - 1 + 1) := by ring
      rw [this, Nat.sub_add_cancel hh_pos, mul_comm]
    omega
  have hfac_combine :
      (m.factorial : ℝ) * (m.factorial : ℝ) ^ (h - 1) = (m.factorial : ℝ) ^ h := by
    rw [← pow_succ', Nat.sub_add_cancel hh_pos]
  have hCfix_combine :
      C_fix ^ (m - s) * C_fix ^ ((m - s) * (h - 1)) = C_fix ^ ((m - s) * h) := by
    rw [← pow_add]
    congr 1
    have : (m - s) + (m - s) * (h - 1) = (m - s) * (1 + (h - 1)) := by ring
    rw [this, show 1 + (h - 1) = h by omega]
  have hHQ_expand :
      H_Q ^ (h * s - 1) =
        (C_H ^ (h * s - 1)) ^ (n + 1) *
          ((n + 1 : ℝ) ^ (((h * s - 1 : ℕ) : ℝ) * ((3 / 2 + 2 * δ) * (n : ℝ)))) := by
    dsimp only [H_Q]
    rw [mul_pow, ← pow_mul, mul_comm (n + 1) (h * s - 1), pow_mul,
      ← Real.rpow_natCast ((n + 1 : ℝ) ^ _) (h * s - 1),
      ← Real.rpow_mul (by positivity), mul_comm ((3 / 2 + 2 * δ) * (n : ℝ))]
  have hexp_le_neg :
      ((h * s - 1 : ℕ) : ℝ) * ((3 / 2 + 2 * δ) * (n : ℝ)) +
        (2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ) ≤ -(n : ℝ) := by
    have hhs_pos : 1 ≤ h * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hhs_cast : ((h * s - 1 : ℕ) : ℝ) = (h : ℝ) * (s : ℝ) - 1 := by
      rw [Nat.cast_sub hhs_pos, Nat.cast_mul, Nat.cast_one]
    have h2hs_le : 2 * (h : ℝ) * (s : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hδm : (m : ℝ) * δ = 1 / 8 := by
      dsimp only [δ]
      field_simp [hm_pos_r.ne']
    have hδhs : (2 * (h : ℝ) * (s : ℝ) + (m : ℝ)) * δ ≤ 1 / 4 := by
      calc (2 * (h : ℝ) * (s : ℝ) + (m : ℝ)) * δ
        _ ≤ (2 * (m : ℝ)) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
        _ = 2 * ((m : ℝ) * δ) := by ring
        _ = 1 / 4 := by rw [hδm]; norm_num
    have hcoeff : ((h * s - 1 : ℕ) : ℝ) * (3 / 2 + 2 * δ) +
        (2 - (m : ℝ) + ((m : ℝ) + 2) * δ) ≤ -1 := by
      rw [hhs_cast]
      have hid : ((h : ℝ) * (s : ℝ) - 1) * (3 / 2 + 2 * δ) +
            (2 - (m : ℝ) + ((m : ℝ) + 2) * δ) =
          (3 / 2) * ((h : ℝ) * (s : ℝ)) + 1 / 2 - (m : ℝ) +
            (2 * (h : ℝ) * (s : ℝ) + (m : ℝ)) * δ := by ring
      rw [hid]
      linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc ((h * s - 1 : ℕ) : ℝ) * ((3 / 2 + 2 * δ) * (n : ℝ)) +
          (2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ)
      _ = (((h * s - 1 : ℕ) : ℝ) * (3 / 2 + 2 * δ) +
            (2 - (m : ℝ) + ((m : ℝ) + 2) * δ)) * (n : ℝ) := by ring
      _ ≤ (-1) * (n : ℝ) := mul_le_mul_of_nonneg_right hcoeff hn0
      _ = -(n : ℝ) := by ring
  have h1_le_ratio : (1 : ℝ) ≤ C_final ^ (n + 1) / ((n + 1 : ℝ) ^ n) := by
    have hm_pow : (m : ℝ) ≤ (m : ℝ) ^ (n + 1) :=
      le_self_pow₀ (Nat.one_le_cast.mpr hm) (by omega)
    have hfac_pow : (m.factorial : ℝ) ^ h ≤ ((m.factorial : ℝ) ^ h) ^ (n + 1) :=
      le_self_pow₀ (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos m))) (by omega)
    have hCfix_pow : C_fix ^ ((m - s) * h) ≤ (C_fix ^ ((m - s) * h)) ^ (n + 1) :=
      le_self_pow₀ (one_le_pow₀ hCfix_one) (by omega)
    have hrpow_le :
        (n + 1 : ℝ) ^ (((h * s - 1 : ℕ) : ℝ) * ((3 / 2 + 2 * δ) * (n : ℝ))) *
          ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))) ≤
        1 / ((n + 1 : ℝ) ^ n) := by
      rw [← Real.rpow_add (by positivity)]
      calc (n + 1 : ℝ) ^ (((h * s - 1 : ℕ) : ℝ) * ((3 / 2 + 2 * δ) * (n : ℝ)) +
              (2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))
        _ ≤ (n + 1 : ℝ) ^ (-(n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              hexp_le_neg
        _ = 1 / ((n + 1 : ℝ) ^ n) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
    calc (1 : ℝ)
      _ ≤ ‖algebraMap K ℂ W.det‖ * NumberField.house W.det ^ (h - 1) := hliouv
      _ ≤ ((m : ℝ) * ((m.factorial : ℝ) * C_fix ^ (m - s) * H_Q ^ (s - 1)) *
            ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) *
            ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ)))) *
          (((m.factorial : ℝ) ^ (h - 1)) * (C_fix ^ ((m - s) * (h - 1))) *
            (H_Q ^ (s * (h - 1)))) :=
          mul_le_mul hdet_norm hdet_house_pow
            (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)
      _ = (m : ℝ) * ((m.factorial : ℝ) * (m.factorial : ℝ) ^ (h - 1)) *
            (C_fix ^ (m - s) * C_fix ^ ((m - s) * (h - 1))) *
            ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) *
            (H_Q ^ (s - 1) * H_Q ^ (s * (h - 1))) *
            ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))) := by ring
      _ = (m : ℝ) * ((m.factorial : ℝ) ^ h) * (C_fix ^ ((m - s) * h)) *
            ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) * (C_H ^ (h * s - 1)) ^ (n + 1) *
            ((n + 1 : ℝ) ^ (((h * s - 1 : ℕ) : ℝ) * ((3 / 2 + 2 * δ) * (n : ℝ))) *
              ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ)))) := by
          rw [hfac_combine, hCfix_combine, hHQ_combine, hHQ_expand]
          ring
      _ ≤ (m : ℝ) ^ (n + 1) * ((m.factorial : ℝ) ^ h) ^ (n + 1) *
            (C_fix ^ ((m - s) * h)) ^ (n + 1) *
            ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) * (C_H ^ (h * s - 1)) ^ (n + 1) *
            (1 / ((n + 1 : ℝ) ^ n)) := by
          refine mul_le_mul ?_ hrpow_le (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul hm_pow hfac_pow (by positivity) (by positivity))
                  hCfix_pow (by positivity) (by positivity))
                (by positivity))
              (by positivity))
            (by positivity)
      _ = C_final ^ (n + 1) / ((n + 1 : ℝ) ^ n) := by
          dsimp only [C_final]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_one_div]
  have hle_final : (n + 1 : ℝ) ^ n ≤ C_final ^ (n + 1) := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ n := by positivity
    exact (one_le_div hpos).mp h1_le_ratio
  have hlt_final : C_final ^ (n + 1) < (n + 1 : ℝ) ^ n := by
    have h1 : C_final ^ (n + 1) ≤ (C_final ^ 2) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hCfinal_one (by omega)
    have h2 : C_final ^ 2 < (n + 1 : ℝ) := by
      have hceil_le : C_final ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil (C_final ^ 2)).trans (Nat.cast_le.mpr hnceil)
      linarith
    exact lt_of_le_of_lt h1 (pow_lt_pow_left₀ h2 (by positivity) (by omega))
  linarith

/-- **Core Siegel–Shidlovsky rank contradiction**: a family of $m \ge 1$ $\mathbb{C}[X]$-linearly
independent Siegel $E$-functions $M_0, \dots, M_{m-1}$ solving a homogeneous cleared differential
system over $\mathcal{O}_K[z]$ with $M_0(\alpha) = 1$ at a nonsingular nonzero algebraic point
$\alpha \in K^\times$ cannot satisfy $m - s$ $K$-linearly independent linear relations at $\alpha$
whenever $2 [K : \mathbb{Q}] s + 4 \le m$. -/
private lemma homogeneous_rank_contradiction {m s : ℕ} (hm : 1 ≤ m) (hs_le : s ≤ m)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (hm_ge : 2 * Module.finrank ℚ K * s + 4 ≤ m)
    {α : ℂ} (hα0 : α ≠ 0) (αK : K) (hαK : (αK : ℂ) = α)
    (T_O : Polynomial (𝓞 K)) (B_O : Matrix (Fin m) (Fin m) (Polynomial (𝓞 K)))
    (hTα : (T_O.map (algebraMap (𝓞 K) ℂ)).eval α ≠ 0)
    {M : Fin m → ℂ → ℂ} {aM : Fin m → ℕ → K} {qM : ℕ → ℕ}
    (hM0 : M ⟨0, hm⟩ α = 1)
    (hM_sum :
      ∀ j z, HasSum (fun n : ℕ ↦ (aM j n : ℂ) / (n.factorial : ℂ) * z ^ n) (M j z))
    (haM_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (j : Fin m) (n : ℕ) (σ : K →+* ℂ),
        ‖σ (aM j n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hqM_pos : ∀ n, 1 ≤ qM n)
    (hqM_int : ∀ j n k, k ≤ n → IsIntegral ℤ ((qM n : K) * aM j k))
    (hqM_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n, (qM n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hM_diff : ∀ j, Differentiable ℂ (M j))
    (hM_ode : ∀ j z, (T_O.map (algebraMap (𝓞 K) ℂ)).eval z * deriv (M j) z =
      ∑ k : Fin m, ((B_O j k).map (algebraMap (𝓞 K) ℂ)).eval z * M k z)
    (hM_ser_ode :
      let M_ser : Fin m → PowerSeries ℂ :=
        fun j ↦ PowerSeries.mk fun n ↦ (aM j n : ℂ) / (n.factorial : ℂ)
      ∀ j, ((T_O.map (algebraMap (𝓞 K) ℂ) : Polynomial ℂ) : PowerSeries ℂ) *
          PowerSeries.derivative (M_ser j) =
        ∑ k : Fin m,
          (((B_O j k).map (algebraMap (𝓞 K) ℂ) : Polynomial ℂ) : PowerSeries ℂ) * M_ser k)
    (hM_ser_indep :
      let M_ser : Fin m → PowerSeries ℂ :=
        fun j ↦ PowerSeries.mk fun n ↦ (aM j n : ℂ) / (n.factorial : ℂ)
      ∀ P : Fin m → Polynomial ℂ,
        (∑ j : Fin m, (P j : PowerSeries ℂ) * M_ser j) = 0 → P = 0)
    (v : Fin (m - s) → Fin m → K) (hv_li : LinearIndependent K v)
    (hv_rel : ∀ i : Fin (m - s), ∑ j : Fin m, (v i j : ℂ) * M j α = 0) :
    False := by
  classical
  -- Trivial case `s = 0`: `v` already forms an invertible `m × m` matrix annihilating `M(α)`.
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · let V : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ v ⟨i.1, by omega⟩ j
    have hV_li : LinearIndependent K V.row := by
      have hrow : V.row = v ∘ Fin.cast (Nat.sub_zero m).symm := by
        funext i j; rfl
      rw [hrow]
      exact hv_li.comp (Fin.cast (Nat.sub_zero m).symm) (Fin.cast_injective _)
    have hV_det : V.det ≠ 0 :=
      isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det V).mp (Matrix.linearIndependent_row_iff_isUnit.mp hV_li))
    let VC : Matrix (Fin m) (Fin m) ℂ := V.map (algebraMap K ℂ)
    have hVC_det : VC.det ≠ 0 := by
      have hmap : VC.det = algebraMap K ℂ V.det := (RingHom.map_det (algebraMap K ℂ) V).symm
      rw [hmap]
      exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K ℂ).injective
        (mem_nonZeroDivisors_of_ne_zero hV_det)
    have hmul : VC.mulVec (fun j ↦ M j α) = 0 := by
      ext i
      simpa [VC, V, Matrix.mulVec, dotProduct] using hv_rel ⟨i.1, by omega⟩
    have hzero : VC.det * M ⟨0, hm⟩ α = 0 := by
      have h1 := congr_fun (congrArg VC.adjugate.mulVec hmul) ⟨0, hm⟩
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      exact h1
    rw [hM0, mul_one] at hzero
    exact hVC_det hzero
  -- Main case `1 ≤ s`: clear denominators and assemble Padé, Shidlovsky, house, analytic bounds.
  let h : ℕ := Module.finrank ℚ K
  let toK : 𝓞 K →+* K := algebraMap (𝓞 K) K
  let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
  let T_C : Polynomial ℂ := T_O.map toC
  let B_C : Matrix (Fin m) (Fin m) (Polynomial ℂ) := B_O.map (Polynomial.map toC)
  let M_ser : Fin m → PowerSeries ℂ :=
    fun j ↦ PowerSeries.mk fun n ↦ (aM j n : ℂ) / (n.factorial : ℂ)
  let vSet : Finset K := Finset.univ.image fun p : Fin (m - s) × Fin m ↦ v p.1 p.2
  obtain ⟨d_v, hdv_pos, hdv_int⟩ := exists_nat_pos_mul_isIntegral vSet
  let w : Fin (m - s) → Fin m → K := fun i j ↦ (d_v : K) * v i j
  have hw_int : ∀ i j, IsIntegral ℤ (w i j) := fun i j ↦
    hdv_int (v i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hw_li : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdv_ne : (d_v : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hscale : ∑ i : Fin (m - s), c i • v i = 0 := by
      funext j
      have hj := congr_fun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, w] at hj ⊢
      have hfactor : ∑ i : Fin (m - s), c i * ((d_v : K) * v i j) =
          (d_v : K) * ∑ i : Fin (m - s), c i * v i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor] at hj
      exact (mul_eq_zero.mp hj).resolve_left hdv_ne
    exact Fintype.linearIndependent_iff.mp hv_li c hscale
  have hw_rel : ∀ i : Fin (m - s), ∑ j : Fin m, (w i j : ℂ) * M j α = 0 := by
    intro i
    calc ∑ j : Fin m, (w i j : ℂ) * M j α
      _ = (d_v : ℂ) * ∑ j : Fin m, (v i j : ℂ) * M j α := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by
            have hcoe : ((w i j : K) : ℂ) = (d_v : ℂ) * (v i j : ℂ) := by
              change algebraMap K ℂ ((d_v : K) * v i j) = _
              rw [map_mul, map_natCast]
              rfl
            rw [hcoe]
            ring
      _ = 0 := by rw [hv_rel i, mul_zero]
  let rowSum : Fin (m - s) → ℝ := fun i ↦ ∑ j : Fin m, NumberField.house (w i j)
  let C_fix : ℝ := 1 + ∑ i : Fin (m - s), rowSum i
  have hCfix_one : 1 ≤ C_fix := by
    have hsum0 : 0 ≤ ∑ i : Fin (m - s), rowSum i :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
    linarith
  have hw_house : ∀ i j, NumberField.house (w i j) ≤ C_fix := by
    intro i j
    have h1 : NumberField.house (w i j) ≤ rowSum i :=
      Finset.single_le_sum (f := fun j' : Fin m ↦ NumberField.house (w i j'))
        (fun j' _ ↦ NumberField.house_nonneg (w i j')) (Finset.mem_univ j)
    have h2 : rowSum i ≤ ∑ i' : Fin (m - s), rowSum i' :=
      Finset.single_le_sum (f := rowSum)
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ NumberField.house_nonneg (w i' j'))
        (Finset.mem_univ i)
    linarith
  obtain ⟨d_α, hdα_pos, hdα_int⟩ := exists_nat_pos_mul_isIntegral ({αK} : Finset K)
  have hdα_int' : IsIntegral ℤ ((d_α : K) * αK) := hdα_int αK (Finset.mem_singleton_self αK)
  let δ : ℝ := 1 / (8 * (m : ℝ))
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨C_p, hCp_one, hPade⟩ :=
    exists_pade_linear_form hm K haM_grow hqM_pos hqM_int hqM_grow hδ_pos
  obtain ⟨c₀, c₁, c₂, hShid⟩ :=
    shidlovsky_lemma hm T_C B_C hTα M_ser hM_ser_ode hM_ser_indep
  let c_extra : ℕ := m + c₁ + c₂
  let d_sys : ℕ :=
    max T_O.natDegree (Finset.univ.sup fun p : Fin m × Fin m ↦ (B_O p.1 p.2).natDegree)
  obtain ⟨C_H, hCH_one, hHouse⟩ :=
    house_diffChain_eval_le K T_O B_O hdα_pos hdα_int' c_extra hδ_pos hCp_one
  obtain ⟨C_A, hCA_one, hAnalytic⟩ :=
    norm_diffChain_eval_le hm K T_O B_O hM_sum haM_grow hM_diff hM_ode α c_extra
      hδ_pos hδ_lt hCp_one
  let C_D : ℕ := 1 + (1 + c_extra) * d_sys
  let C_final : ℝ :=
    (m : ℝ) * ((m.factorial : ℝ) ^ h) * (C_fix ^ ((m - s) * h)) *
      ((d_α : ℝ) ^ C_D) * C_A * (C_H ^ (h * s - 1))
  let n : ℕ := max (max (max 2 c₀) (2 * c₂)) (Nat.ceil (C_final ^ 2))
  have hn2 : 2 ≤ n :=
    le_trans (le_max_left 2 c₀) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hnc0 : c₀ ≤ n :=
    le_trans (le_max_right 2 c₀) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hnc2 : 2 * c₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnceil : Nat.ceil (C_final ^ 2) ≤ n := le_max_right _ _
  -- Step 1: Padé form `P₀` of degree `≤ n` and order `≥ L`.
  obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_house, hP₀_ord⟩ := hPade n hn2
  let L : ℕ := m * (n + 1) - n / 2
  let P₀_C : Fin m → Polynomial ℂ := fun j ↦ (P₀ j).map toC
  have htoC_inj : Function.Injective toC := by
    have heq : toC = (algebraMap K ℂ).comp toK := rfl
    rw [heq]
    exact (algebraMap K ℂ).injective.comp Subtype.val_injective
  have hP₀C_ne : P₀_C ≠ 0 := by
    intro h0
    apply hP₀_ne
    funext j
    have hj : (P₀ j).map toC = 0 := congr_fun h0 j
    exact Polynomial.map_injective toC htoC_inj (by simpa using hj)
  have hP₀C_deg : ∀ j, (P₀_C j).natDegree ≤ n := fun j ↦
    Polynomial.natDegree_map_le.trans (hP₀_deg j)
  have hmn_le : m * n ≤ L + n / 2 := by
    have h1 : n + 1 ≤ m * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : m * (n + 1) = m * n + m := by ring
    omega
  have hL_ge_c2 : c₂ ≤ L := by
    have h1 : n + 1 ≤ m * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Step 2: Shidlovsky's lemma + multiplicity bound + full-rank row extraction at `α`.
  obtain ⟨hΔ_ne, hΔ_deg, hΔ_ord⟩ :=
    hShid n L P₀_C hnc0 hmn_le hP₀C_ne hP₀C_deg hP₀_ord
  have hmult_le :
      (Matrix.det (fun k j : Fin m ↦ diffChain T_C B_C P₀_C k.1 j)).rootMultiplicity α ≤
        n / 2 + c₁ + c₂ := by
    have h1 := rootMultiplicity_le_of_le_order hΔ_ne hα0 hΔ_deg hΔ_ord
    omega
  obtain ⟨k', hk'_lt, hEval_det_ne⟩ :=
    exists_eval_det_ne_zero_of_rootMultiplicity_le T_C B_C P₀_C hTα hΔ_ne hmult_le
  have hk'_le : ∀ a : Fin m, k' a ≤ n / 2 + c_extra := fun a ↦ by
    have := hk'_lt a
    dsimp only [c_extra]
    omega
  -- Step 3: Build cleared numerical Padé matrix `Q_mat` over `K` and extend `w` to `W`.
  let D_n : ℕ := n + (n / 2 + c_extra) * d_sys
  let Q_mat : Matrix (Fin m) (Fin m) K := Matrix.of fun a j ↦
    (d_α : K) ^ D_n * ((diffChain T_O B_O P₀ (k' a) j).map toK).eval αK
  have hQ_map_entry : ∀ a j,
      algebraMap K ℂ (Q_mat a j) =
        (d_α : ℂ) ^ D_n * (diffChain T_C B_C P₀_C (k' a) j).eval α := by
    intro a j
    dsimp only [Q_mat, Matrix.of_apply]
    rw [map_mul, map_pow, map_natCast]
    congr 1
    have hmap : ((diffChain T_O B_O P₀ (k' a) j).map toK).map (algebraMap K ℂ) =
        (diffChain T_O B_O P₀ (k' a) j).map toC := by
      rw [Polynomial.map_map]
      rfl
    have hchain := diffChain_map toC T_O B_O P₀ (k' a) j
    have hev : algebraMap K ℂ (((diffChain T_O B_O P₀ (k' a) j).map toK).eval αK) =
        (((diffChain T_O B_O P₀ (k' a) j).map toK).map (algebraMap K ℂ)).eval α := by
      rw [← hαK]
      exact (Polynomial.eval_map_apply (f := algebraMap K ℂ) αK).symm
    rw [hev, hmap, hchain]
  have hQ_det_ne : Q_mat.det ≠ 0 := by
    intro h0
    have hC0 : (Q_mat.map (algebraMap K ℂ)).det = 0 := by
      have hmap : (Q_mat.map (algebraMap K ℂ)).det = algebraMap K ℂ Q_mat.det :=
        (RingHom.map_det (algebraMap K ℂ) Q_mat).symm
      rw [hmap, h0, map_zero]
    have hscale : Q_mat.map (algebraMap K ℂ) =
        ((d_α : ℂ) ^ D_n) •
          Matrix.of (fun a j : Fin m ↦ (diffChain T_C B_C P₀_C (k' a) j).eval α) := by
      ext a j
      simp [Matrix.map_apply, hQ_map_entry]
    rw [hscale, Matrix.det_smul, Fintype.card_fin] at hC0
    have hdαC_ne : ((d_α : ℂ) ^ D_n) ^ m ≠ 0 :=
      pow_ne_zero m (pow_ne_zero D_n (Nat.cast_ne_zero.mpr (by omega)))
    exact hEval_det_ne ((mul_eq_zero.mp hC0).resolve_left hdαC_ne)
  obtain ⟨idx, hW_det_ne⟩ := exists_det_ne_zero_extend_rows hs_le w hw_li Q_mat hQ_det_ne
  have hDn_le : D_n ≤ C_D * (n + 1) := by
    have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
    have hprod : C_D * (n + 1) = n + 1 + (1 + c_extra) * (n + 1) * d_sys := by
      dsimp only [C_D]; ring
    have hmul : (n / 2 + c_extra) * d_sys ≤ (1 + c_extra) * (n + 1) * d_sys := by
      refine Nat.mul_le_mul_right d_sys ?_
      have h1 : (1 + c_extra) * (n + 1) = n + 1 + c_extra * n + c_extra := by ring
      omega
    dsimp only [D_n]
    omega
  have hdα_pow : (d_α : ℝ) ^ D_n ≤ ((d_α : ℝ) ^ C_D) ^ (n + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hdα_pos) hDn_le
  have hQ_norm : ∀ a, ‖∑ j : Fin m, algebraMap K ℂ (Q_mat a j) * M j α‖ ≤
      ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) *
        ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))) := by
    intro a
    have hrow_eq : ∑ j : Fin m, algebraMap K ℂ (Q_mat a j) * M j α =
        (d_α : ℂ) ^ D_n *
          ∑ j : Fin m, ((diffChain T_O B_O P₀ (k' a) j).map toC).eval α * M j α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQ_map_entry, diffChain_map toC T_O B_O P₀ (k' a) j]
      ring
    rw [hrow_eq, norm_mul, norm_pow, Complex.norm_natCast]
    have hA := hAnalytic n P₀ hn2 hP₀_deg hP₀_house hP₀_ord (k' a) (hk'_le a)
    calc (d_α : ℝ) ^ D_n *
          ‖∑ j : Fin m, ((diffChain T_O B_O P₀ (k' a) j).map toC).eval α * M j α‖
      _ ≤ ((d_α : ℝ) ^ C_D) ^ (n + 1) *
            (C_A ^ (n + 1) *
              ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ)))) :=
          mul_le_mul hdα_pow hA (norm_nonneg _) (by positivity)
      _ = ((d_α : ℝ) ^ C_D) ^ (n + 1) * C_A ^ (n + 1) *
            ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))) := by ring
  exact liouville_matrix_contradiction hm hs_pos hs_le hn2 K hm_ge hM0 w hw_int hw_rel
    hCfix_one hw_house Q_mat idx hCH_one hCA_one hdα_pos
    (fun a j ↦ (hHouse n P₀ hn2 hP₀_deg hP₀_house (k' a) j (hk'_le a)).1)
    (fun a j ↦ (hHouse n P₀ hn2 hP₀_deg hP₀_house (k' a) j (hk'_le a)).2)
    hQ_norm hW_det_ne hnceil

/-! ### Main Proof of the Siegel–Shidlovsky Theorem -/

/-- Telescoping Pascal identity upper bound:
$\binom{a + d}{r} - \binom{a}{r} \le d \binom{a + d - 1}{r - 1}$ for $r \ge 1$ and $d \ge 1$. -/
private lemma choose_add_sub_le {r a d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (a + d).choose r - a.choose r ≤ d * (a + d - 1).choose (r - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hpas : (a + 1).choose r = a.choose (r - 1) + a.choose r := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        rw [Nat.choose_succ_succ, show (r - 1).succ = r by omega, add_comm]
      simp only [zero_add, Nat.add_sub_cancel, one_mul, hpas, Nat.add_sub_cancel]
      exact le_rfl
    · have hpas : (a + (d + 1)).choose r = (a + d).choose (r - 1) + (a + d).choose r := by
        conv_lhs => rw [show a + (d + 1) = (a + d) + 1 by omega, show r = (r - 1) + 1 by omega]
        rw [Nat.choose_succ_succ, show (r - 1).succ = r by omega, add_comm]
      have hmono1 : a.choose r ≤ (a + d).choose r := Nat.choose_le_choose r (Nat.le_add_right a d)
      have hmono2 : (a + d - 1).choose (r - 1) ≤ (a + d).choose (r - 1) :=
        Nat.choose_le_choose (r - 1) (Nat.sub_le (a + d) 1)
      have hih := ih hd_pos
      have hsub : (a + (d + 1)).choose r - a.choose r =
          (a + d).choose (r - 1) + ((a + d).choose r - a.choose r) := by omega
      rw [hsub]
      calc (a + d).choose (r - 1) + ((a + d).choose r - a.choose r)
        _ ≤ (a + d).choose (r - 1) + d * (a + d - 1).choose (r - 1) :=
            Nat.add_le_add_left hih _
        _ ≤ (a + d).choose (r - 1) + d * (a + d).choose (r - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left d hmono2) _
        _ = (d + 1) * (a + (d + 1) - 1).choose (r - 1) := by
            have : a + (d + 1) - 1 = a + d := by omega
            rw [this]; ring

universe u in
/-- **Main proof of the Siegel–Shidlovsky theorem**: if $f : \iota \to \mathbb{C} \to \mathbb{C}$
is a finite family of functionally algebraically independent Siegel $E$-functions solving a cleared
inhomogeneous linear differential system $(T, A, b)$, then at every nonsingular nonzero algebraic
point $\alpha$ for $T$, the values $(f_i(\alpha))_{i \in \iota}$ are algebraically independent over
$\mathbb{Q}$. -/
public theorem algebraicIndependent_eval_main
    {ι : Type u} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hE : ∀ i : ι, IsSiegelEFunction (f i))
    (hode : SatisfiesClearedLinearDiffEq T A b f)
    (hindep : IsAlgIndepOverRatFunc f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    AlgebraicIndependent ℚ (fun i : ι ↦ f i α) := by
  classical
  -- Step 1: Reindex `ι ≃ Fin r` and handle the empty case `r = 0`.
  let r : ℕ := Fintype.card ι
  let eι : ι ≃ Fin r := Fintype.equivFin ι
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hr0
    exact algebraicIndependent_empty_type
  let f' : Fin r → ℂ → ℂ := fun k ↦ f (eι.symm k)
  let A' : Matrix (Fin r) (Fin r) (Polynomial ℂ) := Matrix.submatrix A eι.symm eι.symm
  let b' : Fin r → Polynomial ℂ := fun k ↦ b (eι.symm k)
  have hE' : ∀ k : Fin r, IsSiegelEFunction (f' k) := fun k ↦ hE (eι.symm k)
  have hode' : SatisfiesClearedLinearDiffEq T A' b' f' := by
    refine ⟨fun k ↦ hode.1 (eι.symm k), fun k z ↦ ?_⟩
    have h := hode.2 (eι.symm k) z
    rw [← Equiv.sum_comp eι.symm (fun j ↦ (A (eι.symm k) j).eval z * f j z)] at h
    exact h
  have hindep' : IsAlgIndepOverRatFunc f' := by
    intro Q hQ
    let Qι : MvPolynomial ι (Polynomial ℂ) := MvPolynomial.rename eι.symm Q
    have hQι : Qι = 0 := by
      refine hindep Qι fun z ↦ ?_
      have h1 : MvPolynomial.map (Polynomial.evalRingHom z) Qι =
          MvPolynomial.rename eι.symm (MvPolynomial.map (Polynomial.evalRingHom z) Q) :=
        MvPolynomial.map_rename _ _ _
      rw [h1, MvPolynomial.eval_rename]
      exact hQ z
    exact MvPolynomial.rename_injective eι.symm eι.symm.injective (by simpa [Qι] using hQι)
  suffices hfin : AlgebraicIndependent ℚ (fun k : Fin r ↦ f' k α) by
    rw [algebraicIndependent_iff]
    intro P hP
    let P' : MvPolynomial (Fin r) ℚ := MvPolynomial.rename eι P
    have hcomp : (fun k : Fin r ↦ f' k α) ∘ eι = fun i : ι ↦ f i α :=
      funext fun i ↦ by simp [f']
    have hP'_eval : MvPolynomial.aeval (fun k : Fin r ↦ f' k α) P' = 0 := by
      rw [show P' = MvPolynomial.rename eι P from rfl, MvPolynomial.aeval_rename, hcomp]
      exact hP
    have hP'_zero : P' = 0 := algebraicIndependent_iff.mp hfin P' hP'_eval
    exact MvPolynomial.rename_injective eι eι.injective (by simpa [P'] using hP'_zero)
  -- Step 2: Assume algebraic dependence of `(f'_k(α))` over `ℚ` and extract `Q₀ ≠ 0`.
  by_contra hdep
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨Q₀, hQ₀_eval, hQ₀_ne⟩ := hdep
  let d₀ : ℕ := Q₀.totalDegree
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra hd0
    have hdeg0 : Q₀.totalDegree = 0 := by omega
    have hQ₀_C : Q₀ = MvPolynomial.C (Q₀.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : Q₀.coeff 0 ≠ 0 := fun h ↦ hQ₀_ne (by rw [hQ₀_C, h, map_zero])
    rw [hQ₀_C, MvPolynomial.aeval_C] at hQ₀_eval
    exact hc0 ((algebraMap ℚ ℂ).injective (by simpa using hQ₀_eval))
  -- Step 3: Merge coefficient fields and prolong to degree-`≤ N` homogeneous monomial system.
  obtain ⟨K, _, αK, aK, q, T_O, A_O, b_O, hαK, hsumK, hgrowK, hq_pos, hq_int, hq_grow,
    hTα_O, hode_O⟩ := exists_common_numberField_and_integral_ode hE' hode' hα
  let h : ℕ := Module.finrank ℚ K
  have hh_pos : 1 ≤ h := Module.finrank_pos
  let N : ℕ := 2 * h * d₀ * r + 3 * r + d₀
  let m : ℕ := (N + r).choose r
  obtain ⟨hm, e, M, aM, qM, B_O, he_inj, he_sum, he_surj, he0, hM_eq, hM_sum, haM_grow,
    hqM_pos, hqM_int, hqM_grow, hM_diff, hM_ode, hM_ser_ode, hM_ser_indep⟩ :=
    exists_monomial_homogeneous_system K hsumK hgrowK hq_pos hq_int hq_grow hode_O hindep' N
  have hM0 : M ⟨0, hm⟩ α = 1 := by
    rw [hM_eq, he0]
    simp
  -- Step 4: Construct `k_dim = C(N - d₀ + r, r)` linearly independent shifted relations at `α`.
  let N' : ℕ := N - d₀
  have hN'_add : N' + d₀ = N := by dsimp only [N', N]; omega
  let k_dim : ℕ := (N' + r).choose r
  have hk_le_m : k_dim ≤ m := Nat.choose_le_choose r (by omega)
  let s : ℕ := m - k_dim
  have hs_le : s ≤ m := Nat.sub_le m k_dim
  have hms_eq : m - s = k_dim := by omega
  have hm_ge : 2 * h * s + 4 ≤ m := by
    let C' : ℕ := (N + r - 1).choose (r - 1)
    have hC'_pos : 1 ≤ C' := Nat.choose_pos (by omega)
    have hs_le_dC : s ≤ d₀ * C' := by
      have h1 : (N' + r + d₀).choose r - (N' + r).choose r ≤
          d₀ * (N' + r + d₀ - 1).choose (r - 1) :=
        choose_add_sub_le hr_pos hd₀_pos
      have hNr : N' + r + d₀ = N + r := by omega
      simpa [s, m, k_dim, C', hNr] using h1
    have hrm : r * m = (N + r) * C' := by
      have h1 := Nat.add_one_mul_choose_eq (N + r - 1) (r - 1)
      have ha : (N + r - 1) + 1 = N + r := by omega
      have hb : (r - 1) + 1 = r := by omega
      rw [ha, hb] at h1
      simpa [m, C', mul_comm] using h1.symm
    have hr_ineq : r * (2 * h * s + 4) ≤ r * m := by
      calc r * (2 * h * s + 4)
        _ = 2 * h * r * s + 4 * r := by ring
        _ ≤ 2 * h * r * (d₀ * C') + 4 * r * C' := by
            refine Nat.add_le_add ?_ ?_
            · exact Nat.mul_le_mul_left (2 * h * r) hs_le_dC
            · exact Nat.le_mul_of_pos_right (4 * r) hC'_pos
        _ = (2 * h * d₀ * r + 4 * r) * C' := by ring
        _ ≤ (N + r) * C' := Nat.mul_le_mul_right C' (by dsimp only [N]; omega)
        _ = r * m := hrm.symm
    exact Nat.le_of_mul_le_mul_left hr_ineq hr_pos
  -- Lift `Q₀` to `K` and enumerate exponents of degree `≤ N'`.
  let Q_K : MvPolynomial (Fin r) K := MvPolynomial.map (algebraMap ℚ K) Q₀
  have hQK_ne : Q_K ≠ 0 := by
    intro h0
    exact hQ₀_ne (MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
      (by simpa [Q_K] using h0))
  have hQK_deg : Q_K.totalDegree ≤ d₀ := by
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun γ hγ ↦
      MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset (algebraMap ℚ K) Q₀ hγ)
  have hQK_eval : MvPolynomial.eval₂ (algebraMap K ℂ) (fun i : Fin r ↦ f' i α) Q_K = 0 := by
    dsimp only [Q_K]
    rw [MvPolynomial.eval₂_map]
    have hcomp : (algebraMap K ℂ).comp (algebraMap ℚ K) = algebraMap ℚ ℂ :=
      RingHom.ext fun q ↦ by simp
    rw [hcomp]
    simpa [MvPolynomial.aeval_def] using hQ₀_eval
  let E_low : Finset (Fin r → ℕ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.range (N' + 1)).filter
      (fun β : Fin r → ℕ ↦ ∑ i : Fin r, β i ≤ N')
  have hE_low_card : E_low.card = k_dim := card_monomialExponents r N'
  let e_low : Fin (m - s) ≃ E_low :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_low_card, ← hms_eq])).symm
  let toFS : (Fin r → ℕ) ≃ (Fin r →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let P_shift : Fin (m - s) → MvPolynomial (Fin r) K :=
    fun a ↦ MvPolynomial.monomial (toFS (e_low a).1) 1 * Q_K
  have hP_shift_supp : ∀ (a : Fin (m - s)) (γ : Fin r →₀ ℕ),
      γ ∈ (P_shift a).support → ∑ i : Fin r, γ i ≤ N := by
    intro a γ hγ
    have hsub := MvPolynomial.support_mul (MvPolynomial.monomial (toFS (e_low a).1) (1 : K)) Q_K hγ
    rw [Finset.mem_add] at hsub
    obtain ⟨β', hβ', δ', hδ', rfl⟩ := hsub
    have hβ_eq : β' = toFS (e_low a).1 := by
      have hmem := MvPolynomial.support_monomial_subset hβ'
      exact Finset.mem_singleton.mp hmem
    subst hβ_eq
    have hβ_sum : ∑ i : Fin r, (e_low a).1 i ≤ N' := (Finset.mem_filter.mp (e_low a).2).2
    have hδ_sum : ∑ i : Fin r, δ' i ≤ d₀ := by
      have h1 : δ'.sum (fun _ e ↦ e) ≤ Q_K.totalDegree := MvPolynomial.le_totalDegree hδ'
      have h2 : δ'.sum (fun _ e ↦ e) = ∑ i : Fin r, δ' i := by
        rw [Finsupp.sum_fintype]
        intro _; rfl
      omega
    have hsum_add : ∑ i : Fin r, (toFS (e_low a).1 + δ') i =
        (∑ i : Fin r, (e_low a).1 i) + ∑ i : Fin r, δ' i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [toFS]
    omega
  let v : Fin (m - s) → Fin m → K := fun a j ↦ (P_shift a).coeff (toFS (e j))
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let R_poly : MvPolynomial (Fin r) K := ∑ a : Fin (m - s), MvPolynomial.C (c a) * P_shift a
    have hR_zero : R_poly = 0 := by
      refine MvPolynomial.ext R_poly 0 fun γ ↦ ?_
      change R_poly.coeff γ = 0
      by_cases hsum : ∑ i : Fin r, γ i ≤ N
      · obtain ⟨j, hj⟩ := he_surj (fun i ↦ γ i) hsum
        have hγ_eq : γ = toFS (e j) := by
          ext i
          simp [toFS, hj]
        rw [hγ_eq]
        have hj0 := congr_fun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v] at hj0
        simpa [R_poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] using hj0
      · simp only [R_poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hnot : γ ∉ (P_shift a).support := fun hmem ↦ hsum (hP_shift_supp a γ hmem)
        rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
    have hfactor : R_poly =
        (∑ a : Fin (m - s), MvPolynomial.monomial (toFS (e_low a).1) (c a)) * Q_K := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [P_shift]
      rw [← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
    rw [hfactor] at hR_zero
    have hlin0 : ∑ a : Fin (m - s), MvPolynomial.monomial (toFS (e_low a).1) (c a) = 0 :=
      (mul_eq_zero.mp hR_zero).resolve_right hQK_ne
    intro a₀
    have hcoeff := congrArg (fun p : MvPolynomial (Fin r) K ↦ p.coeff (toFS (e_low a₀).1)) hlin0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    rw [Finset.sum_eq_single a₀] at hcoeff
    · simpa using hcoeff
    · intro a _ ha
      have hne : toFS (e_low a).1 ≠ toFS (e_low a₀).1 := fun heq ↦
        ha (e_low.injective (Subtype.ext (toFS.injective heq)))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hv_rel : ∀ a : Fin (m - s), ∑ j : Fin m, (v a j : ℂ) * M j α = 0 := by
    intro a
    have hev0 :
        MvPolynomial.eval₂ (algebraMap K ℂ) (fun i : Fin r ↦ f' i α) (P_shift a) = 0 := by
      dsimp only [P_shift]
      rw [MvPolynomial.eval₂_mul, hQK_eval, mul_zero]
    rw [MvPolynomial.eval₂_eq'] at hev0
    rw [← hev0]
    let img : Finset (Fin r →₀ ℕ) := Finset.univ.image (fun j : Fin m ↦ toFS (e j))
    have hsub : (P_shift a).support ⊆ img := by
      intro γ hγ
      obtain ⟨j, hj⟩ := he_surj (fun i ↦ γ i) (hP_shift_supp a γ hγ)
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      ext i
      simp [toFS, hj]
    have hinj : Set.InjOn (fun j : Fin m ↦ toFS (e j)) (Finset.univ : Finset (Fin m)) :=
      fun j₁ _ j₂ _ h ↦ he_inj (toFS.injective h)
    calc ∑ j : Fin m, (v a j : ℂ) * M j α
      _ = ∑ j : Fin m,
            algebraMap K ℂ ((P_shift a).coeff (toFS (e j))) *
              ∏ i : Fin r, f' i α ^ (toFS (e j)) i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hM_eq j α]
          rfl
      _ = ∑ γ ∈ img,
            algebraMap K ℂ ((P_shift a).coeff γ) *
              ∏ i : Fin r, f' i α ^ γ i := by
          dsimp only [img]
          exact (Finset.sum_image
            (f := fun γ : Fin r →₀ ℕ ↦
              algebraMap K ℂ ((P_shift a).coeff γ) * ∏ i : Fin r, f' i α ^ γ i) hinj).symm
      _ = ∑ γ ∈ (P_shift a).support,
            algebraMap K ℂ ((P_shift a).coeff γ) *
              ∏ i : Fin r, f' i α ^ γ i := by
          symm
          refine Finset.sum_subset hsub fun γ _ hnot ↦ ?_
          rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]
  exact homogeneous_rank_contradiction hm hs_le K hm_ge hα.ne_zero αK hαK T_O B_O hTα_O
    hM0 hM_sum haM_grow hqM_pos hqM_int hqM_grow hM_diff hM_ode hM_ser_ode hM_ser_indep
    v hv_li hv_rel

end SiegelShidlovsky
