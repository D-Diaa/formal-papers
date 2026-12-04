module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.BugeaudLaurent

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.Padics.PadicValRat

/-!
# General Ultrametric Interpolation-Determinant Minorants and $p$-Adic Two-Logarithm Bounds

This module establishes Laurent's and Bugeaud–Laurent's general ultrametric and discrete-valuation
interpolation-determinant minorants over arbitrary number fields (`NumberField K`) and over
`ℚ`/`ℤ`, together with $p$-adic multiplicative order selection (`ZMod p` / `ZMod 4`) and
unconditional odd-prime and $2$-adic Bugeaud–Laurent two-logarithm core bounds under standard Lean
axioms.

## Main results

* Ultrametric determinant bounds (`nonarch_det_le_prod_row_bound`, `adicAbv_det_le_prod_row_sup`,
  `adicAbv_det_le_prod_col_sup`): removal of the archimedean $N!$ factor via the ultrametric
  triangle inequality.
* Ultrametric Schwarz interpolation-determinant minorant (`nonarch_det_poly_eval_le`,
  `adicAbv_det_poly_eval_le`, `adicAbv_det_poly_eval_le_one`) and Vandermonde minorants
  (`adicAbv_det_vandermonde_le`, `adicAbv_det_vandermonde_le_of_sub`).
* Discrete $p$-adic valuation minorants over `ℤ` and `ℚ` (`dvd_det_poly_eval_of_dvd`,
  `padicValInt_det_poly_eval_ge`, `padicValRat_det_poly_eval_ge`, `padicValInt_vandermonde_ge`,
  `padicValInt_vandermonde_ge_of_sub_dvd`).
* $p$-adic order selection (`exists_bugeaudLaurent_order_exponent`,
  `exists_bugeaudLaurent_order_exponent_of_isMulIndepPair`,
  `exists_bugeaudLaurent_order_exponent_int`) and unconditional Bugeaud–Laurent core bounds
  (`bugeaudLaurent_oddPrime_int_bound`, `bugeaudLaurent_oddPrime_rat_bound`,
  `bugeaudLaurent_twoAdic_diff_bound`, `bugeaudLaurent_twoAdic_sum_bound`,
  `bugeaudLaurent_twoAdic_rat_diff_bound`).

## References

* Y. Bugeaud and M. Laurent, *Minorations effectives de la distance $p$-adique entre puissances
  des nombres algébriques*, J. Number Theory **61** (1996), 311–342.
* M. Laurent, *Sur quelques résultats récents de transcendance*, Astérisque **198–200** (1991),
  209–230.
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore

open Matrix Polynomial
open scoped NumberField

section UltrametricHelpers

private lemma abv_one_le_one {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ) :
    abv 1 ≤ 1 := by
  have hmul : abv 1 * abv 1 = abv 1 := by simpa only [mul_one] using (abv.map_mul 1 1).symm
  nlinarith [abv.nonneg 1]

private lemma abv_prod_le {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ) {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    abv (∏ i ∈ s, f i) ≤ ∏ i ∈ s, abv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using abv_one_le_one abv
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, abv.map_mul]
    exact mul_le_mul_of_nonneg_left ih (abv.nonneg _)

private lemma abv_pow_le {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ) (x : R) (k : ℕ) :
    abv (x ^ k) ≤ abv x ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using abv_one_le_one abv
  | succ k ih =>
    rw [pow_succ, pow_succ, abv.map_mul]
    exact mul_le_mul_of_nonneg_right ih (abv.nonneg _)

private lemma nonarch_finset_sum_le {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ)
    (hna : IsNonarchimedean abv) {ι : Type*} (s : Finset ι) (f : ι → R) {B : ℝ}
    (hB0 : 0 ≤ B) (hf : ∀ i ∈ s, abv (f i) ≤ B) :
    abv (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using hB0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hna (f a) (∑ i ∈ s, f i)).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abv_sign_smul {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ)
    {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : R) :
    abv (Equiv.Perm.sign σ • x) = abv x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma choose_two_le_finset_sum :
    ∀ (n : ℕ) (s : Finset ℕ), s.card = n → n.choose 2 ≤ ∑ m ∈ s, m := by
  intro n
  induction n with
  | zero =>
    intro s _
    simp
  | succ n ih =>
    intro s hs
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := s.max' hs_ne
    have hm_mem : m ∈ s := s.max'_mem hs_ne
    have hsub : s ⊆ Finset.range (m + 1) := fun x hx ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' x hx))
    have hcard_le : n + 1 ≤ m + 1 := by
      simpa [hs, Finset.card_range] using Finset.card_le_card hsub
    have _hnm : n ≤ m := by omega
    have herase_card : (s.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hs]
      simp
    have hih := ih (s.erase m) herase_card
    have hsum : ∑ x ∈ s, x = m + ∑ x ∈ s.erase m, x :=
      (Finset.add_sum_erase s id hm_mem).symm
    have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right n, add_comm]
    omega

private lemma choose_two_le_sum_of_injective {N : ℕ} (k : Fin N → ℕ)
    (hk : Function.Injective k) :
    N.choose 2 ≤ ∑ i : Fin N, k i := by
  classical
  have hcard : (Finset.univ.image k).card = N := by
    rw [Finset.card_image_of_injective Finset.univ hk, Finset.card_fin]
  have hsum : ∑ m ∈ Finset.univ.image k, m = ∑ i : Fin N, k i :=
    Finset.sum_image fun _ _ _ _ h ↦ hk h
  rw [← hsum]
  exact choose_two_le_finset_sum N (Finset.univ.image k) hcard

private lemma det_of_sum_rows {R : Type*} [CommRing R] {N : ℕ} (S : Finset ℕ)
    (f : Fin N → ℕ → Fin N → R) :
    (Matrix.of fun i j : Fin N ↦ ∑ k ∈ S, f i k j).det =
      ∑ k : Fin N → S, (Matrix.of fun i j : Fin N ↦ f i (k i).1 j).det := by
  classical
  have h1 : ∀ σ : Equiv.Perm (Fin N),
      ∏ i : Fin N, ∑ k ∈ S, f i k (σ i) =
        ∑ k : Fin N → S, ∏ i : Fin N, f i (k i).1 (σ i) := fun σ ↦ by
    have hcoe : ∀ i : Fin N, ∑ k ∈ S, f i k (σ i) = ∑ k : S, f i k.1 (σ i) := fun i ↦
      (Finset.sum_coe_sort S fun k ↦ f i k (σ i)).symm
    simp_rw [hcoe]
    exact Fintype.prod_sum fun i (k : S) ↦ f i k.1 (σ i)
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hrew :
      (∑ σ : Equiv.Perm (Fin N),
        Equiv.Perm.sign σ • ∏ i : Fin N,
          (Matrix.of fun i j : Fin N ↦ ∑ k ∈ S, f i k j)ᵀ (σ i) i) =
      ∑ σ : Equiv.Perm (Fin N),
        ∑ k : Fin N → S, Equiv.Perm.sign σ • ∏ i : Fin N, f i (k i).1 (σ i) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [h1 σ, Finset.smul_sum]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]

private lemma det_poly_eval_eq_sum {R : Type*} [CommRing R] {N : ℕ}
    (P : Fin N → R[X]) (z : Fin N → R) :
    (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det =
      ∑ k : Fin N → (Finset.univ.biUnion fun i ↦ (P i).support),
        if Function.Injective (fun i : Fin N ↦ (k i).1) then
          (∏ i : Fin N, (P i).coeff (k i).1) *
            (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1).det
        else 0 := by
  classical
  let S : Finset ℕ := Finset.univ.biUnion fun i ↦ (P i).support
  have heval : ∀ i j : Fin N, (P i).eval (z j) = ∑ k ∈ S, (P i).coeff k * z j ^ k :=
    fun i j ↦ by
    rw [Polynomial.eval_eq_sum]
    refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i ↦ (P i).support)
      (Finset.mem_univ i)) fun k _ hk ↦ ?_
    simp [Polynomial.notMem_support_iff.mp hk]
  have hmat_eq : (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)) =
      Matrix.of fun i j : Fin N ↦ ∑ k ∈ S, (P i).coeff k * z j ^ k := by
    ext i j
    exact heval i j
  rw [hmat_eq, det_of_sum_rows]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfactor :
      (Matrix.of fun i j : Fin N ↦ (P i).coeff (k i).1 * z j ^ (k i).1).det =
        (∏ i : Fin N, (P i).coeff (k i).1) *
          (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1).det := by
    simpa using Matrix.det_mul_column (fun i : Fin N ↦ (P i).coeff (k i).1)
      (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1)
  rw [hfactor]
  split_ifs with hk
  · rfl
  · rw [Function.Injective] at hk
    push Not at hk
    obtain ⟨i₁, i₂, heq, hne⟩ := hk
    have hrow : (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1) i₁ =
        (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1) i₂ := by
      ext j
      simp [heq]
    rw [Matrix.det_zero_of_row_eq hne hrow, mul_zero]

private lemma card_pairs_lt (N : ℕ) :
    (∑ i : Fin N, (Finset.Ioi i).card) = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hbij : (∑ i : Fin (N + 1), (Finset.Ioi i).card) =
        N + ∑ i : Fin N, (Finset.Ioi i).card := by
      rw [Fin.sum_univ_succ]
      have h0 : (Finset.Ioi (0 : Fin (N + 1))).card = N := by
        have himg : Finset.Ioi (0 : Fin (N + 1)) = Finset.univ.image Fin.succ := by
          ext j
          simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro hj
            refine ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), Fin.succ_pred j _⟩
          · rintro ⟨x, rfl⟩
            exact Fin.succ_pos x
        rw [himg, Finset.card_image_of_injective _ (Fin.succ_injective N), Finset.card_fin]
      have hsucc : ∀ i : Fin N, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := fun i ↦ by
        have himg : Finset.Ioi i.succ = (Finset.Ioi i).image Fin.succ := by
          ext j
          simp only [Finset.mem_Ioi, Finset.mem_image]
          constructor
          · intro hj
            have hj0 : j ≠ 0 := Fin.ne_zero_of_lt hj
            refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
            exact Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred j hj0] using hj)
          · rintro ⟨x, hx, rfl⟩
            exact Fin.succ_lt_succ_iff.mpr hx
        rw [himg, Finset.card_image_of_injective _ (Fin.succ_injective N)]
      simp_rw [h0, hsucc]
    rw [hbij, ih, Nat.choose_succ_succ N 1, Nat.choose_one_right N]

end UltrametricHelpers

section UltrametricDet

/-- **General nonarchimedean rowwise determinant bound**: for an ultrametric (nonarchimedean)
absolute value `abv` on a commutative ring `R`, if `abv (M i j) ≤ M_row i` for all `i, j`, then
$$\mathrm{abv}(\det M) \le \prod_{i=0}^{N-1} M_{\mathrm{row}}(i),$$
removing the archimedean $N!$ factor present in Hadamard's inequality. -/
theorem nonarch_det_le_prod_row_bound {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ)
    (hna : IsNonarchimedean abv) {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (M_row : Fin N → ℝ)
    (hM : ∀ i j : Fin N, abv (M i j) ≤ M_row i) :
    abv M.det ≤ ∏ i : Fin N, M_row i := by
  have hM_nn : ∀ i : Fin N, 0 ≤ M_row i := fun i ↦ (abv.nonneg (M i i)).trans (hM i i)
  have hB_nn : 0 ≤ ∏ i : Fin N, M_row i := Finset.prod_nonneg fun i _ ↦ hM_nn i
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine nonarch_finset_sum_le abv hna Finset.univ _ hB_nn fun σ _ ↦ ?_
  rw [abv_sign_smul abv σ]
  simp only [Matrix.transpose_apply]
  refine (abv_prod_le abv Finset.univ _).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ ↦ abv.nonneg _) fun i _ ↦ hM i (σ i)

/-- **General nonarchimedean rowwise sup-norm determinant bound**:
$$\mathrm{abv}(\det M) \le \prod_{i=0}^{N-1} \sup_j \mathrm{abv}(M_{i, j}).$$ -/
theorem nonarch_det_le_prod_row_sup {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ)
    (hna : IsNonarchimedean abv) {N : ℕ} (M : Matrix (Fin N) (Fin N) R) :
    abv M.det ≤ ∏ i : Fin N, ⨆ j : Fin N, abv (M i j) := by
  refine nonarch_det_le_prod_row_bound abv hna M _ fun i j ↦ ?_
  exact le_ciSup (Finite.bddAbove_range (fun j : Fin N ↦ abv (M i j))) j

/-- **General nonarchimedean columnwise determinant bound**: if `abv (M i j) ≤ M_col j` for all
`i, j`, then `abv M.det ≤ ∏ j, M_col j`. -/
theorem nonarch_det_le_prod_col_bound {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ)
    (hna : IsNonarchimedean abv) {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (M_col : Fin N → ℝ)
    (hM : ∀ i j : Fin N, abv (M i j) ≤ M_col j) :
    abv M.det ≤ ∏ j : Fin N, M_col j := by
  rw [← Matrix.det_transpose]
  exact nonarch_det_le_prod_row_bound abv hna Mᵀ M_col fun j i ↦ hM i j

/-- **General nonarchimedean columnwise sup-norm determinant bound**. -/
theorem nonarch_det_le_prod_col_sup {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ)
    (hna : IsNonarchimedean abv) {N : ℕ} (M : Matrix (Fin N) (Fin N) R) :
    abv M.det ≤ ∏ j : Fin N, ⨆ i : Fin N, abv (M i j) := by
  rw [← Matrix.det_transpose]
  exact nonarch_det_le_prod_row_sup abv hna Mᵀ

/-- **Finite-place rowwise determinant bound over a number field**: for any finite place `v` of a
number field `K` and matrix $M \in M_N(K)$ with $\lvert M_{i, j} \rvert_v \le M_{\mathrm{row}}(i)$,
$$\lvert \det M \rvert_v \le \prod_{i=0}^{N-1} M_{\mathrm{row}}(i).$$ -/
theorem adicAbv_det_le_prod_row_bound {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (M : Matrix (Fin N) (Fin N) K)
    (M_row : Fin N → ℝ)
    (hM : ∀ i j : Fin N, NumberField.HeightOneSpectrum.adicAbv K v (M i j) ≤ M_row i) :
    NumberField.HeightOneSpectrum.adicAbv K v M.det ≤ ∏ i : Fin N, M_row i :=
  nonarch_det_le_prod_row_bound (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.adicAbv_add_le_max K v) M M_row hM

/-- **Finite-place rowwise supremum determinant bound over a number field**:
$$\lvert \det M \rvert_v \le \prod_{i=0}^{N-1} \sup_j \lvert M_{i, j} \rvert_v.$$ -/
theorem adicAbv_det_le_prod_row_sup {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (M : Matrix (Fin N) (Fin N) K) :
    NumberField.HeightOneSpectrum.adicAbv K v M.det ≤
      ∏ i : Fin N, ⨆ j : Fin N, NumberField.HeightOneSpectrum.adicAbv K v (M i j) :=
  nonarch_det_le_prod_row_sup (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.adicAbv_add_le_max K v) M

/-- **Finite-place columnwise determinant bound over a number field**. -/
theorem adicAbv_det_le_prod_col_bound {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (M : Matrix (Fin N) (Fin N) K)
    (M_col : Fin N → ℝ)
    (hM : ∀ i j : Fin N, NumberField.HeightOneSpectrum.adicAbv K v (M i j) ≤ M_col j) :
    NumberField.HeightOneSpectrum.adicAbv K v M.det ≤ ∏ j : Fin N, M_col j :=
  nonarch_det_le_prod_col_bound (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.adicAbv_add_le_max K v) M M_col hM

/-- **Finite-place columnwise supremum determinant bound over a number field**. -/
theorem adicAbv_det_le_prod_col_sup {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (M : Matrix (Fin N) (Fin N) K) :
    NumberField.HeightOneSpectrum.adicAbv K v M.det ≤
      ∏ j : Fin N, ⨆ i : Fin N, NumberField.HeightOneSpectrum.adicAbv K v (M i j) :=
  nonarch_det_le_prod_col_sup (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.adicAbv_add_le_max K v) M

/-- **General ultrametric Schwarz interpolation-determinant minorant**: for any nonarchimedean
absolute value `abv` on a commutative ring `R`, polynomials $P_0, \dots, P_{N-1} \in R[X]$ with
$\mathrm{abv}(\mathrm{coeff}_k(P_i)) \le C_i$, and nodes $z_0, \dots, z_{N-1} \in R$ with
$\mathrm{abv}(z_j) \le \rho \le 1$,
$$\mathrm{abv}\Bigl(\det_{i, j}\bigl(P_i(z_j)\bigr)\Bigr) \le
  \rho^{\binom{N}{2}} \prod_{i=0}^{N-1} C_i.$$ -/
theorem nonarch_det_poly_eval_le {R : Type*} [CommRing R] (abv : AbsoluteValue R ℝ)
    (hna : IsNonarchimedean abv) {N : ℕ} (P : Fin N → R[X]) (z : Fin N → R)
    (C : Fin N → ℝ) {ρ : ℝ}
    (hC : ∀ (i : Fin N) (k : ℕ), abv ((P i).coeff k) ≤ C i)
    (hz : ∀ j : Fin N, abv (z j) ≤ ρ) (hρ : ρ ≤ 1) :
    abv (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det ≤
      ρ ^ (N.choose 2) * ∏ i : Fin N, C i := by
  by_cases hN : N = 0
  · subst hN
    simpa using abv_one_le_one abv
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have hρ_nn : 0 ≤ ρ := (abv.nonneg (z ⟨0, hN_pos⟩)).trans (hz ⟨0, hN_pos⟩)
    have hC_nn : ∀ i : Fin N, 0 ≤ C i := fun i ↦ (abv.nonneg ((P i).coeff 0)).trans (hC i 0)
    have hB_nn : 0 ≤ ρ ^ (N.choose 2) * ∏ i : Fin N, C i :=
      mul_nonneg (pow_nonneg hρ_nn _) (Finset.prod_nonneg fun i _ ↦ hC_nn i)
    rw [det_poly_eval_eq_sum]
    refine nonarch_finset_sum_le abv hna Finset.univ _ hB_nn fun k _ ↦ ?_
    split_ifs with hk
    · rw [abv.map_mul]
      have hcoeff_bd : abv (∏ i : Fin N, (P i).coeff (k i).1) ≤ ∏ i : Fin N, C i :=
        (abv_prod_le abv Finset.univ _).trans
          (Finset.prod_le_prod₀ (fun i _ ↦ abv.nonneg _) fun i _ ↦ hC i (k i).1)
      have hmon_bd :
          abv (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1).det ≤
            ∏ i : Fin N, ρ ^ (k i).1 := by
        refine nonarch_det_le_prod_row_bound abv hna _ (fun i ↦ ρ ^ (k i).1) fun i j ↦ ?_
        simp only [Matrix.of_apply]
        exact (abv_pow_le abv (z j) (k i).1).trans
          (pow_le_pow_left₀ (abv.nonneg _) (hz j) (k i).1)
      have hpow_bd : ∏ i : Fin N, ρ ^ (k i).1 ≤ ρ ^ (N.choose 2) := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one hρ_nn hρ
          (choose_two_le_sum_of_injective (fun i ↦ (k i).1) hk)
      calc abv (∏ i : Fin N, (P i).coeff (k i).1) *
              abv (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1).det
          ≤ (∏ i : Fin N, C i) * ρ ^ (N.choose 2) :=
            mul_le_mul hcoeff_bd (hmon_bd.trans hpow_bd) (abv.nonneg _)
              (Finset.prod_nonneg fun i _ ↦ hC_nn i)
        _ = ρ ^ (N.choose 2) * ∏ i : Fin N, C i := mul_comm _ _
    · simpa only [map_zero] using hB_nn

/-- **Ultrametric Schwarz interpolation-determinant minorant over a number field**: for any finite
place `v` of `K`, polynomials $P_0, \dots, P_{N-1} \in K[X]$ with
$\lvert \mathrm{coeff}_k(P_i) \rvert_v \le C_i$, and nodes $z_0, \dots, z_{N-1} \in K$ with
$\lvert z_j \rvert_v \le \rho \le 1$,
$$\Bigl\lvert \det_{i, j}\bigl(P_i(z_j)\bigr) \Bigr\rvert_v \le
  \rho^{\binom{N}{2}} \prod_{i=0}^{N-1} C_i.$$ -/
theorem adicAbv_det_poly_eval_le {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (P : Fin N → K[X]) (z : Fin N → K)
    (C : Fin N → ℝ) {ρ : ℝ}
    (hC : ∀ (i : Fin N) (k : ℕ),
      NumberField.HeightOneSpectrum.adicAbv K v ((P i).coeff k) ≤ C i)
    (hz : ∀ j : Fin N, NumberField.HeightOneSpectrum.adicAbv K v (z j) ≤ ρ) (hρ : ρ ≤ 1) :
    NumberField.HeightOneSpectrum.adicAbv K v
        (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det ≤
      ρ ^ (N.choose 2) * ∏ i : Fin N, C i :=
  nonarch_det_poly_eval_le (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.adicAbv_add_le_max K v) P z C hC hz hρ

/-- **Integral-coefficient ultrametric Schwarz minorant over a number field**: when every $P_i$ has
$v$-integral coefficients ($\lvert \mathrm{coeff}_k(P_i) \rvert_v \le 1$),
$$\Bigl\lvert \det_{i, j}\bigl(P_i(z_j)\bigr) \Bigr\rvert_v \le \rho^{\binom{N}{2}}.$$ -/
theorem adicAbv_det_poly_eval_le_one {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (P : Fin N → K[X]) (z : Fin N → K)
    {ρ : ℝ}
    (hC : ∀ (i : Fin N) (k : ℕ),
      NumberField.HeightOneSpectrum.adicAbv K v ((P i).coeff k) ≤ 1)
    (hz : ∀ j : Fin N, NumberField.HeightOneSpectrum.adicAbv K v (z j) ≤ ρ) (hρ : ρ ≤ 1) :
    NumberField.HeightOneSpectrum.adicAbv K v
        (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det ≤
      ρ ^ (N.choose 2) := by
  simpa using adicAbv_det_poly_eval_le v P z (fun _ ↦ 1) hC hz hρ

/-- **Ultrametric Vandermonde minorant (pairwise form)**: if
$\lvert z_j - z_i \rvert_v \le \rho$ for all $0 \le i < j < N$, then
$$\lvert \det V(z) \rvert_v \le \rho^{\binom{N}{2}}.$$ -/
theorem adicAbv_det_vandermonde_le {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (z : Fin N → K) {ρ : ℝ}
    (hz : ∀ i j : Fin N, i < j →
      NumberField.HeightOneSpectrum.adicAbv K v (z j - z i) ≤ ρ) :
    NumberField.HeightOneSpectrum.adicAbv K v (Matrix.vandermonde z).det ≤ ρ ^ (N.choose 2) := by
  rw [Matrix.det_vandermonde]
  simp_rw [map_prod]
  have hle :
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
        NumberField.HeightOneSpectrum.adicAbv K v (z j - z i)) ≤
      ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, ρ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      (NumberField.HeightOneSpectrum.adicAbv K v).nonneg _) fun i _ ↦ ?_
    refine Finset.prod_le_prod₀ (fun _ _ ↦
      (NumberField.HeightOneSpectrum.adicAbv K v).nonneg _) fun j hj ↦ ?_
    exact hz i j (Finset.mem_Ioi.mp hj)
  refine hle.trans_eq ?_
  simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, card_pairs_lt]

/-- **Ultrametric Vandermonde minorant (centered form)**: if $\lvert z_j - z_0 \rvert_v \le \rho$
for all $j$, then $\lvert \det V(z) \rvert_v \le \rho^{\binom{N}{2}}$. -/
theorem adicAbv_det_vandermonde_le_of_sub {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (z : Fin N → K) (z₀ : K) {ρ : ℝ}
    (hz : ∀ j : Fin N, NumberField.HeightOneSpectrum.adicAbv K v (z j - z₀) ≤ ρ) :
    NumberField.HeightOneSpectrum.adicAbv K v (Matrix.vandermonde z).det ≤ ρ ^ (N.choose 2) := by
  refine adicAbv_det_vandermonde_le v z fun i j _ ↦ ?_
  have hsub : z j - z i = (z j - z₀) + (-(z i - z₀)) := by ring
  rw [hsub]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max K v _ _).trans (max_le (hz j) ?_)
  simpa only [AbsoluteValue.map_neg] using hz i

end UltrametricDet

section PadicInterpolation

/-- **Integer divisibility Schwarz minorant**: for any $p \in \mathbb{Z}$, $r \in \mathbb{N}$,
polynomials $P_0, \dots, P_{N-1} \in \mathbb{Z}[X]$, and nodes $z_0, \dots, z_{N-1} \in \mathbb{Z}$
with $p^r \mid z_j$ for all $j$,
$$p^{r \binom{N}{2}} \;\Big|\; \det_{i, j}\bigl(P_i(z_j)\bigr).$$ -/
theorem dvd_det_poly_eval_of_dvd (p : ℤ) (r : ℕ) {N : ℕ} (P : Fin N → ℤ[X]) (z : Fin N → ℤ)
    (hz : ∀ j : Fin N, p ^ r ∣ z j) :
    p ^ (r * N.choose 2) ∣ (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det := by
  classical
  rw [det_poly_eval_eq_sum]
  refine Finset.dvd_sum fun k _ ↦ ?_
  split_ifs with hk
  · refine dvd_mul_of_dvd_right ?_ _
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ ↦ ?_
    have hdvd_prod : p ^ (r * N.choose 2) ∣ ∏ i : Fin N, z (σ i) ^ (k i).1 := by
      have h1 : ∀ i : Fin N, p ^ (r * (k i).1) ∣ z (σ i) ^ (k i).1 := fun i ↦ by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd (hz (σ i)) (k i).1
      have h2 : (∏ i : Fin N, p ^ (r * (k i).1)) ∣ ∏ i : Fin N, z (σ i) ^ (k i).1 :=
        Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ h1 i
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] at h2
      exact (pow_dvd_pow p (Nat.mul_le_mul_left r
        (choose_two_le_sum_of_injective (fun i ↦ (k i).1) hk))).trans h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simpa [h, Matrix.transpose_apply] using hdvd_prod
  · exact dvd_zero _

/-- **$p$-adic integer interpolation-determinant minorant (divisibility form)**: if $p$ is prime,
$p^r \mid z_j$ for all $j$, and $\det_{i, j} P_i(z_j) \ne 0$, then
$$r \binom{N}{2} \le v_p\Bigl(\det_{i, j}\bigl(P_i(z_j)\bigr)\Bigr).$$ -/
theorem padicValInt_det_poly_eval_ge_of_dvd {p r N : ℕ} (hp : p.Prime)
    (P : Fin N → ℤ[X]) (z : Fin N → ℤ) (hz : ∀ j : Fin N, (p : ℤ) ^ r ∣ z j)
    (hdet : (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det ≠ 0) :
    r * N.choose 2 ≤ padicValInt p (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det := by
  have : Fact p.Prime := ⟨hp⟩
  exact ((padicValInt_dvd_iff (p := p) _ _).mp
    (dvd_det_poly_eval_of_dvd (p : ℤ) r P z hz)).resolve_left hdet

/-- **$p$-adic integer interpolation-determinant minorant**: if $p$ is prime,
$r \le v_p(z_j)$ whenever $z_j \ne 0$, and $\det_{i, j} P_i(z_j) \ne 0$, then
$$r \binom{N}{2} \le v_p\Bigl(\det_{i, j}\bigl(P_i(z_j)\bigr)\Bigr).$$ -/
theorem padicValInt_det_poly_eval_ge {p r N : ℕ} (hp : p.Prime)
    (P : Fin N → ℤ[X]) (z : Fin N → ℤ)
    (hz : ∀ j : Fin N, z j ≠ 0 → r ≤ padicValInt p (z j))
    (hdet : (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det ≠ 0) :
    r * N.choose 2 ≤ padicValInt p (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det := by
  have : Fact p.Prime := ⟨hp⟩
  refine padicValInt_det_poly_eval_ge_of_dvd hp P z (fun j ↦ ?_) hdet
  by_cases hj : z j = 0
  · simp [hj]
  · exact (padicValInt_dvd_iff (p := p) _ _).mpr (Or.inr (hz j hj))

private lemma le_padicValRat_finset_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (c : ℤ) (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0 → c ≤ padicValRat p (f i)) (hsum : ∑ i ∈ s, f i ≠ 0) :
    c ≤ padicValRat p (∑ i ∈ s, f i) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hsum
  | @insert a s has ih =>
    rw [Finset.sum_insert has] at hsum ⊢
    by_cases ha0 : f a = 0
    · rw [ha0, zero_add] at hsum ⊢
      exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hsum
    · by_cases hs0 : ∑ i ∈ s, f i = 0
      · simpa [hs0] using hf a (Finset.mem_insert_self a s) ha0
      · exact (le_min (hf a (Finset.mem_insert_self a s) ha0)
          (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hs0)).trans
          (padicValRat.min_le_padicValRat_add hsum)

private lemma padicValRat_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    rw [padicValRat.mul ha hs, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **$p$-adic rational interpolation-determinant minorant**: if $p$ is prime,
$c_i \le v_p(\mathrm{coeff}_k(P_i))$ whenever $\mathrm{coeff}_k(P_i) \ne 0$,
$r \le v_p(z_j)$ whenever $z_j \ne 0$ ($r \in \mathbb{N}$), and $\det_{i, j} P_i(z_j) \ne 0$, then
$$r \binom{N}{2} + \sum_{i=0}^{N-1} c_i \le v_p\Bigl(\det_{i, j}\bigl(P_i(z_j)\bigr)\Bigr).$$ -/
theorem padicValRat_det_poly_eval_ge {p r N : ℕ} (hp : p.Prime)
    (P : Fin N → ℚ[X]) (z : Fin N → ℚ) (c : Fin N → ℤ)
    (hC : ∀ (i : Fin N) (k : ℕ), (P i).coeff k ≠ 0 → c i ≤ padicValRat p ((P i).coeff k))
    (hz : ∀ j : Fin N, z j ≠ 0 → (r : ℤ) ≤ padicValRat p (z j))
    (hdet : (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det ≠ 0) :
    (r : ℤ) * (N.choose 2 : ℤ) + ∑ i : Fin N, c i ≤
      padicValRat p (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [det_poly_eval_eq_sum] at hdet ⊢
  refine le_padicValRat_finset_sum hp _ Finset.univ _ (fun k _ hk_ne ↦ ?_) hdet
  by_cases hk : Function.Injective fun i : Fin N ↦ (k i).1
  · simp only [hk, ↓reduceIte] at hk_ne ⊢
    obtain ⟨hcoeff_ne, hmon_ne⟩ := mul_ne_zero_iff.mp hk_ne
    have hcoeff_each : ∀ i : Fin N, (P i).coeff (k i).1 ≠ 0 := fun i ↦
      Finset.prod_ne_zero_iff.mp hcoeff_ne i (Finset.mem_univ i)
    have hval_coeff : ∑ i : Fin N, c i ≤ padicValRat p (∏ i : Fin N, (P i).coeff (k i).1) := by
      rw [padicValRat_finset_prod hp Finset.univ _ fun i _ ↦ hcoeff_each i]
      exact Finset.sum_le_sum fun i _ ↦ hC i (k i).1 (hcoeff_each i)
    have hval_mon :
        (r : ℤ) * (N.choose 2 : ℤ) ≤
          padicValRat p (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply] at hmon_ne ⊢
      refine le_padicValRat_finset_sum hp _ Finset.univ _ (fun σ _ hσ_ne ↦ ?_) hmon_ne
      have hsign_eq :
          Equiv.Perm.sign σ •
              ∏ i : Fin N, (Matrix.of fun i j : Fin N ↦ z j ^ (k i).1)ᵀ (σ i) i =
            (Equiv.Perm.sign σ : ℚ) * ∏ i : Fin N, z (σ i) ^ (k i).1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Matrix.transpose_apply]
      rw [hsign_eq] at hσ_ne ⊢
      have hprod_ne : ∏ i : Fin N, z (σ i) ^ (k i).1 ≠ 0 := (mul_ne_zero_iff.mp hσ_ne).2
      have hpow_ne : ∀ i : Fin N, z (σ i) ^ (k i).1 ≠ 0 := fun i ↦
        Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
      have hsign_val : padicValRat p (Equiv.Perm.sign σ : ℚ) = 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [padicValRat.mul (mul_ne_zero_iff.mp hσ_ne).1 hprod_ne, hsign_val, zero_add,
        padicValRat_finset_prod hp Finset.univ _ fun i _ ↦ hpow_ne i]
      have hterm_val : ∀ i : Fin N,
          ((r : ℤ) * ((k i).1 : ℤ)) ≤ padicValRat p (z (σ i) ^ (k i).1) := fun i ↦ by
        by_cases hki : (k i).1 = 0
        · simp [hki]
        · have hz_ne : z (σ i) ≠ 0 := fun hz0 ↦ hpow_ne i (by simp [hz0, hki])
          rw [padicValRat.pow, mul_comm ((k i).1 : ℤ)]
          exact mul_le_mul_of_nonneg_right (hz (σ i) hz_ne) (Nat.cast_nonneg _)
      have hsum_val :
          (∑ i : Fin N, (r : ℤ) * ((k i).1 : ℤ)) ≤
            ∑ i : Fin N, padicValRat p (z (σ i) ^ (k i).1) :=
        Finset.sum_le_sum fun i _ ↦ hterm_val i
      rw [← Finset.mul_sum] at hsum_val
      have hchooseZ : (N.choose 2 : ℤ) ≤ ∑ i : Fin N, ((k i).1 : ℤ) := by
        exact_mod_cast choose_two_le_sum_of_injective (fun i ↦ (k i).1) hk
      exact (mul_le_mul_of_nonneg_left hchooseZ (Nat.cast_nonneg r)).trans hsum_val
    rw [padicValRat.mul hcoeff_ne hmon_ne]
    linarith
  · simp only [hk, ↓reduceIte] at hk_ne
    exact absurd rfl hk_ne

/-- **$p$-adic rational interpolation-determinant minorant for integer polynomials**: if $p$ is
prime, $P_0, \dots, P_{N-1} \in \mathbb{Z}[X]$, $r \le v_p(z_j)$ whenever $z_j \ne 0$, and
$\det_{i, j} P_i(z_j) \ne 0$, then
$$r \binom{N}{2} \le v_p\Bigl(\det_{i, j}\bigl(P_i(z_j)\bigr)\Bigr).$$ -/
theorem padicValRat_det_intPoly_eval_ge {p r N : ℕ} (hp : p.Prime)
    (P : Fin N → ℤ[X]) (z : Fin N → ℚ)
    (hz : ∀ j : Fin N, z j ≠ 0 → (r : ℤ) ≤ padicValRat p (z j))
    (hdet : (Matrix.of fun i j : Fin N ↦
      ((P i).map (Int.castRingHom ℚ)).eval (z j)).det ≠ 0) :
    (r : ℤ) * (N.choose 2 : ℤ) ≤
      padicValRat p (Matrix.of fun i j : Fin N ↦
        ((P i).map (Int.castRingHom ℚ)).eval (z j)).det := by
  have : Fact p.Prime := ⟨hp⟩
  have h := padicValRat_det_poly_eval_ge hp (fun i ↦ (P i).map (Int.castRingHom ℚ)) z
    (fun _ ↦ 0) (fun i k _ ↦ by simp [padicValRat.of_int]) hz hdet
  simpa using h

/-- **Integer Vandermonde divisibility minorant**: if $p^r \mid z_j - z_i$ for all
$0 \le i < j < N$, then $p^{r \binom{N}{2}} \mid \det V(z)$. -/
theorem dvd_det_vandermonde_of_sub_dvd (p : ℤ) (r : ℕ) {N : ℕ} (z : Fin N → ℤ)
    (hz : ∀ i j : Fin N, i < j → p ^ r ∣ z j - z i) :
    p ^ (r * N.choose 2) ∣ (Matrix.vandermonde z).det := by
  rw [Matrix.det_vandermonde]
  have hdvd :
      (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, p ^ r) ∣
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z j - z i) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
      Finset.prod_dvd_prod_of_dvd _ _ fun j hj ↦ hz i j (Finset.mem_Ioi.mp hj)
  refine dvd_trans ?_ hdvd
  have heq : (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, p ^ r) = p ^ (r * N.choose 2) := by
    simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, card_pairs_lt, ← pow_mul]
  exact heq.symm.dvd

/-- **Exact $p$-adic valuation of an integer Vandermonde determinant**: if $p$ is prime and $z$ is
injective, then $v_p(\det V(z)) = \sum_{0 \le i < j < N} v_p(z_j - z_i)$. -/
theorem padicValInt_vandermonde_eq_sum {p N : ℕ} (hp : p.Prime) (z : Fin N → ℤ)
    (hz : Function.Injective z) :
    padicValInt p (Matrix.vandermonde z).det =
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, padicValInt p (z j - z i) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub_ne : ∀ i j : Fin N, j ∈ Finset.Ioi i → z j - z i ≠ 0 := fun i j hij h0 ↦
    (Finset.mem_Ioi.mp hij).ne' (hz (sub_eq_zero.mp h0))
  have hprod_ne : ∀ i : Fin N, ∏ j ∈ Finset.Ioi i, (z j - z i) ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hsub_ne i j hj
  have hrat := padicValRat_finset_prod hp Finset.univ
    (fun i : Fin N ↦ ((∏ j ∈ Finset.Ioi i, (z j - z i) : ℤ) : ℚ))
    (fun i _ ↦ Int.cast_ne_zero.mpr (hprod_ne i))
  have hrat_eq :
      padicValRat p (∏ i : Fin N, ((∏ j ∈ Finset.Ioi i, (z j - z i) : ℤ) : ℚ)) =
        (padicValInt p (Matrix.vandermonde z).det : ℤ) := by
    rw [← Int.cast_prod, ← Matrix.det_vandermonde, padicValRat.of_int]
  rw [hrat_eq] at hrat
  have hrhs :
      (∑ i : Fin N, padicValRat p ((∏ j ∈ Finset.Ioi i, (z j - z i) : ℤ) : ℚ)) =
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (padicValInt p (z j - z i) : ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.cast_prod, padicValRat_finset_prod hp _ _ fun j hj ↦
      Int.cast_ne_zero.mpr (hsub_ne i j hj)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact padicValRat.of_int
  rw [hrhs] at hrat
  exact_mod_cast hrat

/-- **$p$-adic valuation minorant for integer Vandermonde matrices**: if $p$ is prime, $z$ is
injective, and $r \le v_p(z_j - z_i)$ for all $0 \le i < j < N$, then
$$r \binom{N}{2} \le v_p(\det V(z)).$$ -/
theorem padicValInt_vandermonde_ge {p r N : ℕ} (hp : p.Prime) (z : Fin N → ℤ)
    (hz_inj : Function.Injective z)
    (hz : ∀ i j : Fin N, i < j → r ≤ padicValInt p (z j - z i)) :
    r * N.choose 2 ≤ padicValInt p (Matrix.vandermonde z).det := by
  rw [padicValInt_vandermonde_eq_sum hp z hz_inj]
  have hle :
      (∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, r) ≤
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, padicValInt p (z j - z i) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hz i j (Finset.mem_Ioi.mp hj)
  have hsum_eq : (∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, r) = r * N.choose 2 := by
    simp_rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul, card_pairs_lt, mul_comm]
  exact hsum_eq ▸ hle

/-- **Centered $p$-adic valuation minorant for integer Vandermonde matrices**: if $p$ is prime,
$z$ is injective, and $p^r \mid z_j - z_0$ for all $j$, then
$r \binom{N}{2} \le v_p(\det V(z))$. -/
theorem padicValInt_vandermonde_ge_of_sub_dvd {p r N : ℕ} (hp : p.Prime)
    (z : Fin N → ℤ) (z₀ : ℤ) (hz_inj : Function.Injective z)
    (hz : ∀ j : Fin N, (p : ℤ) ^ r ∣ z j - z₀) :
    r * N.choose 2 ≤ padicValInt p (Matrix.vandermonde z).det := by
  have : Fact p.Prime := ⟨hp⟩
  refine padicValInt_vandermonde_ge hp z hz_inj fun i j hij ↦ ?_
  have hdvd : (p : ℤ) ^ r ∣ z j - z i := by
    have hsub : z j - z i = (z j - z₀) - (z i - z₀) := by ring
    rw [hsub]
    exact dvd_sub (hz j) (hz i)
  have hne : z j - z i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij.ne' (hz_inj h)
  exact ((padicValInt_dvd_iff (p := p) _ _).mp hdvd).resolve_left hne

end PadicInterpolation

section BugeaudLaurentCore

private lemma exists_zmod_unit_rep {p m : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0)
    (hv : padicValRat p q = 0) :
    IsUnit (q.den : ZMod (p ^ m)) ∧ ∃ u : (ZMod (p ^ m))ˣ,
      (u : ZMod (p ^ m)) * (q.den : ZMod (p ^ m)) = (q.num : ZMod (p ^ m)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hn_num, hn_den⟩ := (padicValRat.eq_zero_iff hq).mp hv
  obtain ⟨ud, hud⟩ := (ZMod.isUnit_iff_coprime q.den (p ^ m)).mpr
    ((hp.coprime_iff_not_dvd.mpr hn_den).symm.pow_right m)
  have hu_abs : IsUnit ((q.num.natAbs : ℕ) : ZMod (p ^ m)) :=
    (ZMod.isUnit_iff_coprime q.num.natAbs (p ^ m)).mpr
      ((hp.coprime_iff_not_dvd.mpr hn_num).symm.pow_right m)
  obtain ⟨un, hun⟩ : IsUnit (q.num : ZMod (p ^ m)) := by
    rcases le_or_gt 0 q.num with hnn | hneg
    · rwa [← Int.natAbs_of_nonneg hnn, Int.cast_natCast]
    · rw [show q.num = -((q.num.natAbs : ℕ) : ℤ) by
        linarith [Int.ofNat_natAbs_of_nonpos hneg.le], Int.cast_neg, Int.cast_natCast]
      exact hu_abs.neg
  refine ⟨hud ▸ ud.isUnit, un * ud⁻¹, ?_⟩
  rw [Units.val_mul, hun, ← hud, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

private lemma zmod_unit_mul_rep {p m : ℕ} (hp : p.Prime) {x y : ℚ} (hx : x ≠ 0)
    (hvx : padicValRat p x = 0) (hy : y ≠ 0) (hvy : padicValRat p y = 0) {ux uy : (ZMod (p ^ m))ˣ}
    (hux : (ux : ZMod (p ^ m)) * (x.den : ZMod (p ^ m)) = (x.num : ZMod (p ^ m)))
    (huy : (uy : ZMod (p ^ m)) * (y.den : ZMod (p ^ m)) = (y.num : ZMod (p ^ m))) :
    (((ux * uy : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) * ((x * y).den : ZMod (p ^ m)) =
      ((x * y).num : ZMod (p ^ m)) := by
  have hrat_eq : ((x * y).num : ℚ) / ((x * y).den : ℚ) =
      ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    rw [Rat.num_div_den (x * y)]
    nth_rw 1 [← Rat.num_div_den x]
    nth_rw 1 [← Rat.num_div_den y]
    push_cast
    ring
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (x * y).den_nz)
    (Nat.cast_ne_zero.mpr (mul_ne_zero x.den_nz y.den_nz))] at hrat_eq
  have hcrossM := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ m)))
    (show (x * y).num * (x.den * y.den : ℕ) = x.num * y.num * (x * y).den by exact_mod_cast hrat_eq)
  push_cast at hcrossM
  rw [← hux, ← huy] at hcrossM
  rw [Units.val_mul]
  exact ((exists_zmod_unit_rep (m := m) hp hx hvx).1.mul
    (exists_zmod_unit_rep (m := m) hp hy hvy).1).mul_right_cancel (by linear_combination -hcrossM)

private lemma zmod_unit_pow_rep {p m : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0)
    (hvx : padicValRat p x = 0) {ux : (ZMod (p ^ m))ˣ}
    (hux : (ux : ZMod (p ^ m)) * (x.den : ZMod (p ^ m)) = (x.num : ZMod (p ^ m))) (n : ℕ) :
    (((ux ^ n : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) * ((x ^ n).den : ZMod (p ^ m)) =
      ((x ^ n).num : ZMod (p ^ m)) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp
  | succ n ih =>
    exact pow_succ ux n ▸ pow_succ x n ▸
      zmod_unit_mul_rep hp (pow_ne_zero n hx) (by rw [padicValRat.pow, hvx, mul_zero]) hx hvx ih hux

private lemma padicValRat_sub_one_ge_of_zmod_unit_eq_one {p m : ℕ} (hp : p.Prime) {q : ℚ}
    (hq : q ≠ 0) (hq1 : q ≠ 1) (hv : padicValRat p q = 0) {u : (ZMod (p ^ m))ˣ}
    (hu : (u : ZMod (p ^ m)) * (q.den : ZMod (p ^ m)) = (q.num : ZMod (p ^ m)))
    (hu1 : u = 1) :
    (m : ℤ) ≤ padicValRat p (q - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hndvd_den⟩ := (padicValRat.eq_zero_iff hq).mp hv
  have hnum_den : (q.num : ZMod (p ^ m)) = (q.den : ZMod (p ^ m)) := by
    simpa [hu1] using hu.symm
  have hdvd : ((p ^ m : ℕ) : ℤ) ∣ q.num - (q.den : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hnum_den, sub_self]
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have heq_div : q - 1 = ((q.num - (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) := by
    nth_rw 1 [← Rat.num_div_den q]
    field_simp [hdenQ]
    push_cast
    ring
  have hnumZ_ne : q.num - (q.den : ℤ) ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hq1 (by rw [heq_div, h0, Int.cast_zero, zero_div])
  rw [heq_div, padicValRat.div (Int.cast_ne_zero.mpr hnumZ_ne) hdenQ, padicValRat.of_int,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd_den, Nat.cast_zero, sub_zero]
  have hm_le : m ≤ padicValInt p (q.num - (q.den : ℤ)) :=
    ((padicValInt_dvd_iff (p := p) _ _).mp (by simpa using hdvd)).resolve_left hnumZ_ne
  exact_mod_cast hm_le

private lemma rat_pow_ne_one_of_ne_one_ne_neg_one {α : ℚ} (h1 : α ≠ 1) (hneg1 : α ≠ -1)
    {g : ℕ} (hg : 1 ≤ g) :
    α ^ g ≠ 1 := by
  intro heq
  have habs : |α| ^ g = 1 := by
    rw [← abs_pow, heq, abs_one]
  have h0 : 0 ≤ |α| := abs_nonneg α
  have hlt_or : |α| < 1 ∨ |α| = 1 ∨ 1 < |α| := lt_trichotomy |α| 1
  rcases hlt_or with hlt | heq1 | hgt
  · have : |α| ^ g < 1 ^ g := pow_lt_pow_left₀ hlt h0 (by omega)
    rw [one_pow] at this
    linarith
  · rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp heq1 with hpos | hneg
    · exact h1 hpos
    · exact hneg1 hneg
  · have : 1 ^ g < |α| ^ g := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    rw [one_pow] at this
    linarith

/-- **Existence of Bugeaud–Laurent multiplicative order exponent** (via Fermat's Little Theorem /
`ZMod` unit groups): for any prime $p$ and rational $p$-adic units $\alpha_1, \alpha_2 \in
\mathbb{Q} \setminus \{0, \pm 1\}$ ($v_p(\alpha_1) = v_p(\alpha_2) = 0$), there exists $g \ge 1$
with $g \mid p - 1$ ($1 \le g \le p - 1$) when $p \ge 3$, and $g \in \{1, 2\}$ when $p = 2$, such
that `Rat.HasBugeaudLaurentOrder p g α₁ α₂`. -/
theorem exists_bugeaudLaurent_order_exponent {p : ℕ} (hp : p.Prime) {α₁ α₂ : ℚ}
    (h₁ : α₁ ≠ 0) (h₁_one : α₁ ≠ 1) (h₁_neg : α₁ ≠ -1) (hv₁ : padicValRat p α₁ = 0)
    (h₂ : α₂ ≠ 0) (h₂_one : α₂ ≠ 1) (h₂_neg : α₂ ≠ -1) (hv₂ : padicValRat p α₂ = 0) :
    ∃ g : ℕ, 1 ≤ g ∧ (3 ≤ p → g ∣ p - 1 ∧ g ≤ p - 1) ∧ (p = 2 → g = 1 ∨ g = 2) ∧
      Rat.HasBugeaudLaurentOrder p g α₁ α₂ := by
  let m : ℕ := if p = 2 then 2 else 1
  let E : ℕ := if p = 2 then 2 else p - 1
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨_, u₁, hu₁⟩ := exists_zmod_unit_rep (m := m) hp h₁ hv₁
  obtain ⟨_, u₂, hu₂⟩ := exists_zmod_unit_rep (m := m) hp h₂ hv₂
  have hcard : Fintype.card (ZMod (p ^ m))ˣ = E := by
    rw [ZMod.card_units_eq_totient]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [m, E, ↓reduceIte]
      decide
    · simp only [m, E, hp2, ↓reduceIte]
      rw [Nat.totient_prime_pow_succ hp 0, pow_zero, one_mul]
  have hord₁ : orderOf u₁ ∣ E := hcard ▸ orderOf_dvd_card
  have hord₂ : orderOf u₂ ∣ E := hcard ▸ orderOf_dvd_card
  let g : ℕ := Nat.lcm (orderOf u₁) (orderOf u₂)
  have hE_pos : 0 < E := by
    by_cases hp2 : p = 2
    · simp [E, hp2]
    · have hp_ge : 3 ≤ p := hp.two_le.lt_or_eq.elim (fun h ↦ h) (fun h ↦ absurd h.symm hp2)
      simp only [E, hp2, ↓reduceIte]
      omega
  have hg_dvd_E : g ∣ E := Nat.lcm_dvd hord₁ hord₂
  have hord₁_pos : 0 < orderOf u₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hord₁
    omega
  have hord₂_pos : 0 < orderOf u₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hord₂
    omega
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hord₁_pos.ne' hord₂_pos.ne')
  have hu₁_pow : u₁ ^ g = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
  have hu₂_pow : u₂ ^ g = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  have hv₁_pow : (m : ℤ) ≤ padicValRat p (α₁ ^ g - 1) :=
    padicValRat_sub_one_ge_of_zmod_unit_eq_one hp (pow_ne_zero g h₁)
      (rat_pow_ne_one_of_ne_one_ne_neg_one h₁_one h₁_neg hg_pos)
      (by rw [padicValRat.pow, hv₁, mul_zero])
      (zmod_unit_pow_rep hp h₁ hv₁ hu₁ g) hu₁_pow
  have hv₂_pow : (m : ℤ) ≤ padicValRat p (α₂ ^ g - 1) :=
    padicValRat_sub_one_ge_of_zmod_unit_eq_one hp (pow_ne_zero g h₂)
      (rat_pow_ne_one_of_ne_one_ne_neg_one h₂_one h₂_neg hg_pos)
      (by rw [padicValRat.pow, hv₂, mul_zero])
      (zmod_unit_pow_rep hp h₂ hv₂ hu₂ g) hu₂_pow
  refine ⟨g, hg_pos, ?_, ?_, ?_⟩
  · intro hp3
    have hp2 : p ≠ 2 := by omega
    have hg_dvd : g ∣ p - 1 := by simpa [E, hp2] using hg_dvd_E
    exact ⟨hg_dvd, Nat.le_of_dvd (by omega) hg_dvd⟩
  · intro hp2
    have hg_dvd : g ∣ 2 := by simpa [E, hp2] using hg_dvd_E
    exact (Nat.dvd_prime Nat.prime_two).mp hg_dvd
  · rw [Rat.hasBugeaudLaurentOrder_iff]
    refine ⟨hg_pos, fun hp3 ↦ ?_, fun hp2 ↦ ?_⟩
    · have hp2 : p ≠ 2 := by omega
      have hm1 : m = 1 := by simp [m, hp2]
      rw [hm1, Nat.cast_one] at hv₁_pow hv₂_pow
      exact ⟨hv₁_pow, hv₂_pow⟩
    · have hm2 : m = 2 := by simp [m, hp2]
      rw [hm2, Nat.cast_ofNat, hp2] at hv₁_pow hv₂_pow
      exact ⟨hv₁_pow, hv₂_pow⟩

/-- **Order exponent selection for multiplicatively independent rational $p$-adic units**. -/
theorem exists_bugeaudLaurent_order_exponent_of_isMulIndepPair {p : ℕ} (hp : p.Prime)
    {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0)
    (hindep : Rat.IsMulIndepPair α₁ α₂) :
    ∃ g : ℕ, 1 ≤ g ∧ (3 ≤ p → g ∣ p - 1 ∧ g ≤ p - 1) ∧ (p = 2 → g = 1 ∨ g = 2) ∧
      Rat.HasBugeaudLaurentOrder p g α₁ α₂ :=
  exists_bugeaudLaurent_order_exponent hp hindep.ne_zero_left hindep.ne_one_left
    hindep.ne_neg_one_left hv₁ hindep.ne_zero_right hindep.ne_one_right hindep.ne_neg_one_right hv₂

/-- **Order exponent selection for integer $p$-adic units** ($\lvert \alpha_i \rvert \ne 1$,
$p \nmid \alpha_i$). -/
theorem exists_bugeaudLaurent_order_exponent_int {p : ℕ} (hp : p.Prime) {α₁ α₂ : ℤ}
    (h₁ : ¬ (p : ℤ) ∣ α₁) (h₁_abs : |α₁| ≠ 1)
    (h₂ : ¬ (p : ℤ) ∣ α₂) (h₂_abs : |α₂| ≠ 1) :
    ∃ g : ℕ, 1 ≤ g ∧ (3 ≤ p → g ∣ p - 1 ∧ g ≤ p - 1) ∧ (p = 2 → g = 1 ∨ g = 2) ∧
      Rat.HasBugeaudLaurentOrder p g (α₁ : ℚ) (α₂ : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha₁ : α₁ ≠ 0 := fun h0 ↦ h₁ (h0 ▸ dvd_zero _)
  have ha₂ : α₂ ≠ 0 := fun h0 ↦ h₂ (h0 ▸ dvd_zero _)
  have hv₁ : padicValRat p (α₁ : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h₁, Nat.cast_zero]
  have hv₂ : padicValRat p (α₂ : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h₂, Nat.cast_zero]
  refine exists_bugeaudLaurent_order_exponent hp (Int.cast_ne_zero.mpr ha₁)
    (fun h ↦ h₁_abs (by rw [show α₁ = 1 from Int.cast_injective h]; simp))
    (fun h ↦ h₁_abs (by rw [show α₁ = -1 from Int.cast_injective h]; simp)) hv₁
    (Int.cast_ne_zero.mpr ha₂)
    (fun h ↦ h₂_abs (by rw [show α₂ = 1 from Int.cast_injective h]; simp))
    (fun h ↦ h₂_abs (by rw [show α₂ = -1 from Int.cast_injective h]; simp)) hv₂

private lemma bugeaudLaurentRHS_mono_degree {p g₁ g₂ : ℕ} (hp : 2 ≤ p) (hg : g₁ ≤ g₂)
    {A₁ A₂ : ℝ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (b₁ b₂ : ℕ) :
    Real.bugeaudLaurentRHS p g₁ A₁ A₂ b₁ b₂ ≤ Real.bugeaudLaurentRHS p g₂ A₁ A₂ b₁ b₂ := by
  rw [Real.bugeaudLaurentRHS_def, Real.bugeaudLaurentRHS_def]
  have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have _hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hlog₁_nn : 0 ≤ Real.log A₁ := Real.log_nonneg hA₁
  have hlog₂_nn : 0 ≤ Real.log A₂ := Real.log_nonneg hA₂
  gcongr

/-- **Sharp odd-prime integer-base Bugeaud–Laurent bound (with chosen divisor $g \mid p - 1$)**:
for any odd prime $p \ge 3$ and multiplicatively independent integers $\alpha_1, \alpha_2$ coprime
to $p$, there exists $1 \le g \le p - 1$ dividing $p - 1$ such that
$$v_p(\alpha_1^{b_1} - \alpha_2^{b_2}) \le B_{\mathrm{BL}}(p, g, A_1, A_2, b_1, b_2).$$ -/
theorem exists_bugeaudLaurent_oddPrime_int_bound
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (α₁ α₂ : ℤ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (h₁ : ¬ (p : ℤ) ∣ α₁) (h₂ : ¬ (p : ℤ) ∣ α₂)
    (hindep : Rat.IsMulIndepPair (α₁ : ℚ) (α₂ : ℚ))
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Real.log |(α₁ : ℝ)|) (Real.log p) ≤ Real.log A₁)
    (hA₂ : max (Real.log |(α₂ : ℝ)|) (Real.log p) ≤ Real.log A₂) :
    ∃ g : ℕ, 1 ≤ g ∧ g ∣ p - 1 ∧ g ≤ p - 1 ∧
      (padicValInt p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS p g A₁ A₂ b₁ b₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hv₁ : padicValRat p (α₁ : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h₁, Nat.cast_zero]
  have hv₂ : padicValRat p (α₂ : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h₂, Nat.cast_zero]
  obtain ⟨g, hg_pos, hg_odd, _, hord⟩ :=
    exists_bugeaudLaurent_order_exponent_of_isMulIndepPair hp hv₁ hv₂ hindep
  obtain ⟨hg_dvd, hg_le⟩ := hg_odd hp3
  have hval_cast :
      (padicValInt p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) =
        (padicValRat p ((α₁ : ℚ) ^ b₁ - (α₂ : ℚ) ^ b₂) : ℝ) := by
    have hq : ((α₁ ^ b₁ - α₂ ^ b₂ : ℤ) : ℚ) = (α₁ : ℚ) ^ b₁ - (α₂ : ℚ) ^ b₂ := by
      push_cast
      rfl
    rw [← hq, padicValRat.of_int, Int.cast_natCast]
  refine ⟨g, hg_pos, hg_dvd, hg_le, ?_⟩
  rw [hval_cast]
  exact Rat.bugeaudLaurent_padicLogarithms hp (α₁ : ℚ) (α₂ : ℚ) b₁ b₂ A₁ A₂
    hv₁ hv₂ hindep hb₁ hb₂ hord hA₁_gt hA₂_gt
    (by rwa [Rat.logHeight₁_intCast]) (by rwa [Rat.logHeight₁_intCast])

/-- **Unconditional odd-prime integer-base Bugeaud–Laurent bound**: for any odd prime $p \ge 3$
and multiplicatively independent integers $\alpha_1, \alpha_2$ with $p \nmid \alpha_1$ and
$p \nmid \alpha_2$, without requiring an explicit order hypothesis `HasBugeaudLaurentOrder`,
$$v_p(\alpha_1^{b_1} - \alpha_2^{b_2}) \le B_{\mathrm{BL}}(p, p - 1, A_1, A_2, b_1, b_2).$$ -/
theorem bugeaudLaurent_oddPrime_int_bound
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (α₁ α₂ : ℤ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (h₁ : ¬ (p : ℤ) ∣ α₁) (h₂ : ¬ (p : ℤ) ∣ α₂)
    (hindep : Rat.IsMulIndepPair (α₁ : ℚ) (α₂ : ℚ))
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Real.log |(α₁ : ℝ)|) (Real.log p) ≤ Real.log A₁)
    (hA₂ : max (Real.log |(α₂ : ℝ)|) (Real.log p) ≤ Real.log A₂) :
    (padicValInt p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤
      Real.bugeaudLaurentRHS p (p - 1) A₁ A₂ b₁ b₂ := by
  obtain ⟨g, _, _, hg_le, hbd⟩ := exists_bugeaudLaurent_oddPrime_int_bound hp hp3 α₁ α₂ b₁ b₂
    A₁ A₂ h₁ h₂ hindep hb₁ hb₂ hA₁_gt hA₂_gt hA₁ hA₂
  exact hbd.trans (bugeaudLaurentRHS_mono_degree (by omega) hg_le hA₁_gt.le hA₂_gt.le b₁ b₂)

/-- **Unconditional odd-prime rational-base Bugeaud–Laurent bound**: for any odd prime $p \ge 3$
and multiplicatively independent rational $p$-adic units $\alpha_1, \alpha_2$
($v_p(\alpha_1) = v_p(\alpha_2) = 0$),
$$v_p(\alpha_1^{b_1} - \alpha_2^{b_2}) \le B_{\mathrm{BL}}(p, p - 1, A_1, A_2, b_1, b_2).$$ -/
theorem bugeaudLaurent_oddPrime_rat_bound
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0)
    (hindep : Rat.IsMulIndepPair α₁ α₂)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂) :
    (padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤
      Real.bugeaudLaurentRHS p (p - 1) A₁ A₂ b₁ b₂ := by
  obtain ⟨g, _, hg_odd, _, hord⟩ :=
    exists_bugeaudLaurent_order_exponent_of_isMulIndepPair hp hv₁ hv₂ hindep
  have hbd := Rat.bugeaudLaurent_padicLogarithms hp α₁ α₂ b₁ b₂ A₁ A₂ hv₁ hv₂ hindep hb₁ hb₂
    hord hA₁_gt hA₂_gt hA₁ hA₂
  exact hbd.trans (bugeaudLaurentRHS_mono_degree (by omega) (hg_odd hp3).2
    hA₁_gt.le hA₂_gt.le b₁ b₂)

/-- **$2$-adic Bugeaud–Laurent bound for differences of odd integer powers** in `LinearFormsCore`:
$$v_2(\alpha_1^{b_1} - \alpha_2^{b_2}) \le B_{\mathrm{BL}}(2, 1, A_1, A_2, b_1, b_2).$$ -/
theorem bugeaudLaurent_twoAdic_diff_bound
    (α₁ α₂ : ℤ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (h₁ : ¬ (2 : ℤ) ∣ α₁) (h₂ : ¬ (2 : ℤ) ∣ α₂)
    (hindep : Rat.IsMulIndepPair (α₁ : ℚ) (α₂ : ℚ))
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Real.log |(α₁ : ℝ)|) (Real.log 2) ≤ Real.log A₁)
    (hA₂ : max (Real.log |(α₂ : ℝ)|) (Real.log 2) ≤ Real.log A₂) :
    (padicValInt 2 (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS 2 1 A₁ A₂ b₁ b₂ :=
  Int.bugeaudLaurent_twoAdic_g_one α₁ α₂ b₁ b₂ A₁ A₂ h₁ h₂ hindep hb₁ hb₂ hA₁_gt hA₂_gt hA₁ hA₂

/-- **$2$-adic Bugeaud–Laurent bound for sums of odd integer powers** in `LinearFormsCore`:
$$v_2(\alpha_1^{b_1} + \alpha_2^{b_2}) \le B_{\mathrm{BL}}(2, 1, A_1, A_2, b_1, b_2).$$ -/
theorem bugeaudLaurent_twoAdic_sum_bound
    (α₁ α₂ : ℤ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (h₁ : ¬ (2 : ℤ) ∣ α₁) (h₂ : ¬ (2 : ℤ) ∣ α₂)
    (hindep : Rat.IsMulIndepPair (α₁ : ℚ) (α₂ : ℚ))
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Real.log |(α₁ : ℝ)|) (Real.log 2) ≤ Real.log A₁)
    (hA₂ : max (Real.log |(α₂ : ℝ)|) (Real.log 2) ≤ Real.log A₂) :
    (padicValInt 2 (α₁ ^ b₁ + α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS 2 1 A₁ A₂ b₁ b₂ :=
  Int.bugeaudLaurent_twoAdic_add_g_one α₁ α₂ b₁ b₂ A₁ A₂ h₁ h₂ hindep hb₁ hb₂
    hA₁_gt hA₂_gt hA₁ hA₂

/-- **$2$-adic Bugeaud–Laurent bound for differences of rational $2$-adic unit powers** in
`LinearFormsCore`:
$$v_2(\alpha_1^{b_1} - \alpha_2^{b_2}) \le B_{\mathrm{BL}}(2, 1, A_1, A_2, b_1, b_2).$$ -/
theorem bugeaudLaurent_twoAdic_rat_diff_bound
    (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (hv₁ : padicValRat 2 α₁ = 0) (hv₂ : padicValRat 2 α₂ = 0)
    (hindep : Rat.IsMulIndepPair α₁ α₂)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log 2) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log 2) ≤ Real.log A₂) :
    (padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS 2 1 A₁ A₂ b₁ b₂ :=
  Rat.bugeaudLaurent_twoAdic_g_one α₁ α₂ b₁ b₂ A₁ A₂ hv₁ hv₂ hindep hb₁ hb₂ hA₁_gt hA₂_gt hA₁ hA₂

end BugeaudLaurentCore

section NonDegenerateWitnesses

example :
    (padicValInt 3 ((Matrix.of fun i j : Fin 2 ↦
      (if i = 0 then (1 : ℤ[X]) else Polynomial.X).eval (![0, 3] j)).det)) ≥
      1 * (2 : ℕ).choose 2 := by
  refine padicValInt_det_poly_eval_ge_of_dvd Nat.prime_three
    (fun i ↦ if i = 0 then 1 else Polynomial.X) ![0, 3]
    (fun j ↦ by fin_cases j <;> norm_num) ?_
  rw [Matrix.det_fin_two]
  norm_num

example :
    1 * (2 : ℕ).choose 2 ≤
      padicValInt 2 (Matrix.vandermonde ![1, 3]).det := by
  refine padicValInt_vandermonde_ge Nat.prime_two ![1, 3] (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all) ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValInt 2 2 = 1 := by simpa using padicValInt.self (p := 2) (by norm_num)
  omega

example :
    (padicValInt 5 ((2 : ℤ) ^ 2 - (7 : ℤ) ^ 3) : ℝ) ≤
      Real.bugeaudLaurentRHS 5 (5 - 1) 5 7 2 3 := by
  refine bugeaudLaurent_oddPrime_int_bound Nat.prime_five (by norm_num) 2 7 2 3 5 7
    (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · exact Rat.isMulIndepPair_intCast_of_exists_prime_dvd (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨2, Nat.prime_two, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · norm_num
    exact Real.log_le_log (by norm_num) (by norm_num)
  · norm_num
    exact Real.log_le_log (by norm_num) (by norm_num)

example :
    (padicValInt 2 ((5 : ℤ) ^ 1 + (9 : ℤ) ^ 1) : ℝ) ≤
      Real.bugeaudLaurentRHS 2 1 5 9 1 1 := by
  refine bugeaudLaurent_twoAdic_sum_bound 5 9 1 1 5 9 (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · exact Rat.isMulIndepPair_intCast_of_exists_prime_dvd (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨5, Nat.prime_five, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · norm_num
    exact Real.log_le_log (by norm_num) (by norm_num)
  · norm_num
    exact Real.log_le_log (by norm_num) (by norm_num)

example (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    NumberField.HeightOneSpectrum.adicAbv ℚ v
        (Matrix.of fun i j : Fin 2 ↦
          (if i = 0 then (1 : ℚ[X]) else Polynomial.X).eval (![0, 2] j)).det ≤
      (1 : ℝ) ^ ((2 : ℕ).choose 2) := by
  refine adicAbv_det_poly_eval_le_one v (fun i ↦ if i = 0 then 1 else Polynomial.X) ![0, 2]
    ?_ ?_ le_rfl
  · intro i k
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero,
      Polynomial.coeff_one, Polynomial.coeff_X] <;> split_ifs <;> simp
  · intro j
    fin_cases j
    · simp
    · simpa using NumberField.HeightOneSpectrum.adicAbv_intCast_le_one ℚ v 2

end NonDegenerateWitnesses

end PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore
