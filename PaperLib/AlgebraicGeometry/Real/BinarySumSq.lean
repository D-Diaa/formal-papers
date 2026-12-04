module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.Algebra.Polynomial.RealNonnegative
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Hilbert Diagonalization, Binary Forms, Markov–Lukács, and Bivariate Lawrence Prisms

Pure-formalizations under standard Lean axioms of four sum-of-squares representation theorems over
`ℝ`:

1. **Hilbert quadratic diagonalization**: nonnegative real quadratic forms on finite-dimensional
   spaces and nonnegative homogeneous degree-`2` polynomials in `n` variables.
2. **Univariate and homogeneous binary two-square theorems** with sharp degree bounds.
3. **Markov–Lukács on `[a₀, a₁]`** (univariate and homogeneous binary) and the **quadratic
   two-interval theorem** on `[a₀, a₁] ∪ [a₂, a₃]`.
4. **Four-square theorem on two-dimensional Lawrence prisms** `A(Y) + 2 B(Y) X + C(Y) X²`.

## Main declarations

* `QuadraticForm.exists_sum_sq_dual_of_nonneg`, `QuadraticForm.nonneg_iff_exists_sum_sq_dual`,
  `MvPolynomial.isHomogeneous_two_eval_nonneg_iff_exists_sum_sq`
* `Polynomial.eval_nonneg_iff_exists_sq_add_sq`,
  `MvPolynomial.isHomogeneous_two_mul_eval_nonneg_tfae`,
  `MvPolynomial.isHomogeneous_two_mul_eval_nonneg_iff_exists_sq_add_sq`
* `Polynomial.eval_nonneg_Icc_iff_exists_markovLukacs`,
  `MvPolynomial.isHomogeneous_two_mul_eval_nonneg_Icc_iff_exists_markovLukacs`,
  `MvPolynomial.isHomogeneous_two_mul_eval_nonneg_Icc_iff_exists_sum_sq`,
  `Polynomial.eval_nonneg_union_Icc_iff_of_natDegree_le_two`
* `Polynomial.lawrencePrism_nonneg_tfae`, `Polynomial.lawrencePrism_nonneg_iff_exists_sum_four_sq`
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

/-! ### Part 1: Hilbert Quadratic Diagonalization -/

namespace QuadraticForm

/-- **Hilbert diagonalization of nonnegative real quadratic forms**: every quadratic form `Q` on a
finite-dimensional real vector space `V` satisfying `0 ≤ Q v` for all `v` is a sum of
`Module.finrank ℝ V` squares of linear functionals on `V`. -/
theorem exists_sum_sq_dual_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : ∀ v : V, 0 ≤ Q v) :
    ∃ ℓ : Fin (Module.finrank ℝ V) → Module.Dual ℝ V,
      ∀ v : V, Q v = ∑ i, (ℓ i v) ^ 2 := by
  obtain ⟨w, ⟨iso⟩⟩ := Q.equivalent_weightedSumSquares
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by
    have h := hQ (iso.symm (Pi.single i 1))
    rw [← iso.map_app, iso.apply_symm_apply, QuadraticMap.weightedSumSquares_apply] at h
    have hsingle : (∑ j, w j • (Pi.single i (1 : ℝ) j * Pi.single i (1 : ℝ) j)) = w i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rwa [hsingle] at h
  refine ⟨fun i ↦ Real.sqrt (w i) • (LinearMap.proj i).comp iso.toLinearEquiv.toLinearMap,
    fun v ↦ ?_⟩
  rw [← iso.map_app v, QuadraticMap.weightedSumSquares_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change w i * (iso v i * iso v i) = (Real.sqrt (w i) * iso v i) ^ 2
  rw [mul_pow, Real.sq_sqrt (hw i), sq]

/-- A real quadratic form on a finite-dimensional real vector space `V` is everywhere nonnegative
iff it is a sum of `Module.finrank ℝ V` squares of linear functionals on `V`. -/
theorem nonneg_iff_exists_sum_sq_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) :
    (∀ v : V, 0 ≤ Q v) ↔
      ∃ ℓ : Fin (Module.finrank ℝ V) → Module.Dual ℝ V,
        ∀ v : V, Q v = ∑ i, (ℓ i v) ^ 2 :=
  ⟨Q.exists_sum_sq_dual_of_nonneg, fun ⟨ℓ, hℓ⟩ v ↦ by
    rw [hℓ v]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _⟩

end QuadraticForm

namespace MvPolynomial

private lemma exists_pair_of_degree_eq_two {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree = 2) :
    ∃ a b : Fin n, m = Finsupp.single a 1 + Finsupp.single b 1 := by
  have hsum : ∑ i ∈ m.support, m i = 2 := hm
  have hne : m.support.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum
  obtain ⟨a, ha⟩ := hne
  have ha1 : 1 ≤ m a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  let m' : Fin n →₀ ℕ := m - Finsupp.single a 1
  have hm_eq : m' + Finsupp.single a 1 = m := by
    ext i; by_cases hia : i = a
    · subst hia; simp [m']; omega
    · simp [m', Finsupp.single_eq_of_ne hia]
  have hm'_sum : ∑ i ∈ m'.support, m' i = 1 := by
    have hw := congrArg Finsupp.degree hm_eq
    rw [map_add, hm] at hw
    have hs : (Finsupp.single a 1 : Fin n →₀ ℕ).degree = 1 := by
      change (Finsupp.single a 1).sum (fun _ k ↦ k) = 1; exact Finsupp.sum_single_index rfl
    change (∑ i ∈ m'.support, m' i) + (Finsupp.single a 1 : Fin n →₀ ℕ).degree = 2 at hw
    omega
  have hne' : m'.support.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hm'_sum
  obtain ⟨b, hb⟩ := hne'
  have hb1 : m' b = 1 := by
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
    have := Finset.single_le_sum (f := fun i ↦ m' i) (fun _ _ ↦ Nat.zero_le _) hb
    omega
  have hm'_eq : m' = Finsupp.single b 1 := by
    ext i; by_cases hib : i = b
    · simp [hib, hb1]
    · simp only [Finsupp.single_eq_of_ne hib]; by_contra hi0
      have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ m' j)
        (show {b, i} ⊆ m'.support from fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hb
          · exact Finsupp.mem_support_iff.mpr hi0)
      rw [Finset.sum_pair (Ne.symm hib)] at hle
      have := Nat.pos_of_ne_zero hi0; omega
  exact ⟨a, b, by rw [← hm_eq, hm'_eq, add_comm]⟩

private lemma isHomogeneous_two_eq_sum_matrix {n : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (hF : F.IsHomogeneous 2) :
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if i = j then F.coeff (Finsupp.single i 2)
      else (1 / 2 : ℝ) * F.coeff (Finsupp.single i 1 + Finsupp.single j 1)
    F = ∑ i : Fin n, ∑ j : Fin n, C (M i j) * X i * X j := by
  intro M; ext m
  have hterm : ∀ i j : Fin n,
      (C (M i j) * X i * X j : MvPolynomial (Fin n) ℝ) =
        monomial (Finsupp.single i 1 + Finsupp.single j 1) (M i j) := fun i j ↦ by
    rw [mul_assoc, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
  simp_rw [hterm, coeff_sum, coeff_monomial]
  by_cases hm : m.degree = 2
  · obtain ⟨a, b, rfl⟩ := exists_pair_of_degree_eq_two hm
    have hpair : ∀ i j : Fin n,
        Finsupp.single i 1 + Finsupp.single j 1 = Finsupp.single a 1 + Finsupp.single b 1 ↔
          (i = a ∧ j = b) ∨ (i = b ∧ j = a) := fun i j ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact add_comm _ _⟩
      have hmem : ∀ k : Fin n, 1 ≤ (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) k →
          k = a ∨ k = b := fun k hk ↦ by
        by_contra hne; push Not at hne
        simp [Finsupp.single_eq_of_ne hne.1, Finsupp.single_eq_of_ne hne.2] at hk
      have hi := hmem i (by rw [← h, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
      have hj := hmem j (by rw [← h, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
      rcases hi with hia | hib <;> rcases hj with hja | hjb
      · rw [hia, hja] at h; by_cases hab : a = b
        · exact Or.inl ⟨hia, hja.trans hab⟩
        · have h2 := congrFun (congrArg DFunLike.coe h) a; simp [Finsupp.single_eq_of_ne hab] at h2
      · exact Or.inl ⟨hia, hjb⟩
      · exact Or.inr ⟨hib, hja⟩
      · rw [hib, hjb] at h; by_cases hab : a = b
        · exact Or.inl ⟨hib.trans hab.symm, hjb⟩
        · have h2 := congrFun (congrArg DFunLike.coe h) b
          simp [Finsupp.single_eq_of_ne (Ne.symm hab)] at h2
    simp_rw [hpair]
    by_cases hab : a = b
    · subst hab
      have h2 : Finsupp.single a 1 + Finsupp.single a 1 = Finsupp.single a 2 := by
        ext k; simp [Finsupp.single_apply]; split_ifs <;> omega
      rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hia])
        (by simp), Finset.sum_eq_single a (fun _ _ hja ↦ by simp [hja]) (by simp)]
      simp [M, h2]
    · have hinner : ∀ i : Fin n,
          (∑ j : Fin n, if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then M i j else 0) =
            if i = a then M a b else if i = b then M b a else 0 := fun i ↦ by
        by_cases hia : i = a
        · subst hia; rw [ite_eq_left rfl, Finset.sum_eq_single b (fun _ _ h ↦ by simp [h, hab])
            (by simp)]; simp
        · by_cases hib : i = b
          · subst hib; rw [ite_eq_right hia, ite_eq_left rfl,
              Finset.sum_eq_single a (fun _ _ h ↦ by simp [h, Ne.symm hab]) (by simp)]; simp
          · rw [ite_eq_right hia, ite_eq_right hib]
            exact Finset.sum_eq_zero fun _ _ ↦ by simp [hia, hib]
      simp_rw [hinner]
      rw [Finset.sum_eq_add a b hab (by rintro i _ ⟨hia, hib⟩; simp [hia, hib]) (by simp) (by simp)]
      simp only [M, Matrix.of_apply, ite_eq_right hab, ite_eq_right (Ne.symm hab), ite_true,
        add_comm (Finsupp.single b 1)]
      ring
  · rw [hF.coeff_eq_zero hm]; symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right]; intro heq; apply hm
    have hdeg1 : ∀ k : Fin n, (Finsupp.single k 1 : Fin n →₀ ℕ).degree = 1 := fun k ↦ by
      change (Finsupp.single k 1).sum (fun _ v ↦ v) = 1; exact Finsupp.sum_single_index rfl
    rw [← heq, map_add, hdeg1, hdeg1]

/-- A homogeneous degree-`2` polynomial `F : MvPolynomial (Fin n) ℝ` is nonnegative on `ℝⁿ` iff
it is a sum of `n` squares of homogeneous degree-`1` polynomials. -/
theorem isHomogeneous_two_eval_nonneg_iff_exists_sum_sq {n : ℕ}
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsHomogeneous 2) :
    (∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x F) ↔
      ∃ L : Fin n → MvPolynomial (Fin n) ℝ,
        (∀ i, (L i).IsHomogeneous 1) ∧ F = ∑ i, (L i) ^ 2 := by
  constructor
  · intro hnonneg
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if i = j then F.coeff (Finsupp.single i 2)
      else (1 / 2 : ℝ) * F.coeff (Finsupp.single i 1 + Finsupp.single j 1)
    have hF_eq : F = ∑ i : Fin n, ∑ j : Fin n, C (M i j) * X i * X j :=
      isHomogeneous_two_eq_sum_matrix hF
    have heval : ∀ x : Fin n → ℝ, MvPolynomial.eval x F = M.toQuadraticForm' x := fun x ↦ by
      rw [hF_eq, Matrix.toQuadraticForm'_apply, dotProduct]
      simp only [map_sum, map_mul, eval_C, eval_X, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    obtain ⟨ℓ, hℓ⟩ := M.toQuadraticForm'.exists_sum_sq_dual_of_nonneg fun x ↦ heval x ▸ hnonneg x
    let e : Fin n ≃ Fin (Module.finrank ℝ (Fin n → ℝ)) := finCongr (Module.finrank_fin_fun ℝ).symm
    let L : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ ∑ j : Fin n, C (ℓ (e i) (Pi.single j 1)) * X j
    refine ⟨L, fun i ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa using (isHomogeneous_C (Fin n) (ℓ (e i) (Pi.single j 1))).mul (isHomogeneous_X ℝ j), ?_⟩
    apply MvPolynomial.funext; intro x
    rw [heval x, hℓ x, map_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow]; congr 1
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [L, map_sum, map_smul, map_mul, eval_C, eval_X, smul_eq_mul, mul_comm]
  · rintro ⟨L, -, rfl⟩ x
    rw [map_sum]; exact Finset.sum_nonneg fun i _ ↦ by rw [map_pow]; exact sq_nonneg _

end MvPolynomial

/-! ### Part 2: Univariate and Homogeneous Binary Form Two-Square Theorems -/

namespace Polynomial

/-- Leading-term non-cancellation for sums of squares in `ℝ[X]`: every summand satisfies
`2 * (u k).natDegree ≤ (∑ j ∈ s, (u j) ^ 2).natDegree`. -/
private lemma two_mul_natDegree_le_natDegree_sum_sq {ι : Type*} (s : Finset ι) (u : ι → ℝ[X])
    {k : ι} (hk : k ∈ s) :
    2 * (u k).natDegree ≤ (∑ j ∈ s, (u j) ^ 2).natDegree := by
  by_cases hdeg0 : (u k).natDegree = 0
  · rw [hdeg0, mul_zero]; exact Nat.zero_le _
  set d := s.sup (fun j ↦ (u j).natDegree)
  have hkd : (u k).natDegree ≤ d := Finset.le_sup (f := fun j ↦ (u j).natDegree) hk
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.pos_of_ne_zero hdeg0) hkd
  obtain ⟨k₁, hk₁, hk₁_deg⟩ := Finset.exists_mem_eq_sup s ⟨k, hk⟩ (fun j ↦ (u j).natDegree)
  have hk₁_d : (u k₁).natDegree = d := hk₁_deg.symm
  have hsq_coeff : ∀ j ∈ s, ((u j) ^ 2).coeff (2 * d) = ((u j).coeff d) ^ 2 := fun j hj ↦ by
    have hjd : (u j).natDegree ≤ d := Finset.le_sup (f := fun i ↦ (u i).natDegree) hj
    rw [sq, coeff_mul, Finset.sum_eq_single (d, d)]
    · rw [sq]
    · rintro ⟨x1, x2⟩ hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : d < x1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hjd hx1), zero_mul]
      · have : x1 ≠ d ∨ x2 ≠ d := not_and_or.mp (by simpa [Prod.mk.injEq] using hne)
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hjd (by omega : d < x2)), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
  have hk₁_ne : u k₁ ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hk₁_d; omega
  have hcoeff_pos : 0 < (∑ j ∈ s, (u j) ^ 2).coeff (2 * d) := by
    rw [finsetSum_coeff, Finset.sum_congr rfl hsq_coeff]
    exact lt_of_lt_of_le
      (by rw [← hk₁_d]; exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hk₁_ne))
      (Finset.single_le_sum (f := fun j ↦ ((u j).coeff d) ^ 2) (fun _ _ ↦ sq_nonneg _) hk₁)
  exact (Nat.mul_le_mul_left 2 hkd).trans (le_natDegree_of_ne_zero hcoeff_pos.ne')

/-- **Univariate two-square theorem**: a polynomial `p : ℝ[X]` is nonnegative on `ℝ` iff
`p = g ^ 2 + h ^ 2` for some `g, h : ℝ[X]` with `2 * g.natDegree ≤ p.natDegree` and
`2 * h.natDegree ≤ p.natDegree`. -/
theorem eval_nonneg_iff_exists_sq_add_sq {p : ℝ[X]} :
    (∀ t : ℝ, 0 ≤ p.eval t) ↔
      ∃ g h : ℝ[X], 2 * g.natDegree ≤ p.natDegree ∧ 2 * h.natDegree ≤ p.natDegree ∧
        p = g ^ 2 + h ^ 2 := by
  constructor
  · intro hp
    suffices ∃ g h : ℝ[X], p = g ^ 2 + h ^ 2 by
      rcases this with ⟨g, h, rfl⟩
      have hsum : g ^ 2 + h ^ 2 = ∑ i : Fin 2, (![g, h] i) ^ 2 := by simp [Fin.sum_univ_two]
      refine ⟨g, h, ?_, ?_, rfl⟩
      · rw [hsum]
        exact two_mul_natDegree_le_natDegree_sum_sq Finset.univ ![g, h]
          (Finset.mem_univ (0 : Fin 2))
      · rw [hsum]
        exact two_mul_natDegree_le_natDegree_sum_sq Finset.univ ![g, h]
          (Finset.mem_univ (1 : Fin 2))
    by_cases hp0 : p = 0
    · exact ⟨0, 0, by simp [hp0]⟩
    have hlc : 0 < p.leadingCoeff := IsNonnegRealPoly.leadingCoeff_pos hp hp0
    let c := p.leadingCoeff
    let q : ℝ[X] := C c⁻¹ * p
    have hq_mon : q.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc.ne']
    have hq_nonneg : q.IsNonnegRealPoly := fun x ↦ by
      rw [eval_mul, eval_C]; exact mul_nonneg (inv_nonneg.mpr hlc.le) (hp x)
    obtain ⟨S, hS_mem, hS_prod⟩ := exists_multiset_monic_nonneg_quadratic hq_mon hq_nonneg
    have hS_sq : ∀ (T : Multiset ℝ[X]), (∀ r ∈ T, r.IsMonicNonnegQuadratic) →
        ∃ g₁ h₁ : ℝ[X], T.prod = g₁ ^ 2 + h₁ ^ 2 := fun T ↦ by
      induction T using Multiset.induction_on with
      | empty => intro _; exact ⟨1, 0, by simp⟩
      | cons r T' ih =>
        intro hT
        obtain ⟨α, s, hs, hr_eq⟩ := isMonicNonnegQuadratic_iff_exists_sq_add_C.mp
          (hT r (Multiset.mem_cons_self r T'))
        obtain ⟨g₂, h₂, hT'⟩ := ih (fun w hw ↦ hT w (Multiset.mem_cons_of_mem hw))
        have hr_sq : r = (X - C α) ^ 2 + (C (Real.sqrt s)) ^ 2 := by
          rw [hr_eq, ← C_pow, Real.sq_sqrt hs]
        exact ⟨(X - C α) * g₂ - C (Real.sqrt s) * h₂,
          (X - C α) * h₂ + C (Real.sqrt s) * g₂, by rw [Multiset.prod_cons, hr_sq, hT']; ring⟩
    obtain ⟨g₁, h₁, hq_sq⟩ := hS_sq S hS_mem
    rw [hS_prod] at hq_sq
    refine ⟨C (Real.sqrt c) * g₁, C (Real.sqrt c) * h₁, ?_⟩
    have hp_eq : p = C c * q := by
      dsimp only [q]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc.ne', C_1, one_mul]
    rw [hp_eq, hq_sq, mul_pow, mul_pow, ← C_pow, Real.sq_sqrt hlc.le]; ring
  · rintro ⟨g, h, -, -, rfl⟩ t
    simp only [eval_add, eval_pow]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)

end Polynomial

namespace MvPolynomial

/-- **Homogeneous binary form two-square theorem**: for a homogeneous polynomial
`F : MvPolynomial (Fin 2) ℝ` of even degree `2 * c`, nonnegativity on `ℝ²`, nonnegativity on
`{(t, 1) | t ∈ ℝ}`, and representability as `G ^ 2 + H ^ 2` with homogeneous degree-`c` forms
`G, H` are equivalent. -/
theorem isHomogeneous_two_mul_eval_nonneg_tfae {c : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous (2 * c)) :
    [∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x F,
     ∀ t : ℝ, 0 ≤ MvPolynomial.eval ![t, 1] F,
     ∃ G H : MvPolynomial (Fin 2) ℝ,
       G.IsHomogeneous c ∧ H.IsHomogeneous c ∧ F = G ^ 2 + H ^ 2].TFAE := by
  tfae_have 1 → 2 := fun h t ↦ h ![t, 1]
  tfae_have 2 → 3 := by
    intro h
    let p : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 1] F
    have hp_deg : p.natDegree ≤ 2 * c := hF.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
    have hp_hom : p.homogenize (2 * c) = F := Polynomial.homogenize_eq_of_isHomogeneous hF rfl
    have hp_nonneg : ∀ t : ℝ, 0 ≤ p.eval t := fun t ↦ by
      have hev := Polynomial.eval₂_homogenize_of_eq_one hp_deg (RingHom.id ℝ) ![t, 1] rfl
      rw [hp_hom] at hev
      change 0 ≤ p.eval₂ (RingHom.id ℝ) (![t, 1] 0)
      rw [← hev]; exact h t
    obtain ⟨g, h_p, hg_deg, hh_deg, hp_eq⟩ :=
      Polynomial.eval_nonneg_iff_exists_sq_add_sq.mp hp_nonneg
    refine ⟨g.homogenize c, h_p.homogenize c,
      Polynomial.isHomogeneous_homogenize g, Polynomial.isHomogeneous_homogenize h_p, ?_⟩
    rw [← hp_hom, hp_eq, Polynomial.homogenize_add, two_mul, sq, sq,
      Polynomial.homogenize_mul g g (by omega) (by omega),
      Polynomial.homogenize_mul h_p h_p (by omega) (by omega), ← sq, ← sq]
  tfae_have 3 → 1 := by
    rintro ⟨G, H, -, -, rfl⟩ x
    simp only [map_add, map_pow]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  tfae_finish

/-- A homogeneous binary form `F : MvPolynomial (Fin 2) ℝ` of degree `2 * c` is nonnegative on
`ℝ²` iff `F = G ^ 2 + H ^ 2` for homogeneous degree-`c` forms `G, H`. -/
theorem isHomogeneous_two_mul_eval_nonneg_iff_exists_sq_add_sq {c : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous (2 * c)) :
    (∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x F) ↔
      ∃ G H : MvPolynomial (Fin 2) ℝ,
        G.IsHomogeneous c ∧ H.IsHomogeneous c ∧ F = G ^ 2 + H ^ 2 :=
  (isHomogeneous_two_mul_eval_nonneg_tfae hF).out 1 3

end MvPolynomial

/-! ### Part 3: Markov–Lukács on `[a₀, a₁]` and Quadratic Two-Interval Theorem -/

namespace Polynomial

/-- Every polynomial `G : ℝ[X]` splits into even and odd parts `G = a(X²) + X * d(X²)`. -/
private lemma exists_even_odd_comp_sq (G : ℝ[X]) :
    ∃ a d : ℝ[X], G = a.comp (X ^ 2) + X * d.comp (X ^ 2) := by
  let a : ℝ[X] := ∑ k ∈ Finset.range (G.natDegree + 1), C (G.coeff (2 * k)) * X ^ k
  let d : ℝ[X] := ∑ k ∈ Finset.range (G.natDegree + 1), C (G.coeff (2 * k + 1)) * X ^ k
  refine ⟨a, d, ?_⟩
  ext m
  have hsum_coeff : ∀ (r : ℕ → ℝ) (s : ℕ),
      (X ^ s * (∑ k ∈ Finset.range (G.natDegree + 1), C (r k) * X ^ k).comp (X ^ 2)).coeff m =
        ∑ k ∈ Finset.range (G.natDegree + 1),
          if m = 2 * k + s then r k else 0 := fun r s ↦ by
    rw [sum_comp, Finset.mul_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
      show X ^ s * (C (r k) * X ^ (2 * k)) = C (r k) * X ^ (2 * k + s) by ring,
      coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have ha : (a.comp (X ^ 2)).coeff m =
      ∑ k ∈ Finset.range (G.natDegree + 1), if m = 2 * k then G.coeff (2 * k) else 0 := by
    have h0 := hsum_coeff (fun k ↦ G.coeff (2 * k)) 0
    rw [pow_zero, one_mul] at h0; simpa [a] using h0
  have hd : (X * d.comp (X ^ 2)).coeff m =
      ∑ k ∈ Finset.range (G.natDegree + 1), if m = 2 * k + 1 then G.coeff (2 * k + 1) else 0 := by
    have h1 := hsum_coeff (fun k ↦ G.coeff (2 * k + 1)) 1
    rw [pow_one] at h1; exact h1
  have heval_pick : ∀ (s : ℕ) (k : ℕ),
      (∑ j ∈ Finset.range (G.natDegree + 1),
        if 2 * k + s = 2 * j + s then G.coeff (2 * j + s) else 0) = G.coeff (2 * k + s) := by
    intro s k
    by_cases hk : k < G.natDegree + 1
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun h ↦ (h (Finset.mem_range.mpr hk)).elim)]; simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj; simp [show k ≠ j by omega]
  rw [coeff_add, ha, hd]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hodd0 : (∑ j ∈ Finset.range (G.natDegree + 1),
        if 2 * k = 2 * j + 1 then G.coeff (2 * j + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [show 2 * k ≠ 2 * j + 1 by omega]
    rw [hodd0, add_zero]; exact (heval_pick 0 k).symm
  · have hev0 : (∑ j ∈ Finset.range (G.natDegree + 1),
        if 2 * k + 1 = 2 * j then G.coeff (2 * j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [show 2 * k + 1 ≠ 2 * j by omega]
    rw [hev0, zero_add]; exact (heval_pick 1 k).symm

/-- **Sharp Lukács theorem on `[0, ∞)`**: every polynomial `q : ℝ[X]` nonnegative on `[0, ∞)`
with `q.natDegree ≤ 2 * c` (`1 ≤ c`) writes as `(a ^ 2 + b ^ 2) + X * (d ^ 2 + e ^ 2)` with
`a.natDegree, b.natDegree ≤ c` and `d.natDegree, e.natDegree ≤ c - 1`. -/
private lemma exists_lukacs_Ici_of_natDegree_le {c : ℕ} (hc : 1 ≤ c) {q : ℝ[X]}
    (hq_deg : q.natDegree ≤ 2 * c) (hq : ∀ u : ℝ, 0 ≤ u → 0 ≤ q.eval u) :
    ∃ a b d e : ℝ[X],
      a.natDegree ≤ c ∧ b.natDegree ≤ c ∧ d.natDegree ≤ c - 1 ∧ e.natDegree ≤ c - 1 ∧
      q = (a ^ 2 + b ^ 2) + X * (d ^ 2 + e ^ 2) := by
  obtain ⟨G, H, -, -, hGH⟩ := (eval_nonneg_iff_exists_sq_add_sq (p := q.comp (X ^ 2))).mp fun t ↦ by
    rw [eval_comp, eval_pow, eval_X]; exact hq (t ^ 2) (sq_nonneg t)
  obtain ⟨a, d, hG⟩ := exists_even_odd_comp_sq G
  obtain ⟨b, e, hH⟩ := exists_even_odd_comp_sq H
  let r : ℝ[X] := q - ((a ^ 2 + b ^ 2) + X * (d ^ 2 + e ^ 2))
  have hr_nonneg : ∀ u : ℝ, 0 ≤ u → r.eval u = 0 := fun u hu ↦ by
    have h1 := congrArg (fun P : ℝ[X] ↦ P.eval (Real.sqrt u)) hGH
    have h2 := congrArg (fun P : ℝ[X] ↦ P.eval (-Real.sqrt u)) hGH
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have hnsq : (-Real.sqrt u) ^ 2 = u := by rw [neg_sq, hsq]
    simp only [hG, hH, eval_comp, eval_add, eval_mul, eval_pow, eval_X, hsq, hnsq] at h1 h2
    simp only [r, eval_sub, eval_add, eval_mul, eval_pow, eval_X]; nlinarith [hsq]
  have hq_eq : q = (a ^ 2 + b ^ 2) + X * (d ^ 2 + e ^ 2) := by
    apply sub_eq_zero.mp
    let S : Finset ℝ := (Finset.range (r.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
    have hcard : r.natDegree < S.card := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' r S (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hr_nonneg k (Nat.cast_nonneg k)) hcard
  set P₀ : ℝ[X] := a ^ 2 + b ^ 2
  set P₁ : ℝ[X] := X * (d ^ 2 + e ^ 2)
  have hP_le : P₀.natDegree ≤ q.natDegree ∧ P₁.natDegree ≤ q.natDegree := by
    rw [hq_eq]
    by_cases hP₀0 : P₀ = 0; · simp [hP₀0]
    by_cases hP₁0 : P₁ = 0; · simp [hP₁0]
    have hde0 : d ^ 2 + e ^ 2 ≠ 0 := fun h0 ↦ hP₁0 (by simp [P₁, h0])
    have hev0 : Even P₀.natDegree := IsNonnegRealPoly.even_natDegree fun x ↦ by
      simp only [P₀, eval_add, eval_pow]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hev1 : Even (d ^ 2 + e ^ 2).natDegree := IsNonnegRealPoly.even_natDegree fun x ↦ by
      simp only [eval_add, eval_pow]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hP₁_deg : P₁.natDegree = (d ^ 2 + e ^ 2).natDegree + 1 := natDegree_X_mul hde0
    have hne_deg : P₀.natDegree ≠ P₁.natDegree := by
      rcases hev0 with ⟨k₀, hk₀⟩; rcases hev1 with ⟨k₁, hk₁⟩; omega
    rcases lt_or_gt_of_ne hne_deg with hlt | hgt
    · rw [natDegree_add_eq_right_of_natDegree_lt hlt]; exact ⟨hlt.le, le_rfl⟩
    · rw [natDegree_add_eq_left_of_natDegree_lt hgt]; exact ⟨le_rfl, hgt.le⟩
  have hsum0 : P₀ = ∑ i : Fin 2, (![a, b] i) ^ 2 := by simp [P₀, Fin.sum_univ_two]
  have hsum1 : d ^ 2 + e ^ 2 = ∑ i : Fin 2, (![d, e] i) ^ 2 := by simp [Fin.sum_univ_two]
  have ha_le : 2 * a.natDegree ≤ P₀.natDegree := by
    rw [hsum0]; exact two_mul_natDegree_le_natDegree_sum_sq Finset.univ ![a, b] (Finset.mem_univ 0)
  have hb_le : 2 * b.natDegree ≤ P₀.natDegree := by
    rw [hsum0]; exact two_mul_natDegree_le_natDegree_sum_sq Finset.univ ![a, b] (Finset.mem_univ 1)
  have hodd_bound : ∀ i : Fin 2, (![d, e] i).natDegree ≤ c - 1 := fun i ↦ by
    by_cases hw0 : ![d, e] i = 0
    · rw [hw0, natDegree_zero]; exact Nat.zero_le _
    have hde0 : d ^ 2 + e ^ 2 ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ : ∃ x : ℝ, (![d, e] i).eval x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hw0 (Polynomial.funext fun x ↦ by simpa using hall x)
      have hv := congrArg (fun P : ℝ[X] ↦ P.eval x) h0
      simp only [eval_add, eval_pow, eval_zero] at hv
      fin_cases i
      · have hx' : d.eval x ≠ 0 := hx; nlinarith [sq_pos_of_ne_zero hx', sq_nonneg (e.eval x)]
      · have hx' : e.eval x ≠ 0 := hx; nlinarith [sq_pos_of_ne_zero hx', sq_nonneg (d.eval x)]
    have h2w : 2 * (![d, e] i).natDegree ≤ (d ^ 2 + e ^ 2).natDegree := by
      rw [hsum1]
      exact two_mul_natDegree_le_natDegree_sum_sq Finset.univ ![d, e] (Finset.mem_univ i)
    have hP₁_deg : P₁.natDegree = (d ^ 2 + e ^ 2).natDegree + 1 := natDegree_X_mul hde0
    omega
  exact ⟨a, b, d, e, by omega, by omega, hodd_bound 0, hodd_bound 1, hq_eq⟩

end Polynomial

namespace MvPolynomial

private lemma isHomogeneous_aeval_linear {σ τ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {d : ℕ} (hP : P.IsHomogeneous d)
    {L : σ → MvPolynomial τ R} (hL : ∀ i, (L i).IsHomogeneous 1) :
    (MvPolynomial.aeval L P).IsHomogeneous d := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq, ← zero_add d]
  refine (isHomogeneous_C τ (P.coeff m)).mul ?_
  rw [Finsupp.prod, (hP.degree_eq_sum_deg_support hm)]
  exact IsHomogeneous.prod m.support (fun i ↦ L i ^ m i) (fun i ↦ m i) fun i _ ↦ by
    simpa using (hL i).pow (m i)

/-- **Homogeneous Markov–Lukács theorem on `[a₀, a₁]`**: for `a₀ < a₁`, `1 ≤ c`, and a homogeneous
binary form `F : MvPolynomial (Fin 2) ℝ` of degree `2 * c`, `F(t, 1) ≥ 0` on `[a₀, a₁]` iff
`F = (G₀ ^ 2 + H₀ ^ 2) + (G₁ ^ 2 + H₁ ^ 2) * (C a₀ * X 1 - X 0) * (X 0 - C a₁ * X 1)` for
homogeneous forms `G₀, H₀` of degree `c` and `G₁, H₁` of degree `c - 1`. -/
theorem isHomogeneous_two_mul_eval_nonneg_Icc_iff_exists_markovLukacs
    {a₀ a₁ : ℝ} (ha : a₀ < a₁) {c : ℕ} (hc : 1 ≤ c)
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous (2 * c)) :
    (∀ t ∈ Set.Icc a₀ a₁, 0 ≤ MvPolynomial.eval ![t, 1] F) ↔
      ∃ G₀ H₀ G₁ H₁ : MvPolynomial (Fin 2) ℝ,
        G₀.IsHomogeneous c ∧ H₀.IsHomogeneous c ∧
        G₁.IsHomogeneous (c - 1) ∧ H₁.IsHomogeneous (c - 1) ∧
        F = (G₀ ^ 2 + H₀ ^ 2) +
          (G₁ ^ 2 + H₁ ^ 2) * (C a₀ * X 1 - X 0) * (X 0 - C a₁ * X 1) := by
  constructor
  · intro hF_nonneg
    let Φ : Fin 2 → MvPolynomial (Fin 2) ℝ := ![C a₀ * X 1 + C a₁ * X 0, X 1 + X 0]
    have hCmulX : ∀ (r : ℝ) (i : Fin 2), (C r * X i : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      fun r i ↦ by simpa using (isHomogeneous_C (Fin 2) r).mul (isHomogeneous_X ℝ i)
    have hΦ_hom : ∀ i : Fin 2, (Φ i).IsHomogeneous 1 := fun i ↦ by
      fin_cases i
      · exact (hCmulX a₀ 1).add (hCmulX a₁ 0)
      · exact (isHomogeneous_X ℝ 1).add (isHomogeneous_X ℝ 0)
    let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval Φ F
    have hQ_hom : Q.IsHomogeneous (2 * c) := isHomogeneous_aeval_linear hF hΦ_hom
    let q : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 1] Q
    have hq_deg : q.natDegree ≤ 2 * c := hQ_hom.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
    have hq_hom : q.homogenize (2 * c) = Q := Polynomial.homogenize_eq_of_isHomogeneous hQ_hom rfl
    have hq_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ q.eval u := fun u hu ↦ by
      have hev1 : MvPolynomial.eval ![u, 1] Q = q.eval u := by
        rw [← hq_hom]; exact Polynomial.eval₂_homogenize_of_eq_one hq_deg (RingHom.id ℝ) ![u, 1] rfl
      have hev2 : MvPolynomial.eval ![u, 1] Q = MvPolynomial.eval ![a₀ + a₁ * u, 1 + u] F := by
        change ((MvPolynomial.aeval ![u, 1]).comp (MvPolynomial.aeval Φ)) F =
          MvPolynomial.aeval ![a₀ + a₁ * u, 1 + u] F
        exact AlgHom.congr_fun
          (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [Φ]) F
      rw [← hev1, hev2]
      have h1u : 0 < 1 + u := by linarith
      set t : ℝ := (a₀ + a₁ * u) / (1 + u)
      have ht_mem : t ∈ Set.Icc a₀ a₁ :=
        ⟨(le_div_iff₀ h1u).mpr (by nlinarith), (div_le_iff₀ h1u).mpr (by nlinarith)⟩
      have hscale : ![a₀ + a₁ * u, 1 + u] = (1 + u) • ![t, 1] := by
        ext i; fin_cases i
        · simp [t, mul_div_cancel₀ _ h1u.ne']
        · simp
      rw [hscale, hF.eval_smul]
      exact mul_nonneg (pow_nonneg h1u.le _) (hF_nonneg t ht_mem)
    obtain ⟨a, b, d, e, ha_deg, hb_deg, hd_deg, he_deg, hq_eq⟩ :=
      Polynomial.exists_lukacs_Ici_of_natDegree_le hc hq_deg hq_nonneg
    let A := a.homogenize c; let B := b.homogenize c
    let D := d.homogenize (c - 1); let E := e.homogenize (c - 1)
    have hQ_eq : Q = (A ^ 2 + B ^ 2) + (X 0 * X 1) * (D ^ 2 + E ^ 2) := by
      have h2c : 2 * c = 2 + 2 * (c - 1) := by omega
      have hde_deg : (d ^ 2 + e ^ 2).natDegree ≤ 2 * (c - 1) :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          (Polynomial.natDegree_pow_le.trans (by omega))
          (Polynomial.natDegree_pow_le.trans (by omega)))
      rw [← hq_hom, hq_eq, Polynomial.homogenize_add]; congr 1
      · rw [Polynomial.homogenize_add, two_mul, sq, sq,
          Polynomial.homogenize_mul a a ha_deg ha_deg,
          Polynomial.homogenize_mul b b hb_deg hb_deg, ← sq, ← sq]
      · rw [h2c, Polynomial.homogenize_mul Polynomial.X (d ^ 2 + e ^ 2) (by simp) hde_deg,
          Polynomial.homogenize_X (by omega), show (2 : ℕ) - 1 = 1 by rfl, pow_one,
          Polynomial.homogenize_add, two_mul (c - 1), sq, sq,
          Polynomial.homogenize_mul d d hd_deg hd_deg,
          Polynomial.homogenize_mul e e he_deg he_deg, ← sq, ← sq]
    let δ : ℝ := a₁ - a₀; have hδ : δ ≠ 0 := sub_ne_zero.mpr ha.ne'
    let Ψ : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![C δ⁻¹ * (X 0 - C a₀ * X 1), C δ⁻¹ * (C a₁ * X 1 - X 0)]
    have hΨ_hom : ∀ i : Fin 2, (Ψ i).IsHomogeneous 1 := fun i ↦ by
      fin_cases i
      · simpa [Ψ] using (isHomogeneous_C (Fin 2) δ⁻¹).mul ((isHomogeneous_X ℝ 0).sub (hCmulX a₀ 1))
      · simpa [Ψ] using (isHomogeneous_C (Fin 2) δ⁻¹).mul ((hCmulX a₁ 1).sub (isHomogeneous_X ℝ 0))
    have hΨΦ : ∀ i : Fin 2, MvPolynomial.aeval Ψ (Φ i) = X i := fun i ↦ by
      fin_cases i
      · calc MvPolynomial.aeval Ψ (Φ 0)
          _ = C a₀ * (C δ⁻¹ * (C a₁ * X 1 - X 0)) + C a₁ * (C δ⁻¹ * (X 0 - C a₀ * X 1)) := by
            simp [Φ, Ψ]
          _ = C (δ⁻¹ * (a₁ - a₀)) * X 0 := by simp only [map_mul, map_sub]; ring
          _ = X 0 := by rw [inv_mul_cancel₀ hδ, map_one, one_mul]
      · calc MvPolynomial.aeval Ψ (Φ 1)
          _ = C δ⁻¹ * (C a₁ * X 1 - X 0) + C δ⁻¹ * (X 0 - C a₀ * X 1) := by simp [Φ, Ψ]
          _ = C (δ⁻¹ * (a₁ - a₀)) * X 1 := by simp only [map_mul, map_sub]; ring
          _ = X 1 := by rw [inv_mul_cancel₀ hδ, map_one, one_mul]
    have hΨQ : MvPolynomial.aeval Ψ Q = F := by
      change ((MvPolynomial.aeval Ψ).comp (MvPolynomial.aeval Φ)) F =
        AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) F
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [hΨΦ i]) F
    have hmul_hom : ∀ p : Polynomial ℝ,
        (C δ⁻¹ * MvPolynomial.aeval Ψ (p.homogenize (c - 1))).IsHomogeneous (c - 1) := fun p ↦ by
      simpa using (isHomogeneous_C (Fin 2) δ⁻¹).mul
        (isHomogeneous_aeval_linear (Polynomial.isHomogeneous_homogenize p) hΨ_hom)
    refine ⟨MvPolynomial.aeval Ψ A, MvPolynomial.aeval Ψ B,
      C δ⁻¹ * MvPolynomial.aeval Ψ D, C δ⁻¹ * MvPolynomial.aeval Ψ E,
      isHomogeneous_aeval_linear (Polynomial.isHomogeneous_homogenize a) hΨ_hom,
      isHomogeneous_aeval_linear (Polynomial.isHomogeneous_homogenize b) hΨ_hom,
      hmul_hom d, hmul_hom e, ?_⟩
    have happly := congrArg (MvPolynomial.aeval Ψ) hQ_eq
    rw [hΨQ] at happly; rw [happly]
    simp only [map_add, map_mul, map_pow, aeval_X, Ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rintro ⟨G₀, H₀, G₁, H₁, -, -, -, -, rfl⟩ t ⟨ht₀, ht₁⟩
    simp only [map_add, map_mul, map_sub, map_pow, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hquad : 0 ≤ (a₀ - t) * (t - a₁) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht₀) (sub_nonpos.mpr ht₁)
    nlinarith [sq_nonneg (MvPolynomial.eval ![t, 1] G₀), sq_nonneg (MvPolynomial.eval ![t, 1] H₀),
      sq_nonneg (MvPolynomial.eval ![t, 1] G₁), sq_nonneg (MvPolynomial.eval ![t, 1] H₁)]

/-- Finite sum-of-squares form of the homogeneous Markov–Lukács theorem on `[a₀, a₁]`. -/
theorem isHomogeneous_two_mul_eval_nonneg_Icc_iff_exists_sum_sq
    {a₀ a₁ : ℝ} (ha : a₀ < a₁) {c : ℕ} (hc : 1 ≤ c)
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous (2 * c)) :
    (∀ t ∈ Set.Icc a₀ a₁, 0 ≤ MvPolynomial.eval ![t, 1] F) ↔
      ∃ (k₀ k₁ : ℕ) (G : Fin k₀ → MvPolynomial (Fin 2) ℝ)
        (H : Fin k₁ → MvPolynomial (Fin 2) ℝ),
        (∀ i, (G i).IsHomogeneous c) ∧ (∀ j, (H j).IsHomogeneous (c - 1)) ∧
        F = (∑ i, (G i) ^ 2) +
          (∑ j, (H j) ^ 2) * (C a₀ * X 1 - X 0) * (X 0 - C a₁ * X 1) := by
  constructor
  · intro h
    obtain ⟨G₀, H₀, G₁, H₁, hG₀, hH₀, hG₁, hH₁, hF_eq⟩ :=
      (isHomogeneous_two_mul_eval_nonneg_Icc_iff_exists_markovLukacs ha hc hF).mp h
    refine ⟨2, 2, ![G₀, H₀], ![G₁, H₁],
      fun i ↦ by fin_cases i <;> assumption,
      fun j ↦ by fin_cases j <;> assumption, by simpa [Fin.sum_univ_two] using hF_eq⟩
  · rintro ⟨k₀, k₁, G, H, -, -, rfl⟩ t ⟨ht₀, ht₁⟩
    simp only [map_add, map_mul, map_sub, map_sum, map_pow, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hquad : 0 ≤ (a₀ - t) * (t - a₁) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht₀) (sub_nonpos.mpr ht₁)
    have h0 : 0 ≤ ∑ i : Fin k₀, MvPolynomial.eval ![t, 1] (G i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h1 : 0 ≤ ∑ j : Fin k₁, MvPolynomial.eval ![t, 1] (H j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    nlinarith

end MvPolynomial

namespace Polynomial

/-- **Univariate Markov–Lukács theorem on `[a₀, a₁]`**: for `a₀ < a₁`, `1 ≤ c`, and `p : ℝ[X]`
with `p.natDegree ≤ 2 * c`, `p` is nonnegative on `[a₀, a₁]` iff
`p = (g₀ ^ 2 + h₀ ^ 2) + (X - C a₀) * (C a₁ - X) * (g₁ ^ 2 + h₁ ^ 2)` for `g₀, h₀` of degree
`≤ c` and `g₁, h₁` of degree `≤ c - 1`. -/
theorem eval_nonneg_Icc_iff_exists_markovLukacs {a₀ a₁ : ℝ} (ha : a₀ < a₁)
    {c : ℕ} (hc : 1 ≤ c) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * c) :
    (∀ t ∈ Set.Icc a₀ a₁, 0 ≤ p.eval t) ↔
      ∃ g₀ h₀ g₁ h₁ : ℝ[X],
        g₀.natDegree ≤ c ∧ h₀.natDegree ≤ c ∧
        g₁.natDegree ≤ c - 1 ∧ h₁.natDegree ≤ c - 1 ∧
        p = (g₀ ^ 2 + h₀ ^ 2) + (X - C a₀) * (C a₁ - X) * (g₁ ^ 2 + h₁ ^ 2) := by
  constructor
  · intro hp_nonneg
    let F : MvPolynomial (Fin 2) ℝ := p.homogenize (2 * c)
    have hF_nonneg : ∀ t ∈ Set.Icc a₀ a₁, 0 ≤ MvPolynomial.eval ![t, 1] F := fun t ht ↦ by
      have hev := eval₂_homogenize_of_eq_one hp (RingHom.id ℝ) ![t, 1] rfl
      change 0 ≤ MvPolynomial.eval₂ (RingHom.id ℝ) ![t, 1] F
      rw [hev]; exact hp_nonneg t ht
    obtain ⟨G₀, H₀, G₁, H₁, hG₀, hH₀, hG₁, hH₁, hF_eq⟩ :=
      (MvPolynomial.isHomogeneous_two_mul_eval_nonneg_Icc_iff_exists_markovLukacs ha hc
        (isHomogeneous_homogenize p)).mp hF_nonneg
    refine ⟨MvPolynomial.aeval ![X, 1] G₀, MvPolynomial.aeval ![X, 1] H₀,
      MvPolynomial.aeval ![X, 1] G₁, MvPolynomial.aeval ![X, 1] H₁,
      hG₀.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp,
      hH₀.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp,
      hG₁.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp,
      hH₁.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp, ?_⟩
    have hdehom := congrArg (MvPolynomial.aeval (![X, 1] : Fin 2 → ℝ[X])) hF_eq
    rw [aeval_homogenize_X_one p hp] at hdehom; rw [hdehom]
    simp only [map_add, map_mul, map_sub, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq, mul_one]; ring
  · rintro ⟨g₀, h₀, g₁, h₁, -, -, -, -, rfl⟩ t ⟨ht₀, ht₁⟩
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    have hquad : 0 ≤ (t - a₀) * (a₁ - t) :=
      mul_nonneg (sub_nonneg.mpr ht₀) (sub_nonneg.mpr ht₁)
    nlinarith [sq_nonneg (g₀.eval t), sq_nonneg (h₀.eval t),
      sq_nonneg (g₁.eval t), sq_nonneg (h₁.eval t)]

/-- **Quadratic two-interval representation theorem**: for `a₀ < a₁ < a₂ < a₃` and `p : ℝ[X]`
with `p.natDegree ≤ 2`, `p` is nonnegative on `[a₀, a₁] ∪ [a₂, a₃]` iff
`p = u ^ 2 + v ^ 2 + C c₁ * (X - C a₁) * (X - C a₂) + C c₂ * (C a₀ - X) * (X - C a₃)` for
polynomials `u, v` of degree at most `1` and scalars `c₁, c₂ ≥ 0`. -/
theorem eval_nonneg_union_Icc_iff_of_natDegree_le_two
    {a₀ a₁ a₂ a₃ : ℝ} (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    (∀ t ∈ Set.Icc a₀ a₁ ∪ Set.Icc a₂ a₃, 0 ≤ p.eval t) ↔
      ∃ (u v : ℝ[X]) (c₁ c₂ : ℝ),
        u.natDegree ≤ 1 ∧ v.natDegree ≤ 1 ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
        p = u ^ 2 + v ^ 2 + C c₁ * (X - C a₁) * (X - C a₂) +
          C c₂ * (C a₀ - X) * (X - C a₃) := by
  constructor
  · intro hp_nonneg
    by_cases h_full : ∀ t ∈ Set.Icc a₀ a₃, 0 ≤ p.eval t
    · obtain ⟨g₀, h₀, g₁, h₁, hg₀, hh₀, hg₁, hh₁, hp_eq⟩ :=
        (eval_nonneg_Icc_iff_exists_markovLukacs (h₀₁.trans (h₁₂.trans h₂₃)) le_rfl
          (by omega : p.natDegree ≤ 2 * 1)).mp h_full
      refine ⟨g₀, h₀, 0, g₁.coeff 0 ^ 2 + h₁.coeff 0 ^ 2, hg₀, hh₀, le_rfl,
        add_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
      conv_lhs =>
        rw [hp_eq, eq_C_of_natDegree_eq_zero (by omega : g₁.natDegree = 0),
          eq_C_of_natDegree_eq_zero (by omega : h₁.natDegree = 0)]
      simp only [map_zero, zero_mul, add_zero, map_add, map_pow]; ring
    · push Not at h_full
      obtain ⟨t_star, ⟨ht₀, ht₃⟩, hpt_neg⟩ := h_full
      have ht₁ : a₁ < t_star := not_le.mp fun hle ↦
        hpt_neg.not_ge (hp_nonneg t_star (Or.inl ⟨ht₀, hle⟩))
      have ht₂ : t_star < a₂ := not_le.mp fun hle ↦
        hpt_neg.not_ge (hp_nonneg t_star (Or.inr ⟨hle, ht₃⟩))
      set α : ℝ := p.coeff 2; set β : ℝ := p.coeff 1; set γ : ℝ := p.coeff 0
      have hp_form : p = C α * X ^ 2 + C β * X + C γ := by
        ext n; rcases n with _ | _ | _ | n
        · simp [γ]
        · simp [β]
        · simp [α]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have heval_p : ∀ t : ℝ, p.eval t = α * t ^ 2 + β * t + γ := fun t ↦ by
        rw [hp_form]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      have hpa₁ : 0 ≤ p.eval a₁ := hp_nonneg a₁ (Or.inl ⟨h₀₁.le, le_rfl⟩)
      have hpa₂ : 0 ≤ p.eval a₂ := hp_nonneg a₂ (Or.inr ⟨le_rfl, h₂₃.le⟩)
      have hα_pos : 0 < α := by
        have hdd : (t_star - a₁) * p.eval a₂ + (a₂ - t_star) * p.eval a₁ -
            (a₂ - a₁) * p.eval t_star = α * (a₂ - a₁) * (a₂ - t_star) * (t_star - a₁) := by
          simp only [heval_p]; ring
        have hpos_lhs : 0 < (t_star - a₁) * p.eval a₂ + (a₂ - t_star) * p.eval a₁ -
            (a₂ - a₁) * p.eval t_star := by
          nlinarith [mul_nonneg (sub_pos.mpr ht₁).le hpa₂, mul_nonneg (sub_pos.mpr ht₂).le hpa₁,
            mul_neg_of_pos_of_neg (sub_pos.mpr h₁₂) hpt_neg]
        have hpos_fac : 0 < (a₂ - a₁) * (a₂ - t_star) * (t_star - a₁) :=
          mul_pos (mul_pos (sub_pos.mpr h₁₂) (sub_pos.mpr ht₂)) (sub_pos.mpr ht₁)
        nlinarith
      let m : ℝ := (a₁ + a₂) / 2; let h : ℝ := (a₂ - a₁) / 2
      have hh_pos : 0 < h := by dsimp only [h]; linarith
      let B₁ : ℝ := (2 * α * m + β) * h; let C₁ : ℝ := α * m ^ 2 + β * m + γ
      have hq_eval : ∀ y : ℝ, p.eval (m + h * y) = α * h ^ 2 * y ^ 2 + B₁ * y + C₁ := fun y ↦ by
        rw [heval_p]; dsimp only [B₁, C₁]; ring
      have hq_neg1 : 0 ≤ α * h ^ 2 - B₁ + C₁ := by
        have := hq_eval (-1); rw [show m + h * (-1) = a₁ by dsimp only [m, h]; ring] at this
        linarith
      have hq_pos1 : 0 ≤ α * h ^ 2 + B₁ + C₁ := by
        have := hq_eval 1; rw [show m + h * 1 = a₂ by dsimp only [m, h]; ring] at this; linarith
      have hC₁_lt : C₁ < α * h ^ 2 := by
        by_contra hle; push Not at hle
        let y_star : ℝ := (t_star - m) / h
        have hy_eq : m + h * y_star = t_star := by
          dsimp only [y_star]; field_simp [hh_pos.ne']; ring
        have hy_abs : |y_star| < 1 := abs_lt.mpr
          ⟨by dsimp only [y_star]; rw [lt_div_iff₀ hh_pos]; dsimp only [m, h]; linarith,
           by dsimp only [y_star]; rw [div_lt_iff₀ hh_pos]; dsimp only [m, h]; linarith⟩
        have hqy : α * h ^ 2 * y_star ^ 2 + B₁ * y_star + C₁ < 0 := by
          rw [← hq_eval y_star, hy_eq]; exact hpt_neg
        have habs_B : |B₁| ≤ α * h ^ 2 + C₁ := abs_le.mpr ⟨by linarith, by linarith⟩
        have hstep1 : -(|B₁| * |y_star|) ≤ B₁ * y_star := by rw [← abs_mul]; exact neg_abs_le _
        have hstep2 : |B₁| * |y_star| ≤ (α * h ^ 2 + C₁) * |y_star| :=
          mul_le_mul_of_nonneg_right habs_B (abs_nonneg _)
        have hprod_nonneg : 0 ≤ (1 - |y_star|) * (C₁ - α * h ^ 2 * |y_star|) :=
          mul_nonneg (by linarith) (by
            have := mul_le_mul_of_nonneg_left hy_abs.le (mul_nonneg hα_pos.le (sq_nonneg h))
            linarith)
        nlinarith [sq_abs y_star]
      let c₁ : ℝ := (α * h ^ 2 - C₁) / (2 * h ^ 2)
      have hc₁_nonneg : 0 ≤ c₁ := div_nonneg (by linarith) (by positivity)
      let r : ℝ[X] := p - C c₁ * (X - C a₁) * (X - C a₂)
      have hr_deg : r.natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le hp
        ((natDegree_mul_le (p := C c₁ * (X - C a₁)) (q := X - C a₂)).trans
          (by have : (C c₁ * (X - C a₁)).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
              have : (X - C a₂).natDegree ≤ 1 := by simp
              omega)))
      have hr_nonneg : ∀ t : ℝ, 0 ≤ r.eval t := fun t ↦ by
        let y : ℝ := (t - m) / h
        have ht_eq : m + h * y = t := by dsimp only [y]; field_simp [hh_pos.ne']; ring
        have hquad_y : (t - a₁) * (t - a₂) = h ^ 2 * (y ^ 2 - 1) := by
          rw [← ht_eq]; dsimp only [m, h]; ring
        have hr_eval : r.eval t = ((α * h ^ 2 + C₁) / 2) * (y ^ 2 + 1) + B₁ * y := by
          simp only [r, eval_sub, eval_mul, eval_X, eval_C]
          rw [← ht_eq, hq_eval y, ht_eq,
            show c₁ * (t - a₁) * (t - a₂) = c₁ * ((t - a₁) * (t - a₂)) by ring, hquad_y]
          dsimp only [c₁]; field_simp [hh_pos.ne']; ring
        rw [hr_eval]
        rcases le_or_gt 0 y with hy | hy
        · rw [show ((α * h ^ 2 + C₁) / 2) * (y ^ 2 + 1) + B₁ * y =
              ((α * h ^ 2 + C₁) / 2) * (y - 1) ^ 2 + (α * h ^ 2 + B₁ + C₁) * y by ring]
          exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hq_pos1 hy)
        · rw [show ((α * h ^ 2 + C₁) / 2) * (y ^ 2 + 1) + B₁ * y =
              ((α * h ^ 2 + C₁) / 2) * (y + 1) ^ 2 + (α * h ^ 2 - B₁ + C₁) * (-y) by ring]
          exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
            (mul_nonneg hq_neg1 (by linarith))
      obtain ⟨u, v, hu_deg, hv_deg, hr_sq⟩ := eval_nonneg_iff_exists_sq_add_sq.mp hr_nonneg
      refine ⟨u, v, c₁, 0, by omega, by omega, hc₁_nonneg, le_rfl, ?_⟩
      calc p = r + C c₁ * (X - C a₁) * (X - C a₂) := by dsimp only [r]; ring
        _ = u ^ 2 + v ^ 2 + C c₁ * (X - C a₁) * (X - C a₂) + C 0 * (C a₀ - X) * (X - C a₃) := by
          rw [hr_sq]; simp
  · rintro ⟨u, v, c₁, c₂, -, -, hc₁, hc₂, rfl⟩ t ht
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    have h1 : 0 ≤ (t - a₁) * (t - a₂) := by
      rcases ht with ⟨_, ht₁⟩ | ⟨ht₂, _⟩
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (a₀ - t) * (t - a₃) := by
      rcases ht with ⟨ht₀, ht₁⟩ | ⟨ht₂, ht₃⟩ <;>
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    nlinarith [sq_nonneg (u.eval t), sq_nonneg (v.eval t), mul_nonneg hc₁ h1, mul_nonneg hc₂ h2]

/-! ### Part 4: Four-Square Theorem on Two-Dimensional Lawrence Prisms -/

/-- Standard block-diagonal skew-symmetric orthogonal complex structure on `ℝ⁴`. -/
private def stdComplexStruct4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1
    else if i = 3 ∧ j = 2 then 1 else if i = 2 ∧ j = 3 then -1 else 0

private lemma stdComplexStruct4_transpose : stdComplexStruct4ᵀ = -stdComplexStruct4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stdComplexStruct4]

private lemma stdComplexStruct4_mul_self : stdComplexStruct4 * stdComplexStruct4 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stdComplexStruct4, Matrix.mul_apply]

/-- Transport `stdComplexStruct4` to an arbitrary orthonormal basis of `EuclideanSpace ℝ (Fin 4)`.
-/
private lemma complexStruct4_of_orthonormalBasis
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) :
    ∃ J : Matrix (Fin 4) (Fin 4) ℝ,
      Jᵀ = -J ∧ J * J = -1 ∧
      J *ᵥ (b 0).ofLp = (b 1).ofLp ∧ J *ᵥ (b 1).ofLp = -(b 0).ofLp ∧
      J *ᵥ (b 2).ofLp = (b 3).ofLp ∧ J *ᵥ (b 3).ofLp = -(b 2).ofLp := by
  let U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hUTU : Uᵀ * U = 1 := by
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪b j, b k⟫ = if j = k then (1 : ℝ) else 0 := by
      simpa [eq_comm] using (orthonormal_iff_ite.mp b.orthonormal) j k
    rw [← hinner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [U, mul_comm]
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  let J : Matrix (Fin 4) (Fin 4) ℝ := U * stdComplexStruct4 * Uᵀ
  have hJT : Jᵀ = -J := by
    dsimp only [J]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      stdComplexStruct4_transpose]; simp [Matrix.mul_assoc]
  have hJJ : J * J = -1 := by
    dsimp only [J]
    calc U * stdComplexStruct4 * Uᵀ * (U * stdComplexStruct4 * Uᵀ)
      _ = U * stdComplexStruct4 * (Uᵀ * U) * stdComplexStruct4 * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * (stdComplexStruct4 * stdComplexStruct4) * Uᵀ := by
        rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = -(U * Uᵀ) := by rw [stdComplexStruct4_mul_self]; simp
      _ = -1 := by rw [hUUT]
  have hU_col : ∀ j : Fin 4, U *ᵥ Pi.single j 1 = (b j).ofLp := fun j ↦ by
    ext i; simp [U, Matrix.mulVec_single]
  have hJ_col : ∀ j : Fin 4, J *ᵥ (b j).ofLp = U *ᵥ (stdComplexStruct4 *ᵥ Pi.single j 1) :=
    fun j ↦ by
      dsimp only [J]
      rw [← hU_col j, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        hUTU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  refine ⟨J, hJT, hJJ, ?_, ?_, ?_, ?_⟩
  · rw [hJ_col 0, show stdComplexStruct4 *ᵥ Pi.single (0 : Fin 4) 1 = Pi.single 1 1 by
      ext i; fin_cases i <;> simp [stdComplexStruct4, Matrix.mulVec_single], hU_col 1]
  · rw [hJ_col 1, show stdComplexStruct4 *ᵥ Pi.single (1 : Fin 4) 1 = -(Pi.single 0 1) by
      ext i; fin_cases i <;> simp [stdComplexStruct4, Matrix.mulVec_single], Matrix.mulVec_neg,
      hU_col 0]
  · rw [hJ_col 2, show stdComplexStruct4 *ᵥ Pi.single (2 : Fin 4) 1 = Pi.single 3 1 by
      ext i; fin_cases i <;> simp [stdComplexStruct4, Matrix.mulVec_single], hU_col 3]
  · rw [hJ_col 3, show stdComplexStruct4 *ᵥ Pi.single (3 : Fin 4) 1 = -(Pi.single 2 1) by
      ext i; fin_cases i <;> simp [stdComplexStruct4, Matrix.mulVec_single], Matrix.mulVec_neg,
      hU_col 2]

private lemma exists_skew_complex_structure_fin4_of_ne_zero
    (a b c d : Fin 4 → ℝ) (ha : a ≠ 0)
    (hab : b ⬝ᵥ b = a ⬝ᵥ a) (hba : b ⬝ᵥ a = 0)
    (hcd : d ⬝ᵥ d = c ⬝ᵥ c) (hdc : d ⬝ᵥ c = 0)
    (hbd : b ⬝ᵥ d = a ⬝ᵥ c) (hbc : b ⬝ᵥ c + a ⬝ᵥ d = 0) :
    ∃ J : Matrix (Fin 4) (Fin 4) ℝ,
      Jᵀ = -J ∧ J * J = -1 ∧ J *ᵥ a = b ∧ J *ᵥ c = d := by
  let toE : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have hinner_eq : ∀ x y : Fin 4 → ℝ, ⟪toE x, toE y⟫ = x ⬝ᵥ y := fun x y ↦ by
    rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp [toE, mul_comm]
  have hnorm_sq : ∀ x : Fin 4 → ℝ, ‖toE x‖ ^ 2 = x ⬝ᵥ x := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner_eq]
  have hnorm_a_pos : 0 < ‖toE a‖ := norm_pos_iff.mpr fun h0 ↦ ha (congrArg WithLp.ofLp h0)
  set lam : ℝ := ‖toE a‖
  have hlam_ne : lam ≠ 0 := hnorm_a_pos.ne'
  let e₀ : EuclideanSpace ℝ (Fin 4) := lam⁻¹ • toE a
  let e₁ : EuclideanSpace ℝ (Fin 4) := lam⁻¹ • toE b
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_a_pos.le), inv_mul_cancel₀ hlam_ne]
  have he₁_norm : ‖e₁‖ = 1 := by
    have hnb : ‖toE b‖ = lam := by
      have hsq : ‖toE b‖ ^ 2 = lam ^ 2 := by rw [hnorm_sq, hab, ← hnorm_sq]
      nlinarith [norm_nonneg (toE b), hnorm_a_pos]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_a_pos.le), hnb,
      inv_mul_cancel₀ hlam_ne]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
    simp only [e₀, e₁, real_inner_smul_left, real_inner_smul_right, hinner_eq]
    rw [dotProduct_comm, hba, mul_zero, mul_zero]
  have he₁₀ : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, he₀₁]
  have he₀₀ : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₁₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  let α₀ : ℝ := ⟪toE c, e₀⟫; let α₁ : ℝ := ⟪toE c, e₁⟫
  have hd_e₀ : ⟪toE d, e₀⟫ = -α₁ := by
    simp only [α₁, e₀, e₁, real_inner_smul_right, hinner_eq]
    have : d ⬝ᵥ a = -(c ⬝ᵥ b) := by rw [dotProduct_comm d a, dotProduct_comm c b]; linarith
    rw [this]; ring
  have hd_e₁ : ⟪toE d, e₁⟫ = α₀ := by
    simp only [α₀, e₀, e₁, real_inner_smul_right, hinner_eq]
    rw [dotProduct_comm d b, dotProduct_comm c a, hbd]
  let cPerp : EuclideanSpace ℝ (Fin 4) := toE c - α₀ • e₀ - α₁ • e₁
  let dPerp : EuclideanSpace ℝ (Fin 4) := toE d - (-α₁) • e₀ - α₀ • e₁
  have hcPerp_e₀ : ⟪cPerp, e₀⟫ = 0 := by
    simp only [cPerp, inner_sub_left, real_inner_smul_left, he₀₀, he₁₀]; dsimp only [α₀]; ring
  have hcPerp_e₁ : ⟪cPerp, e₁⟫ = 0 := by
    simp only [cPerp, inner_sub_left, real_inner_smul_left, he₀₁, he₁₁]; dsimp only [α₁]; ring
  have hdPerp_e₀ : ⟪dPerp, e₀⟫ = 0 := by
    simp only [dPerp, inner_sub_left, real_inner_smul_left, he₀₀, he₁₀, hd_e₀]; ring
  have hdPerp_e₁ : ⟪dPerp, e₁⟫ = 0 := by
    simp only [dPerp, inner_sub_left, real_inner_smul_left, he₀₁, he₁₁, hd_e₁]; ring
  have hperp_norm : ‖dPerp‖ ^ 2 = ‖cPerp‖ ^ 2 := by
    have hc2 : ‖cPerp‖ ^ 2 = ‖toE c‖ ^ 2 - α₀ ^ 2 - α₁ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪cPerp, cPerp⟫ = ⟪cPerp, toE c⟫ - α₀ * ⟪cPerp, e₀⟫ - α₁ * ⟪cPerp, e₁⟫ by
          simp only [cPerp, inner_sub_right, real_inner_smul_right], hcPerp_e₀, hcPerp_e₁]
      simp only [cPerp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (toE c) e₀, real_inner_comm (toE c) e₁]; dsimp only [α₀, α₁]; ring
    have hd2 : ‖dPerp‖ ^ 2 = ‖toE d‖ ^ 2 - α₁ ^ 2 - α₀ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪dPerp, dPerp⟫ = ⟪dPerp, toE d⟫ - (-α₁) * ⟪dPerp, e₀⟫ - α₀ * ⟪dPerp, e₁⟫ by
          simp only [dPerp, inner_sub_right, real_inner_smul_right], hdPerp_e₀, hdPerp_e₁]
      simp only [dPerp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (toE d) e₀, real_inner_comm (toE d) e₁, hd_e₀, hd_e₁]; ring
    rw [hc2, hd2, hnorm_sq, hnorm_sq, hcd]; ring
  have hperp_orth : ⟪cPerp, dPerp⟫ = 0 := by
    rw [show ⟪cPerp, dPerp⟫ = ⟪cPerp, toE d⟫ - (-α₁) * ⟪cPerp, e₀⟫ - α₀ * ⟪cPerp, e₁⟫ by
      simp only [dPerp, inner_sub_right, real_inner_smul_right], hcPerp_e₀, hcPerp_e₁]
    simp only [cPerp, inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm (toE d) e₀, real_inner_comm (toE d) e₁, hd_e₀, hd_e₁, hinner_eq,
      dotProduct_comm, hdc]; ring
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Fintype.card (Fin 4) := by simp
  have hex_bE : ∃ bE : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)),
      bE 0 = e₀ ∧ bE 1 = e₁ ∧ cPerp = ‖cPerp‖ • bE 2 ∧ dPerp = ‖cPerp‖ • bE 3 := by
    by_cases hcP0 : cPerp = 0
    · have hdP0 : dPerp = 0 := norm_eq_zero.mp
        (sq_eq_zero_iff.mp (by rw [hperp_norm, hcP0, norm_zero, zero_pow two_ne_zero]))
      let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![e₀, e₁, 0, 0]
      have hv_orth : Orthonormal ℝ (({0, 1} : Set (Fin 4)).domRestrict v) := by
        rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
        simp only [Set.domRestrict_apply, Subtype.mk.injEq]
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · simpa [v] using he₀₀
        · simpa [v] using he₀₁
        · simpa [v] using he₁₀
        · simpa [v] using he₁₁
      obtain ⟨bE, hbE⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hfinrank
      exact ⟨bE, hbE 0 (Or.inl rfl), hbE 1 (Or.inr rfl), by simp [hcP0], by simp [hcP0, hdP0]⟩
    · have hmu_pos : 0 < ‖cPerp‖ := norm_pos_iff.mpr hcP0
      set mu : ℝ := ‖cPerp‖
      have hmu_ne : mu ≠ 0 := hmu_pos.ne'
      let e₂ : EuclideanSpace ℝ (Fin 4) := mu⁻¹ • cPerp
      let e₃ : EuclideanSpace ℝ (Fin 4) := mu⁻¹ • dPerp
      have he₂₂ : ⟪e₂, e₂⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmu_pos.le),
          inv_mul_cancel₀ hmu_ne, one_pow]
      have he₃₃ : ⟪e₃, e₃⟫ = 1 := by
        have hnd : ‖dPerp‖ = mu := by nlinarith [norm_nonneg dPerp, hmu_pos, hperp_norm]
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmu_pos.le),
          hnd, inv_mul_cancel₀ hmu_ne, one_pow]
      have he₂₀ : ⟪e₂, e₀⟫ = 0 := by simp [e₂, real_inner_smul_left, hcPerp_e₀]
      have he₂₁ : ⟪e₂, e₁⟫ = 0 := by simp [e₂, real_inner_smul_left, hcPerp_e₁]
      have he₃₀ : ⟪e₃, e₀⟫ = 0 := by simp [e₃, real_inner_smul_left, hdPerp_e₀]
      have he₃₁ : ⟪e₃, e₁⟫ = 0 := by simp [e₃, real_inner_smul_left, hdPerp_e₁]
      have he₂₃ : ⟪e₂, e₃⟫ = 0 := by
        simp [e₂, e₃, real_inner_smul_left, real_inner_smul_right, hperp_orth]
      let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![e₀, e₁, e₂, e₃]
      have hv_orth : Orthonormal ℝ ((Set.univ : Set (Fin 4)).domRestrict v) := by
        rw [orthonormal_iff_ite]; rintro ⟨i, -⟩ ⟨j, -⟩
        simp only [Set.domRestrict_apply, Subtype.mk.injEq]
        match i, j with
        | 0, 0 => exact he₀₀ | 0, 1 => exact he₀₁
        | 0, 2 => rw [real_inner_comm]; exact he₂₀ | 0, 3 => rw [real_inner_comm]; exact he₃₀
        | 1, 0 => exact he₁₀ | 1, 1 => exact he₁₁
        | 1, 2 => rw [real_inner_comm]; exact he₂₁ | 1, 3 => rw [real_inner_comm]; exact he₃₁
        | 2, 0 => exact he₂₀ | 2, 1 => exact he₂₁ | 2, 2 => exact he₂₂ | 2, 3 => exact he₂₃
        | 3, 0 => exact he₃₀ | 3, 1 => exact he₃₁
        | 3, 2 => rw [real_inner_comm]; exact he₂₃ | 3, 3 => exact he₃₃
      obtain ⟨bE, hbE⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hfinrank
      refine ⟨bE, hbE 0 trivial, hbE 1 trivial, ?_, ?_⟩
      · rw [hbE 2 trivial]; simp [v, e₂, smul_smul, mul_inv_cancel₀ hmu_ne]
      · rw [hbE 3 trivial]; simp [v, e₃, smul_smul, mul_inv_cancel₀ hmu_ne]
  obtain ⟨bE, hb0, hb1, hcP_eq, hdP_eq⟩ := hex_bE
  obtain ⟨J, hJT, hJJ, hJ0, hJ1, hJ2, -⟩ := complexStruct4_of_orthonormalBasis bE
  rw [hb0, hb1] at hJ0 hJ1
  have ha_eq : a = lam • e₀.ofLp := by ext i; simp [e₀, toE, mul_inv_cancel_left₀ hlam_ne]
  have hb_eq : b = lam • e₁.ofLp := by ext i; simp [e₁, toE, mul_inv_cancel_left₀ hlam_ne]
  have hc_eq : c = α₀ • e₀.ofLp + α₁ • e₁.ofLp + ‖cPerp‖ • (bE 2).ofLp := congrArg WithLp.ofLp
    (by calc toE c = α₀ • e₀ + α₁ • e₁ + cPerp := by dsimp only [cPerp]; abel
          _ = α₀ • e₀ + α₁ • e₁ + ‖cPerp‖ • bE 2 := congrArg (α₀ • e₀ + α₁ • e₁ + ·) hcP_eq)
  have hd_eq : d = (-α₁) • e₀.ofLp + α₀ • e₁.ofLp + ‖cPerp‖ • (bE 3).ofLp := congrArg WithLp.ofLp
    (by calc toE d = (-α₁) • e₀ + α₀ • e₁ + dPerp := by dsimp only [dPerp]; abel
          _ = (-α₁) • e₀ + α₀ • e₁ + ‖cPerp‖ • bE 3 := congrArg ((-α₁) • e₀ + α₀ • e₁ + ·) hdP_eq)
  refine ⟨J, hJT, hJJ, by rw [ha_eq, Matrix.mulVec_smul, hJ0, ← hb_eq], ?_⟩
  rw [hc_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hJ0, hJ1, hJ2, hd_eq]
  ext i; simp; ring

private lemma exists_skew_complex_structure_fin4 (sU rU sV rV : Fin 4 → ℝ)
    (h1 : rU ⬝ᵥ rU = sU ⬝ᵥ sU) (h2 : rU ⬝ᵥ sU = 0)
    (h3 : rV ⬝ᵥ rV = sV ⬝ᵥ sV) (h4 : rV ⬝ᵥ sV = 0)
    (h5 : rU ⬝ᵥ rV = sU ⬝ᵥ sV) (h6 : rU ⬝ᵥ sV + sU ⬝ᵥ rV = 0) :
    ∃ J : Matrix (Fin 4) (Fin 4) ℝ,
      Jᵀ = -J ∧ J * J = -1 ∧ J *ᵥ sU = rU ∧ J *ᵥ sV = rV := by
  have eq_zero_of_dot_zero : ∀ w : Fin 4 → ℝ, w ⬝ᵥ w = 0 → w = 0 := fun w hw ↦ by
    ext i
    have hsum : ∑ k : Fin 4, w k ^ 2 = 0 := by simpa [dotProduct, sq] using hw
    have hle := Finset.single_le_sum (f := fun k : Fin 4 ↦ w k ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w i)])
  by_cases hsU : sU = 0
  · subst hsU; have hrU : rU = 0 := eq_zero_of_dot_zero rU (by simpa using h1); subst hrU
    by_cases hsV : sV = 0
    · subst hsV; have hrV : rV = 0 := eq_zero_of_dot_zero rV (by simpa using h3); subst hrV
      exact ⟨stdComplexStruct4, stdComplexStruct4_transpose, stdComplexStruct4_mul_self,
        by simp, by simp⟩
    · obtain ⟨J, hJT, hJJ, hJV, hJU⟩ := exists_skew_complex_structure_fin4_of_ne_zero
        sV rV 0 0 hsV h3 h4 (by simp) (by simp) (by simp) (by simp)
      exact ⟨J, hJT, hJJ, hJU, hJV⟩
  · exact exists_skew_complex_structure_fin4_of_ne_zero sU rU sV rV hsU h1 h2 h3 h4 h5 h6

private lemma cancel_sq_linear_four_sq (α : ℝ) (u v : Fin 4 → ℝ[X])
    (hUU : (X - C α) ^ 2 ∣ ∑ k : Fin 4, (u k) ^ 2)
    (hVV : (X - C α) ^ 2 ∣ ∑ k : Fin 4, (v k) ^ 2) :
    ∃ u' v' : Fin 4 → ℝ[X],
      (X - C α) ^ 2 * (∑ k : Fin 4, (u' k) ^ 2) = ∑ k : Fin 4, (u k) ^ 2 ∧
      (X - C α) ^ 2 * (∑ k : Fin 4, u' k * v' k) = ∑ k : Fin 4, u k * v k ∧
      (X - C α) ^ 2 * (∑ k : Fin 4, (v' k) ^ 2) = ∑ k : Fin 4, (v k) ^ 2 := by
  have hdiv : ∀ w : Fin 4 → ℝ[X], (X - C α) ^ 2 ∣ ∑ k : Fin 4, (w k) ^ 2 →
      ∃ w' : Fin 4 → ℝ[X], ∀ k : Fin 4, w k = (X - C α) * w' k := by
    intro w ⟨m, hm⟩
    have hsum0 : ∑ j : Fin 4, (w j).eval α ^ 2 = 0 := by
      simpa [map_sum, map_pow, map_mul, map_sub, coe_evalRingHom] using congrArg (evalRingHom α) hm
    have hdvd : ∀ k : Fin 4, (X - C α) ∣ w k := fun k ↦ dvd_iff_isRoot.mpr <| by
      have hle := Finset.single_le_sum (f := fun j : Fin 4 ↦ (w j).eval α ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((w k).eval α)])
    exact ⟨fun k ↦ Classical.choose (hdvd k), fun k ↦ Classical.choose_spec (hdvd k)⟩
  obtain ⟨u', hu'⟩ := hdiv u hUU; obtain ⟨v', hv'⟩ := hdiv v hVV
  exact ⟨u', v',
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hu' k]; ring,
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hu' k, hv' k]; ring,
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hv' k]; ring⟩

private lemma cancel_irreducible_quadratic_four_sq (α β : ℝ) (hβ : 0 < β)
    (u v : Fin 4 → ℝ[X])
    (hUU : (X - C α) ^ 2 + C (β ^ 2) ∣ ∑ k : Fin 4, (u k) ^ 2)
    (hUV : (X - C α) ^ 2 + C (β ^ 2) ∣ ∑ k : Fin 4, u k * v k)
    (hVV : (X - C α) ^ 2 + C (β ^ 2) ∣ ∑ k : Fin 4, (v k) ^ 2) :
    ∃ u' v' : Fin 4 → ℝ[X],
      ((X - C α) ^ 2 + C (β ^ 2)) * (∑ k : Fin 4, (u' k) ^ 2) = ∑ k : Fin 4, (u k) ^ 2 ∧
      ((X - C α) ^ 2 + C (β ^ 2)) * (∑ k : Fin 4, u' k * v' k) = ∑ k : Fin 4, u k * v k ∧
      ((X - C α) ^ 2 + C (β ^ 2)) * (∑ k : Fin 4, (v' k) ^ 2) = ∑ k : Fin 4, (v k) ^ 2 := by
  set Q : ℝ[X] := (X - C α) ^ 2 + C (β ^ 2)
  have hQ_mon : Q.Monic := monic_X_sub_C_sq_add_C α (β ^ 2)
  have hQ_deg : Q.natDegree = 2 := natDegree_X_sub_C_sq_add_C α (β ^ 2)
  have hQ_ne_one : Q ≠ 1 := fun h1 ↦ by simp [h1] at hQ_deg
  have hdiv_form : ∀ w : ℝ[X], ∃ q : ℝ[X], ∃ r t : ℝ, w = Q * q + C r + C t * (X - C α) := by
    intro w; let rem := w %ₘ Q
    have hrem_deg : rem.natDegree < 2 := by
      simpa [hQ_deg] using natDegree_modByMonic_lt w hQ_mon hQ_ne_one
    have hlin : rem = C (rem.coeff 0) + C (rem.coeff 1) * X := by
      ext n; rcases n with _ | _ | n
      · simp
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
    have hrem_eq : rem = C (rem.eval α) + C (rem.coeff 1) * (X - C α) := by
      have hev : rem.eval α = rem.coeff 0 + rem.coeff 1 * α := by conv_lhs => rw [hlin]; simp
      rw [hev]; conv_lhs => rw [hlin]
      simp only [map_add, map_mul]; ring
    refine ⟨w /ₘ Q, rem.eval α, rem.coeff 1, ?_⟩
    calc w = rem + Q * (w /ₘ Q) := (modByMonic_add_div w Q).symm
      _ = C (rem.eval α) + C (rem.coeff 1) * (X - C α) + Q * (w /ₘ Q) :=
        congrArg (· + Q * (w /ₘ Q)) hrem_eq
      _ = Q * (w /ₘ Q) + C (rem.eval α) + C (rem.coeff 1) * (X - C α) := by ring
  choose qu rU sU hu_dec using fun k : Fin 4 ↦ hdiv_form (u k)
  choose qv rV sV hv_dec using fun k : Fin 4 ↦ hdiv_form (v k)
  have hrem_zero : ∀ {c₀ c₁ : ℝ}, Q ∣ C c₀ + C c₁ * (X - C α) → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ ⟨m, hm⟩
    have hlin0 : C c₀ + C c₁ * (X - C α) = 0 := by
      by_contra hne
      have hm0 : m ≠ 0 := fun h0 ↦ hne (by simp [hm, h0])
      have h1 : (C c₀ + C c₁ * (X - C α)).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      have h2 : (Q * m).natDegree ≥ 2 := by rw [natDegree_mul hQ_mon.ne_zero hm0, hQ_deg]; omega
      rw [hm] at h1; omega
    exact ⟨by simpa using congrArg (fun P : ℝ[X] ↦ P.eval α) hlin0,
      by simpa using congrArg (fun P : ℝ[X] ↦ P.coeff 1) hlin0⟩
  have hdot_rel : ∀ (w₁ w₂ q₁ q₂ : Fin 4 → ℝ[X]) (r₁ s₁ r₂ s₂ : Fin 4 → ℝ),
      (∀ k, w₁ k = Q * q₁ k + C (r₁ k) + C (s₁ k) * (X - C α)) →
      (∀ k, w₂ k = Q * q₂ k + C (r₂ k) + C (s₂ k) * (X - C α)) →
      Q ∣ ∑ k : Fin 4, w₁ k * w₂ k →
      r₁ ⬝ᵥ r₂ = β ^ 2 * (s₁ ⬝ᵥ s₂) ∧ r₁ ⬝ᵥ s₂ + s₁ ⬝ᵥ r₂ = 0 := by
    intro w₁ w₂ q₁ q₂ r₁ s₁ r₂ s₂ hw₁ hw₂ hdvd
    have hsq_rel : (X - C α) ^ 2 = Q - C (β ^ 2) := by dsimp only [Q]; ring
    have hexp_k : ∀ k : Fin 4, w₁ k * w₂ k =
        Q * (Q * q₁ k * q₂ k + q₁ k * (C (r₂ k) + C (s₂ k) * (X - C α)) +
          q₂ k * (C (r₁ k) + C (s₁ k) * (X - C α)) + C (s₁ k * s₂ k)) +
        (C (r₁ k * r₂ k - β ^ 2 * (s₁ k * s₂ k)) + C (r₁ k * s₂ k + s₁ k * r₂ k) * (X - C α)) :=
      fun k ↦ by
        rw [hw₁ k, hw₂ k]
        have hring : (Q * q₁ k + C (r₁ k) + C (s₁ k) * (X - C α)) *
              (Q * q₂ k + C (r₂ k) + C (s₂ k) * (X - C α)) =
            Q * (Q * q₁ k * q₂ k + q₁ k * (C (r₂ k) + C (s₂ k) * (X - C α)) +
              q₂ k * (C (r₁ k) + C (s₁ k) * (X - C α))) +
            C (r₁ k * r₂ k) + C (r₁ k * s₂ k + s₁ k * r₂ k) * (X - C α) +
            C (s₁ k * s₂ k) * (X - C α) ^ 2 := by simp only [map_add, map_mul]; ring
        rw [hring, hsq_rel]; simp only [map_sub, map_add, map_mul, map_pow]; ring
    have hexp : ∑ k : Fin 4, w₁ k * w₂ k =
        Q * (∑ k : Fin 4, (Q * q₁ k * q₂ k +
          q₁ k * (C (r₂ k) + C (s₂ k) * (X - C α)) +
          q₂ k * (C (r₁ k) + C (s₁ k) * (X - C α)) + C (s₁ k * s₂ k))) +
        (C (r₁ ⬝ᵥ r₂ - β ^ 2 * (s₁ ⬝ᵥ s₂)) + C (r₁ ⬝ᵥ s₂ + s₁ ⬝ᵥ r₂) * (X - C α)) := by
      simp_rw [hexp_k]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, ← map_sum]; congr 1
      · congr 1; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      · congr 1; congr 1; rw [Finset.sum_add_distrib]; rfl
    obtain ⟨h0, h1⟩ := hrem_zero ((dvd_add_right (dvd_mul_right Q _)).mp (hexp ▸ hdvd))
    exact ⟨sub_eq_zero.mp h0, h1⟩
  obtain ⟨h1_raw, h2_raw⟩ := hdot_rel u u qu qu rU sU rU sU hu_dec hu_dec (by simpa [sq] using hUU)
  obtain ⟨h3_raw, h4_raw⟩ := hdot_rel v v qv qv rV sV rV sV hv_dec hv_dec (by simpa [sq] using hVV)
  obtain ⟨h5_raw, h6_raw⟩ := hdot_rel u v qu qv rU sU rV sV hu_dec hv_dec hUV
  obtain ⟨J, hJT, hJJ, hJU, hJV⟩ := exists_skew_complex_structure_fin4 sU (β⁻¹ • rU) sV (β⁻¹ • rV)
    (by simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, h1_raw]; field_simp [hβ.ne'])
    (by simp only [smul_dotProduct, smul_eq_mul]
        rw [show rU ⬝ᵥ sU = 0 by rw [dotProduct_comm sU rU] at h2_raw; linarith, mul_zero])
    (by simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, h3_raw]; field_simp [hβ.ne'])
    (by simp only [smul_dotProduct, smul_eq_mul]
        rw [show rV ⬝ᵥ sV = 0 by rw [dotProduct_comm sV rV] at h4_raw; linarith, mul_zero])
    (by simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, h5_raw]; field_simp [hβ.ne'])
    (by simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_add, h6_raw, mul_zero])
  let Jp : Matrix (Fin 4) (Fin 4) ℝ[X] := J.map C
  have hJpT : Jpᵀ = -Jp := Matrix.ext fun i j ↦ by
    change C (J j i) = -C (J i j)
    have h := congrFun (congrFun hJT i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; rw [h, map_neg]
  have hJp_sq : Jp * Jp = -1 := by
    have hmap : Jp * Jp = (J * J).map C := Matrix.ext fun i j ↦ by
      simp [Jp, Matrix.mul_apply, map_sum, map_mul]
    rw [hmap, hJJ]; exact Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply, map_neg]; split_ifs <;> simp
  let L : Matrix (Fin 4) (Fin 4) ℝ[X] :=
    C β • Jp - (X - C α) • (1 : Matrix (Fin 4) (Fin 4) ℝ[X])
  have hLT : Lᵀ = -(C β • Jp) - (X - C α) • (1 : Matrix (Fin 4) (Fin 4) ℝ[X]) := by
    simp only [L, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hJpT, smul_neg]
  have hL_prod : ∀ s : ℝ[X], (s • Jp - (X - C α) • (1 : Matrix (Fin 4) (Fin 4) ℝ[X])) *
      ((-s) • Jp - (X - C α) • 1) = (s ^ 2 + (X - C α) ^ 2) • 1 := fun s ↦ by
    have h1 : (s • Jp) * ((-s) • Jp) = s ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ[X]) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hJp_sq, smul_neg, neg_smul, neg_neg, smul_smul, ← sq]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      smul_smul, smul_smul, smul_smul, ← sq, Matrix.one_mul]
    exact Matrix.ext fun i j ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
  have hLTL : Lᵀ * L = Q • (1 : Matrix (Fin 4) (Fin 4) ℝ[X]) := by
    rw [hLT]; have h := hL_prod (-C β)
    simp only [neg_smul, neg_neg, neg_sq, ← C_pow] at h; simpa [L, Q, add_comm] using h
  have hLLT : L * Lᵀ = Q • (1 : Matrix (Fin 4) (Fin 4) ℝ[X]) := by
    rw [hLT]; have h := hL_prod (C β)
    simp only [neg_smul, ← C_pow] at h; simpa [L, Q, add_comm] using h
  let u' : Fin 4 → ℝ[X] := L *ᵥ qu - fun k ↦ C (sU k)
  let v' : Fin 4 → ℝ[X] := L *ᵥ qv - fun k ↦ C (sV k)
  have hrec : ∀ (w q : Fin 4 → ℝ[X]) (r t : Fin 4 → ℝ),
      (∀ k, w k = Q * q k + C (r k) + C (t k) * (X - C α)) →
      J *ᵥ t = β⁻¹ • r → Lᵀ *ᵥ (L *ᵥ q - fun k ↦ C (t k)) = w := by
    intro w q r t hw hJt
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hLTL, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hLT_c : Lᵀ *ᵥ (fun k ↦ C (t k)) =
        -(fun k ↦ C (r k)) - (X - C α) • (fun k ↦ C (t k)) := by
      rw [hLT, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      congr 1; congr 1; funext k
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Jp, Matrix.map_apply]
      have hk : ∑ j : Fin 4, J k j * t j = β⁻¹ * r k := congrFun hJt k
      have hsum : (∑ j : Fin 4, C (J k j) * C (t j)) = C (∑ j : Fin 4, J k j * t j) := by
        simp only [map_sum, map_mul]
      rw [hsum, hk, ← map_mul, mul_inv_cancel_left₀ hβ.ne']
    rw [hLT_c]; funext k; rw [hw k]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hu_rec : Lᵀ *ᵥ u' = u := hrec u qu rU sU hu_dec hJU
  have hv_rec : Lᵀ *ᵥ v' = v := hrec v qv rV sV hv_dec hJV
  have hdot_cancel : ∀ a' b' : Fin 4 → ℝ[X], Q * (a' ⬝ᵥ b') = (Lᵀ *ᵥ a') ⬝ᵥ (Lᵀ *ᵥ b') :=
    fun a' b' ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hLLT,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
  exact ⟨u', v', by simpa [dotProduct, sq, hu_rec] using hdot_cancel u' u',
    by simpa [dotProduct, hu_rec, hv_rec] using hdot_cancel u' v',
    by simpa [dotProduct, sq, hv_rec] using hdot_cancel v' v'⟩

private lemma cancel_monicNonnegQuadratic_four_sq {Q : ℝ[X]} (hQ : Q.IsMonicNonnegQuadratic)
    (u v : Fin 4 → ℝ[X])
    (hUU : Q ∣ ∑ k : Fin 4, (u k) ^ 2)
    (hUV : Q ∣ ∑ k : Fin 4, u k * v k)
    (hVV : Q ∣ ∑ k : Fin 4, (v k) ^ 2) :
    ∃ u' v' : Fin 4 → ℝ[X],
      Q * (∑ k : Fin 4, (u' k) ^ 2) = ∑ k : Fin 4, (u k) ^ 2 ∧
      Q * (∑ k : Fin 4, u' k * v' k) = ∑ k : Fin 4, u k * v k ∧
      Q * (∑ k : Fin 4, (v' k) ^ 2) = ∑ k : Fin 4, (v k) ^ 2 := by
  obtain ⟨α, s, hs, rfl⟩ := isMonicNonnegQuadratic_iff_exists_sq_add_C.mp hQ
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [map_zero, add_zero] at hUU hVV ⊢
    exact cancel_sq_linear_four_sq α u v hUU hVV
  · rw [← Real.sq_sqrt hs_pos.le] at hUU hUV hVV ⊢
    exact cancel_irreducible_quadratic_four_sq α (Real.sqrt s) (Real.sqrt_pos.mpr hs_pos) u v
      hUU hUV hVV

private lemma lawrencePrism_poly_eq_iff (A B C : ℝ[X]) (u v : Fin 4 → ℝ[X]) :
    (Polynomial.C A + Polynomial.C (2 * B) * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 =
      ∑ k : Fin 4, (Polynomial.C (u k) + Polynomial.C (v k) * Polynomial.X) ^ 2) ↔
    (A = ∑ k : Fin 4, (u k) ^ 2 ∧ B = ∑ k : Fin 4, u k * v k ∧
      C = ∑ k : Fin 4, (v k) ^ 2) := by
  have hrhs : ∑ k : Fin 4, (Polynomial.C (u k) + Polynomial.C (v k) * Polynomial.X) ^ 2 =
      Polynomial.C (∑ k : Fin 4, (u k) ^ 2) +
        Polynomial.C (2 * ∑ k : Fin 4, u k * v k) * Polynomial.X +
        Polynomial.C (∑ k : Fin 4, (v k) ^ 2) * Polynomial.X ^ 2 := by
    simp only [map_sum, map_mul, map_ofNat, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_pow]; ring
  rw [hrhs]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ by rw [h0, h1, h2]⟩
  have h0 := congrArg (fun P : ℝ[X][X] ↦ P.coeff 0) h
  have h1 := congrArg (fun P : ℝ[X][X] ↦ P.coeff 1) h
  have h2 := congrArg (fun P : ℝ[X][X] ↦ P.coeff 2) h
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at h0 h1 h2
  norm_num at h0 h1 h2; exact ⟨h0, h1, h2⟩

private lemma lawrencePrism_exists_four_sq_of_nonneg {A B C : ℝ[X]}
    (hnonneg : ∀ x y : ℝ, 0 ≤ A.eval y + 2 * B.eval y * x + C.eval y * x ^ 2) :
    ∃ u v : Fin 4 → ℝ[X],
      A = ∑ k : Fin 4, (u k) ^ 2 ∧ B = ∑ k : Fin 4, u k * v k ∧
      C = ∑ k : Fin 4, (v k) ^ 2 := by
  by_cases hC0 : C = 0
  · subst hC0
    have hB0 : B = 0 := Polynomial.funext fun y ↦ by
      rw [eval_zero]; by_contra hBy
      have h := hnonneg (-(A.eval y + 1) / (2 * B.eval y)) y
      rw [eval_zero, zero_mul, add_zero, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hBy)] at h
      linarith
    subst hB0
    obtain ⟨g, h, -, -, hA_sq⟩ := eval_nonneg_iff_exists_sq_add_sq.mp
      fun y ↦ by simpa using hnonneg 0 y
    exact ⟨![g, h, 0, 0], 0, by simp [Fin.sum_univ_four, hA_sq], by simp, by simp⟩
  · have hC_nonneg : C.IsNonnegRealPoly := fun y ↦ by
      by_contra hlt; push Not at hlt
      let M : ℝ := 1 + |A.eval y| + 2 * |B.eval y|; let x : ℝ := M / (-C.eval y) + 1
      have hpos : 0 < -C.eval y := neg_pos.mpr hlt
      have hx1 : 1 ≤ x := le_add_of_nonneg_left (div_nonneg (by positivity) hpos.le)
      have hCx : C.eval y * x ≤ -M := by
        have : C.eval y * x = -M + C.eval y := by dsimp only [x]; field_simp [hlt.ne]
        linarith
      have hval := hnonneg x y
      have hA_le : A.eval y ≤ |A.eval y| * x :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hx1)
      have hB_le : 2 * B.eval y * x ≤ 2 * |B.eval y| * x := by nlinarith [le_abs_self (B.eval y)]
      have hCx2 : C.eval y * x ^ 2 ≤ (-M) * x := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCx (by linarith)
      nlinarith
    have hD_nonneg : ∀ y : ℝ, 0 ≤ (A * C - B ^ 2).eval y := fun y ↦ by
      simp only [eval_sub, eval_mul, eval_pow]
      rcases eq_or_lt_of_le (hC_nonneg y) with hCy0 | hCy_pos
      · have hBy0 : B.eval y = 0 := by
          by_contra hBy
          have h := hnonneg (-(A.eval y + 1) / (2 * B.eval y)) y
          rw [← hCy0, zero_mul, add_zero, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hBy)] at h
          linarith
        rw [← hCy0, hBy0]; norm_num
      · have h := hnonneg (-B.eval y / C.eval y) y
        have hmul : C.eval y * (A.eval y + 2 * B.eval y * (-B.eval y / C.eval y) +
            C.eval y * (-B.eval y / C.eval y) ^ 2) = A.eval y * C.eval y - B.eval y ^ 2 := by
          field_simp [hCy_pos.ne']; ring
        rw [← hmul]; exact mul_nonneg hCy_pos.le h
    obtain ⟨d₁, d₂, -, -, hD_sq⟩ := eval_nonneg_iff_exists_sq_add_sq.mp hD_nonneg
    have hlc : 0 < C.leadingCoeff := hC_nonneg.leadingCoeff_pos hC0
    let c₀ : ℝ := C.leadingCoeff
    have hCmon_mon : (Polynomial.C c₀⁻¹ * C).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc.ne']
    have hCmon_nonneg : (Polynomial.C c₀⁻¹ * C).IsNonnegRealPoly := fun y ↦ by
      rw [eval_mul, eval_C]; exact mul_nonneg (inv_nonneg.mpr hlc.le) (hC_nonneg y)
    obtain ⟨S, hS_mem, hS_prod⟩ :=
      exists_multiset_monic_nonneg_quadratic hCmon_mon hCmon_nonneg
    have hC_fac : C = Polynomial.C c₀ * S.prod := by
      rw [hS_prod, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc.ne', C_1, one_mul]
    have hinit : ∑ k : Fin 4, (![B, d₁, d₂, 0] k) ^ 2 = Polynomial.C c₀ * S.prod * A ∧
        ∑ k : Fin 4, ![B, d₁, d₂, 0] k * ![C, 0, 0, 0] k = Polynomial.C c₀ * S.prod * B ∧
        ∑ k : Fin 4, (![C, 0, 0, 0] k) ^ 2 = Polynomial.C c₀ * S.prod * C :=
      ⟨by simp [Fin.sum_univ_four, ← hC_fac, add_assoc, ← hD_sq]; ring,
       by simp [Fin.sum_univ_four, ← hC_fac, mul_comm],
       by simp [Fin.sum_univ_four, ← hC_fac, sq]⟩
    have hcancel_all : ∀ (T : Multiset ℝ[X]), (∀ q ∈ T, q.IsMonicNonnegQuadratic) →
        (∃ u₀ v₀ : Fin 4 → ℝ[X],
          ∑ k : Fin 4, (u₀ k) ^ 2 = Polynomial.C c₀ * T.prod * A ∧
          ∑ k : Fin 4, u₀ k * v₀ k = Polynomial.C c₀ * T.prod * B ∧
          ∑ k : Fin 4, (v₀ k) ^ 2 = Polynomial.C c₀ * T.prod * C) →
        ∃ u₁ v₁ : Fin 4 → ℝ[X],
          ∑ k : Fin 4, (u₁ k) ^ 2 = Polynomial.C c₀ * A ∧
          ∑ k : Fin 4, u₁ k * v₁ k = Polynomial.C c₀ * B ∧
          ∑ k : Fin 4, (v₁ k) ^ 2 = Polynomial.C c₀ * C := fun T ↦ by
      induction T using Multiset.induction_on with
      | empty =>
        intro _ ⟨u₀, v₀, h1, h2, h3⟩
        exact ⟨u₀, v₀, by simpa using h1, by simpa using h2, by simpa using h3⟩
      | cons q T' ih =>
        intro hT ⟨u₀, v₀, h1, h2, h3⟩
        have hq : q.IsMonicNonnegQuadratic := hT q (Multiset.mem_cons_self q T')
        rw [Multiset.prod_cons] at h1 h2 h3
        obtain ⟨u', v', hu', huv', hv'⟩ := cancel_monicNonnegQuadratic_four_sq hq u₀ v₀
          ⟨Polynomial.C c₀ * T'.prod * A, by rw [h1]; ring⟩
          ⟨Polynomial.C c₀ * T'.prod * B, by rw [h2]; ring⟩
          ⟨Polynomial.C c₀ * T'.prod * C, by rw [h3]; ring⟩
        refine ih (fun r hr ↦ hT r (Multiset.mem_cons_of_mem hr)) ⟨u', v',
          mul_left_cancel₀ hq.1.ne_zero (by rw [hu', h1]; ring),
          mul_left_cancel₀ hq.1.ne_zero (by rw [huv', h2]; ring),
          mul_left_cancel₀ hq.1.ne_zero (by rw [hv', h3]; ring)⟩
    obtain ⟨u₁, v₁, hu₁, huv₁, hv₁⟩ :=
      hcancel_all S hS_mem ⟨![B, d₁, d₂, 0], ![C, 0, 0, 0], hinit⟩
    let s₀ : ℝ := (Real.sqrt c₀)⁻¹
    have hs₀_sq : s₀ ^ 2 * c₀ = 1 := by
      dsimp only [s₀]; rw [inv_pow, Real.sq_sqrt hlc.le, inv_mul_cancel₀ hlc.ne']
    refine ⟨fun k ↦ Polynomial.C s₀ * u₁ k, fun k ↦ Polynomial.C s₀ * v₁ k, ?_, ?_, ?_⟩
    · simp_rw [mul_pow, ← Finset.mul_sum, hu₁, ← mul_assoc, ← C_pow, ← C_mul, hs₀_sq, C_1, one_mul]
    · have hmul : ∑ k : Fin 4, (Polynomial.C s₀ * u₁ k) * (Polynomial.C s₀ * v₁ k) =
          Polynomial.C (s₀ ^ 2) * ∑ k : Fin 4, u₁ k * v₁ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [C_pow]; ring
      rw [hmul, huv₁, ← mul_assoc, ← C_mul, hs₀_sq, C_1, one_mul]
    · simp_rw [mul_pow, ← Finset.mul_sum, hv₁, ← mul_assoc, ← C_pow, ← C_mul, hs₀_sq, C_1, one_mul]

/-- **Four-square theorem on two-dimensional Lawrence prisms**: for `A, B, C : ℝ[X]` with
`A.natDegree ≤ 2 * h₁` and `C.natDegree ≤ 2 * h₂`, nonnegativity of
`A(y) + 2 B(y) x + C(y) x²` on `ℝ²`, nonnegativity on `(ℝˣ)²`, and a four-square representation
`∑ k : Fin 4, (u_k(Y) + v_k(Y) X)²` in `ℝ[Y][X]` with `deg u_k ≤ h₁` and `deg v_k ≤ h₂` are
equivalent. -/
theorem lawrencePrism_nonneg_tfae {h₁ h₂ : ℕ} {A B C : ℝ[X]}
    (hA : A.natDegree ≤ 2 * h₁) (hC : C.natDegree ≤ 2 * h₂) :
    [∀ x y : ℝ, 0 ≤ A.eval y + 2 * B.eval y * x + C.eval y * x ^ 2,
     ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → 0 ≤ A.eval y + 2 * B.eval y * x + C.eval y * x ^ 2,
     ∃ u v : Fin 4 → ℝ[X],
       (∀ k, (u k).natDegree ≤ h₁) ∧ (∀ k, (v k).natDegree ≤ h₂) ∧
       Polynomial.C A + Polynomial.C (2 * B) * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 =
         ∑ k : Fin 4, (Polynomial.C (u k) + Polynomial.C (v k) * Polynomial.X) ^ 2].TFAE := by
  tfae_have 1 → 2 := fun h x y _ _ ↦ h x y
  tfae_have 2 → 1 := by
    intro h x y
    let xn : ℕ → ℝ := fun n ↦ if x = 0 then 1 / ((n : ℝ) + 1) else x
    let yn : ℕ → ℝ := fun n ↦ if y = 0 then 1 / ((n : ℝ) + 1) else y
    have hxt : ∀ z : ℝ, Filter.Tendsto (fun n : ℕ ↦ if z = 0 then 1 / ((n : ℝ) + 1) else z)
        Filter.atTop (nhds z) := fun z ↦ by
      split_ifs with hz
      · subst hz; exact tendsto_one_div_add_atTop_nhds_zero_nat
      · exact tendsto_const_nhds
    have hft : Filter.Tendsto
        (fun n : ℕ ↦ A.eval (yn n) + 2 * B.eval (yn n) * xn n + C.eval (yn n) * xn n ^ 2)
        Filter.atTop (nhds (A.eval y + 2 * B.eval y * x + C.eval y * x ^ 2)) :=
      ((A.continuous.continuousAt.tendsto.comp (hxt y)).add
        ((tendsto_const_nhds.mul (B.continuous.continuousAt.tendsto.comp (hxt y))).mul (hxt x))).add
        ((C.continuous.continuousAt.tendsto.comp (hxt y)).mul ((hxt x).pow 2))
    have hne : ∀ (z : ℝ) (n : ℕ), (if z = 0 then 1 / ((n : ℝ) + 1) else z) ≠ 0 := fun z n ↦ by
      split_ifs with hz
      · positivity
      · exact hz
    exact ge_of_tendsto hft
      (Filter.Eventually.of_forall fun n ↦ h (xn n) (yn n) (hne x n) (hne y n))
  tfae_have 3 → 1 := by
    rintro ⟨u, v, -, -, heq⟩ x y
    obtain ⟨rfl, rfl, rfl⟩ := (lawrencePrism_poly_eq_iff A B C u v).mp heq
    have hsum : (∑ k : Fin 4, (u k) ^ 2).eval y + 2 * (∑ k : Fin 4, u k * v k).eval y * x +
        (∑ k : Fin 4, (v k) ^ 2).eval y * x ^ 2 =
        ∑ k : Fin 4, ((u k).eval y + (v k).eval y * x) ^ 2 := by
      simp only [← coe_evalRingHom, map_sum, map_pow, map_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  tfae_have 1 → 3 := by
    intro hnonneg
    obtain ⟨u, v, hAu, hBuv, hCv⟩ := lawrencePrism_exists_four_sq_of_nonneg hnonneg
    refine ⟨u, v, fun k ↦ ?_, fun k ↦ ?_,
      (lawrencePrism_poly_eq_iff A B C u v).mpr ⟨hAu, hBuv, hCv⟩⟩
    · have := two_mul_natDegree_le_natDegree_sum_sq Finset.univ u (Finset.mem_univ k)
      rw [← hAu] at this; omega
    · have := two_mul_natDegree_le_natDegree_sum_sq Finset.univ v (Finset.mem_univ k)
      rw [← hCv] at this; omega
  tfae_finish

/-- Equivalence between pointwise nonnegativity of `A(y) + 2 B(y) x + C(y) x²` on `ℝ²` and a
four-square decomposition in `ℝ[Y][X]` with degree bounds `deg u_k ≤ h₁`, `deg v_k ≤ h₂`. -/
theorem lawrencePrism_nonneg_iff_exists_sum_four_sq {h₁ h₂ : ℕ} {A B C : ℝ[X]}
    (hA : A.natDegree ≤ 2 * h₁) (hC : C.natDegree ≤ 2 * h₂) :
    (∀ x y : ℝ, 0 ≤ A.eval y + 2 * B.eval y * x + C.eval y * x ^ 2) ↔
      ∃ u v : Fin 4 → ℝ[X],
        (∀ k, (u k).natDegree ≤ h₁) ∧ (∀ k, (v k).natDegree ≤ h₂) ∧
        Polynomial.C A + Polynomial.C (2 * B) * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 =
          ∑ k : Fin 4, (Polynomial.C (u k) + Polynomial.C (v k) * Polynomial.X) ^ 2 :=
  (lawrencePrism_nonneg_tfae hA hC).out 1 3

/-! ### Part 5: Concrete Positive and Negative Witnesses -/

/-- Positive witness: `X ^ 2 + 1 : ℝ[X]` is a sum of two squares with degree bound `2 * 1 ≤ 2`. -/
theorem exists_sq_add_sq_X_sq_add_one :
    ∃ g h : ℝ[X],
      2 * g.natDegree ≤ (X ^ 2 + 1 : ℝ[X]).natDegree ∧
      2 * h.natDegree ≤ (X ^ 2 + 1 : ℝ[X]).natDegree ∧
      (X ^ 2 + 1 : ℝ[X]) = g ^ 2 + h ^ 2 :=
  eval_nonneg_iff_exists_sq_add_sq.mp fun t ↦ by
    simp only [eval_add, eval_pow, eval_X, eval_one]; positivity

/-- Negative witness: `X : ℝ[X]` is not a sum of two squares in `ℝ[X]`. -/
theorem not_exists_sq_add_sq_X :
    ¬ ∃ g h : ℝ[X], (X : ℝ[X]) = g ^ 2 + h ^ 2 := by
  rintro ⟨g, h, heq⟩
  have hneg := congrArg (fun P : ℝ[X] ↦ P.eval (-1)) heq
  simp only [eval_X, eval_add, eval_pow] at hneg
  nlinarith [sq_nonneg (g.eval (-1)), sq_nonneg (h.eval (-1))]

/-- Interval positive witness: `1 - X ^ 2` admits a Markov–Lukács representation on `[-1, 1]`. -/
theorem exists_markovLukacs_one_sub_X_sq_Icc :
    ∃ g₀ h₀ g₁ h₁ : ℝ[X],
      g₀.natDegree ≤ 1 ∧ h₀.natDegree ≤ 1 ∧ g₁.natDegree ≤ 0 ∧ h₁.natDegree ≤ 0 ∧
      (1 - X ^ 2 : ℝ[X]) = (g₀ ^ 2 + h₀ ^ 2) + (X - C (-1)) * (C 1 - X) * (g₁ ^ 2 + h₁ ^ 2) :=
  (eval_nonneg_Icc_iff_exists_markovLukacs (a₀ := -1) (a₁ := 1) (c := 1) (by norm_num) le_rfl
    ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))).mp fun t ⟨ht₀, ht₁⟩ ↦ by
      simp only [eval_sub, eval_one, eval_pow, eval_X]; nlinarith

/-- Negative witness contrasting `[-1, 1]` with `ℝ`: `1 - X ^ 2` is not nonnegative on `ℝ`. -/
theorem not_eval_nonneg_one_sub_X_sq :
    ¬ ∀ t : ℝ, 0 ≤ (1 - X ^ 2 : ℝ[X]).eval t := fun h ↦ by
  have h2 := h 2; simp only [eval_sub, eval_one, eval_pow, eval_X] at h2; norm_num at h2

/-- Concrete positive Lawrence prism witness: `(X² + 1) + 2 X · T + 1 · T²` admits a four-square
representation with `h₁ = 1`, `h₂ = 0`. -/
theorem exists_lawrencePrism_four_sq_example :
    ∃ u v : Fin 4 → ℝ[X],
      (∀ k, (u k).natDegree ≤ 1) ∧ (∀ k, (v k).natDegree ≤ 0) ∧
      Polynomial.C (X ^ 2 + 1 : ℝ[X]) + Polynomial.C (2 * X : ℝ[X]) * Polynomial.X +
        Polynomial.C (1 : ℝ[X]) * Polynomial.X ^ 2 =
        ∑ k : Fin 4, (Polynomial.C (u k) + Polynomial.C (v k) * Polynomial.X) ^ 2 :=
  (lawrencePrism_nonneg_iff_exists_sum_four_sq
    ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)) :
      (X ^ 2 + 1 : ℝ[X]).natDegree ≤ 2 * 1)
    (by simp : (1 : ℝ[X]).natDegree ≤ 2 * 0)).mp fun x y ↦ by
      simp only [eval_add, eval_pow, eval_X, eval_one]; nlinarith [sq_nonneg (y + x)]

/-- Concrete negative Lawrence prism witness: `2 · T + 1 · T²` is not a sum of four squares in
`ℝ[Y][X]`. -/
theorem not_lawrencePrism_four_sq_example :
    ¬ ∃ u v : Fin 4 → ℝ[X],
      Polynomial.C (0 : ℝ[X]) + Polynomial.C (2 * (1 : ℝ[X])) * Polynomial.X +
        Polynomial.C (1 : ℝ[X]) * Polynomial.X ^ 2 =
        ∑ k : Fin 4, (Polynomial.C (u k) + Polynomial.C (v k) * Polynomial.X) ^ 2 := by
  rintro ⟨u, v, heq⟩
  obtain ⟨hA, -, hC⟩ := (lawrencePrism_poly_eq_iff 0 1 1 u v).mp heq
  have hnonneg := (lawrencePrism_nonneg_iff_exists_sum_four_sq
    (A := 0) (B := 1) (C := 1) (h₁ := 0) (h₂ := 0) (by simp) (by simp)).mpr ⟨u, v,
      fun k ↦ by
        have := two_mul_natDegree_le_natDegree_sum_sq Finset.univ u (Finset.mem_univ k)
        rw [← hA, natDegree_zero] at this; omega,
      fun k ↦ by
        have := two_mul_natDegree_le_natDegree_sum_sq Finset.univ v (Finset.mem_univ k)
        rw [← hC, natDegree_one] at this; omega,
      heq⟩
  have hbad := hnonneg (-1) 0; simp only [eval_zero, eval_one] at hbad; norm_num at hbad

end Polynomial
