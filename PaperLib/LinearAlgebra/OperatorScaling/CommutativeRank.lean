/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank
public import PaperLib.Algebra.PolynomialIdentity.Multilinearization
public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Commutative Matrix Rank, Bounded-Grid Non-Vanishing, and Fortin--Reutenauer Factorization

Algebraic foundations linking commutative rational matrix rank, noncommutative inner rank, bounded
integer polynomial non-vanishing, Amitsur--Levitzki polynomial non-vanishing, and
Fortin--Reutenauer's factor-2 bound:

- `MvPolynomial.forall_rename_perm_eq_iff_isSymmetric`: permutation-invariant polynomials are
  precisely the symmetric polynomials.
- `MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree`: over any characteristic-zero integral
  domain `R`, every nonzero `p : MvPolynomial σ R` is non-vanishing at a finitely supported tuple
  `a : σ → ℕ` satisfying `∑ i ∈ p.vars, a i ≤ p.totalDegree` and `∀ i, a i ≤ p.degreeOf i`.
- `Matrix.exists_matrix_eval_ne_zero_of_gt_half_degree`: over any field `F`, any nonzero
  noncommutative polynomial `f : FreeAlgebra F X` of total degree `≤ k` evaluates to a nonzero
  matrix on `Matrix (Fin d) (Fin d) F` whenever `k / 2 < d`.
- `Matrix.commPencil`, `Matrix.commRank`: commutative linear pencils and rational-function rank,
  determinantal submatrix characterizations, commutative nonsingularity equivalences, and maximal
  specialization rank `commRank M = sSup { (M.map (eval c)).rank | c : ι → F }`.
- `Matrix.noncommPencil`, `Matrix.innerRank`, `Matrix.IsFullMatrix`, and
  `Matrix.innerRank_noncommPencil_le_two_mul_commRank`: Cohn's inner rank over associative rings,
  universal division-ring rank bound `divRingRank (M.map φ) ≤ innerRank M`, and the
  Fortin--Reutenauer inequality `innerRank (noncommPencil A) ≤ 2 * commRank (commPencil A)`.

## Main declarations

- `forall_rename_perm_eq_iff_isSymmetric`, `exists_nat_eval_ne_zero_le_totalDegree`,
  `exists_nat_eval_ne_zero_fintype`, `exists_matrix_eval_ne_zero_of_gt_half_degree`,
  `commPencil`, `map_eval_commPencil`, `commRank`, `le_commRank_iff_exists_submatrix_det_ne_zero`.
-/

@[expose] public section

namespace MvPolynomial

/-- The polynomials invariant under all coordinate permutations `Equiv.Perm σ` are precisely the
symmetric polynomials `MvPolynomial.IsSymmetric`. -/
theorem forall_rename_perm_eq_iff_isSymmetric {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) :
    (∀ π : Equiv.Perm σ, MvPolynomial.rename π p = p) ↔ p.IsSymmetric :=
  Iff.rfl

section BoundedGridNonvanishing

private noncomputable def toPolyX {σ R : Type*} [CommSemiring R] [DecidableEq σ] (x : σ) :
    MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun y ↦ if y = x then Polynomial.X else Polynomial.C (MvPolynomial.X y))

private lemma toPolyX_monomial {σ R : Type*} [CommSemiring R] [DecidableEq σ] (x : σ)
    (m : σ →₀ ℕ) (c : R) :
    toPolyX x (MvPolynomial.monomial m c) =
      Polynomial.monomial (m x) (MvPolynomial.monomial (m.erase x) c) := by
  classical
  rw [toPolyX, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  by_cases hx : m x = 0
  · have herase : m.erase x = m := Finsupp.erase_of_notMem_support (by simpa using hx)
    have hprod : (∏ y ∈ m.support,
        (if y = x then (Polynomial.X : Polynomial (MvPolynomial σ R))
          else Polynomial.C (MvPolynomial.X y)) ^ m y) =
        Polynomial.C (∏ y ∈ m.support, (MvPolynomial.X y : MvPolynomial σ R) ^ m y) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hy hx
      simp [hyx]
    rw [hx, herase, hprod, Polynomial.monomial_zero_left, RingHom.comp_apply, ← map_mul]
    congr 1
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  · have hmem : x ∈ m.support := Finsupp.mem_support_iff.mpr hx
    rw [← Finset.mul_prod_erase m.support _ hmem]
    simp only [↓reduceIte]
    have hprod : (∏ y ∈ m.support.erase x,
        (if y = x then (Polynomial.X : Polynomial (MvPolynomial σ R))
          else Polynomial.C (MvPolynomial.X y)) ^ m y) =
        Polynomial.C (∏ y ∈ (m.erase x).support,
          (MvPolynomial.X y : MvPolynomial σ R) ^ (m.erase x) y) := by
      rw [Finsupp.support_erase, map_prod]
      refine Finset.prod_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      simp [hyx]
    rw [hprod, RingHom.comp_apply]
    calc Polynomial.C (MvPolynomial.C c) *
          (Polynomial.X ^ m x *
            Polynomial.C (∏ y ∈ (m.erase x).support, MvPolynomial.X y ^ (m.erase x) y))
        = Polynomial.C (MvPolynomial.C c *
            ∏ y ∈ (m.erase x).support, MvPolynomial.X y ^ (m.erase x) y) *
          Polynomial.X ^ m x := by rw [map_mul]; ring
      _ = Polynomial.monomial (m x) (MvPolynomial.monomial (m.erase x) c) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq, Finsupp.prod]

private lemma coeff_coeff_toPolyX {σ R : Type*} [CommSemiring R] [DecidableEq σ] (x : σ)
    (p : MvPolynomial σ R) (k : ℕ) (m' : σ →₀ ℕ) :
    ((toPolyX x p).coeff k).coeff m' =
      if m' x = 0 then p.coeff (m' + Finsupp.single x k) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [toPolyX_monomial, Polynomial.coeff_monomial_apply]
    by_cases hmx : m' x = 0
    · simp only [hmx, ↓reduceIte]
      by_cases hk : m x = k
      · subst hk
        simp only [↓reduceIte, coeff_monomial]
        have heq : (m.erase x = m') ↔ (m = m' + Finsupp.single x (m x)) := by
          constructor
          · intro h; ext z; by_cases hzx : z = x
            · subst hzx; simp [hmx]
            · have := congrArg (fun f ↦ f z) h; simpa [hzx] using this
          · intro h; ext z; by_cases hzx : z = x
            · subst hzx; simp [hmx]
            · have := congrArg (fun f ↦ f z) h; simpa [hzx] using this
        by_cases h1 : m.erase x = m'
        · have h2 : m' + Finsupp.single x (m x) = m := (heq.mp h1).symm
          simp only [h1, h2, ↓reduceIte]
        · have h2 : m ≠ m' + Finsupp.single x (m x) := fun hh ↦ h1 (heq.mpr hh)
          simp [h1, h2]
      · simp only [hk, ↓reduceIte, coeff_monomial]
        have hne : m ≠ m' + Finsupp.single x k := fun hh ↦ hk (by
          have := congrArg (fun f ↦ f x) hh; simpa [hmx] using this)
        simp [hne]
    · simp only [hmx, ↓reduceIte]
      split_ifs with hk
      · rw [coeff_monomial]
        have hne : m.erase x ≠ m' := fun hh ↦ hmx (by rw [← hh]; simp)
        simp [hne]
      · rfl
  | add p q ihp ihq =>
    have hpq : ((toPolyX x (p + q)).coeff k).coeff m' =
        ((toPolyX x p).coeff k).coeff m' + ((toPolyX x q).coeff k).coeff m' := by
      rw [map_add, Polynomial.coeff_add]; rfl
    have hpq2 : (p + q).coeff (m' + Finsupp.single x k) =
        p.coeff (m' + Finsupp.single x k) + q.coeff (m' + Finsupp.single x k) := rfl
    rw [hpq, ihp, ihq, hpq2]
    split_ifs <;> ring

private lemma eval_map_toPolyX {σ R : Type*} [CommSemiring R] [DecidableEq σ] (x : σ)
    (p : MvPolynomial σ R) (g : σ → R) (t : R) :
    Polynomial.eval t ((toPolyX x p).map (MvPolynomial.eval g)) =
      MvPolynomial.eval (Function.update g x t) p := by
  have hhom : (Polynomial.evalRingHom t).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval g)).comp (toPolyX x)) =
      MvPolynomial.eval (Function.update g x t) := by
    refine MvPolynomial.ringHom_ext' ?_ fun y ↦ ?_
    · ext r; simp [toPolyX]
    · by_cases hyx : y = x
      · subst hyx; simp [toPolyX]
      · simp [toPolyX, hyx]
  exact congrFun (congrArg DFunLike.coe hhom) p

private lemma toPolyX_top_coeff_props {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p : MvPolynomial σ R} {x : σ} (hx : x ∈ p.vars) :
    ((toPolyX x p).coeff (p.degreeOf x)) ≠ 0 ∧
      ((toPolyX x p).coeff (p.degreeOf x)).vars ⊆ p.vars.erase x ∧
      ((toPolyX x p).coeff (p.degreeOf x)).totalDegree + p.degreeOf x ≤ p.totalDegree ∧
      (∀ y, ((toPolyX x p).coeff (p.degreeOf x)).degreeOf y ≤ p.degreeOf y) ∧
      ∀ k > p.degreeOf x, (toPolyX x p).coeff k = 0 := by
  set k₀ := p.degreeOf x
  set q := (toPolyX x p).coeff k₀
  have hk₀_ne : k₀ ≠ 0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hx
  have hsup_ne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hdeg0 : p.degreeOf x = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, hemp, Finset.sup_empty, Nat.bot_eq_zero]
    exact hk₀_ne hdeg0
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup p.support hsup_ne (fun m ↦ m x)
  have hm₀_k₀ : m₀ x = k₀ := by
    dsimp only [k₀]; rw [MvPolynomial.degreeOf_eq_sup]; exact hm₀_eq.symm
  have hq_ne : q ≠ 0 := by
    intro h0
    have hc := coeff_coeff_toPolyX x p k₀ (m₀.erase x)
    have hsum : m₀.erase x + Finsupp.single x k₀ = m₀ := by
      ext z; by_cases hzx : z = x
      · subst hzx; simp [hm₀_k₀]
      · simp [hzx]
    simp only [Finsupp.erase_same, ↓reduceIte] at hc
    rw [hsum] at hc
    change q.coeff (m₀.erase x) = p.coeff m₀ at hc
    have hq0 : q.coeff (m₀.erase x) = 0 := by rw [h0]; rfl
    rw [hq0] at hc
    exact MvPolynomial.mem_support_iff.mp hm₀_mem hc.symm
  have hq_vars : q.vars ⊆ p.vars.erase x := fun z hz ↦ by
    obtain ⟨m', hm'_mem, hzm'⟩ := (MvPolynomial.mem_vars_iff_mem_support z).mp hz
    have hc_ne : q.coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'_mem
    have hc := coeff_coeff_toPolyX x p k₀ m'
    by_cases hmx : m' x = 0
    · simp only [hmx, ↓reduceIte] at hc
      have hzx : z ≠ x := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hzm' hmx
      refine Finset.mem_erase.mpr ⟨hzx, (MvPolynomial.mem_vars_iff_mem_support z).mpr ?_⟩
      refine ⟨m' + Finsupp.single x k₀, MvPolynomial.mem_support_iff.mpr (hc ▸ hc_ne), ?_⟩
      have hzm_ne : m' z ≠ 0 := Finsupp.mem_support_iff.mp hzm'
      simpa [Finsupp.mem_support_iff, Finsupp.single_apply, hzx.symm] using hzm_ne
    · simp only [hmx, ↓reduceIte] at hc; exact absurd hc hc_ne
  have hq_tdeg : q.totalDegree + k₀ ≤ p.totalDegree := by
    have hq_sup : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq_ne
    obtain ⟨m', hm'_mem, hm'_eq⟩ :=
      Finset.exists_mem_eq_sup q.support hq_sup (fun s ↦ (Finsupp.toMultiset s).card)
    rw [MvPolynomial.totalDegree_eq, hm'_eq, Finsupp.card_toMultiset]
    change m'.sum (fun _ e ↦ e) + k₀ ≤ p.totalDegree
    have hc_ne : q.coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'_mem
    have hc := coeff_coeff_toPolyX x p k₀ m'
    by_cases hmx : m' x = 0
    · simp only [hmx, ↓reduceIte] at hc
      have hmem_p : m' + Finsupp.single x k₀ ∈ p.support :=
        MvPolynomial.mem_support_iff.mpr (hc ▸ hc_ne)
      have hle := MvPolynomial.le_totalDegree hmem_p
      have hsum_add : (m' + Finsupp.single x k₀).sum (fun _ e ↦ e) =
          m'.sum (fun _ e ↦ e) + k₀ := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega
    · simp only [hmx, ↓reduceIte] at hc; exact absurd hc hc_ne
  have hq_deg : ∀ y, q.degreeOf y ≤ p.degreeOf y := fun y ↦ by
    rw [MvPolynomial.degreeOf_le_iff]
    intro m' hm'_mem
    have hc_ne : q.coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'_mem
    have hc := coeff_coeff_toPolyX x p k₀ m'
    by_cases hmx : m' x = 0
    · simp only [hmx, ↓reduceIte] at hc
      have hmem_p : m' + Finsupp.single x k₀ ∈ p.support :=
        MvPolynomial.mem_support_iff.mpr (hc ▸ hc_ne)
      have hle := MvPolynomial.le_degreeOf_of_mem_support y hmem_p
      exact (Nat.le_add_right (m' y) _).trans hle
    · simp only [hmx, ↓reduceIte] at hc; exact absurd hc hc_ne
  have hhi_zero : ∀ k > k₀, (toPolyX x p).coeff k = 0 := fun k hk ↦ by
    ext m'
    change ((toPolyX x p).coeff k).coeff m' = 0
    rw [coeff_coeff_toPolyX]
    split_ifs with hmx
    · by_contra hc_ne
      have hmem_p : m' + Finsupp.single x k ∈ p.support := MvPolynomial.mem_support_iff.mpr hc_ne
      have hle := MvPolynomial.le_degreeOf_of_mem_support x hmem_p
      simp only [Finsupp.add_apply, hmx, zero_add, Finsupp.single_eq_same] at hle
      omega
    · rfl
  exact ⟨hq_ne, hq_vars, hq_tdeg, hq_deg, hhi_zero⟩

/-- **Bounded-Grid Nonzero Polynomial Evaluation**: over any characteristic-zero integral domain
`R`, every nonzero multivariate polynomial `p : MvPolynomial σ R` admits a finitely supported
evaluation point `a : σ → ℕ` (vanishing outside `p.vars`) with `∑ i ∈ p.vars, a i ≤ p.totalDegree`,
`∀ i, a i ≤ p.degreeOf i`, and `MvPolynomial.eval (fun i ↦ (a i : R)) p ≠ 0`. -/
theorem exists_nat_eval_ne_zero_le_totalDegree {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ a : σ → ℕ, (∀ i ∉ p.vars, a i = 0) ∧ (∑ i ∈ p.vars, a i ≤ p.totalDegree) ∧
      (∀ i, a i ≤ p.degreeOf i) ∧ MvPolynomial.eval (fun i ↦ (a i : R)) p ≠ 0 := by
  classical
  suffices hrec : ∀ n : ℕ, ∀ q : MvPolynomial σ R, q.vars.card = n → q ≠ 0 →
      ∃ a : σ → ℕ, (∀ i ∉ q.vars, a i = 0) ∧ (∑ i ∈ q.vars, a i ≤ q.totalDegree) ∧
        (∀ i, a i ≤ q.degreeOf i) ∧ MvPolynomial.eval (fun i ↦ (a i : R)) q ≠ 0 from
    hrec p.vars.card p rfl hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q hcard hq
    by_cases hn0 : n = 0
    · have hv0 : q.vars = ∅ := Finset.card_eq_zero.mp (hcard.trans hn0)
      have hqC : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hv0
      have hc0 : q.coeff 0 ≠ 0 := fun h ↦ hq (by rw [hqC, h, map_zero])
      refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, by simp, fun _ ↦ Nat.zero_le _, ?_⟩
      rw [hqC, MvPolynomial.eval_C]; exact hc0
    · have hv_ne : q.vars.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hv_ne
      obtain ⟨hlead_ne, hlead_vars, hlead_tdeg, hlead_deg, hhi_zero⟩ := toPolyX_top_coeff_props hx
      set k₀ := q.degreeOf x
      set q_lead := (toPolyX x q).coeff k₀
      have hlt_card : q_lead.vars.card < n := by
        calc q_lead.vars.card ≤ (q.vars.erase x).card := Finset.card_le_card hlead_vars
          _ < q.vars.card := Finset.card_erase_lt_of_mem hx
          _ = n := hcard
      obtain ⟨a', ha'_supp, ha'_sum, ha'_deg, ha'_eval⟩ := ih _ hlt_card q_lead rfl hlead_ne
      set f : Polynomial R := (toPolyX x q).map (MvPolynomial.eval (fun y ↦ (a' y : R)))
      have hf_k₀ : f.coeff k₀ = MvPolynomial.eval (fun y ↦ (a' y : R)) q_lead := by
        simp [f, q_lead]
      have hf_ne : f ≠ 0 := fun h0 ↦ ha'_eval (by rw [← hf_k₀, h0, Polynomial.coeff_zero])
      have hf_deg : f.natDegree ≤ k₀ := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        simp [f, hhi_zero k hk]
      have hex_t : ∃ t ∈ Finset.range (k₀ + 1), f.eval (t : R) ≠ 0 := by
        by_contra hall_zero
        push Not at hall_zero
        let S : Finset R := (Finset.range (k₀ + 1)).image (Nat.cast : ℕ → R)
        have hS_card : S.card = k₀ + 1 := by
          rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        have hS_sub : S ⊆ f.roots.toFinset := fun r hr ↦ by
          obtain ⟨t, ht_mem, rfl⟩ := Finset.mem_image.mp hr
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
          exact hall_zero t ht_mem
        have hle1 : S.card ≤ f.roots.toFinset.card := Finset.card_le_card hS_sub
        have hle2 : f.roots.toFinset.card ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
        have hle3 : Multiset.card f.roots ≤ f.natDegree := Polynomial.card_roots' f
        omega
      obtain ⟨t, ht_mem, ht_eval⟩ := hex_t
      have ht_le : t ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
      refine ⟨Function.update a' x t, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hix : i ≠ x := fun h ↦ hi (h ▸ hx)
        have hi_lead : i ∉ q_lead.vars := fun hm ↦ hi (Finset.mem_of_mem_erase (hlead_vars hm))
        simp [hix, ha'_supp i hi_lead]
      · rw [← Finset.add_sum_erase _ _ hx, Function.update_self]
        have hsum_eq :
            ∑ i ∈ q.vars.erase x, Function.update a' x t i = ∑ i ∈ q_lead.vars, a' i := by
          have h1 :
              ∑ i ∈ q.vars.erase x, Function.update a' x t i = ∑ i ∈ q.vars.erase x, a' i :=
            Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [h1]
          exact (Finset.sum_subset hlead_vars fun i _ hi_not ↦ ha'_supp i hi_not).symm
        rw [hsum_eq]; omega
      · intro i
        by_cases hix : i = x
        · subst hix; simp [ht_le, k₀]
        · simp [hix, (ha'_deg i).trans (hlead_deg i)]
      · have hupd : (fun i ↦ ((Function.update a' x t i : ℕ) : R)) =
            Function.update (fun i ↦ (a' i : R)) x (t : R) := by
          funext i; by_cases hix : i = x
          · subst hix; simp
          · simp [hix]
        rw [hupd, ← eval_map_toPolyX]; exact ht_eval

/-- Finite-type specialization of `exists_nat_eval_ne_zero_le_totalDegree` on `[Fintype σ]`. -/
theorem exists_nat_eval_ne_zero_fintype {σ R : Type*} [Fintype σ] [CommRing R] [IsDomain R]
    [CharZero R] {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ a : σ → ℕ, (∑ i : σ, a i ≤ p.totalDegree) ∧ (∀ i, a i ≤ p.degreeOf i) ∧
      MvPolynomial.eval (fun i ↦ (a i : R)) p ≠ 0 := by
  obtain ⟨a, ha_supp, ha_sum, ha_deg, ha_eval⟩ := exists_nat_eval_ne_zero_le_totalDegree hp
  refine ⟨a, ?_, ha_deg, ha_eval⟩
  have hsum_eq : ∑ i : σ, a i = ∑ i ∈ p.vars, a i :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ha_supp i hi).symm
  omega

end BoundedGridNonvanishing

end MvPolynomial

namespace Matrix

/-- **Amitsur--Levitzki Non-Vanishing Bound**: over any field `F`, if `k / 2 < d`, then no nonzero
noncommutative polynomial `f : FreeAlgebra F X` of total degree `≤ k` vanishes identically on
`Matrix (Fin d) (Fin d) F`. -/
theorem exists_matrix_eval_ne_zero_of_gt_half_degree {F X : Type*} [Field F]
    {k d : ℕ} (hd : k / 2 < d) {f : FreeAlgebra F X} (hf : f ≠ 0) (hk : f.totalDegree ≤ k) :
    ∃ B : X → Matrix (Fin d) (Fin d) F, FreeAlgebra.lift F B f ≠ 0 := by
  by_contra hvan
  push Not at hvan
  have hsat : Algebra.SatisfiesPoly F (Matrix (Fin d) (Fin d) F) f :=
    Algebra.satisfiesPoly_iff.mpr hvan
  have hd_pos : 0 < d := by omega
  have hnt : Nontrivial (Matrix (Fin d) (Fin d) F) :=
    ⟨⟨1, 0, fun h ↦ by
      have h10 : (1 : F) = 0 := by simpa using congrFun (congrFun h ⟨0, hd_pos⟩) ⟨0, hd_pos⟩
      exact one_ne_zero h10⟩⟩
  obtain ⟨⟨c, hc1, hmc⟩, _, hdeg⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf hk hsat
  obtain ⟨hd1, _⟩ := hdeg hnt
  have hlt : f.totalDegree < 2 * d := by omega
  have heval_zero : ∀ M : Fin f.totalDegree → Matrix (Fin d) (Fin d) F,
      ∑ σ : Equiv.Perm (Fin f.totalDegree),
        c σ • (List.ofFn fun m : Fin f.totalDegree ↦ M (σ m)).prod = 0 := fun M ↦ by
    have h1 := Algebra.satisfiesPoly_iff.mp hmc M
    rwa [← Algebra.multilinearEval_eq_lift, Algebra.multilinearEval_apply] at h1
  have hc0 : c 1 = 0 := Matrix.multilinear_eq_zero_imp_coeff_eq_zero hd1 hlt heval_zero 1
  exact one_ne_zero (hc1.symm.trans hc0)

section CommutativeRankAndPencils

/-- Commutative linear matrix pencil `∑ i, X i • A i` over `MvPolynomial ι R`. -/
noncomputable def commPencil {ι m n R : Type*} [Fintype ι] [CommSemiring R]
    (A : ι → Matrix m n R) : Matrix m n (MvPolynomial ι R) :=
  ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι R) •
    ((A i).map (MvPolynomial.C : R →+* MvPolynomial ι R))

/-- Definitional expansion of `Matrix.commPencil`. -/
theorem commPencil_def {ι m n R : Type*} [Fintype ι] [CommSemiring R]
    (A : ι → Matrix m n R) :
    commPencil A = ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι R) •
      ((A i).map (MvPolynomial.C : R →+* MvPolynomial ι R)) :=
  rfl

/-- Evaluating `commPencil A` at `c : ι → R` yields `∑ i, c i • A i`. -/
theorem map_eval_commPencil {ι m n R : Type*} [Fintype ι] [CommSemiring R]
    (A : ι → Matrix m n R) (c : ι → R) :
    (commPencil A).map (MvPolynomial.eval c) = ∑ i : ι, c i • A i := by
  rw [commPencil_def]
  ext u v
  simp [Matrix.sum_apply, Matrix.smul_apply]

/-- Commutative matrix rank over the rational function field `FractionRing (MvPolynomial ι F)`. -/
noncomputable def commRank {ι m n F : Type*} [Fintype n] [Field F]
    (M : Matrix m n (MvPolynomial ι F)) : ℕ :=
  (M.map (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)))).rank

/-- Definitional expansion of `Matrix.commRank`. -/
theorem commRank_def {ι m n F : Type*} [Fintype n] [Field F]
    (M : Matrix m n (MvPolynomial ι F)) :
    commRank M =
      (M.map (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)))).rank :=
  rfl

private lemma linIndep_op_of_comm {m idx K : Type*} [Field K] {f : idx → m → K}
    (hf : LinearIndependent K f) :
    LinearIndependent Kᵐᵒᵖ f := by
  rw [linearIndependent_iff'] at hf ⊢
  intro s g hsum i hi
  have hg : (∑ j ∈ s, (MulOpposite.unop (g j)) • f j) = 0 := by
    ext u
    have hu := congrFun hsum u
    simpa [Finset.sum_apply, MulOpposite.smul_eq_mul_unop, mul_comm] using hu
  exact MulOpposite.unop_injective (hf s (fun j ↦ MulOpposite.unop (g j)) hg i hi)

private lemma rank_ge_iff_submatrix_det {m n K : Type*} [Finite m] [Fintype n] [Field K]
    {A : Matrix m n K} {k : ℕ} :
    k ≤ A.rank ↔ ∃ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det ≠ 0 := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨r, c, h⟩, fun ⟨r, c, h⟩ ↦ ?_⟩
  have hr : Function.Injective r := fun i j hij ↦ by
    by_contra hne; exact h (Matrix.det_zero_of_row_eq hne (by ext q; simp [hij]))
  have hc : Function.Injective c := fun i j hij ↦ by
    by_contra hne; exact h (Matrix.det_zero_of_column_eq hne (by intro p; simp [hij]))
  exact ⟨⟨r, hr⟩, ⟨c, hc⟩, h⟩

private lemma map_ringHom_det {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix n n R) :
    (M.map φ).det = φ M.det :=
  (φ.map_det M).symm

/-- `r ≤ commRank M` iff `M` has an `r × r` submatrix with nonzero polynomial determinant in
`MvPolynomial ι F`. -/
theorem le_commRank_iff_exists_submatrix_det_ne_zero {ι m n F : Type*} [Finite m] [Fintype n]
    [Field F] (M : Matrix m n (MvPolynomial ι F)) (r : ℕ) :
    r ≤ commRank M ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  cases nonempty_fintype m
  rw [commRank_def, rank_ge_iff_submatrix_det]
  have hinj := IsFractionRing.injective (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
  refine exists_congr fun f ↦ exists_congr fun g ↦ ?_
  have hmap : ((M.map (algebraMap (MvPolynomial ι F)
      (FractionRing (MvPolynomial ι F)))).submatrix f g).det =
      algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (M.submatrix f g).det :=
    map_ringHom_det (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)))
      (M.submatrix f g)
  rw [hmap]
  exact ⟨fun h h0 ↦ h (by rw [h0, map_zero]), fun h h0 ↦ h (hinj (h0.trans (map_zero _).symm))⟩

/-- Over a characteristic-zero field `F`, `commRank M` equals the maximum rank of `M` across all
scalar evaluations `c : ι → F` (and in fact is attained at some `c₀ : ι → F`). -/
theorem exists_eval_rank_eq_commRank {ι m n F : Type*} [Finite m] [Fintype n] [Field F]
    [CharZero F] (M : Matrix m n (MvPolynomial ι F)) :
    (∀ c : ι → F, (M.map (MvPolynomial.eval c)).rank ≤ commRank M) ∧
      ∃ c₀ : ι → F, (M.map (MvPolynomial.eval c₀)).rank = commRank M := by
  cases nonempty_fintype m
  have hle_all : ∀ c : ι → F, (M.map (MvPolynomial.eval c)).rank ≤ commRank M := fun c ↦ by
    obtain ⟨f, g, hdet⟩ :=
      (rank_ge_iff_submatrix_det (A := M.map (MvPolynomial.eval c))).mp le_rfl
    refine (le_commRank_iff_exists_submatrix_det_ne_zero M _).mpr ⟨f, g, fun h0 ↦ hdet ?_⟩
    change ((M.submatrix f g).map (MvPolynomial.eval c)).det = 0
    rw [map_ringHom_det, h0, map_zero]
  obtain ⟨f, g, hdet⟩ := (le_commRank_iff_exists_submatrix_det_ne_zero M (commRank M)).mp le_rfl
  obtain ⟨a, _, _, _, heval_ne⟩ := MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree hdet
  let c₀ : ι → F := fun i ↦ (a i : F)
  have hge : commRank M ≤ (M.map (MvPolynomial.eval c₀)).rank := by
    refine rank_ge_iff_submatrix_det.mpr ⟨f, g, ?_⟩
    change ((M.submatrix f g).map (MvPolynomial.eval c₀)).det ≠ 0
    rw [map_ringHom_det]
    exact heval_ne
  exact ⟨hle_all, c₀, le_antisymm (hle_all c₀) hge⟩

/-- **Maximal Specialization Formula for Commutative Rank**: `commRank M` is the supremum of
`(M.map (MvPolynomial.eval c)).rank` over all `c : ι → F`. -/
theorem commRank_eq_sSup_eval_rank {ι m n F : Type*} [Finite m] [Fintype n] [Field F]
    [CharZero F] (M : Matrix m n (MvPolynomial ι F)) :
    commRank M = sSup { r : ℕ | ∃ c : ι → F, (M.map (MvPolynomial.eval c)).rank = r } := by
  obtain ⟨hle_all, c₀, hc₀⟩ := exists_eval_rank_eq_commRank M
  have hbdd : BddAbove { r : ℕ | ∃ c : ι → F, (M.map (MvPolynomial.eval c)).rank = r } :=
    ⟨commRank M, by rintro _ ⟨c, rfl⟩; exact hle_all c⟩
  exact le_antisymm (le_csSup hbdd ⟨c₀, hc₀⟩)
    (csSup_le ⟨_, c₀, hc₀⟩ (by rintro _ ⟨c, rfl⟩; exact hle_all c))

/-- **Commutative PIT Equivalence**: for a square linear pencil `commPencil A` over a
characteristic-zero field `F`:
1. `commPencil A` is invertible over `FractionRing (MvPolynomial ι F)` iff
   `(commPencil A).det ≠ 0`;
2. `(commPencil A).det ≠ 0` iff `∃ c : ι → F, IsUnit (∑ i, c i • A i)`;
3. `(commPencil A).det ≠ 0` iff `∃ a : ι → ℕ` with `∑ i, a i ≤ |n|`, `∀ i, a i ≤ |n|`, and
   `IsUnit (∑ i, (a i : F) • A i)`. -/
theorem isUnit_commPencil_equivalences {ι n F : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Field F] [CharZero F] (A : ι → Matrix n n F) :
    (IsUnit ((commPencil A).map
        (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)))) ↔
      (commPencil A).det ≠ 0) ∧
    ((commPencil A).det ≠ 0 ↔ ∃ c : ι → F, IsUnit (∑ i : ι, c i • A i)) ∧
    ((commPencil A).det ≠ 0 ↔
      ∃ a : ι → ℕ, (∑ i : ι, a i ≤ Fintype.card n) ∧ (∀ i, a i ≤ Fintype.card n) ∧
        IsUnit (∑ i : ι, (a i : F) • A i)) := by
  have hinj := IsFractionRing.injective (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
  have h1 : IsUnit ((commPencil A).map
      (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)))) ↔
      (commPencil A).det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, map_ringHom_det]
    exact ⟨fun h h0 ↦ h (by rw [h0, map_zero]),
      fun h h0 ↦ h (hinj (h0.trans (map_zero _).symm))⟩
  have hdeg_entry : ∀ (u v : n), ((commPencil A) u v).totalDegree ≤ 1 := fun u v ↦ by
    rw [commPencil_def, Matrix.sum_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    calc (MvPolynomial.X i * MvPolynomial.C (A i u v)).totalDegree
        ≤ (MvPolynomial.X i : MvPolynomial ι F).totalDegree +
            (MvPolynomial.C (A i u v) : MvPolynomial ι F).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 0 := add_le_add (by rw [MvPolynomial.totalDegree_X])
          (by rw [MvPolynomial.totalDegree_C])
      _ = 1 := Nat.add_zero 1
  have hdet_tdeg : (commPencil A).det.totalDegree ≤ Fintype.card n := by
    rw [Matrix.det_apply']
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
    have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial ι F) =
        MvPolynomial.C (Equiv.Perm.sign σ : F) := by simp
    rw [hsign]
    calc (MvPolynomial.C (Equiv.Perm.sign σ : F) * ∏ u : n, (commPencil A) (σ u) u).totalDegree
        ≤ (MvPolynomial.C (Equiv.Perm.sign σ : F) : MvPolynomial ι F).totalDegree +
            (∏ u : n, (commPencil A) (σ u) u).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + ∑ u : n, ((commPencil A) (σ u) u).totalDegree :=
          add_le_add (by rw [MvPolynomial.totalDegree_C]) (MvPolynomial.totalDegree_finsetProd _ _)
      _ ≤ ∑ _ : n, 1 := by rw [zero_add]; exact Finset.sum_le_sum fun u _ ↦ hdeg_entry (σ u) u
      _ = Fintype.card n := by simp
  have h3 : (commPencil A).det ≠ 0 ↔
      ∃ a : ι → ℕ, (∑ i : ι, a i ≤ Fintype.card n) ∧ (∀ i, a i ≤ Fintype.card n) ∧
        IsUnit (∑ i : ι, (a i : F) • A i) := by
    constructor
    · intro hne
      obtain ⟨a, ha_sum, ha_deg, ha_eval⟩ := MvPolynomial.exists_nat_eval_ne_zero_fintype hne
      refine ⟨a, ha_sum.trans hdet_tdeg,
        fun i ↦ (ha_deg i).trans ((MvPolynomial.degreeOf_le_totalDegree _ i).trans hdet_tdeg), ?_⟩
      rw [← map_eval_commPencil, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, map_ringHom_det]
      exact ha_eval
    · rintro ⟨a, _, _, hunit⟩ h0
      have hd := (Matrix.isUnit_iff_isUnit_det _).mp hunit
      rw [← map_eval_commPencil, map_ringHom_det, h0, map_zero] at hd
      exact not_isUnit_zero hd
  have h2 : (commPencil A).det ≠ 0 ↔ ∃ c : ι → F, IsUnit (∑ i : ι, c i • A i) := by
    refine ⟨fun h ↦ let ⟨a, _, _, hu⟩ := h3.mp h; ⟨fun i ↦ (a i : F), hu⟩, ?_⟩
    rintro ⟨c, hu⟩ h0
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [← map_eval_commPencil, map_ringHom_det, h0, map_zero] at hd
    exact not_isUnit_zero hd
  exact ⟨h1, h2, h3⟩

end CommutativeRankAndPencils

section InnerRankAndFortinReutenauer

/-- Noncommutative linear matrix pencil `∑ i, FreeAlgebra.ι R i • A i` over `FreeAlgebra R ι`. -/
noncomputable def noncommPencil {ι m n R : Type*} [Fintype ι] [CommSemiring R]
    (A : ι → Matrix m n R) : Matrix m n (FreeAlgebra R ι) :=
  ∑ i : ι, (FreeAlgebra.ι R i : FreeAlgebra R ι) •
    ((A i).map (algebraMap R (FreeAlgebra R ι)))

/-- Definitional expansion of `Matrix.noncommPencil`. -/
theorem noncommPencil_def {ι m n R : Type*} [Fintype ι] [CommSemiring R]
    (A : ι → Matrix m n R) :
    noncommPencil A = ∑ i : ι, (FreeAlgebra.ι R i : FreeAlgebra R ι) •
      ((A i).map (algebraMap R (FreeAlgebra R ι))) :=
  rfl

/-- **Cohn Inner Rank**: minimum `r : ℕ` such that `M : Matrix m n R` factors as `K * N` for
`K : Matrix m (Fin r) R` and `N : Matrix (Fin r) n R`. -/
noncomputable def innerRank {m n R : Type*} [Semiring R] (M : Matrix m n R) : ℕ :=
  sInf { r : ℕ | ∃ (K : Matrix m (Fin r) R) (N : Matrix (Fin r) n R), M = K * N }

/-- Definitional expansion of `Matrix.innerRank`. -/
theorem innerRank_def {m n R : Type*} [Semiring R] (M : Matrix m n R) :
    innerRank M =
      sInf { r : ℕ | ∃ (K : Matrix m (Fin r) R) (N : Matrix (Fin r) n R), M = K * N } :=
  rfl

/-- Existence of a witnessing factorization `M = K * N` of inner dimension `innerRank M`. -/
theorem exists_eq_mul_innerRank {m n R : Type*} [Finite n] [Semiring R] (M : Matrix m n R) :
    ∃ (K : Matrix m (Fin (innerRank M)) R) (N : Matrix (Fin (innerRank M)) n R), M = K * N := by
  classical
  cases nonempty_fintype n
  have hne : { r : ℕ | ∃ (K : Matrix m (Fin r) R) (N : Matrix (Fin r) n R), M = K * N }.Nonempty :=
    by
      let e := Fintype.equivFin n
      refine ⟨Fintype.card n, M.submatrix id e.symm, (1 : Matrix n n R).submatrix e.symm id, ?_⟩
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
      · simp [Matrix.one_apply]
      · intro k _ hk
        have hne_j : e.symm k ≠ j := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
        simp [hne_j]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [innerRank_def]
  exact Nat.sInf_mem hne

/-- Upper bound `innerRank M ≤ r` from any `r`-column factorization `M = K * N`. -/
theorem innerRank_le_of_eq_mul {m n R : Type*} [Semiring R] {M : Matrix m n R}
    {r : ℕ} (K : Matrix m (Fin r) R) (N : Matrix (Fin r) n R) (h : M = K * N) :
    innerRank M ≤ r := by
  rw [innerRank_def]
  exact Nat.sInf_le ⟨K, N, h⟩

/-- **Full Matrix Predicate** (Cohn): a square matrix `M : Matrix n n R` is full if its inner rank
equals `Fintype.card n`. -/
def IsFullMatrix {n R : Type*} [Fintype n] [Semiring R] (M : Matrix n n R) : Prop :=
  innerRank M = Fintype.card n

/-- Definitional expansion of `Matrix.IsFullMatrix`. -/
theorem isFullMatrix_def {n R : Type*} [Fintype n] [Semiring R] (M : Matrix n n R) :
    IsFullMatrix M ↔ innerRank M = Fintype.card n :=
  Iff.rfl

/-- Every ring homomorphism `φ : R →+* D` into a division ring `D` satisfies
`(M.map φ).divRingRank ≤ innerRank M`. -/
theorem divRingRank_map_le_innerRank {m n R D : Type*} [Fintype n] [Semiring R] [DivisionRing D]
    (φ : R →+* D) (M : Matrix m n R) :
    (M.map φ).divRingRank ≤ innerRank M := by
  obtain ⟨r, hr, K, N, hMN⟩ : ∃ r, r = innerRank M ∧
      ∃ (K : Matrix m (Fin r) R) (N : Matrix (Fin r) n R), M = K * N :=
    ⟨_, rfl, exists_eq_mul_innerRank M⟩
  have hmap : M.map φ = K.map φ * N.map φ := by rw [hMN, Matrix.map_mul]
  rw [hmap, ← hr]
  exact (divRingRank_mul_le_left (K.map φ) (N.map φ)).trans
    ((K.map φ).divRingRank_le_card_cols.trans_eq (Fintype.card_fin _))

private lemma exists_left_right_factor_inverses {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {r : ℕ} {B : Matrix m n F} {U : Matrix m (Fin r) F} {V : Matrix (Fin r) n F}
    (hB : B = U * V) (hrk : B.rank = r) :
    ∃ (U_L : Matrix (Fin r) m F) (V_R : Matrix n (Fin r) F), U_L * U = 1 ∧ V * V_R = 1 := by
  classical
  have hB_dr : B.divRingRank = r := B.divRingRank_eq_rank_of_field.trans hrk
  have hU_rk : U.rank = r := by
    rw [← U.divRingRank_eq_rank_of_field]
    refine le_antisymm (U.divRingRank_le_card_cols.trans_eq (Fintype.card_fin r)) ?_
    calc r = B.divRingRank := hB_dr.symm
      _ = (U * V).divRingRank := by rw [hB]
      _ ≤ U.divRingRank := divRingRank_mul_le_left U V
  have hUT_rk : r ≤ (Uᵀ).rank := by rw [Matrix.rank_transpose, hU_rk]
  obtain ⟨f, gU, hdetU⟩ := rank_ge_iff_submatrix_det.mp hUT_rk
  have hbijU : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
    by_contra hnot_inj
    rw [Function.not_injective_iff] at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    exact hdetU (Matrix.det_zero_of_row_eq hne (by ext j; simp [hab]))
  let eU : Fin r ≃ Fin r := Equiv.ofBijective f hbijU
  have hdetU' : (U.submatrix gU id).det ≠ 0 := by
    intro h0
    have hsub : (Uᵀ).submatrix f gU = ((U.submatrix gU id)ᵀ).submatrix eU id := rfl
    have hd : ((Uᵀ).submatrix f gU).det = 0 := by
      rw [hsub, Matrix.det_permute, Matrix.det_transpose, h0, mul_zero]
    exact hdetU hd
  have huU : IsUnit (U.submatrix gU id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetU')
  let P_sel : Matrix (Fin r) m F := (1 : Matrix m m F).submatrix gU id
  have hPU : P_sel * U = U.submatrix gU id := by
    ext k j; simp [P_sel, Matrix.mul_apply, Matrix.one_apply]
  let U_L : Matrix (Fin r) m F := (U.submatrix gU id)⁻¹ * P_sel
  have hULU : U_L * U = 1 := by
    calc U_L * U = (U.submatrix gU id)⁻¹ * (P_sel * U) := Matrix.mul_assoc _ _ _
      _ = (U.submatrix gU id)⁻¹ * (U.submatrix gU id) := by rw [hPU]
      _ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huU)
  have hV_rk : r ≤ V.rank := by
    rw [← V.divRingRank_eq_rank_of_field]
    calc r = B.divRingRank := hB_dr.symm
      _ = (U * V).divRingRank := by rw [hB]
      _ ≤ V.divRingRank := divRingRank_mul_le_right U V
  obtain ⟨fV, g, hdetV⟩ := rank_ge_iff_submatrix_det.mp hV_rk
  have hbijV : Function.Bijective fV := by
    refine (Fintype.bijective_iff_injective_and_card fV).mpr ⟨?_, rfl⟩
    by_contra hnot_inj
    rw [Function.not_injective_iff] at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    exact hdetV (Matrix.det_zero_of_row_eq hne (by ext j; simp [hab]))
  let eV : Fin r ≃ Fin r := Equiv.ofBijective fV hbijV
  have hdetV' : (V.submatrix id g).det ≠ 0 := by
    intro h0
    have hsub : V.submatrix fV g = (V.submatrix id g).submatrix eV id := rfl
    have hd : (V.submatrix fV g).det = 0 := by
      rw [hsub, Matrix.det_permute, h0, mul_zero]
    exact hdetV hd
  have huV : IsUnit (V.submatrix id g) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetV')
  let Q_sel : Matrix n (Fin r) F := (1 : Matrix n n F).submatrix id g
  have hVQ : V * Q_sel = V.submatrix id g := by
    ext k j; simp [Q_sel, Matrix.mul_apply, Matrix.one_apply]
  let V_R : Matrix n (Fin r) F := Q_sel * (V.submatrix id g)⁻¹
  have hVVR : V * V_R = 1 := by
    calc V * V_R = (V * Q_sel) * (V.submatrix id g)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (V.submatrix id g) * (V.submatrix id g)⁻¹ := by rw [hVQ]
      _ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huV)
  exact ⟨U_L, V_R, hULU, hVVR⟩

private lemma augmented_cols_rank_ge {m F : Type*} [Fintype m] [DecidableEq m] [Field F]
    {r : ℕ} {U : Matrix m (Fin r) F} {U_L : Matrix (Fin r) m F} {z : m → F}
    (hULU : U_L * U = 1) (hz_perp : (1 - U * U_L) *ᵥ z ≠ 0) :
    r + 1 ≤ (Matrix.of fun u (k : Fin (r + 1)) ↦
      if hk : k.1 < r then U u ⟨k.1, hk⟩ else z u).rank := by
  set W0 : Matrix m (Fin (r + 1)) F :=
    Matrix.of fun u (k : Fin (r + 1)) ↦ if hk : k.1 < r then U u ⟨k.1, hk⟩ else z u
  have hW0_li : LinearIndependent F (fun k : Fin (r + 1) ↦ W0.col k) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hlast_zero : coeff (Fin.last r) = 0 := by
      by_contra hc_ne
      have hU_part : z = U *ᵥ (fun j : Fin r ↦ -((coeff (Fin.last r))⁻¹ * coeff j.castSucc)) := by
        ext u
        have hu := congrFun hsum u
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_castSucc] at hu
        have hcol_cast : ∀ j : Fin r, W0.col j.castSucc u = U u j := fun j ↦ by
          simp [W0, Matrix.col_apply, j.isLt]
        have hcol_last : W0.col (Fin.last r) u = z u := by simp [W0, Matrix.col_apply]
        simp only [hcol_cast, hcol_last] at hu
        rw [Matrix.mulVec, dotProduct]
        have hsum_neg : ∑ j : Fin r, U u j * (-((coeff (Fin.last r))⁻¹ * coeff j.castSucc)) =
            -(coeff (Fin.last r))⁻¹ * ∑ j : Fin r, coeff j.castSucc * U u j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hsum_eq : ∑ j : Fin r, coeff j.castSucc * U u j = -(coeff (Fin.last r) * z u) :=
          eq_neg_of_add_eq_zero_left hu
        rw [hsum_neg, hsum_eq, mul_neg, neg_mul, neg_neg, inv_mul_cancel_left₀ hc_ne]
      refine hz_perp ?_
      rw [hU_part, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hULU,
        Matrix.mul_one, sub_self, Matrix.zero_mulVec]
    intro k
    cases k using Fin.lastCases with
    | last => exact hlast_zero
    | cast j =>
      have hsum' : U *ᵥ (fun j' : Fin r ↦ coeff j'.castSucc) = 0 := by
        funext u
        have hcast : ∀ j' : Fin r, coeff j'.castSucc * W0.col j'.castSucc u =
            U u j' * coeff j'.castSucc := fun j' ↦ by
          simp [W0, Matrix.col_apply, mul_comm]
        have hu := congrFun hsum u
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_castSucc, hlast_zero, zero_mul, add_zero] at hu
        rw [Matrix.mulVec, dotProduct]
        rwa [← Finset.sum_congr rfl fun j' _ ↦ hcast j']
      have hmul := congrArg U_L.mulVec hsum'
      rw [Matrix.mulVec_mulVec, hULU, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact congrFun hmul j
  change r + 1 ≤ W0.rank
  rw [← W0.divRingRank_eq_rank_of_field]
  calc r + 1 = (Finset.univ : Finset (Fin (r + 1))).card := (Finset.card_fin (r + 1)).symm
    _ ≤ W0.divRingRank := W0.card_le_divRingRank_of_linearIndependent_cols (s := Finset.univ)
        ((linIndep_op_of_comm hW0_li).comp Subtype.val Subtype.val_injective)

private lemma perp_block_vanishes_of_max_rank {m n F : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field F] [CharZero F]
    {r : ℕ} {B E : Matrix m n F} {U : Matrix m (Fin r) F} {V : Matrix (Fin r) n F}
    {U_L : Matrix (Fin r) m F} {V_R : Matrix n (Fin r) F}
    (hB : B = U * V) (hULU : U_L * U = 1) (hVVR : V * V_R = 1)
    (hmax : ∀ t : F, (B + t • E).rank ≤ r) :
    (1 - U * U_L) * E * (1 - V_R * V) = 0 := by
  classical
  by_contra hne
  have hex_col : ∃ v₀ : n, ((1 - U * U_L) * E * (1 - V_R * V)) *ᵥ Pi.single v₀ 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hne (Matrix.ext fun u v ↦ ?_)
    have hv := congrFun (hall v) u
    simpa [Matrix.mulVec_single_one] using hv
  obtain ⟨v₀, hv₀⟩ := hex_col
  set y : n → F := (1 - V_R * V) *ᵥ Pi.single v₀ (1 : F)
  set z : m → F := E *ᵥ y
  have hVy : V *ᵥ y = 0 := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hVVR, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
  have hBy : B *ᵥ y = 0 := by rw [hB, ← Matrix.mulVec_mulVec, hVy, Matrix.mulVec_zero]
  have hz_perp : (1 - U * U_L) *ᵥ z ≠ 0 := by
    simpa only [z, y, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hv₀
  set W0 : Matrix m (Fin (r + 1)) F :=
    Matrix.of fun u (k : Fin (r + 1)) ↦ if hk : k.1 < r then U u ⟨k.1, hk⟩ else z u
  have hW0_rk : r + 1 ≤ W0.rank := augmented_cols_rank_ge hULU hz_perp
  obtain ⟨f_row, g_col, hdet0⟩ := rank_ge_iff_submatrix_det.mp hW0_rk
  let Y_cols : Matrix n (Fin (r + 1)) F :=
    Matrix.of fun v (k : Fin (r + 1)) ↦ if hk : k.1 < r then V_R v ⟨k.1, hk⟩ else y v
  let Wt : Matrix m (Fin (r + 1)) (Polynomial F) :=
    Matrix.of fun u (k : Fin (r + 1)) ↦
      if hk : k.1 < r then
        Polynomial.C (U u ⟨k.1, hk⟩) + Polynomial.X * Polynomial.C ((E * V_R) u ⟨k.1, hk⟩)
      else Polynomial.C (z u)
  let q : Polynomial F := Polynomial.X * (Wt.submatrix f_row g_col).det
  have hWt0 : (Wt.submatrix f_row g_col).det.eval 0 = (W0.submatrix f_row g_col).det := by
    rw [← Polynomial.coe_evalRingHom, ← map_ringHom_det]
    congr 1; ext i j
    change Polynomial.eval 0 (Wt (f_row i) (g_col j)) = W0 (f_row i) (g_col j)
    simp only [Wt, W0, Matrix.of_apply]
    split_ifs <;> simp
  have hq_ne : q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun hd0 ↦
    hdet0 (by rw [← hWt0, hd0, Polynomial.eval_zero])
  obtain ⟨t_nat, ht_eval⟩ : ∃ t_nat : ℕ, q.eval (t_nat : F) ≠ 0 := by
    by_contra hall_z; push Not at hall_z
    let S : Finset F := (Finset.range (q.natDegree + 1)).image (Nat.cast : ℕ → F)
    have hcard : S.card = q.natDegree + 1 := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : S ⊆ q.roots.toFinset := fun c hc ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hall_z t))
    have h1 := Finset.card_le_card hsub
    have h2 := Multiset.toFinset_card_le q.roots
    have h3 := Polynomial.card_roots' q
    omega
  set t₀ : F := (t_nat : F)
  have hBY_det : (((B + t₀ • E) * Y_cols).submatrix f_row g_col).det = q.eval t₀ := by
    let D_scale : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
      Matrix.diagonal fun k ↦ if (g_col k).1 < r then 1 else t₀
    have hprod_eq : ((B + t₀ • E) * Y_cols).submatrix f_row g_col =
        ((Wt.submatrix f_row g_col).map (Polynomial.evalRingHom t₀)) * D_scale := by
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.mul_diagonal]
      simp only [Matrix.submatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
      by_cases hgb : (g_col b).1 < r
      · simp only [Wt, Matrix.of_apply, hgb, ↓reduceDIte, ↓reduceIte, mul_one,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have hcolY : ∀ v, Y_cols v (g_col b) = V_R v ⟨(g_col b).1, hgb⟩ := fun v ↦ by
          simp [Y_cols, hgb]
        have hBV : (B * V_R) (f_row a) ⟨(g_col b).1, hgb⟩ = U (f_row a) ⟨(g_col b).1, hgb⟩ := by
          rw [hB, Matrix.mul_assoc, hVVR, Matrix.mul_one]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hm1 : (B * Y_cols) (f_row a) (g_col b) = (B * V_R) (f_row a) ⟨(g_col b).1, hgb⟩ := by
          simp [Matrix.mul_apply, hcolY]
        have hm2 : (E * Y_cols) (f_row a) (g_col b) = (E * V_R) (f_row a) ⟨(g_col b).1, hgb⟩ := by
          simp [Matrix.mul_apply, hcolY]
        rw [hm1, hBV, hm2]
      · simp only [Wt, Matrix.of_apply, hgb, ↓reduceDIte, ↓reduceIte, Polynomial.eval_C]
        have hcolY : ∀ v, Y_cols v (g_col b) = y v := fun v ↦ by simp [Y_cols, hgb]
        have h1 : ((B + t₀ • E) * Y_cols) (f_row a) (g_col b) = ((B + t₀ • E) *ᵥ y) (f_row a) := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcolY]
        rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, hBy, zero_add]
        simp [z, mul_comm]
    have hbij_g : Function.Bijective g_col := by
      refine (Fintype.bijective_iff_injective_and_card g_col).mpr ⟨?_, rfl⟩
      by_contra hni; rw [Function.not_injective_iff] at hni
      obtain ⟨a, b, hab, hne_ab⟩ := hni
      exact hdet0 (Matrix.det_zero_of_column_eq hne_ab fun k ↦ by simp [hab])
    have hD_det : D_scale.det = t₀ := by
      rw [Matrix.det_diagonal]
      obtain ⟨b₀, hb₀⟩ := hbij_g.2 (Fin.last r)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀)]
      have hb0_nlt : ¬ (g_col b₀).1 < r := by rw [hb₀]; simp
      have herase : ∏ b ∈ Finset.univ.erase b₀, (if (g_col b).1 < r then (1 : F) else t₀) = 1 :=
        Finset.prod_eq_one fun b hb ↦ by
          have hne_last : g_col b ≠ Fin.last r := fun hh ↦
            Finset.ne_of_mem_erase hb (hbij_g.1 (hh.trans hb₀.symm))
          have hlt : (g_col b).1 < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (g_col b).2)
            fun hv ↦ hne_last (Fin.ext hv)
          simp [hlt]
      simp [hb0_nlt, herase]
    rw [hprod_eq, Matrix.det_mul, hD_det, map_ringHom_det]
    simp [q, mul_comm]
  have hrk_gt : r + 1 ≤ (B + t₀ • E).rank := by
    have h1 : r + 1 ≤ ((B + t₀ • E) * Y_cols).rank :=
      rank_ge_iff_submatrix_det.mpr ⟨f_row, g_col, hBY_det ▸ ht_eval⟩
    rw [← divRingRank_eq_rank_of_field] at h1 ⊢
    exact h1.trans (divRingRank_mul_le_left (B + t₀ • E) Y_cols)
  exact absurd (hmax t₀) (by omega)

/-- **Fortin--Reutenauer Factorization Bound**: over any characteristic-zero field `F`, the Cohn
inner rank of a noncommutative linear pencil `noncommPencil A` over `FreeAlgebra F ι` is at most
twice the commutative rational rank `2 * commRank (commPencil A)`. -/
theorem innerRank_noncommPencil_le_two_mul_commRank {ι m n F : Type*} [Fintype ι] [Finite m]
    [Fintype n] [Field F] [CharZero F] (A : ι → Matrix m n F) :
    innerRank (noncommPencil A) ≤ 2 * commRank (commPencil A) := by
  classical
  cases nonempty_fintype m
  obtain ⟨hle_all, c₀, hc₀⟩ := exists_eval_rank_eq_commRank (commPencil A)
  set r := commRank (commPencil A)
  set B := ∑ i : ι, c₀ i • A i
  have hB_rk : B.rank = r := by
    have hmap := map_eval_commPencil A c₀
    rwa [hmap] at hc₀
  obtain ⟨d, hd, U, V, hBUV⟩ : ∃ d, d = B.divRingRank ∧
      ∃ (U : Matrix m (Fin d) F) (V : Matrix (Fin d) n F), B = U * V :=
    ⟨_, rfl, B.exists_eq_mul_fin_divRingRank⟩
  have hdr_eq : d = r := hd.trans (B.divRingRank_eq_rank_of_field.trans hB_rk)
  let U' : Matrix m (Fin r) F := U.submatrix id (finCongr hdr_eq).symm
  let V' : Matrix (Fin r) n F := V.submatrix (finCongr hdr_eq).symm id
  have hB' : B = U' * V' := by
    rw [hBUV]; ext u v
    simp [U', V', Matrix.mul_apply, ← (finCongr hdr_eq).symm.sum_comp]
  obtain ⟨U_L, V_R, hULU, hVVR⟩ := exists_left_right_factor_inverses hB' hB_rk
  have hperp : ∀ i : ι, (1 - U' * U_L) * A i * (1 - V_R * V') = 0 := fun i ↦ by
    refine perp_block_vanishes_of_max_rank hB' hULU hVVR fun t ↦ ?_
    let ct : ι → F := fun j ↦ c₀ j + if j = i then t else 0
    have hct : B + t • A i = (commPencil A).map (MvPolynomial.eval ct) := by
      rw [map_eval_commPencil]
      simp [B, ct, add_smul, Finset.sum_add_distrib]
    rw [hct]; exact hle_all ct
  have hAi_decomp : ∀ i : ι,
      A i = U' * (U_L * A i * (1 - V_R * V')) + (A i * V_R) * V' := fun i ↦ by
    have hz := hperp i
    calc A i = A i - (1 - U' * U_L) * A i * (1 - V_R * V') := by rw [hz, sub_zero]
      _ = U' * (U_L * A i * (1 - V_R * V')) + (A i * V_R) * V' := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
  let e2 : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
    finSumFinEquiv.trans (finCongr (two_mul r).symm)
  let φ : F →+* FreeAlgebra F ι := algebraMap F (FreeAlgebra F ι)
  let K_sum : Matrix m (Fin r ⊕ Fin r) (FreeAlgebra F ι) :=
    Matrix.fromCols (U'.map φ)
      (∑ i : ι, (FreeAlgebra.ι F i : FreeAlgebra F ι) • ((A i * V_R).map φ))
  let N_sum : Matrix (Fin r ⊕ Fin r) n (FreeAlgebra F ι) :=
    Matrix.fromRows
      (∑ i : ι, (FreeAlgebra.ι F i : FreeAlgebra F ι) • ((U_L * A i * (1 - V_R * V')).map φ))
      (V'.map φ)
  have hprod : noncommPencil A =
      (K_sum.submatrix id e2.symm) * (N_sum.submatrix e2.symm id) := by
    have hsub_mul : (K_sum.submatrix id e2.symm) * (N_sum.submatrix e2.symm id) =
        K_sum * N_sum := Matrix.submatrix_mul_equiv K_sum N_sum id e2.symm id
    rw [hsub_mul, Matrix.fromCols_mul_fromRows, noncommPencil_def]
    refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have hs1 : (∑ k : Fin r, φ (U' u k) *
        ∑ i : ι, FreeAlgebra.ι F i * φ ((U_L * A i * ((1 : Matrix n n F) - V_R * V')) k v)) =
        ∑ i : ι, ∑ k : Fin r, φ (U' u k) *
          (FreeAlgebra.ι F i * φ ((U_L * A i * ((1 : Matrix n n F) - V_R * V')) k v)) := by
      rw [Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    have hs2 : (∑ k : Fin r,
        (∑ i : ι, FreeAlgebra.ι F i * φ ((A i * V_R) u k)) * φ (V' k v)) =
        ∑ i : ι, ∑ k : Fin r,
          (FreeAlgebra.ι F i * φ ((A i * V_R) u k)) * φ (V' k v) := by
      rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (∑ k : Fin r, φ (U' u k) *
        (FreeAlgebra.ι F i * φ ((U_L * A i * ((1 : Matrix n n F) - V_R * V')) k v))) =
        FreeAlgebra.ι F i * φ ((U' * (U_L * A i * ((1 : Matrix n n F) - V_R * V'))) u v) := by
      rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, ← mul_assoc, Algebra.commutes, mul_assoc]
    have h2 : (∑ k : Fin r,
        (FreeAlgebra.ι F i * φ ((A i * V_R) u k)) * φ (V' k v)) =
        FreeAlgebra.ι F i * φ (((A i * V_R) * V') u v) := by
      rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, mul_assoc]
    rw [h1, h2, ← mul_add, ← map_add, ← Matrix.add_apply, ← hAi_decomp i]
  exact innerRank_le_of_eq_mul _ _ hprod

/-- The commutative linear pencil of the zero matrix family is `0`. -/
@[simp]
theorem commPencil_zero {ι m n R : Type*} [Fintype ι] [CommSemiring R] :
    commPencil (0 : ι → Matrix m n R) = 0 := by
  simp [commPencil_def]

/-- The noncommutative linear pencil of the zero matrix family is `0`. -/
@[simp]
theorem noncommPencil_zero {ι m n R : Type*} [Fintype ι] [CommSemiring R] :
    noncommPencil (0 : ι → Matrix m n R) = 0 := by
  simp [noncommPencil_def]

/-- Cohn's inner rank of the zero matrix is `0`. -/
@[simp]
theorem innerRank_zero {m n R : Type*} [Semiring R] :
    innerRank (0 : Matrix m n R) = 0 :=
  Nat.eq_zero_of_le_zero (innerRank_le_of_eq_mul (r := 0) 0 0 (by simp))

end InnerRankAndFortinReutenauer

end Matrix
