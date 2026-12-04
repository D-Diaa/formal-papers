module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.PolynomialHit
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.ThomAntipode
public import PaperLib.Data.Nat.Popcount

/-!
# Conjugate Steenrod Squares, the Dyadic `β`-Invariant, and Wood's Hit Theorem

This module develops Thom's conjugate Steenrod squares `mvChiSteenrodSq` on multivariate polynomial
algebras `MvPolynomial σ (ZMod 2)`, proves their right convolution-inverse law, Cartan product
formula, Wood's chi-reciprocity congruence `U * V ^ 2 ≡ χ(Sq^e)(U) * V (mod 𝒜⁺ · P)`, and dyadic
vanishing `χ(Sq^e)(U) = 0` when `deg(U) < (deg(U) + e).popcount`, introduces the Kameko--Wood
dyadic invariant `steenrodBeta`, and proves Wood's monomial hit theorem together with Peterson's
conjecture in arbitrary finite rank.

## Main declarations

- `AlgebraicTopology.mvChiSteenrodSq`, `AlgebraicTopology.mvChiSteenrodSq_mul`,
  `AlgebraicTopology.sum_mvChiSteenrodSq_comp_mvSteenrodSq`: conjugate Steenrod squares on
  `MvPolynomial σ (ZMod 2)`, Cartan formula, and right convolution identity.
- `AlgebraicTopology.mul_sq_sub_mvChiSteenrodSq_mem_mvHitSubmodule`,
  `AlgebraicTopology.mvChiSteenrodSq_X`, `AlgebraicTopology.mvChiSteenrodSq_eq_zero_of_lt_popcount`,
  `AlgebraicTopology.wood_mul_sq_mem_mvHitSubmodule`: Wood's chi-reciprocity identity and dyadic
  vanishing theorem.
- `AlgebraicTopology.steenrodBeta`, `AlgebraicTopology.steenrodBeta_le_iff`,
  `AlgebraicTopology.lt_steenrodBeta_iff`, `AlgebraicTopology.steenrodBeta_le_self`,
  `AlgebraicTopology.even_add_steenrodBeta`: the dyadic `β`-invariant and its upward-closure and
  parity properties.
- `AlgebraicTopology.monomialOddWeight`, `AlgebraicTopology.wood_monomial_mem_mvHitSubmodule`,
  `AlgebraicTopology.peterson_homogeneous_le_mvHitSubmodule`,
  `AlgebraicTopology.finrank_mvHitIndecomposables_eq_zero_of_lt_popcount`: Wood's monomial hit
  theorem and Peterson's conjecture.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Part 1: Conjugate Steenrod Squares `mvChiSteenrodSq` and Wood's Reciprocity -/

section ConjugateSteenrodAndWood

/-- The `a`-th conjugate Steenrod square `χ(Sqᵃ)` acting on `MvPolynomial σ (ZMod 2)` via Thom's
recursive antipode `thomChi mvSteenrodSq a`. -/
noncomputable def mvChiSteenrodSq {σ : Type*} (a : ℕ) :
    Module.End (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  thomChi (mvSteenrodSq (σ := σ)) a

/-- Definitional unfolding of `AlgebraicTopology.mvChiSteenrodSq`. -/
lemma mvChiSteenrodSq_def {σ : Type*} (a : ℕ) :
    mvChiSteenrodSq (σ := σ) a = thomChi (mvSteenrodSq (σ := σ)) a := rfl

/-- Zeroth conjugate Steenrod square is the identity endomorphism. -/
@[simp, grind =]
theorem mvChiSteenrodSq_zero_apply {σ : Type*} (P : MvPolynomial σ (ZMod 2)) :
    mvChiSteenrodSq 0 P = P := by
  rw [mvChiSteenrodSq_def, thomChi_zero]
  rfl

/-- Recursive evaluation of `mvChiSteenrodSq (a + 1)` on a polynomial `P`. -/
theorem mvChiSteenrodSq_succ_apply {σ : Type*} (a : ℕ) (P : MvPolynomial σ (ZMod 2)) :
    mvChiSteenrodSq (a + 1) P =
      ∑ i : Fin (a + 1), mvSteenrodSq (a + 1 - i.1) (mvChiSteenrodSq i.1 P) := by
  rw [mvChiSteenrodSq_def, thomChi_succ, LinearMap.sum_apply]
  rfl

/-- Every positive-degree conjugate Steenrod square `mvChiSteenrodSq a P` (`0 < a`) belongs to
`mvHitSubmodule σ`. -/
theorem mvChiSteenrodSq_mem_mvHitSubmodule {σ : Type*} {a : ℕ} (ha : 0 < a)
    (P : MvPolynomial σ (ZMod 2)) :
    mvChiSteenrodSq a P ∈ mvHitSubmodule σ := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  rw [mvChiSteenrodSq_succ_apply]
  exact Submodule.sum_mem _ fun i _ ↦
    mvSteenrodSq_mem_mvHitSubmodule (by have := i.2; omega) _

/-- Left convolution identity `∑_{i=0}^{a+1} Sq^{a+1-i}(χ(Sq^i)(P)) = 0`. -/
theorem sum_mvSteenrodSq_comp_mvChiSteenrodSq {σ : Type*} (a : ℕ)
    (P : MvPolynomial σ (ZMod 2)) :
    ∑ i ∈ Finset.range (a + 2), mvSteenrodSq (a + 1 - i) (mvChiSteenrodSq i P) = 0 := by
  have hfin : (∑ x ∈ Finset.range (a + 1), mvSteenrodSq (a + 1 - x) (mvChiSteenrodSq x P)) =
      ∑ i : Fin (a + 1), mvSteenrodSq (a + 1 - i.1) (mvChiSteenrodSq i.1 P) :=
    (Fin.sum_univ_eq_sum_range (fun x ↦ mvSteenrodSq (a + 1 - x) (mvChiSteenrodSq x P))
      (a + 1)).symm
  rw [Finset.sum_range_succ, Nat.sub_self, mvSteenrodSq_zero_apply, mvChiSteenrodSq_succ_apply,
    hfin]
  exact CharTwo.add_self_eq_zero _

private lemma sum_range_convolution_assoc {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    (∑ m ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range (m + 1), f i (m - i) (n - m)) =
    (∑ i ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (n - i + 1), f i j (n - i - j)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x : Σ _ : ℕ, ℕ ↦ (⟨x.2, x.1 - x.2⟩ : Σ _ : ℕ, ℕ))
    (fun y : Σ _ : ℕ, ℕ ↦ (⟨y.1 + y.2, y.1⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨i, j⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢
    omega
  · rintro ⟨m, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨i, j⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨m, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    dsimp
    have hsub : n - m = n - i - (m - i) := by omega
    rw [hsub]

/-- Right convolution identity `∑_{i=0}^{m} χ(Sq^i)(Sq^{m-i}(P)) = 0` for `0 < m`. -/
theorem sum_mvChiSteenrodSq_comp_mvSteenrodSq {σ : Type*} {m : ℕ} (hm : 0 < m)
    (P : MvPolynomial σ (ZMod 2)) :
    ∑ i ∈ Finset.range (m + 1), mvChiSteenrodSq i (mvSteenrodSq (m - i) P) = 0 := by
  induction m using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hAssoc := sum_range_convolution_assoc (a + 1)
      (fun i j k ↦ mvChiSteenrodSq i (mvSteenrodSq j (mvChiSteenrodSq k P)))
    have hRHS : (∑ i ∈ Finset.range (a + 2),
        ∑ j ∈ Finset.range (a + 1 - i + 1),
          mvChiSteenrodSq i (mvSteenrodSq j (mvChiSteenrodSq (a + 1 - i - j) P))) =
        mvChiSteenrodSq (a + 1) P := by
      rw [Finset.sum_range_succ]
      have hinit : ∑ i ∈ Finset.range (a + 1),
          ∑ j ∈ Finset.range (a + 1 - i + 1),
            mvChiSteenrodSq i (mvSteenrodSq j (mvChiSteenrodSq (a + 1 - i - j) P)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt : i < a + 1 := Finset.mem_range.mp hi
        obtain ⟨b, hb⟩ : ∃ b, a + 1 - i = b + 1 := ⟨a - i, by omega⟩
        rw [← map_sum, hb]
        have hs := sum_mvSteenrodSq_comp_mvChiSteenrodSq b P
        rw [← Fin.sum_univ_eq_sum_range] at hs ⊢
        have hrev := Equiv.sum_comp (Fin.revPerm (n := b + 2))
          (fun j : Fin (b + 2) ↦ mvSteenrodSq (b + 1 - j.1) (mvChiSteenrodSq j.1 P))
        rw [hs] at hrev
        have hEq : (∑ x : Fin (b + 2),
            mvSteenrodSq x.1 (mvChiSteenrodSq (b + 1 - x.1) P)) = 0 := by
          rw [← hrev]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.revPerm_apply, Fin.val_rev]
          have hj1 : b + 2 - (j.1 + 1) = b + 1 - j.1 := by have := j.2; omega
          have hj2 : b + 1 - (b + 1 - j.1) = j.1 := by have := j.2; omega
          rw [hj1, hj2]
        rw [hEq, map_zero]
      rw [hinit, zero_add, Nat.sub_self, Finset.sum_range_one, Nat.sub_zero,
        mvChiSteenrodSq_zero_apply, mvSteenrodSq_zero_apply]
    have hLHS : (∑ m' ∈ Finset.range (a + 2),
        ∑ i ∈ Finset.range (m' + 1),
          mvChiSteenrodSq i (mvSteenrodSq (m' - i) (mvChiSteenrodSq (a + 1 - m') P))) =
        mvChiSteenrodSq (a + 1) P +
          ∑ i ∈ Finset.range (a + 2), mvChiSteenrodSq i (mvSteenrodSq (a + 1 - i) P) := by
      rw [Finset.sum_range_succ]
      have hmid : ∑ m' ∈ Finset.range (a + 1),
          ∑ i ∈ Finset.range (m' + 1),
            mvChiSteenrodSq i (mvSteenrodSq (m' - i) (mvChiSteenrodSq (a + 1 - m') P)) =
          mvChiSteenrodSq (a + 1) P := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m' hm' hm0
          have hm'_lt : m' < a + 1 := Finset.mem_range.mp hm'
          exact ih m' hm'_lt (Nat.pos_of_ne_zero hm0) (mvChiSteenrodSq (a + 1 - m') P)
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by omega))).elim
      rw [hmid, Nat.sub_self]
      simp only [mvChiSteenrodSq_zero_apply]
    have hEq : mvChiSteenrodSq (a + 1) P +
        (∑ i ∈ Finset.range (a + 2), mvChiSteenrodSq i (mvSteenrodSq (a + 1 - i) P)) =
        mvChiSteenrodSq (a + 1) P := hLHS.symm.trans (hAssoc.trans hRHS)
    have hSub := congrArg (mvChiSteenrodSq (a + 1) P + ·) hEq
    simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using hSub

/-- Cartan formula for conjugate Steenrod squares on multivariate polynomials:
`χ(Sq^m)(P * Q) = ∑_{i=0}^m χ(Sq^i)(P) * χ(Sq^{m-i})(Q)`. -/
theorem mvChiSteenrodSq_mul {σ : Type*} (m : ℕ) (P Q : MvPolynomial σ (ZMod 2)) :
    mvChiSteenrodSq m (P * Q) =
      ∑ i ∈ Finset.range (m + 1), mvChiSteenrodSq i P * mvChiSteenrodSq (m - i) Q := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | a
    · simp
    · have hvan : ∀ k : ℕ, 0 < k → ∀ R : MvPolynomial σ (ZMod 2),
          (∑ p ∈ Finset.range (k + 1), mvSteenrodSq p (mvChiSteenrodSq (k - p) R)) = 0 := by
        intro k hk R
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        have hs := sum_mvSteenrodSq_comp_mvChiSteenrodSq b R
        rw [← Fin.sum_univ_eq_sum_range] at hs ⊢
        have hrev := Equiv.sum_comp (Fin.revPerm (n := b + 2))
          (fun j : Fin (b + 2) ↦ mvSteenrodSq (b + 1 - j.1) (mvChiSteenrodSq j.1 R))
        rw [hs] at hrev
        rw [← hrev]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have hj1 : b + 2 - (j.1 + 1) = b + 1 - j.1 := by have := j.2; omega
        have hj2 : b + 1 - (b + 1 - j.1) = j.1 := by have := j.2; omega
        rw [hj1, hj2]
      have hZero : (∑ c ∈ Finset.range (a + 2),
          (∑ p ∈ Finset.range (c + 1), mvSteenrodSq p (mvChiSteenrodSq (c - p) P)) *
          (∑ q ∈ Finset.range (a + 1 - c + 1),
            mvSteenrodSq q (mvChiSteenrodSq (a + 1 - c - q) Q))) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc_lt : c < a + 2 := Finset.mem_range.mp hc
        by_cases hc0 : 0 < c
        · rw [hvan c hc0 P, zero_mul]
        · rw [hvan (a + 1 - c) (by omega) Q, mul_zero]
      let S : Finset (Σ _ : ℕ, ℕ × ℕ) :=
        Finset.sigma (Finset.range (a + 2)) fun c ↦
          Finset.range (c + 1) ×ˢ Finset.range (a + 1 - c + 1)
      have hExpand1 : (∑ c ∈ Finset.range (a + 2),
          (∑ p ∈ Finset.range (c + 1), mvSteenrodSq p (mvChiSteenrodSq (c - p) P)) *
          (∑ q ∈ Finset.range (a + 1 - c + 1),
            mvSteenrodSq q (mvChiSteenrodSq (a + 1 - c - q) Q))) =
          ∑ x ∈ S, mvSteenrodSq x.2.1 (mvChiSteenrodSq (x.1 - x.2.1) P) *
            mvSteenrodSq x.2.2 (mvChiSteenrodSq (a + 1 - x.1 - x.2.2) Q) := by
        conv_rhs => dsimp only [S]; rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hSwap : (∑ x ∈ S, mvSteenrodSq x.2.1 (mvChiSteenrodSq (x.1 - x.2.1) P) *
            mvSteenrodSq x.2.2 (mvChiSteenrodSq (a + 1 - x.1 - x.2.2) Q)) =
          ∑ y ∈ S, mvSteenrodSq y.2.1 (mvChiSteenrodSq y.2.2 P) *
            mvSteenrodSq (y.1 - y.2.1) (mvChiSteenrodSq (a + 1 - y.1 - y.2.2) Q) := by
        refine Finset.sum_nbij'
          (fun x : Σ _ : ℕ, ℕ × ℕ ↦
            (⟨x.2.1 + x.2.2, (x.2.1, x.1 - x.2.1)⟩ : Σ _ : ℕ, ℕ × ℕ))
          (fun y : Σ _ : ℕ, ℕ × ℕ ↦
            (⟨y.2.1 + y.2.2, (y.2.1, y.1 - y.2.1)⟩ : Σ _ : ℕ, ℕ × ℕ))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨c, ⟨p, q⟩⟩ hx
          simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx ⊢
          omega
        · rintro ⟨r, ⟨p, i⟩⟩ hy
          simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hy ⊢
          omega
        · rintro ⟨c, ⟨p, q⟩⟩ hx
          simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (Prod.ext rfl (by dsimp; omega)))
        · rintro ⟨r, ⟨p, i⟩⟩ hy
          simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hy
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (Prod.ext rfl (by dsimp; omega)))
        · rintro ⟨c, ⟨p, q⟩⟩ hx
          simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
          dsimp
          have h1 : p + q - p = q := by omega
          have h2 : a + 1 - (p + q) - (c - p) = a + 1 - c - q := by omega
          rw [h1, h2]
      have hExpand2 : (∑ y ∈ S, mvSteenrodSq y.2.1 (mvChiSteenrodSq y.2.2 P) *
            mvSteenrodSq (y.1 - y.2.1) (mvChiSteenrodSq (a + 1 - y.1 - y.2.2) Q)) =
          (∑ i ∈ Finset.range (a + 2), mvChiSteenrodSq i P * mvChiSteenrodSq (a + 1 - i) Q) +
            mvChiSteenrodSq (a + 1) (P * Q) := by
        conv_lhs => dsimp only [S]; rw [Finset.sum_sigma]
        rw [Finset.sum_range_succ']
        have hr0 : (∑ x ∈ Finset.range (0 + 1) ×ˢ Finset.range (a + 1 - 0 + 1),
            mvSteenrodSq x.1 (mvChiSteenrodSq x.2 P) *
              mvSteenrodSq (0 - x.1) (mvChiSteenrodSq (a + 1 - 0 - x.2) Q)) =
            ∑ i ∈ Finset.range (a + 2), mvChiSteenrodSq i P * mvChiSteenrodSq (a + 1 - i) Q := by
          rw [Finset.sum_product, Finset.sum_range_one]
          simp
        have hrPos : (∑ k ∈ Finset.range (a + 1),
            ∑ x ∈ Finset.range (k + 1 + 1) ×ˢ Finset.range (a + 1 - (k + 1) + 1),
              mvSteenrodSq x.1 (mvChiSteenrodSq x.2 P) *
                mvSteenrodSq (k + 1 - x.1) (mvChiSteenrodSq (a + 1 - (k + 1) - x.2) Q)) =
            mvChiSteenrodSq (a + 1) (P * Q) := by
          rw [mvChiSteenrodSq_succ_apply, ← Fin.sum_univ_eq_sum_range]
          have hrev := Equiv.sum_comp (Fin.revPerm (n := a + 1))
            (fun j : Fin (a + 1) ↦ mvSteenrodSq (a + 1 - j.1) (mvChiSteenrodSq j.1 (P * Q)))
          rw [← hrev]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Fin.revPerm_apply, Fin.val_rev]
          have hsub1 : a + 1 - (a + 1 - (k.1 + 1)) = k.1 + 1 := by have := k.2; omega
          have hsub2 : a + 1 - (k.1 + 1) = a - k.1 := by have := k.2; omega
          rw [hsub1, hsub2, ih (a - k.1) (by have := k.2; omega), map_sum, Finset.sum_product,
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mvSteenrodSq_mul]
        rw [hr0, hrPos, add_comm]
      have hSum0 : (∑ i ∈ Finset.range (a + 2),
          mvChiSteenrodSq i P * mvChiSteenrodSq (a + 1 - i) Q) +
          mvChiSteenrodSq (a + 1) (P * Q) = 0 :=
        hExpand2.symm.trans (hSwap.symm.trans (hExpand1.symm.trans hZero))
      have hAdd := congrArg (mvChiSteenrodSq (a + 1) (P * Q) + ·) hSum0
      rw [add_comm _ (mvChiSteenrodSq (a + 1) (P * Q)), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add, add_zero] at hAdd
      exact hAdd.symm

/-- Wood's chi-reciprocity identity: for any polynomial `U` and any homogeneous polynomial `V` of
degree `e`, `U * V ^ 2 - mvChiSteenrodSq e U * V` belongs to `mvHitSubmodule σ`. -/
theorem mul_sq_sub_mvChiSteenrodSq_mem_mvHitSubmodule {σ : Type*} {e : ℕ}
    (U : MvPolynomial σ (ZMod 2)) {V : MvPolynomial σ (ZMod 2)}
    (hV : V ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) e) :
    U * V ^ 2 - mvChiSteenrodSq e U * V ∈ mvHitSubmodule σ := by
  have hId : (∑ m ∈ Finset.range (e + 1),
      mvChiSteenrodSq m (U * mvSteenrodSq (e - m) V)) =
      mvChiSteenrodSq e U * V := by
    calc
      (∑ m ∈ Finset.range (e + 1), mvChiSteenrodSq m (U * mvSteenrodSq (e - m) V))
        = ∑ m ∈ Finset.range (e + 1),
            ∑ i ∈ Finset.range (m + 1),
              mvChiSteenrodSq i U * mvChiSteenrodSq (m - i) (mvSteenrodSq (e - m) V) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mvChiSteenrodSq_mul]
      _ = ∑ i ∈ Finset.range (e + 1),
            ∑ j ∈ Finset.range (e - i + 1),
              mvChiSteenrodSq i U * mvChiSteenrodSq j (mvSteenrodSq (e - i - j) V) :=
          sum_range_convolution_assoc e
            (fun i j k ↦ mvChiSteenrodSq i U * mvChiSteenrodSq j (mvSteenrodSq k V))
      _ = mvChiSteenrodSq e U * V := by
          rw [Finset.sum_eq_single e]
          · rw [Nat.sub_self, Finset.sum_range_one, Nat.sub_zero, mvSteenrodSq_zero_apply,
              mvChiSteenrodSq_zero_apply]
          · intro i hi hie
            have hi_lt : i < e := by
              have := Finset.mem_range.mp hi
              omega
            rw [← Finset.mul_sum, sum_mvChiSteenrodSq_comp_mvSteenrodSq (by omega : 0 < e - i) V,
              mul_zero]
          · intro hnot
            exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rcases e with _ | e'
  · rw [mvChiSteenrodSq_zero_apply, ← mvSteenrodSq_self_eq_sq hV, mvSteenrodSq_zero_apply, sub_self]
    exact Submodule.zero_mem _
  · rw [Finset.sum_range_succ', Nat.sub_zero, mvChiSteenrodSq_zero_apply,
      mvSteenrodSq_self_eq_sq hV] at hId
    have hEq : U * V ^ 2 - mvChiSteenrodSq (e' + 1) U * V =
        ∑ k ∈ Finset.range (e' + 1),
          mvChiSteenrodSq (k + 1) (U * mvSteenrodSq (e' + 1 - (k + 1)) V) := by
      rw [← hId, CharTwo.sub_eq_add, add_comm (U * V ^ 2), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    rw [hEq]
    exact Submodule.sum_mem _ fun k _ ↦ mvChiSteenrodSq_mem_mvHitSubmodule (by omega) _

/-- Evaluation of `mvChiSteenrodSq m (X i)` on a single indeterminate: equals `X i ^ (m + 1)` when
`m + 1` is a power of `2`, and `0` otherwise. -/
theorem mvChiSteenrodSq_X {σ : Type*} (m : ℕ) (i : σ) :
    mvChiSteenrodSq m (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) =
      if (m + 1).popcount = 1 then MvPolynomial.X i ^ (m + 1) else 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | a
    · simp
    · rw [mvChiSteenrodSq_succ_apply]
      by_cases hpow : (a + 2).popcount = 1
      · rw [ite_eq_left hpow]
        obtain ⟨r, hr⟩ := Nat.popcount_eq_one_iff.mp hpow
        have hr1 : 1 ≤ r := by
          rcases r with _ | r' <;> omega
        obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        have hidx : 2 ^ s - 1 < a + 1 := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
          have : 0 < 2 ^ s := Nat.two_pow_pos s
          omega
        rw [Finset.sum_eq_single ⟨2 ^ s - 1, hidx⟩]
        · rw [ih (2 ^ s - 1) hidx]
          have hsub : 2 ^ s - 1 + 1 = 2 ^ s := by
            have := Nat.two_pow_pos s
            omega
          rw [hsub, ite_eq_left (Nat.popcount_two_pow s),
            show a + 1 - (2 ^ s - 1) = 2 ^ s by omega,
            mvSteenrodSq_X_two_pow, ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos s)),
            ite_eq_left rfl, hr]
        · rintro ⟨j, hj⟩ _ hne
          dsimp only
          have hj_ne : j ≠ 2 ^ s - 1 := fun h ↦ hne (Fin.ext h)
          rw [ih j hj]
          split_ifs with hjp
          · obtain ⟨t, ht⟩ := Nat.popcount_eq_one_iff.mp hjp
            rw [ht, mvSteenrodSq_X_two_pow, ite_eq_right (by omega), ite_eq_right]
            intro hEq
            have h2t : 2 * 2 ^ t = 2 ^ (s + 1) := by omega
            have hts : t + 1 = s + 1 :=
              Nat.pow_right_injective (by decide : 1 < 2) (by simpa [pow_succ'] using h2t)
            have : t = s := by omega
            subst this
            omega
          · exact map_zero _
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · rw [ite_eq_right hpow]
        refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
        dsimp only
        rw [ih j hj]
        split_ifs with hjp
        · obtain ⟨t, ht⟩ := Nat.popcount_eq_one_iff.mp hjp
          rw [ht, mvSteenrodSq_X_two_pow, ite_eq_right (by omega), ite_eq_right]
          intro hEq
          have ha2 : a + 2 = 2 ^ (t + 1) := by
            have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
            omega
          exact hpow (ha2 ▸ Nat.popcount_two_pow (t + 1))
        · exact map_zero _

/-- `mvChiSteenrodSq m (X i) = 0` whenever `(m + 1).popcount ≠ 1`. -/
theorem mvChiSteenrodSq_X_eq_zero_of_popcount_ne_one {σ : Type*} {m : ℕ}
    (hm : (m + 1).popcount ≠ 1) (i : σ) :
    mvChiSteenrodSq m (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) = 0 := by
  rw [mvChiSteenrodSq_X, ite_eq_right hm]

/-- Wood's dyadic vanishing lemma: for any homogeneous polynomial `U` of degree `d` and any `e : ℕ`
satisfying `d < (d + e).popcount`, `mvChiSteenrodSq e U = 0`. -/
theorem mvChiSteenrodSq_eq_zero_of_lt_popcount {σ : Type*} {d : ℕ} :
    ∀ {e : ℕ} {U : MvPolynomial σ (ZMod 2)},
      U ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) d →
      d < (d + e).popcount →
      mvChiSteenrodSq e U = 0 := by
  induction d with
  | zero =>
    intro e U hU hpop
    rw [zero_add, Nat.popcount_pos_iff] at hpop
    have hUhom := (MvPolynomial.mem_homogeneousSubmodule 0 U).mp hU
    have hdeg_zero : ∀ m : σ →₀ ℕ, m.degree = 0 → m = 0 := by
      classical
      intro m
      refine Finsupp.induction m (fun _ ↦ rfl) fun i k m' _ hk0 _ hdeg ↦ ?_
      rw [map_add, Finsupp.degree_single] at hdeg
      omega
    have hUconst : U = MvPolynomial.C (U.coeff 0) := by
      classical
      ext m
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
        by_contra hne
        have hdeg : m.degree = 0 :=
          (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).trans (hUhom hne)
        exact hm0 (hdeg_zero m hdeg)
    have hC0 : ∀ k : ℕ, 0 < k → ∀ c : ZMod 2,
        mvChiSteenrodSq k (MvPolynomial.C c : MvPolynomial σ (ZMod 2)) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro hk c
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        rw [mvChiSteenrodSq_succ_apply]
        refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
        by_cases hj0 : j = 0
        · subst hj0
          rw [mvChiSteenrodSq_zero_apply, mvSteenrodSq_C, ite_eq_right (by omega)]
        · rw [ihk j hj (Nat.pos_of_ne_zero hj0) c, map_zero]
    rw [hUconst, hC0 e hpop]
  | succ d ih =>
    intro e U hU hpop
    have hUhom := (MvPolynomial.mem_homogeneousSubmodule (d + 1) U).mp hU
    rw [← MvPolynomial.support_sum_monomial_coeff U, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_deg : m.degree = d + 1 :=
      (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).trans
        (hUhom (MvPolynomial.mem_support_iff.mp hm))
    have hsupp_ne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      subst hempty
      simp at hm_deg
    obtain ⟨i, hi⟩ := hsupp_ne
    have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    classical
    let m' : σ →₀ ℕ := m - Finsupp.single i 1
    have hm_split : Finsupp.single i 1 + m' = m := by
      ext j
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; omega
      · rw [ite_eq_right (Ne.symm hji), Nat.sub_zero, zero_add]
    have hm'_deg : m'.degree = d := by
      have h1 : (Finsupp.single i 1 + m').degree = d + 1 := hm_split ▸ hm_deg
      rw [map_add, Finsupp.degree_single] at h1
      omega
    have hfac : MvPolynomial.monomial m (U.coeff m) =
        U.coeff m • ((MvPolynomial.X i : MvPolynomial σ (ZMod 2)) *
          MvPolynomial.monomial m' 1) := by
      rw [← hm_split, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hfac, map_smul, mvChiSteenrodSq_mul]
    suffices hsum0 : (∑ q ∈ Finset.range (e + 1),
        mvChiSteenrodSq q (MvPolynomial.X i) *
          mvChiSteenrodSq (e - q) (MvPolynomial.monomial m' (1 : ZMod 2))) = 0 by
      rw [hsum0, smul_zero]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqe : q ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    by_cases hqp : (q + 1).popcount = 1
    · have hlt_d : d < (d + (e - q)).popcount := by
        have hadd : (q + 1) + (d + (e - q)) = d + 1 + e := by omega
        have hsub := Nat.popcount_add_le (q + 1) (d + (e - q))
        rw [hadd, hqp] at hsub
        omega
      have hm'_hom : MvPolynomial.monomial m' (1 : ZMod 2) ∈
          MvPolynomial.homogeneousSubmodule σ (ZMod 2) d :=
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (MvPolynomial.isHomogeneous_monomial _ hm'_deg)
      rw [ih hm'_hom hlt_d, mul_zero]
    · rw [mvChiSteenrodSq_X_eq_zero_of_popcount_ne_one hqp, zero_mul]

/-- Wood's polynomial hit lemma: if `U` is homogeneous of degree `d`, `V` is homogeneous of degree
`e`, and `d < (d + e).popcount`, then `U * V ^ 2 ∈ mvHitSubmodule σ`. -/
theorem wood_mul_sq_mem_mvHitSubmodule {σ : Type*} {d e : ℕ}
    {U V : MvPolynomial σ (ZMod 2)}
    (hU : U ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) d)
    (hV : V ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) e)
    (hpop : d < (d + e).popcount) :
    U * V ^ 2 ∈ mvHitSubmodule σ := by
  have hrec := mul_sq_sub_mvChiSteenrodSq_mem_mvHitSubmodule U hV
  rw [mvChiSteenrodSq_eq_zero_of_lt_popcount hU hpop, zero_mul, sub_zero] at hrec
  exact hrec

end ConjugateSteenrodAndWood

/-! ### Part 2: The Dyadic `β`-Invariant, Wood's Theorem, and Peterson's Conjecture -/

section SteenrodBetaAndPeterson

/-- Upward closure of `(n + m).popcount ≤ m`: if `(n + m).popcount ≤ m`, then
`(n + (m + 1)).popcount ≤ m + 1`. -/
theorem popcount_add_succ_le_succ {n m : ℕ} (h : (n + m).popcount ≤ m) :
    (n + (m + 1)).popcount ≤ m + 1 := by
  calc
    (n + (m + 1)).popcount = ((n + m) + 1).popcount := by rw [add_assoc]
    _ ≤ (n + m).popcount + (1 : ℕ).popcount := Nat.popcount_add_le (n + m) 1
    _ = (n + m).popcount + 1 := by rw [Nat.popcount_one]
    _ ≤ m + 1 := Nat.add_le_add_right h 1

/-- Upward monotonicity of `(n + m).popcount ≤ m`: if `m₁ ≤ m₂` and `(n + m₁).popcount ≤ m₁`,
then `(n + m₂).popcount ≤ m₂`. -/
theorem popcount_add_le_of_le {n m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : (n + m₁).popcount ≤ m₁) :
    (n + m₂).popcount ≤ m₂ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  subst hk
  clear hle
  induction k with
  | zero => simpa using h
  | succ k ih => exact popcount_add_succ_le_succ ih

/-- Kameko--Wood dyadic invariant `β(n) = min { m ∈ ℕ | (n + m).popcount ≤ m }`. -/
def steenrodBeta (n : ℕ) : ℕ :=
  Nat.find (⟨n, by rw [← two_mul, Nat.popcount_two_mul]; exact Nat.popcount_le_self n⟩ :
    ∃ m : ℕ, (n + m).popcount ≤ m)

/-- Definitional unfolding of `AlgebraicTopology.steenrodBeta`. -/
lemma steenrodBeta_def (n : ℕ) :
    steenrodBeta n =
      Nat.find (⟨n, by rw [← two_mul, Nat.popcount_two_mul]; exact Nat.popcount_le_self n⟩ :
        ∃ m : ℕ, (n + m).popcount ≤ m) := rfl

/-- Defining property `(n + steenrodBeta n).popcount ≤ steenrodBeta n`. -/
theorem popcount_add_steenrodBeta_le (n : ℕ) :
    (n + steenrodBeta n).popcount ≤ steenrodBeta n :=
  Nat.find_spec (⟨n, by rw [← two_mul, Nat.popcount_two_mul]; exact Nat.popcount_le_self n⟩ :
    ∃ m : ℕ, (n + m).popcount ≤ m)

/-- Exact characterization `steenrodBeta n ≤ m ↔ (n + m).popcount ≤ m`. -/
@[simp, grind =]
theorem steenrodBeta_le_iff {n m : ℕ} :
    steenrodBeta n ≤ m ↔ (n + m).popcount ≤ m :=
  ⟨fun hle ↦ popcount_add_le_of_le hle (popcount_add_steenrodBeta_le n),
    Nat.find_min' (⟨n, by rw [← two_mul, Nat.popcount_two_mul]; exact Nat.popcount_le_self n⟩ :
      ∃ m' : ℕ, (n + m').popcount ≤ m')⟩

/-- Exact strict-inequality characterization `m < steenrodBeta n ↔ m < (n + m).popcount`. -/
@[simp, grind =]
theorem lt_steenrodBeta_iff {n m : ℕ} :
    m < steenrodBeta n ↔ m < (n + m).popcount := by
  rw [← not_le, steenrodBeta_le_iff, not_le]

/-- At `n = 0`, `steenrodBeta 0 = 0`. -/
@[simp, grind =]
theorem steenrodBeta_zero : steenrodBeta 0 = 0 := by
  rw [← Nat.le_zero, steenrodBeta_le_iff]
  simp

/-- `steenrodBeta n = 0` if and only if `n = 0`. -/
@[simp, grind =]
theorem steenrodBeta_eq_zero_iff {n : ℕ} : steenrodBeta n = 0 ↔ n = 0 := by
  rw [← Nat.le_zero, steenrodBeta_le_iff, add_zero, Nat.le_zero, Nat.popcount_eq_zero_iff]

/-- `0 < steenrodBeta n` if and only if `0 < n`. -/
theorem steenrodBeta_pos_iff {n : ℕ} : 0 < steenrodBeta n ↔ 0 < n := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_iff_not, steenrodBeta_eq_zero_iff]

/-- Upper bound `steenrodBeta n ≤ n` for all `n : ℕ`. -/
theorem steenrodBeta_le_self (n : ℕ) : steenrodBeta n ≤ n := by
  rw [steenrodBeta_le_iff, ← two_mul, Nat.popcount_two_mul]
  exact Nat.popcount_le_self n

/-- Whenever `1 ≤ steenrodBeta n`, `n + steenrodBeta n` is even. -/
theorem even_add_steenrodBeta {n : ℕ} (h : 1 ≤ steenrodBeta n) :
    Even (n + steenrodBeta n) := by
  let b := steenrodBeta n
  have hb1 : b - 1 < steenrodBeta n := by omega
  rw [lt_steenrodBeta_iff] at hb1
  have hb2 : (n + b).popcount ≤ b := popcount_add_steenrodBeta_le n
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  have hnk : n + (b - 1) = 2 * k := by omega
  rw [hnk, Nat.popcount_two_mul] at hb1
  rw [hk, Nat.popcount_two_mul_add_one] at hb2
  omega

/-- Number of variables with odd exponent in a monomial `d : σ →₀ ℕ`, equal to `τ₁(x)`. -/
def monomialOddWeight {σ : Type*} (d : σ →₀ ℕ) : ℕ :=
  d.sum fun _ m ↦ m % 2

/-- Definitional unfolding of `AlgebraicTopology.monomialOddWeight`. -/
lemma monomialOddWeight_def {σ : Type*} (d : σ →₀ ℕ) :
    monomialOddWeight d = d.sum fun _ m ↦ m % 2 := rfl

/-- On a finite variable set `σ`, `monomialOddWeight d ≤ Fintype.card σ`. -/
theorem monomialOddWeight_le_card {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    monomialOddWeight d ≤ Fintype.card σ := by
  rw [monomialOddWeight_def, Finsupp.sum]
  calc
    ∑ i ∈ d.support, d i % 2 ≤ ∑ _i ∈ d.support, 1 :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    _ = d.support.card := by simp
    _ ≤ Fintype.card σ := Finset.card_le_univ _

/-- Wood's Theorem for monomials: if `d : σ →₀ ℕ` has total degree `n` and
`monomialOddWeight d < steenrodBeta n`, then `monomial d c ∈ mvHitSubmodule σ`. -/
theorem wood_monomial_mem_mvHitSubmodule {σ : Type*} {d : σ →₀ ℕ} {n : ℕ}
    (hdeg : d.degree = n) (hbeta : monomialOddWeight d < steenrodBeta n)
    (c : ZMod 2) :
    MvPolynomial.monomial d c ∈ mvHitSubmodule σ := by
  classical
  let dOdd : σ →₀ ℕ := d.mapRange (· % 2) (by simp)
  let dHalf : σ →₀ ℕ := d.mapRange (· / 2) (by simp)
  have hd_eq : d = dOdd + dHalf + dHalf := by
    ext i
    simp only [dOdd, dHalf, Finsupp.add_apply, Finsupp.mapRange_apply]
    omega
  have hdOdd_deg : dOdd.degree = monomialOddWeight d := by
    rw [DFunLike.congr_fun Finsupp.degree_eq_weight_one dOdd, Finsupp.weight_apply,
      monomialOddWeight_def, Finsupp.sum, Finsupp.sum]
    have hsub : dOdd.support ⊆ d.support := Finsupp.support_mapRange
    refine (Finset.sum_subset hsub fun i _ hi ↦ ?_).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · rw [Finsupp.notMem_support_iff] at hi
      simp [hi]
    · simp [dOdd]
  let e : ℕ := dHalf.degree
  have hn_split : n = monomialOddWeight d + 2 * e := by
    have hsum : d.degree = dOdd.degree + dHalf.degree + dHalf.degree := by
      conv_lhs => rw [hd_eq]
      rw [map_add, map_add]
    dsimp only [e]
    omega
  have hpop : monomialOddWeight d < (monomialOddWeight d + e).popcount := by
    rw [lt_steenrodBeta_iff] at hbeta
    have h2 : n + monomialOddWeight d = 2 * (monomialOddWeight d + e) := by omega
    rwa [h2, Nat.popcount_two_mul] at hbeta
  have hfac : MvPolynomial.monomial d c =
      c • (MvPolynomial.monomial dOdd (1 : ZMod 2) *
        (MvPolynomial.monomial dHalf (1 : ZMod 2)) ^ 2) := by
    rw [sq, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      mul_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← add_assoc, ← hd_eq]
  rw [hfac]
  refine Submodule.smul_mem _ c (wood_mul_sq_mem_mvHitSubmodule ?_ ?_ hpop)
  · exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.isHomogeneous_monomial _ hdOdd_deg)
  · exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.isHomogeneous_monomial _ rfl)

/-- Peterson's Conjecture (Wood's Theorem): on a finite variable set `σ`, if
`Fintype.card σ < (n + Fintype.card σ).popcount` (equivalently `Fintype.card σ < steenrodBeta n`),
every homogeneous polynomial of degree `n` is hit. -/
theorem peterson_homogeneous_le_mvHitSubmodule {σ : Type*} [Fintype σ] {n : ℕ}
    (hpop : Fintype.card σ < (n + Fintype.card σ).popcount) :
    MvPolynomial.homogeneousSubmodule σ (ZMod 2) n ≤ mvHitSubmodule σ := by
  have hbeta : Fintype.card σ < steenrodBeta n := lt_steenrodBeta_iff.mpr hpop
  intro P hP
  have hPhom := (MvPolynomial.mem_homogeneousSubmodule n P).mp hP
  rw [← MvPolynomial.support_sum_monomial_coeff P]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_deg : d.degree = n :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).trans
      (hPhom (MvPolynomial.mem_support_iff.mp hd))
  exact wood_monomial_mem_mvHitSubmodule hd_deg
    (Nat.lt_of_le_of_lt (monomialOddWeight_le_card d) hbeta) (P.coeff d)

/-- Under Peterson's condition `Fintype.card σ < (n + Fintype.card σ).popcount`, the degree-`n`
indecomposable space `MvHitIndecomposables σ n` is a subsingleton. -/
theorem subsingleton_mvHitIndecomposables_of_lt_popcount {σ : Type*} [Fintype σ] {n : ℕ}
    (hpop : Fintype.card σ < (n + Fintype.card σ).popcount) :
    Subsingleton (MvHitIndecomposables σ n) := by
  rw [Submodule.Quotient.subsingleton_iff]
  ext ⟨P, hP⟩
  simp only [Submodule.mem_top, iff_true, mem_mvHomogeneousHitSubmodule_iff]
  exact peterson_homogeneous_le_mvHitSubmodule hpop hP

/-- Under Peterson's condition `Fintype.card σ < (n + Fintype.card σ).popcount`, the `(ZMod 2)`-
dimension `Module.finrank (ZMod 2) (MvHitIndecomposables σ n)` vanishes. -/
theorem finrank_mvHitIndecomposables_eq_zero_of_lt_popcount {σ : Type*} [Fintype σ] {n : ℕ}
    (hpop : Fintype.card σ < (n + Fintype.card σ).popcount) :
    Module.finrank (ZMod 2) (MvHitIndecomposables σ n) = 0 := by
  have := subsingleton_mvHitIndecomposables_of_lt_popcount hpop
  exact Module.finrank_zero_of_subsingleton

end SteenrodBetaAndPeterson

end AlgebraicTopology
