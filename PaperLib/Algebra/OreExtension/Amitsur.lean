module

public import PaperLib.Algebra.OreExtension.Factorization
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.Algebra.OreExtension.SkewPolynomial.SigmaDerivation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Characteristic-`p` Differential `p`-Power Polynomials and Amitsur's Theorem

Characteristic-`p` differential `p`-power polynomials `diffPowPoly` / `diffPowPolyIter`, the
Jacobson–Amitsur commutative formula, and Amitsur's irreducibility and commuting linear
factorization theorems for `X ^ p - X - C a` in differential Ore extensions `R[X; id, δ]`.

## Main declarations

- `TauCeti.OreExtension.diffPowPoly`, `TauCeti.OreExtension.diffPowPolyIter`,
  `TauCeti.OreExtension.diffPowPoly_def`, `TauCeti.OreExtension.diffPowPolyIter_def`,
  `TauCeti.OreExtension.diffPowPolyIter_zero`, `TauCeti.OreExtension.diffPowPolyIter_one`.
- `TauCeti.OreExtension.X_sub_C_pow_prime`, `TauCeti.OreExtension.X_sub_C_pow_prime_pow`,
  `TauCeti.OreExtension.diffPowPolyIter_eq_normPower`,
  `TauCeti.OreExtension.diffPowPoly_eq_normPower`.
- `TauCeti.OreExtension.diffPowPoly_eq_pow_add_iterate`.
- `TauCeti.OreExtension.isIrreducible_X_pow_p_sub_X_sub_C_iff`,
  `TauCeti.OreExtension.isIrreducible_or_exists_commuting_linear_factors`.
- `TauCeti.OreExtension.amitsur_witnesses_zmod2`: nontrivial positive and negative irreducibility
  witnesses over `ZMod 2`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. Differential `p`-power polynomials in prime characteristic -/

section DiffPowPoly
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

private theorem eq_sum_C_mul_X_pow {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (p : OreExtension σ δ) :
    p = ∑ j ∈ Finset.range (p.natDegree + 1), C (coeff p j) * X ^ j := by
  conv_lhs => rw [← PaperLib.OreExtension.sum_range_natDegree_monomial_eq p]
  exact Finset.sum_congr rfl fun _ _ ↦ (C_mul_X_pow_eq_monomial ..).symm

/-- The characteristic-`p` differential `p`-power polynomial
`V_p(b) := -coeff ((X - C b) ^ p) 0`. -/
def diffPowPoly (δ : SigmaDerivation (AlgHom.id k R)) (p : ℕ) (b : R) : R :=
  -coeff ((X (σ := AlgHom.id k R) (δ := δ) - C b) ^ p) 0

/-- The iterated differential `p ^ e`-power polynomial
`V_{p^e}(b) := -coeff ((X - C b) ^ (p ^ e)) 0`. -/
def diffPowPolyIter (δ : SigmaDerivation (AlgHom.id k R)) (p e : ℕ) (b : R) : R :=
  -coeff ((X (σ := AlgHom.id k R) (δ := δ) - C b) ^ (p ^ e)) 0

theorem diffPowPoly_def (δ : SigmaDerivation (AlgHom.id k R)) (p : ℕ) (b : R) :
    diffPowPoly δ p b = -coeff ((X (σ := AlgHom.id k R) (δ := δ) - C b) ^ p) 0 := rfl

theorem diffPowPolyIter_def (δ : SigmaDerivation (AlgHom.id k R)) (p e : ℕ) (b : R) :
    diffPowPolyIter δ p e b = -coeff ((X (σ := AlgHom.id k R) (δ := δ) - C b) ^ (p ^ e)) 0 := rfl

@[simp, grind =] theorem diffPowPolyIter_zero (δ : SigmaDerivation (AlgHom.id k R)) (p : ℕ)
    (b : R) : diffPowPolyIter δ p 0 b = b := by simp [diffPowPolyIter_def]

@[simp, grind =] theorem diffPowPolyIter_one (δ : SigmaDerivation (AlgHom.id k R)) (p : ℕ)
    (b : R) : diffPowPolyIter δ p 1 b = diffPowPoly δ p b := by
  simp [diffPowPolyIter_def, diffPowPoly_def]

section CharPRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [CharP R p]

private theorem charP_oreExtension (δ : SigmaDerivation (AlgHom.id k R)) :
    CharP (OreExtension (AlgHom.id k R) δ) p :=
  charP_of_injective_ringHom (CRingHom_injective (σ := AlgHom.id k R) (δ := δ)) p

section CharPPrime
variable [Fact p.Prime]

private theorem X_pow_prime_pow_mul_C (δ : SigmaDerivation (AlgHom.id k R)) (e : ℕ) (a : R) :
    X (σ := AlgHom.id k R) (δ := δ) ^ (p ^ e) * C a =
      C a * X ^ (p ^ e) + C ((δ : R → R)^[p ^ e] a) := by
  have hp : Nat.Prime p := Fact.out; have hpe : 0 < p ^ e := pow_pos hp.pos e
  rw [PaperLib.OreExtension.X_pow_mul_C, Finset.sum_range_succ,
    PaperLib.SigmaDerivation.skewPowMap_self,
    show ((AlgHom.id k R : R → R)^[p ^ e]) a = a from by change (id : R → R)^[p ^ e] a = a; simp,
    ← C_mul_X_pow_eq_monomial,
    show Finset.range (p ^ e) = insert 0 (Finset.Ico 1 (p ^ e)) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), PaperLib.SigmaDerivation.skewPowMap_zero_right,
    monomial_zero_left,
    Finset.sum_eq_zero (fun j hj ↦ by
      have hj' := Finset.mem_Ico.mp hj; rw [PaperLib.SigmaDerivation.skewPowMap_id]
      rcases hp.dvd_choose_pow (by omega : j ≠ 0) (by omega : j ≠ p ^ e) with ⟨m, hm⟩
      rw [hm, mul_nsmul, show p • ((δ : R → R)^[p ^ e - j] a) = 0 by
        rw [nsmul_eq_mul, CharP.cast_eq_zero R p, zero_mul], smul_zero, map_zero]),
    add_zero, add_comm]

private def derivX (δ : SigmaDerivation (AlgHom.id k R)) :
    OreExtension (AlgHom.id k R) δ →+ OreExtension (AlgHom.id k R) δ where
  toFun q := Finsupp.sum q.toFinsupp fun i a ↦
    if i = 0 then (0 : OreExtension (AlgHom.id k R) δ) else monomial (i - 1) (i • a)
  map_zero' := by simp
  map_add' q₁ q₂ := by
    change Finsupp.sum (q₁ + q₂).toFinsupp _ = _
    rw [toFinsupp_add, Finsupp.sum_add_index'] <;> (intros; split_ifs <;> simp [smul_add, map_add])

private theorem coeff_derivX (δ : SigmaDerivation (AlgHom.id k R))
    (q : OreExtension (AlgHom.id k R) δ) (n : ℕ) :
    coeff (derivX δ q) n = (n + 1) • coeff q (n + 1) := by
  change coeff (Finsupp.sum q.toFinsupp fun i a ↦
    if i = 0 then (0 : OreExtension (AlgHom.id k R) δ) else monomial (i - 1) (i • a)) n = _
  rw [Finsupp.sum, finsetSum_coeff]
  have hne : ∀ i ≠ n + 1, coeff (if i = 0 then (0 : OreExtension (AlgHom.id k R) δ)
      else monomial (i - 1) (i • q.toFinsupp i)) n = 0 := fun i hi ↦ by
    split_ifs with h0
    · simp
    · simp [coeff_monomial, show i - 1 ≠ n by omega]
  by_cases hmem : n + 1 ∈ q.toFinsupp.support
  · rw [Finset.sum_eq_single (n + 1) (fun i _ hi ↦ hne i hi) (fun h ↦ absurd hmem h)]
    simp [coeff_def]
  · rw [Finset.sum_eq_zero fun i hi ↦ hne i (fun h ↦ hmem (h ▸ hi))]
    simp [show coeff q (n + 1) = 0 by simpa [coeff_def] using Finsupp.notMem_support_iff.mp hmem]

private theorem derivX_C (δ : SigmaDerivation (AlgHom.id k R)) (a : R) : derivX δ (C a) = 0 := by
  ext n; rw [coeff_derivX, coeff_C]; simp

private theorem derivX_X (δ : SigmaDerivation (AlgHom.id k R)) :
    derivX δ (X (σ := AlgHom.id k R) (δ := δ)) = 1 := by
  ext n; rw [coeff_derivX, coeff_X, ← C_one, coeff_C]; cases n <;> simp

private theorem derivX_mul (δ : SigmaDerivation (AlgHom.id k R))
    (f g : OreExtension (AlgHom.id k R) δ) :
    derivX δ (f * g) = derivX δ f * g + f * derivX δ g := by
  induction f using induction_on_mul generalizing g with
  | C a =>
    rw [derivX_C, zero_mul, zero_add]; ext n
    rw [coeff_derivX, coeff_C_mul, coeff_C_mul, coeff_derivX, mul_smul_comm]
  | X =>
    rw [derivX_X, one_mul]; ext n
    rw [coeff_derivX, coeff_X_mul_succ, AlgHom.id_apply, coeff_add, smul_add]
    cases n with
    | zero => simp [coeff_X_mul_zero, coeff_derivX]
    | succ m =>
      rw [coeff_X_mul_succ, AlgHom.id_apply, coeff_derivX, coeff_derivX,
        show δ ((m + 2) • coeff g (m + 2)) = (m + 2) • δ (coeff g (m + 2)) from
          map_nsmul δ.toLinearMap.toAddMonoidHom (m + 2) _, add_nsmul, one_nsmul]; abel
  | add f₁ f₂ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul, add_mul]; abel
  | mul f₁ f₂ ih₁ ih₂ =>
    rw [mul_assoc, ih₁, ih₂, ih₁, mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc, add_assoc]

private theorem coeff_eq_zero_of_nsmul_eq_zero {j : ℕ} (hj0 : 0 < j) (hjp : j < p) {a : R}
    (h : j • a = 0) : a = 0 := by
  have hcop : Nat.Coprime j p :=
    ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj0 hjp)).symm
  have hbez : (1 : ℤ) = (j : ℤ) * Nat.gcdA j p + (p : ℤ) * Nat.gcdB j p := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab j p
  have h1 : (1 : ℤ) • a = ((j : ℤ) * Nat.gcdA j p + (p : ℤ) * Nat.gcdB j p) • a := by
    rw [← hbez]
  rw [one_zsmul, add_zsmul, mul_comm (j : ℤ), mul_zsmul, mul_comm (p : ℤ), mul_zsmul,
    natCast_zsmul, natCast_zsmul, h, smul_zero,
    show p • a = 0 by rw [nsmul_eq_mul, CharP.cast_eq_zero R p, zero_mul], smul_zero,
    add_zero] at h1
  exact h1

private theorem natDegree_X_le_one (δ : SigmaDerivation (AlgHom.id k R)) :
    (X (σ := AlgHom.id k R) (δ := δ)).natDegree ≤ 1 := by
  rw [X_eq_monomial]; exact natDegree_monomial_le 1 1

/-- In characteristic `p` (`p` prime), `(X - C b) ^ p = X ^ p - C (diffPowPoly δ p b)`. -/
theorem X_sub_C_pow_prime (δ : SigmaDerivation (AlgHom.id k R)) (b : R) :
    (X (σ := AlgHom.id k R) (δ := δ) - C b) ^ p = X ^ p - C (diffPowPoly δ p b) := by
  have hp : Nat.Prime p := Fact.out; let q : OreExtension (AlgHom.id k R) δ := (X - C b) ^ p - X ^ p
  have : CharP (OreExtension (AlgHom.id k R) δ) p := charP_oreExtension δ
  have hdpow : ∀ c : R, derivX δ ((X (σ := AlgHom.id k R) (δ := δ) - C c) ^ p) = 0 := fun c ↦ by
    let u : OreExtension (AlgHom.id k R) δ := X - C c
    have hdu : derivX δ u = 1 := by rw [map_sub, derivX_X, derivX_C, sub_zero]
    have hpow : ∀ n, derivX δ (u ^ n) = n • u ^ (n - 1) := fun n ↦ by
      induction n with | zero => rw [pow_zero, ← C_one, derivX_C, zero_smul] | succ m ih =>
        rw [pow_succ', derivX_mul, hdu, one_mul, ih]; cases m with | zero => simp | succ r =>
          simp only [Nat.add_sub_cancel]; rw [mul_smul_comm, ← pow_succ', add_comm, ← succ_nsmul]
    rw [hpow p, nsmul_eq_mul, CharP.cast_eq_zero (OreExtension (AlgHom.id k R) δ) p, zero_mul]
  have hq_deg : q.natDegree < p := by
    have hpow_lead : ∀ n, ((X (σ := AlgHom.id k R) (δ := δ) - C b) ^ n).natDegree ≤ n ∧
        coeff ((X (σ := AlgHom.id k R) (δ := δ) - C b) ^ n) n = 1 := fun n ↦ by
      induction n with | zero => simp [← C_one] | succ m ih =>
        rw [pow_succ']
        have h1 : (X (σ := AlgHom.id k R) (δ := δ) - C b).natDegree ≤ 1 := by
          rw [sub_eq_add_neg]; exact (natDegree_add_le _ _).trans
            (max_le (natDegree_X_le_one δ) (by rw [natDegree_neg, natDegree_C]; omega))
        refine ⟨(natDegree_mul_le _ _).trans (by omega), ?_⟩
        rw [sub_mul, coeff_sub, coeff_X_mul_succ, AlgHom.id_apply, coeff_C_mul, ih.2,
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 (Nat.lt_succ_self m)),
          map_zero, mul_zero, add_zero, sub_zero]
    exact lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ by
      rw [coeff_sub]; rcases eq_or_lt_of_le (show p ≤ j by omega) with rfl | hlt
      · rw [(hpow_lead p).2, X_pow_eq_monomial, coeff_monomial]; simp
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_lead p).1 hlt),
          X_pow_eq_monomial, coeff_monomial]; simp [show p ≠ j by omega])
      (Nat.sub_lt hp.pos Nat.one_pos)
  have hdq : derivX δ q = 0 := by
    rw [map_sub, hdpow b, show derivX δ (X (σ := AlgHom.id k R) (δ := δ) ^ p) = 0 by
      simpa [sub_zero] using hdpow 0, sub_self]
  have hEq : (X (σ := AlgHom.id k R) (δ := δ) - C b) ^ p = X ^ p + C (coeff q 0) :=
    eq_add_of_sub_eq' <| by
      ext j; by_cases hj : j = 0
      · subst hj; simp [q]
      · rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        by_cases hjp : j < p
        · have hdj := congrArg (fun f ↦ coeff f (j - 1)) hdq
          rw [coeff_derivX, coeff_zero, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] at hdj
          exact coeff_eq_zero_of_nsmul_eq_zero (Nat.pos_of_ne_zero hj) hjp hdj
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hq_deg (not_lt.mp hjp))
  have h0 : coeff ((X (σ := AlgHom.id k R) (δ := δ) - C b) ^ p) 0 = coeff q 0 := by
    rw [hEq, coeff_add, X_pow_eq_monomial, coeff_monomial, coeff_C]; simp [hp.ne_zero]
  rw [diffPowPoly_def, h0, map_neg, sub_neg_eq_add, hEq]

/-- In characteristic `p` (`p` prime),
`(X - C b) ^ (p ^ e) = X ^ (p ^ e) - C (diffPowPolyIter δ p e b)`. -/
theorem X_sub_C_pow_prime_pow (δ : SigmaDerivation (AlgHom.id k R)) (e : ℕ) (b : R) :
    (X (σ := AlgHom.id k R) (δ := δ) - C b) ^ (p ^ e) =
      X ^ (p ^ e) - C (diffPowPolyIter δ p e b) := by
  have hp : Nat.Prime p := Fact.out
  suffices h : ∀ e : ℕ, ∃ c : R,
      (X (σ := AlgHom.id k R) (δ := δ) - C b) ^ (p ^ e) = X ^ (p ^ e) - C c by
    obtain ⟨c, hc⟩ := h e
    rwa [show diffPowPolyIter δ p e b = c by
      rw [diffPowPolyIter_def, hc, coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
      simp [hp.ne_zero]]
  intro e; induction e with
  | zero => exact ⟨b, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih; rw [pow_succ, pow_mul, hc]
    have hiter : ∀ n (a : R), (δ.toLinearMap ^ n) a = (δ : R → R)^[n] a := fun n ↦ by
      induction n with | zero => intro _; rfl | succ n ih =>
        intro a; rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']; rfl
    let δm : SigmaDerivation (AlgHom.id k R) :=
      { toLinearMap := δ.toLinearMap ^ (p ^ m)
        map_one' := by
          rw [hiter, ← Nat.sub_add_cancel (Nat.one_le_pow m p hp.pos),
            Function.iterate_add_apply, Function.iterate_one, δ.map_one]
          have hz : ∀ n, (δ : R → R)^[n] 0 = 0 := fun n ↦ by
            induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
          exact hz _
        leibniz' := fun x y ↦ by
          apply C_injective (σ := AlgHom.id k R) (δ := δ); simp only [hiter, AlgHom.id_apply]
          rw [eq_sub_of_add_eq' (X_pow_prime_pow_mul_C δ m (x * y)).symm, C_mul, ← mul_assoc,
            X_pow_prime_pow_mul_C δ m x, add_mul, mul_assoc (C x), X_pow_prime_pow_mul_C δ m y,
            mul_add, ← mul_assoc, ← C_mul, C_mul, map_add, C_mul, C_mul]; abel }
    let φ : OreExtension (AlgHom.id k R) δm →ₐ[k] OreExtension (AlgHom.id k R) δ :=
      liftAlgHom (CAlgHom (σ := AlgHom.id k R) (δ := δ)) (X ^ (p ^ m)) fun a ↦ by
        rw [CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C, AlgHom.id_apply,
          show δm a = (δ : R → R)^[p ^ m] a from hiter (p ^ m) a]
        exact X_pow_prime_pow_mul_C δ m a
    exact ⟨diffPowPoly δm p c, by
      rw [show (X ^ (p ^ m) - C c) ^ p = φ ((X - C c) ^ p) by
          rw [map_pow, map_sub, liftAlgHom_X, liftAlgHom_C, CAlgHom_eq_C],
        X_sub_C_pow_prime δm c, map_sub, map_pow, liftAlgHom_X, liftAlgHom_C, CAlgHom_eq_C,
        ← pow_mul]⟩

/-- In characteristic `p` (`p` prime), `diffPowPolyIter δ p e b = normPower id δ b (p ^ e)`. -/
theorem diffPowPolyIter_eq_normPower (δ : SigmaDerivation (AlgHom.id k R)) (e : ℕ) (b : R) :
    diffPowPolyIter δ p e b = normPower (AlgHom.id k R) δ b (p ^ e) := by
  have hev := rightDvd_X_sub_C_iff.mp (show RightDvd (X (σ := AlgHom.id k R) (δ := δ) - C b)
      (X ^ (p ^ e) - C (diffPowPolyIter δ p e b)) by
    rw [← X_sub_C_pow_prime_pow δ e b]
    exact ⟨(X - C b) ^ (p ^ e - 1),
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow e p (Fact.out : Nat.Prime p).pos)]⟩)
  rw [map_sub, skewEval_X_pow, skewEval_C, sub_eq_zero] at hev; exact hev.symm

/-- In characteristic `p` (`p` prime), `diffPowPoly δ p b = normPower id δ b p`. -/
theorem diffPowPoly_eq_normPower (δ : SigmaDerivation (AlgHom.id k R)) (b : R) :
    diffPowPoly δ p b = normPower (AlgHom.id k R) δ b p := by
  simpa using diffPowPolyIter_eq_normPower δ 1 b

end CharPPrime
end CharPRing
end DiffPowPoly

/-! ### 2. Jacobson–Amitsur commutative formula -/

section CommutativeDiffPowPoly
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
  {p : ℕ} [CharP R p] [Fact p.Prime]

private theorem choose_pred_prime_mul_neg_one_pow {i : ℕ} (hi : i < p) :
    ((p - 1).choose i : R) * (-1 : R) ^ (p - 1 - i) = 1 := by
  have hp : Nat.Prime p := Fact.out
  have h1 : ∀ j, j < p → ((p - 1).choose j : R) = (-1 : R) ^ j := fun j ↦ by
    induction j with | zero => intro _; simp | succ m ih =>
      intro hm
      have hch : (p - 1).choose m + (p - 1).choose (m + 1) = p.choose (m + 1) := by
        have h := Nat.choose_succ_succ (p - 1) m
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos] at h; exact h.symm
      have hp0 : (p.choose (m + 1) : R) = 0 := by
        rcases hp.dvd_choose_self (by omega : m + 1 ≠ 0) hm with ⟨c, hc⟩
        rw [hc, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul]
      have hcast : ((p - 1).choose m : R) + ((p - 1).choose (m + 1) : R) = 0 := by
        rw [← Nat.cast_add, hch, hp0]
      rw [ih (by omega)] at hcast; rw [eq_neg_of_add_eq_zero_right hcast, pow_succ, mul_neg_one]
  rw [h1 i hi, ← pow_add, Nat.add_sub_cancel' (by omega : i ≤ p - 1)]
  rcases hp.eq_two_or_odd with rfl | hodd
  · have h2 : (1 : R) + 1 = 0 := by norm_cast; exact CharP.cast_eq_zero R 2
    rw [pow_one, (eq_neg_of_add_eq_zero_left h2).symm]
  · exact Even.neg_one_pow ⟨(p - 1) / 2, by omega⟩

/-- **Jacobson–Amitsur commutative formula**: over a commutative ring `R` of prime characteristic
`p`, `diffPowPoly δ p b = b ^ p + δ^[p - 1] b`. -/
theorem diffPowPoly_eq_pow_add_iterate (δ : SigmaDerivation (AlgHom.id k R)) (b : R) :
    diffPowPoly δ p b = b ^ p + (δ : R → R)^[p - 1] b := by
  have hp : Nat.Prime p := Fact.out; rw [diffPowPoly_eq_normPower]
  let E := Module.End k R; let D : E := δ.toLinearMap
  let L : R →+* E :=
    { toFun := LinearMap.mulLeft k, map_one' := by ext z; simp
      map_mul' := fun x y ↦ by ext z; exact mul_assoc x y z
      map_zero' := by ext z; simp, map_add' := fun x y ↦ by ext z; exact add_mul x y z }
  have hDL : ∀ x : R, D * L x - L x * D = L (δ x) := fun x ↦ by
    ext z; change δ (x * z) - x * δ z = δ x * z; rw [δ.leibniz, AlgHom.id_apply]; abel
  have hDL_pow : ∀ n : ℕ, ((D + L b) ^ n) 1 = normPower (AlgHom.id k R) δ b n := fun n ↦ by
    induction n with | zero => simp | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.add_apply, normPower_succ, AlgHom.id_apply]
      change δ _ + b * _ = _; rw [mul_comm, add_comm]
  let A_ring := OreExtension (σ := AlgHom.id ℤ E) (δ := 0)
  have : CharP E p := charP_of_injective_ringHom (f := L)
    (fun x y h ↦ by simpa [L] using LinearMap.congr_fun h 1) p
  have : CharP A_ring p := charP_oreExtension (k := ℤ) (R := E) 0
  let α : A_ring := C D + C (L b) * X
  have had_iter : ∀ n : ℕ, (LieAlgebra.ad ℤ A_ring α ^ n) (C (L b)) = C (L ((δ : R → R)^[n] b)) :=
    fun n ↦ by
      induction n with | zero => rfl | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply', LieAlgebra.ad_apply,
          Ring.lie_def]
        set x := (δ : R → R)^[m] b
        have hX : X (σ := AlgHom.id ℤ E) (δ := 0) * C (L x) = C (L x) * X := by rw [X_mul_C]; simp
        calc α * C (L x) - C (L x) * α
            = (C D * C (L x) - C (L x) * C D) +
                (C (L b) * (X * C (L x)) - C (L x) * C (L b) * X) := by
              simp only [α, add_mul, mul_add, mul_assoc]; abel
          _ = C (L (δ x)) := by
              rw [← C_mul, ← C_mul, ← map_sub, hDL x, hX, ← mul_assoc, ← C_mul, ← C_mul,
                show L b * L x = L x * L b by rw [← map_mul, mul_comm, map_mul], sub_self, add_zero]
  have hdpow_sum : ∀ n, derivX (k := ℤ) (R := E) 0 (α ^ n) =
      ∑ i ∈ Finset.range n, α ^ i * C (L b) * α ^ (n - 1 - i) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, ← C_one, derivX_C, Finset.range_zero, Finset.sum_empty]
    | succ m ih =>
      rw [pow_succ', derivX_mul, show derivX (k := ℤ) (R := E) 0 α = C (L b) by
          rw [map_add, derivX_C, zero_add, derivX_mul, derivX_C, derivX_X, zero_mul, zero_add,
            mul_one],
        ih, Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, pow_zero, one_mul, Nat.sub_zero]; rw [add_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_sub, add_comm 1 i, ← Nat.sub_sub]
  have hderiv_αp : derivX (k := ℤ) (R := E) 0 (α ^ p) = C (L ((δ : R → R)^[p - 1] b)) := by
    rw [hdpow_sum p, ← had_iter (p - 1), TauCeti.LieAlgebra.ad_pow_apply, Nat.sub_add_cancel hp.pos]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hcoeff : ((p - 1).choose i : A_ring) * (-1 : A_ring) ^ (p - 1 - i) = 1 := by
      simpa [map_mul, map_pow, map_neg, map_one, map_natCast] using
        congrArg (CRingHom (σ := AlgHom.id ℤ E) (δ := 0) |>.comp L)
          (choose_pred_prime_mul_neg_one_pow (R := R) (Finset.mem_range.mp hi))
    have hcomm : (α ^ i * C (L b)) * (-1 : A_ring) ^ (p - 1 - i) =
        (-1 : A_ring) ^ (p - 1 - i) * (α ^ i * C (L b)) :=
      ((Commute.neg_one_left (α ^ i * C (L b))).pow_left (p - 1 - i)).symm.eq
    rw [neg_eq_neg_one_mul α, (Commute.neg_one_left α).mul_pow, nsmul_eq_mul,
      ← mul_assoc (α ^ i * C (L b)), hcomm, mul_assoc ((-1 : A_ring) ^ _),
      ← mul_assoc ((p - 1).choose i : A_ring), hcoeff, one_mul]
  have hα_deg_top : ∀ n, (α ^ n).natDegree ≤ n ∧ coeff (α ^ n) n = L b ^ n := fun n ↦ by
    have h1 : α.natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
      ((natDegree_mul_le _ _).trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le_one 0)))
    induction n with
    | zero => exact ⟨by simp, by rw [pow_zero, ← C_one, coeff_C]; simp⟩
    | succ m ih =>
      refine ⟨by rw [pow_succ']; exact (natDegree_mul_le _ _).trans (by omega), ?_⟩
      rw [pow_succ', show α * α ^ m = C D * α ^ m + C (L b) * (X * α ^ m) by
        simp only [α, add_mul, mul_assoc], coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_succ,
        AlgHom.id_apply, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 (Nat.lt_succ_self m)),
        mul_zero, zero_add, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ih.2, pow_succ']
  have hcoeff_mid : ∀ j, 2 ≤ j → j < p → coeff (α ^ p) j = 0 := fun j hj2 hjp ↦ by
    have hd := congrArg (fun f ↦ coeff f (j - 1)) hderiv_αp
    rw [coeff_derivX, Nat.sub_add_cancel (by omega : 1 ≤ j), coeff_C,
      ite_eq_right_iff.mpr (by omega)] at hd
    exact coeff_eq_zero_of_nsmul_eq_zero (R := E) (by omega) hjp hd
  have hcoeff_zero : coeff (α ^ p) 0 = D ^ p := by
    let ev0 : A_ring →ₐ[ℤ] E := liftAlgHom (AlgHom.id ℤ E) 0 fun a ↦ by simp
    have hev0 : ∀ q : A_ring, ev0 q = coeff q 0 := fun q ↦ by
      rw [eq_sum_C_mul_X_pow q, map_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, liftAlgHom_C, liftAlgHom_X, AlgHom.id_apply, coeff_C_mul,
        X_pow_eq_monomial, coeff_monomial]; cases i <;> simp
    rw [← hev0, map_pow, show ev0 α = D by
      rw [map_add, map_mul, liftAlgHom_C, liftAlgHom_C, liftAlgHom_X]; simp]
  let ev1 : A_ring →ₐ[ℤ] E := liftAlgHom (AlgHom.id ℤ E) 1 fun a ↦ by simp
  have hsum : (D + L b) ^ p = D ^ p + L ((δ : R → R)^[p - 1] b) + L b ^ p := by
    rw [show D + L b = ev1 α by
        rw [map_add, map_mul, liftAlgHom_C, liftAlgHom_C, liftAlgHom_X]; simp,
      ← map_pow, ← PaperLib.OreExtension.sum_range_monomial_eq_of_natDegree_le (hα_deg_top p).1,
      map_sum]
    simp_rw [show ∀ n (e : E), ev1 (monomial n e) = e from fun n e ↦ by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, liftAlgHom_C, liftAlgHom_X, AlgHom.id_apply,
        one_pow, mul_one]]
    rw [Finset.sum_range_succ, (hα_deg_top p).2,
      show ∑ i ∈ Finset.range p, coeff (α ^ p) i =
        coeff (α ^ p) 0 + coeff (α ^ p) 1 + ∑ j ∈ Finset.Ico 2 p, coeff (α ^ p) j by
        have h2 : 2 ≤ p := hp.two_le
        rw [show Finset.range p = insert 0 (insert 1 (Finset.Ico 2 p)) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc],
      hcoeff_zero, show coeff (α ^ p) 1 = L ((δ : R → R)^[p - 1] b) by
        simpa [coeff_derivX, coeff_C] using congrArg (fun f ↦ coeff f 0) hderiv_αp,
      Finset.sum_eq_zero fun j hj ↦ hcoeff_mid j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2,
      add_zero]
  have hD_pow_one : (D ^ p) (1 : R) = 0 := by
    rw [← Nat.sub_add_cancel hp.pos, pow_add, pow_one, mul_apply_eq_comp]
    change (D ^ (p - 1)) (δ 1) = 0; rw [δ.map_one, map_zero]
  rw [← hDL_pow p, hsum, LinearMap.add_apply, LinearMap.add_apply, hD_pow_one, zero_add,
    show (L b ^ p) (1 : R) = b ^ p by rw [← map_pow]; exact mul_one (b ^ p), add_comm]
  exact congrArg (b ^ p + ·) (mul_one _)

end CommutativeDiffPowPoly

/-! ### 3. Amitsur's irreducibility and commuting linear factorization theorems -/

section Amitsur
variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {p : ℕ} [CharP D p] [Fact p.Prime]

private theorem eval_X_pow_p_sub_X_sub_C (δ : SigmaDerivation (AlgHom.id k D)) (a b : D) :
    skewEval b (X (σ := AlgHom.id k D) (δ := δ) ^ p - X - C a) = diffPowPoly δ p b - b - a := by
  rw [map_sub, map_sub, skewEval_X_pow, skewEval_X, skewEval_C, diffPowPoly_eq_normPower]

private def shiftOneEquiv (δ : SigmaDerivation (AlgHom.id k D)) :
    OreExtension (AlgHom.id k D) δ ≃ₐ[k] OreExtension (AlgHom.id k D) δ :=
  let ψ1 := liftAlgHom (CAlgHom (σ := AlgHom.id k D) (δ := δ)) (X + 1) fun c ↦ by
    rw [add_mul, mul_add, one_mul, mul_one, CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C,
      X_mul_C, AlgHom.id_apply]; abel
  let ψ2 := liftAlgHom (CAlgHom (σ := AlgHom.id k D) (δ := δ)) (X - 1) fun c ↦ by
    rw [sub_mul, mul_sub, one_mul, mul_one, CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C,
      X_mul_C, AlgHom.id_apply]; abel
  AlgEquiv.ofAlgHom ψ1 ψ2 (algHom_ext (fun c ↦ by simp [ψ1, ψ2]) (by simp [ψ1, ψ2]))
    (algHom_ext (fun c ↦ by simp [ψ1, ψ2]) (by simp [ψ1, ψ2]))

private theorem shiftOneEquiv_coeff_top_and_pred (δ : SigmaDerivation (AlgHom.id k D))
    (h : OreExtension (AlgHom.id k D) δ) :
    (shiftOneEquiv δ h).natDegree = h.natDegree ∧
      (shiftOneEquiv δ h).leadingCoeff = h.leadingCoeff ∧
      (1 ≤ h.natDegree → coeff (shiftOneEquiv δ h) (h.natDegree - 1) =
        coeff h (h.natDegree - 1) + h.natDegree • h.leadingCoeff) := by
  have hX1 : ∀ n j : ℕ, coeff ((X (σ := AlgHom.id k D) (δ := δ) + 1) ^ n) j = (n.choose j : D) :=
    fun n j ↦ by
      rw [(Commute.one_right (X (σ := AlgHom.id k D) (δ := δ))).add_pow, finsetSum_coeff]
      simp_rw [show ∀ i, coeff ((X (σ := AlgHom.id k D) (δ := δ)) ^ i * 1 ^ (n - i) *
          (n.choose i : OreExtension (AlgHom.id k D) δ)) j =
          if i = j then (n.choose i : D) else 0 from fun i ↦ by
        rw [one_pow, mul_one, ← Nat.cast_commute (n.choose i) (X ^ i),
          show (n.choose i : OreExtension (AlgHom.id k D) δ) = C (n.choose i : D) by
            rw [← CRingHom_eq_C, map_natCast], C_mul_X_pow_eq_monomial, coeff_monomial]]
      by_cases hjn : j ≤ n
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
          (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        exact Finset.sum_eq_zero fun i hi ↦ by
          simp [show i ≠ j by have := Finset.mem_range.mp hi; omega]
  have hcoeff : ∀ j, coeff (shiftOneEquiv δ h) j =
      ∑ i ∈ Finset.range (h.natDegree + 1), coeff h i * (i.choose j : D) := fun j ↦ by
    conv_lhs => rw [eq_sum_C_mul_X_pow h]
    rw [map_sum, finsetSum_coeff]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow,
      show shiftOneEquiv δ (C (coeff h i)) = C (coeff h i) by simp [shiftOneEquiv],
      show shiftOneEquiv δ X = X + 1 by simp [shiftOneEquiv], coeff_C_mul, hX1]
  have hle : (shiftOneEquiv δ h).natDegree ≤ h.natDegree := natDegree_le_iff.mpr fun j hj ↦ by
    rw [hcoeff j]; exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hi; omega), Nat.cast_zero,
        mul_zero]
  have htop : coeff (shiftOneEquiv δ h) h.natDegree = h.leadingCoeff := by
    rw [hcoeff, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero],
      zero_add, leadingCoeff_def]
  have hdeg : (shiftOneEquiv δ h).natDegree = h.natDegree := by
    by_cases h0 : h = 0
    · simp [h0]
    · exact le_antisymm hle (le_natDegree_of_ne_zero (htop.symm ▸ leadingCoeff_eq_zero.not.mpr h0))
  refine ⟨hdeg, by rw [leadingCoeff_def, hdeg, htop], fun hd ↦ ?_⟩
  set d := h.natDegree - 1; have hdeq : h.natDegree = d + 1 := (Nat.sub_add_cancel hd).symm
  rw [hcoeff, hdeq, Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
    mul_one, Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero],
    zero_add, show (d + 1).choose d = d + 1 by rw [Nat.choose_symm_add, Nat.choose_one_right],
    show coeff h (d + 1) = h.leadingCoeff by rw [← hdeq, leadingCoeff_def],
    show h.leadingCoeff * ((d + 1 : ℕ) : D) = (d + 1) • h.leadingCoeff by
      rw [nsmul_eq_mul, (Nat.cast_commute (d + 1) _).eq]]

private theorem prod_ne_zero_and_natDegree_eq_sum_irr {δ : SigmaDerivation (AlgHom.id k D)}
    {L : List (OreExtension (AlgHom.id k D) δ)} (hL : ∀ q ∈ L, IsIrreducible q) :
    L.prod ≠ 0 ∧ L.prod.natDegree = (L.map natDegree).sum := by
  induction L with | nil => simp | cons q t ih =>
    have hq := hL q (List.mem_cons_self ..)
    obtain ⟨ht_ne, ht_deg⟩ := ih fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)
    exact ⟨mul_ne_zero hq.ne_zero ht_ne, by
      rw [List.prod_cons, natDegree_mul (AlgHom.id k D).toRingHom.injective hq.ne_zero ht_ne,
        ht_deg]; simp⟩

/-- **Amitsur's Irreducibility Criterion** (Amitsur 1954): over a division ring `D` of prime
characteristic `p`, `X ^ p - X - C a` in `D[X; id, δ]` is irreducible iff
`diffPowPoly δ p b - b - a ≠ 0` for all `b : D`. -/
theorem isIrreducible_X_pow_p_sub_X_sub_C_iff (δ : SigmaDerivation (AlgHom.id k D)) (a : D) :
    IsIrreducible (X (σ := AlgHom.id k D) (δ := δ) ^ p - X - C a) ↔
      ∀ b : D, diffPowPoly δ p b - b - a ≠ 0 := by
  have hp : Nat.Prime p := Fact.out; let A := OreExtension (AlgHom.id k D) δ
  have : CharP A p := charP_oreExtension δ; have : ExpChar A p := ExpChar.prime hp
  let f : A := X ^ p - X - C a
  have hf_deg : f.natDegree = p := by
    have h1 : (X (σ := AlgHom.id k D) (δ := δ) + C a).natDegree < p := by
      have := (natDegree_add_le (X (σ := AlgHom.id k D) (δ := δ)) (C a)).trans
        (max_le (natDegree_X_le_one δ) (by rw [natDegree_C]; omega))
      have := hp.two_le; omega
    rw [show f = X ^ p - (X + C a) by simp only [f]; abel]; refine le_antisymm ?_ ?_
    · rw [sub_eq_add_neg]; exact (natDegree_add_le _ _).trans
        (by rw [natDegree_neg, natDegree_X_pow]; exact max_le le_rfl h1.le)
    · exact le_natDegree_of_ne_zero (by
        rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_eq_zero_of_natDegree_lt h1]; simp)
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_deg; exact hp.ne_zero hf_deg.symm
  refine ⟨fun hirr b hb ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨q, hq⟩ := rightDvd_X_sub_C_iff.mpr (by rwa [eval_X_pow_p_sub_X_sub_C (p := p) δ a b])
    rcases hirr.2 q (X - C b) hq with hq0 | hb0
    · have hmul := natDegree_mul (AlgHom.id k D).toRingHom.injective
        (left_ne_zero_of_mul (show q * (X - C b) ≠ 0 by rwa [← hq])) (monic_X_sub_C b).ne_zero
      rw [← hq, hf_deg, hq0, natDegree_X_sub_C] at hmul; have := hp.two_le; omega
    · rw [natDegree_X_sub_C] at hb0; omega
  · by_contra hred
    obtain ⟨L, hL_irr, hL_prod⟩ := exists_prod_isIrreducible (f := f) (by have := hp.two_le; omega)
    rcases List.eq_nil_or_concat L with rfl | ⟨L₀, g, rfl⟩
    · have h0 : f.natDegree = 0 := by rw [← hL_prod, List.prod_nil, natDegree_one]
      have := hp.two_le; omega
    rw [List.concat_eq_append] at hL_irr hL_prod
    have hg_irr : IsIrreducible g := hL_irr g (by simp)
    have hg_dvd : RightDvd g f :=
      ⟨L₀.prod, by rw [← hL_prod, List.prod_append, List.prod_singleton]⟩
    have hg_lt : g.natDegree < p := by
      have hL0_ne : L₀ ≠ [] := fun h0 ↦ by
        rw [h0, List.nil_append, List.prod_singleton] at hL_prod
        exact hred (show IsIrreducible f by rwa [← hL_prod])
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil L₀ hL0_ne
      have hdeg := (prod_ne_zero_and_natDegree_eq_sum_irr hL_irr).2
      rw [hL_prod, hf_deg, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        at hdeg
      have hu_le : 1 ≤ (L₀.map natDegree).sum := le_trans (hL_irr u (List.mem_append_left _ hu)).1
        (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hu))
      omega
    let ψ := shiftOneEquiv δ
    have hψ_X : ψ X = X + 1 := by simp [ψ, shiftOneEquiv]
    have hψ_C : ∀ c : D, ψ (C c) = C c := fun c ↦ by simp [ψ, shiftOneEquiv]
    have hψ_f : ψ f = f := by
      have hpow : (X (σ := AlgHom.id k D) (δ := δ) + 1) ^ p = X ^ p + 1 := by
        simpa [one_pow] using add_pow_expChar_of_commute p
          (Commute.one_right (X (σ := AlgHom.id k D) (δ := δ)))
      simp only [f, map_sub, map_pow, hψ_X, hψ_C, hpow]; abel
    have hψ_pow_p : ∀ q : A, ψ^[p] q = q := fun q ↦ by
      have hψp_eq : ∀ n (x : A), ((ψ.toAlgHom) ^ n) x = ψ^[n] x := fun n ↦ by
        induction n with | zero => intro _; rfl | succ m ih =>
          intro x; rw [pow_succ', AlgHom.mul_apply, ih, Function.iterate_succ_apply']; rfl
      have hC : ∀ n (c : D), ψ^[n] (C c) = C c := fun n ↦ by
        induction n with | zero => intro _; rfl | succ m ih =>
          intro c; rw [Function.iterate_succ_apply', ih, hψ_C]
      have hX : ∀ n, ψ^[n] X = X + (n : A) := fun n ↦ by
        induction n with | zero => simp | succ m ih =>
          rw [Function.iterate_succ_apply', ih, map_add, map_natCast, hψ_X, Nat.cast_succ]; abel
      have hψp_id : (ψ.toAlgHom) ^ p = AlgHom.id k A := algHom_ext
        (fun c ↦ by rw [hψp_eq, hC]; rfl)
        (by rw [hψp_eq, hX, CharP.cast_eq_zero A p, add_zero]; rfl)
      rw [← hψp_eq, hψp_id]; rfl
    have hψ_iter_deg : ∀ n (q : A), (ψ^[n] q).natDegree = q.natDegree := fun n ↦ by
      induction n with | zero => intro _; rfl | succ m ih =>
        intro q; rw [Function.iterate_succ_apply', (shiftOneEquiv_coeff_top_and_pred δ _).1, ih]
    have hψ_iter_irr : ∀ n, IsIrreducible (ψ^[n] g) := fun n ↦ by
      induction n with | zero => exact hg_irr | succ m ih =>
        rw [Function.iterate_succ_apply', isIrreducible_iff_irreducible]
        exact (isIrreducible_iff_irreducible.mp ih).map ψ.toMulEquiv
    have hψ_iter_dvd : ∀ n, RightDvd (ψ^[n] g) f := fun n ↦ by
      induction n with | zero => exact hg_dvd | succ m ih =>
        rcases ih with ⟨q, hq⟩
        exact ⟨ψ q, by rw [← hψ_f, hq, map_mul, Function.iterate_succ_apply']⟩
    let J : ℕ → Ideal A := fun r ↦ ⨅ m : Fin r, Ideal.span ({ψ^[m.val] g} : Set A)
    have hJ_gen : ∀ r, ∃ h : A, h.Monic ∧ J r = Ideal.span {h} ∧ g.natDegree ∣ h.natDegree := by
      intro r; induction r with
      | zero =>
        refine ⟨1, monic_one, ?_, by rw [natDegree_one]; exact dvd_zero _⟩
        rw [Ideal.span_singleton_one]; exact le_antisymm le_top (le_iInf fun m ↦ Fin.elim0 m)
      | succ m ih =>
        obtain ⟨h, hh_mon, hh_span, hh_dvd⟩ := ih
        have hJ_succ : J (m + 1) = Ideal.span {h} ⊓ Ideal.span {ψ^[m] g} := by
          rw [← hh_span]; ext x; simp only [J, Ideal.mem_iInf, Submodule.mem_inf]
          exact ⟨fun hx ↦ ⟨fun i ↦ hx i.castSucc, hx (Fin.last m)⟩,
            fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i⟩
        have hcoat := isSimpleModule_iff_isCoatom.mp
          ((isIrreducible_iff_isSimpleModule _).mp (hψ_iter_irr m))
        by_cases hle : Ideal.span ({h} : Set A) ≤ Ideal.span {ψ^[m] g}
        · exact ⟨h, hh_mon, by rw [hJ_succ, inf_eq_left.mpr hle], hh_dvd⟩
        · have hsup : IsRightGcd h (ψ^[m] g) 1 := by
            rw [isRightGcd_def, Ideal.span_singleton_one]
            exact hcoat.2 _ (lt_of_le_of_ne le_sup_right fun heq ↦
              hle (le_sup_left.trans heq.symm.le))
          obtain ⟨h', hh'_mon, hh'_lclm⟩ :=
            exists_monic_isLclm hh_mon.ne_zero (hψ_iter_irr m).ne_zero
          have hdeg := natDegree_add_natDegree_eq_lclm_add_rgcd hh_mon.ne_zero
            (hψ_iter_irr m).ne_zero hsup hh'_lclm
          rw [natDegree_one, add_zero, hψ_iter_deg] at hdeg
          exact ⟨h', hh'_mon, hJ_succ.trans hh'_lclm, by rw [← hdeg]; exact dvd_add hh_dvd dvd_rfl⟩
    obtain ⟨h, hh_mon, hh_span, hg_dvd_h⟩ := hJ_gen p
    have hψ_h_eq : ψ h = h := eq_of_monic_span_singleton_eq
      (by rw [monic_iff, (shiftOneEquiv_coeff_top_and_pred δ h).2.1, monic_iff.mp hh_mon])
      hh_mon <| by
        ext x
        have hmem : ∀ y : A, y ∈ Ideal.span ({ψ h} : Set A) ↔ ψ.symm y ∈ J p := fun y ↦ by
          rw [hh_span, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
          exact ⟨fun ⟨q, hq⟩ ↦ ⟨ψ.symm q, by simpa using congrArg ψ.symm hq⟩,
            fun ⟨q, hq⟩ ↦ ⟨ψ q, by simpa using congrArg ψ hq⟩⟩
        rw [hmem, ← hh_span, Ideal.mem_iInf, Ideal.mem_iInf]
        refine ⟨fun hx m ↦ ?_, fun hx m ↦ ?_⟩
        · let m' : Fin p := ⟨(m.val + p - 1) % p, Nat.mod_lt _ hp.pos⟩
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hx m')
          refine Ideal.mem_span_singleton'.mpr ⟨ψ q, ?_⟩
          have hstep : ψ (ψ^[m'.val] g) = ψ^[m.val] g := by
            rw [← Function.iterate_succ_apply' ψ, Nat.succ_eq_add_one]
            by_cases hm0 : m.val = 0
            · have hm' : m'.val + 1 = p := by
                simp only [m', hm0, zero_add]; rw [Nat.mod_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]
                exact Nat.sub_add_cancel hp.pos
              rw [hm', hm0, hψ_pow_p]; rfl
            · rw [show m'.val + 1 = m.val by
                have : m'.val = m.val - 1 := by
                  simp only [m']; rw [show m.val + p - 1 = (m.val - 1) + p by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega]
          simpa [hstep] using congrArg ψ hq
        · let m' : Fin p := ⟨(m.val + 1) % p, Nat.mod_lt _ hp.pos⟩
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hx m')
          refine Ideal.mem_span_singleton'.mpr ⟨ψ.symm q, ?_⟩
          have hstep : ψ.symm (ψ^[m'.val] g) = ψ^[m.val] g := by
            apply ψ.injective
            rw [AlgEquiv.apply_symm_apply, ← Function.iterate_succ_apply' ψ, Nat.succ_eq_add_one]
            by_cases hm : m.val + 1 = p
            · rw [show m'.val = 0 by simp [m', hm], hm, hψ_pow_p]; rfl
            · rw [show m'.val = m.val + 1 by simp only [m']; exact Nat.mod_eq_of_lt (by omega)]
          simpa [hstep] using congrArg ψ.symm hq
    have hh_ge : g.natDegree ≤ h.natDegree :=
      (rightDvd_iff_mem_span.mpr (Ideal.mem_iInf.mp
        (hh_span ▸ Ideal.mem_span_singleton_self h) ⟨0, hp.pos⟩)).natDegree_le hh_mon.ne_zero
    have hh_le : h.natDegree ≤ p := hf_deg ▸ (rightDvd_iff_mem_span.mpr
      (hh_span ▸ Ideal.mem_iInf.mpr fun m ↦ rightDvd_iff_mem_span.mp
        (hψ_iter_dvd m.val))).natDegree_le hf_ne
    have hh_eq : h.natDegree = p := by
      by_contra hne
      have hpred := (shiftOneEquiv_coeff_top_and_pred δ h).2.2 (le_trans hg_irr.1 hh_ge)
      rw [hψ_h_eq, monic_iff.mp hh_mon] at hpred
      exact one_ne_zero (coeff_eq_zero_of_nsmul_eq_zero (lt_of_lt_of_le hg_irr.1 hh_ge)
        (lt_of_le_of_ne hh_le hne) (add_left_cancel (hpred.symm.trans (add_zero _).symm)))
    rw [hh_eq] at hg_dvd_h
    have hg_deg1 : g.natDegree = 1 :=
      (hp.eq_one_or_self_of_dvd _ hg_dvd_h).resolve_right (ne_of_lt hg_lt)
    let g' : A := C g.leadingCoeff⁻¹ * g
    have hg'_mon : g'.Monic := by
      rw [monic_iff, leadingCoeff_mul (AlgHom.id k D).toRingHom.injective, leadingCoeff_C,
        natDegree_C, Function.iterate_zero_apply,
        inv_mul_cancel₀ (leadingCoeff_eq_zero.not.mpr hg_irr.ne_zero)]
    have hg'_deg : g'.natDegree = 1 := by
      rw [natDegree_mul (AlgHom.id k D).toRingHom.injective
        (fun h0 ↦ inv_ne_zero (leadingCoeff_eq_zero.not.mpr hg_irr.ne_zero)
          (C_injective (by simpa using h0))) hg_irr.ne_zero, natDegree_C, zero_add, hg_deg1]
    have hg'_eq : g' = X - C (-coeff g' 0) := by
      ext j; match j with
      | 0 => simp [coeff_X, coeff_C]
      | 1 =>
        have hlc := monic_iff.mp hg'_mon; rw [leadingCoeff_def, hg'_deg] at hlc
        simp [hlc, coeff_X, coeff_C]
      | j + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt (by omega : g'.natDegree < j + 2), coeff_sub, coeff_X,
          coeff_C]; simp
    have hg'_dvd : RightDvd (X - C (-coeff g' 0)) f := by
      rcases hg_dvd with ⟨q, hq⟩
      exact ⟨q * C g.leadingCoeff, by
        rw [← hg'_eq, mul_assoc, ← mul_assoc (C g.leadingCoeff), ← C_mul,
          mul_inv_cancel₀ (leadingCoeff_eq_zero.not.mpr hg_irr.ne_zero), C_one, one_mul, hq]⟩
    exact hno (-coeff g' 0)
      (by rwa [← eval_X_pow_p_sub_X_sub_C (p := p), ← rightDvd_X_sub_C_iff])

/-- **Amitsur's Dichotomy Theorem** (Amitsur 1954, Lemmas 4 & 6): over a division ring `D` of
prime characteristic `p`, `X ^ p - X - C a` in `D[X; id, δ]` is either irreducible or a product of
`p` pairwise commuting monic linear factors `X - C b_i`. -/
theorem isIrreducible_or_exists_commuting_linear_factors (δ : SigmaDerivation (AlgHom.id k D))
    (a : D) :
    IsIrreducible (X (σ := AlgHom.id k D) (δ := δ) ^ p - X - C a) ∨
      ∃ f : Fin p → D,
        (∀ i j, Commute (X (σ := AlgHom.id k D) (δ := δ) - C (f i)) (X - C (f j))) ∧
        (List.ofFn fun i ↦ X (σ := AlgHom.id k D) (δ := δ) - C (f i)).prod =
          X ^ p - X - C a := by
  have hp : Nat.Prime p := Fact.out
  by_cases h : IsIrreducible (X (σ := AlgHom.id k D) (δ := δ) ^ p - X - C a)
  · exact Or.inl h
  · right; rw [isIrreducible_X_pow_p_sub_X_sub_C_iff] at h; push Not at h; obtain ⟨b, hb⟩ := h
    let A := OreExtension (AlgHom.id k D) δ
    have : CharP A p := charP_oreExtension δ; let u : A := X - C b
    refine ⟨fun i ↦ b + (i : D), fun i j ↦ ?_, ?_⟩
    · have hC : ∀ m : ℕ, C (σ := AlgHom.id k D) (δ := δ) (m : D) = (m : A) :=
        fun m ↦ by rw [← CRingHom_eq_C, map_natCast]
      rw [map_add, map_add, ← sub_sub, ← sub_sub, hC, hC]
      exact ((Commute.refl _).sub_right (Nat.cast_commute _ _).symm).sub_left
        ((Nat.cast_commute _ _).sub_right (Nat.cast_commute _ _).symm)
    · let φ : Polynomial (ZMod p) →+* A :=
        Polynomial.eval₂RingHom' (ZMod.castHom dvd_rfl A) u fun c ↦ by
          rw [← ZMod.natCast_zmod_val c, map_natCast]; exact Nat.cast_commute c.val u
      have hpoly : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) =
          ((List.finRange p).map
            fun i : Fin p ↦ Polynomial.X - Polynomial.C (i : ZMod p)).prod := by
        have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p); rw [ZMod.card p] at hroots
        have hlt : (Polynomial.X : Polynomial (ZMod p)).degree < (p : WithBot ℕ) := by
          rw [Polynomial.degree_X]; exact_mod_cast hp.one_lt
        have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
          (Polynomial.monic_X_pow_sub hlt)
          (by rw [hroots, (Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.one_lt)).trans
            (Polynomial.natDegree_X_pow p)]; exact ZMod.card p)
        rw [hroots] at hprod
        have hnodup : ((List.finRange p).map fun i : Fin p ↦ (i : ZMod p)).Nodup :=
          (List.nodup_finRange p).map fun i j hij ↦ Fin.ext <| by
            simpa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using
              congrArg ZMod.val hij
        have htoFinset : ((List.finRange p).map fun i : Fin p ↦ (i : ZMod p)).toFinset =
            Finset.univ := Finset.ext fun c ↦ by
          simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
            Finset.mem_univ, iff_true]; exact ⟨⟨c.val, c.val_lt⟩, ZMod.natCast_zmod_val c⟩
        rw [← hprod, ← htoFinset, ← Finset.prod_eq_multiset_prod,
          List.prod_toFinset _ hnodup, List.map_map]; rfl
      have hφX : φ Polynomial.X = u := Polynomial.eval₂_X ..
      have hmap := congrArg φ hpoly
      rw [map_sub, map_pow, map_list_prod, List.map_map, hφX] at hmap
      have hprod_eq : (List.ofFn fun i : Fin p ↦
          X (σ := AlgHom.id k D) (δ := δ) - C (b + (i : D))).prod = u ^ p - u := by
        rw [hmap, List.ofFn_eq_map]; congr 1; refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply, map_sub, hφX, u, map_add, sub_add_eq_sub_sub,
          ← CRingHom_eq_C, map_natCast]
      rw [hprod_eq, show u = X - C b from rfl, X_sub_C_pow_prime δ b,
        show a = diffPowPoly δ p b - b from (eq_of_sub_eq_zero hb).symm, map_sub]; abel

end Amitsur

/-! ### 4. Nontrivial positive and negative witnesses -/

section AmitsurWitnesses

/-- Over `ZMod 2` with `δ = 0`, `X ^ 2 - X - C 1` is irreducible while `X ^ 2 - X - C 0` is
reducible. -/
theorem amitsur_witnesses_zmod2 :
    IsIrreducible (k := ℤ) (D := ZMod 2)
      (X (σ := AlgHom.id ℤ (ZMod 2)) (δ := (0 : SigmaDerivation (AlgHom.id ℤ (ZMod 2)))) ^ 2 -
        X - C 1) ∧
    ¬ IsIrreducible (k := ℤ) (D := ZMod 2)
      (X (σ := AlgHom.id ℤ (ZMod 2)) (δ := (0 : SigmaDerivation (AlgHom.id ℤ (ZMod 2)))) ^ 2 -
        X - C 0) := by
  let δ : SigmaDerivation (AlgHom.id ℤ (ZMod 2)) := 0
  have hdp : ∀ b : ZMod 2, diffPowPoly δ 2 b = b ^ 2 := fun b ↦ by
    rw [diffPowPoly_eq_pow_add_iterate (p := 2) δ b]; simp [δ]
  refine ⟨(isIrreducible_X_pow_p_sub_X_sub_C_iff (p := 2) δ 1).mpr fun b ↦ ?_,
    fun h ↦ (isIrreducible_X_pow_p_sub_X_sub_C_iff (p := 2) δ 0).mp h 0 ?_⟩
  · rw [hdp b, ← ZMod.natCast_zmod_val b]
    have hlt : b.val < 2 := b.val_lt
    have hcases : b.val = 0 ∨ b.val = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  · rw [hdp 0]; simp

end AmitsurWitnesses

end TauCeti.OreExtension
