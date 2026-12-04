module

public import PaperLib.Combinatorics.Enumerative.CyclicSieving
public import PaperLib.Combinatorics.Enumerative.PrincipalCompletePoly
public import Mathlib.Data.Sym.Basic

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiset Cyclic Sieving, Orbit-Sum Reduction, and Modular $q$-Binomial Coefficients

This module develops, under standard Lean axioms, the multiset cyclic sieving theory of
principal complete homogeneous polynomials $h_n(1, q, \dots, q^{N - 1})$ (Reiner–Stanton–White
2004, Theorem 1.1 and Corollary 1.3; divisor-reduction recurrence for orbit-sum coefficients):

* **Free and nearly-free cyclic shift actions**: `CyclicSieving.zmodSymMulAction` and
  `CyclicSieving.zmodSymOptionMulAction` exhibit the cyclic sieving phenomenon with
  `hsymmPrincipalPoly (k * m) n` and `hsymmPrincipalPoly (k * m + 1) n`, respectively
  (`CyclicSieving.exhibitsCSP_sym_zmod_hsymmPrincipalPoly`,
  `CyclicSieving.exhibitsCSP_sym_option_zmod_hsymmPrincipalPoly`).
* **Orbit-sum nonnegativity and divisor reduction**:
  `CyclicSieving.orbitCoeff_hsymmPrincipalPoly_nonneg`,
  `CyclicSieving.orbitCoeff_hsymmPrincipalPoly_add_one_nonneg`, and
  `CyclicSieving.orbitCoeff_hsymmPrincipalPoly_dvd`.
* **Modular $q$-binomial coefficients (Corollary 1.3)**:
  `CyclicSieving.remCoeff_hsymmPrincipalPoly_nonneg`, `CyclicSieving.qBinomModCoeff`,
  `CyclicSieving.qBinomModCoeff_def`, `CyclicSieving.qBinomModCoeff_one_left`, and
  `CyclicSieving.qBinomModCoeff_eq_sum_divisors`.
* **Non-vacuity and sharpness**: `CyclicSieving.multisetCyclicSieving_witness`.
-/

public section

namespace CyclicSieving

open Polynomial Finset
open scoped ArithmeticFunction.Moebius

/-! ### Cyclic Shift Actions and Fixed-Point Bijections -/

section CyclicShiftFixed

private lemma addOrderOf_zmod {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    addOrderOf a = m / Nat.gcd m a.val := by
  let _ : NeZero m := ⟨hm.ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact ZMod.addOrderOf_coe _ hm.ne'

private noncomputable def zmodEquivFinGcdProd {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    Fin (Nat.gcd m a.val) × Fin (m / Nat.gcd m a.val) ≃ ZMod m :=
  let _ : NeZero m := ⟨hm.ne'⟩
  let d := Nat.gcd m a.val; let r := m / d
  let hd_dvd : d ∣ m := Nat.gcd_dvd_left m a.val
  let φ : Fin d × Fin r → ZMod m := fun p ↦ (p.1 : ZMod m) + (p.2 : ℕ) • a
  have hφ_inj : Function.Injective φ := by
    rintro ⟨q₁, j₁⟩ ⟨q₂, j₂⟩ hEq
    have hcast := congrArg (ZMod.castHom hd_dvd (ZMod d)) hEq
    have ha_mod : ZMod.castHom hd_dvd (ZMod d) a = 0 := by
      rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.gcd_dvd_right m a.val
    simp only [φ, map_add, map_nsmul, ha_mod, smul_zero, add_zero, map_natCast] at hcast
    have hq_eq : q₁ = q₂ := by
      have _ : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd_dvd hm).ne'⟩
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt q₁.isLt, ZMod.val_natCast_of_lt q₂.isLt] at hval
      exact Fin.ext hval
    subst hq_eq
    have hj_smul : (j₁ : ℕ) • a = (j₂ : ℕ) • a := add_left_cancel hEq
    have hzero : ∀ u v : ℕ, u ≤ v → v < r → u • a = v • a → u = v := fun u v huv hvr heq ↦ by
      have hsub : (v - u) • a = 0 := by
        rw [← Nat.add_sub_cancel' huv, add_nsmul] at heq
        exact add_left_cancel (a := u • a) (heq.symm.trans (add_zero _).symm)
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hsub
      rw [addOrderOf_zmod hm a] at hdvd
      have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega : v - u < r); omega
    rcases le_total (j₁ : ℕ) (j₂ : ℕ) with hle | hle
    · exact Prod.ext rfl (Fin.ext (hzero _ _ hle j₂.isLt hj_smul))
    · exact Prod.ext rfl (Fin.ext (hzero _ _ hle j₁.isLt hj_smul.symm).symm)
  Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      Nat.mul_div_cancel' hd_dvd]⟩)

private lemma zmodEquivFinGcdProd_apply {m : ℕ} (hm : 0 < m) (a : ZMod m)
    (p : Fin (Nat.gcd m a.val) × Fin (m / Nat.gcd m a.val)) :
    zmodEquivFinGcdProd hm a p = (p.1 : ZMod m) + (p.2 : ℕ) • a := rfl

private noncomputable def fixedBySymMapEquiv {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (f : Equiv.Perm α) :
    { s : Sym α n // Sym.map f s = s } ≃ { P : α → ℕ // (∑ x, P x = n) ∧ ∀ x, P (f x) = P x } where
  toFun := fun ⟨s, hs⟩ ↦
    ⟨(Sym.equivNatSumOfFintype α n s).1, (Sym.equivNatSumOfFintype α n s).2, fun x ↦ by
      have hcnt : ∀ y, (Sym.equivNatSumOfFintype α n s).1 y = Multiset.count y (s : Multiset α) :=
        fun y ↦ Sym.coe_equivNatSumOfFintype_apply_apply α n s y
      rw [hcnt (f x), hcnt x]; conv_lhs => rw [← hs]
      rw [Sym.coe_map]; exact Multiset.count_map_eq_count' f _ f.injective x⟩
  invFun := fun ⟨P, hsum, hinv⟩ ↦
    ⟨(Sym.equivNatSumOfFintype α n).symm ⟨P, hsum⟩, by
      ext y; rw [Sym.coe_map]
      have hs_cnt : ∀ z : α, Multiset.count z
          (((Sym.equivNatSumOfFintype α n).symm ⟨P, hsum⟩ : Sym α n) : Multiset α) = P z :=
        fun z ↦ (Sym.coe_equivNatSumOfFintype_apply_apply α n _ z).symm.trans
          (by rw [Equiv.apply_symm_apply])
      obtain ⟨x, rfl⟩ := f.surjective y
      rw [Multiset.count_map_eq_count' f _ f.injective x, hs_cnt, hs_cnt, hinv x]⟩
  left_inv := fun ⟨s, _⟩ ↦ by ext1; exact (Sym.equivNatSumOfFintype α n).symm_apply_apply s
  right_inv := fun ⟨P, hsum, _⟩ ↦ by
    ext x; exact congrArg (fun q : { Q : α → ℕ // ∑ y, Q y = n } ↦ q.1 x)
      ((Sym.equivNatSumOfFintype α n).apply_symm_apply ⟨P, hsum⟩)

private noncomputable def shiftInvariantEquiv (k : ℕ) {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    { P : Fin k × ZMod m → ℕ // ∀ p, P (p.1, a + p.2) = P p } ≃
      (Fin k × Fin (Nat.gcd m a.val) → ℕ) :=
  let _ : NeZero m := ⟨hm.ne'⟩
  let d := Nat.gcd m a.val; let r := m / d
  have hd_dvd : d ∣ m := Nat.gcd_dvd_left m a.val
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hm)
  let ψ : (Fin k × Fin d) × Fin r ≃ Fin k × ZMod m :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongrRight fun _ ↦ zmodEquivFinGcdProd hm a)
  let step : (Fin k × Fin d) × Fin r → (Fin k × Fin d) × Fin r :=
    fun p ↦ (p.1, ⟨((p.2 : ℕ) + 1) % r, Nat.mod_lt _ hr_pos⟩)
  have hψ_conj : ∀ p : (Fin k × Fin d) × Fin r, ψ (step p) = ((ψ p).1, a + (ψ p).2) := by
    rintro ⟨⟨i, q⟩, j⟩; refine Prod.ext rfl ?_
    change (q : ZMod m) + (((j : ℕ) + 1) % r) • a = a + ((q : ZMod m) + (j : ℕ) • a)
    rw [add_comm a _, add_assoc]; congr 1
    rcases Nat.lt_or_ge ((j : ℕ) + 1) r with hlt | _
    · rw [Nat.mod_eq_of_lt hlt, succ_nsmul]
    · have hj1 : (j : ℕ) + 1 = r := by have := j.isLt; omega
      rw [hj1, Nat.mod_self, zero_nsmul, ← succ_nsmul, hj1]
      change 0 = (m / Nat.gcd m a.val) • a
      rw [← addOrderOf_zmod hm a]; exact (addOrderOf_nsmul_eq_zero a).symm
  { toFun := fun ⟨P, _⟩ u ↦ P (ψ (u, ⟨0, hr_pos⟩))
    invFun := fun Q ↦ ⟨fun p ↦ Q (ψ.symm p).1, fun p ↦ by
      have hstep : (p.1, a + p.2) = ψ (step (ψ.symm p)) := by rw [hψ_conj, ψ.apply_symm_apply]
      rw [hstep]; dsimp only; rw [ψ.symm_apply_apply]⟩
    left_inv := fun ⟨P, hP⟩ ↦ by
      ext p
      have hiter : ∀ (u : Fin k × Fin d) (t : ℕ) (ht : t < r),
          P (ψ (u, ⟨0, hr_pos⟩)) = P (ψ (u, ⟨t, ht⟩)) := fun u t ht ↦ by
        induction t with
        | zero => rfl
        | succ t ih =>
          have hst := (hP (ψ (u, ⟨t, by omega⟩))).symm
          rw [← hψ_conj (u, ⟨t, by omega⟩)] at hst
          have hfin : (⟨(t + 1) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = ⟨t + 1, ht⟩ :=
            Fin.ext (Nat.mod_eq_of_lt ht)
          change P (ψ (u, ⟨t, by omega⟩)) = P (ψ (u, ⟨(t + 1) % r, Nat.mod_lt _ hr_pos⟩)) at hst
          rw [hfin] at hst; exact (ih (by omega)).trans hst
      have h0 := hiter (ψ.symm p).1 (ψ.symm p).2.1 (ψ.symm p).2.isLt
      rwa [show ((ψ.symm p).1, (⟨(ψ.symm p).2.1, (ψ.symm p).2.isLt⟩ : Fin r)) = ψ.symm p from
        Prod.ext rfl (Fin.ext rfl), ψ.apply_symm_apply] at h0
    right_inv := fun Q ↦ funext fun u ↦ by dsimp only; rw [ψ.symm_apply_apply] }

private lemma sum_shiftInvariantEquiv_symm (k : ℕ) {m : ℕ} [NeZero m] (a : ZMod m)
    (Q : Fin k × Fin (Nat.gcd m a.val) → ℕ) :
    ∑ p : Fin k × ZMod m,
        ((shiftInvariantEquiv k (Nat.pos_of_ne_zero (NeZero.ne m)) a).symm Q).1 p =
      (m / Nat.gcd m a.val) * ∑ u : Fin k × Fin (Nat.gcd m a.val), Q u := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let ψ : (Fin k × Fin (Nat.gcd m a.val)) × Fin (m / Nat.gcd m a.val) ≃ Fin k × ZMod m :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongrRight fun _ ↦ zmodEquivFinGcdProd hm a)
  have hval : ∀ p, ((shiftInvariantEquiv k hm a).symm Q).1 p = Q (ψ.symm p).1 := fun _ ↦ rfl
  simp_rw [hval]
  rw [Fintype.sum_equiv ψ.symm _ (fun x ↦ Q x.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]

/-- Free cyclic shift action of `Multiplicative (ZMod m)` on `n`-multisets of `Fin k × ZMod m`:
`g • s` translates the second coordinate of each element in `s` by `Multiplicative.toAdd g`. -/
@[instance_reducible]
def zmodSymMulAction (k m n : ℕ) :
    MulAction (Multiplicative (ZMod m)) (Sym (Fin k × ZMod m) n) where
  smul g s := Sym.map (fun p : Fin k × ZMod m ↦ (p.1, Multiplicative.toAdd g + p.2)) s
  one_smul s := by change Sym.map (fun p ↦ (p.1, (0 : ZMod m) + p.2)) s = s; simp
  mul_smul g₁ g₂ s := by
    change Sym.map _ s = Sym.map _ (Sym.map _ s)
    simp only [Sym.map_map, Function.comp_def, toAdd_mul, add_assoc]

/-- Nearly-free cyclic shift action of `Multiplicative (ZMod m)` on `n`-multisets of
`Option (Fin k × ZMod m)`: `g • s` translates `some (i, z)` to
`some (i, Multiplicative.toAdd g + z)` and fixes `none`. -/
@[instance_reducible]
def zmodSymOptionMulAction (k m n : ℕ) :
    MulAction (Multiplicative (ZMod m)) (Sym (Option (Fin k × ZMod m)) n) where
  smul g s :=
    Sym.map (Option.map fun p : Fin k × ZMod m ↦ (p.1, Multiplicative.toAdd g + p.2)) s
  one_smul s := by change Sym.map (Option.map fun p ↦ (p.1, (0 : ZMod m) + p.2)) s = s; simp
  mul_smul g₁ g₂ s := by
    change Sym.map _ s = Sym.map _ (Sym.map _ s)
    simp only [Sym.map_map, Function.comp_def, Option.map_map, toAdd_mul, add_assoc]

end CyclicShiftFixed

/-! ### Reiner–Stanton–White Theorem 1.1 (Free and Nearly-Free Cases) -/

section RSWTheorem

private lemma orderOf_multiplicative_zmod {m : ℕ} (hm : 0 < m) (c : Multiplicative (ZMod m)) :
    orderOf c = m / Nat.gcd m (Multiplicative.toAdd c).val :=
  addOrderOf_zmod hm (Multiplicative.toAdd c)

private lemma orderOf_dvd_zmod {m : ℕ} (hm : 0 < m) (c : Multiplicative (ZMod m)) :
    orderOf c ∣ m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hcard : Fintype.card (Multiplicative (ZMod m)) = m := by
    rw [Fintype.card_of_bijective Multiplicative.toAdd.bijective, ZMod.card]
  exact orderOf_dvd_of_pow_eq_one (by simpa [hcard] using pow_card_eq_one (x := c))

private lemma isPrimitiveRoot_pow_gcd {m : ℕ} (hm : 0 < m) {ω : ℂ} (hω : IsPrimitiveRoot ω m)
    (j : ℕ) : IsPrimitiveRoot (ω ^ j) (m / Nat.gcd m j) := by
  set g := Nat.gcd m j; have hg_dvd : g ∣ m := Nat.gcd_dvd_left m j
  have hcop : Nat.Coprime (j / g) (m / g) := by
    simpa [Nat.gcd_comm j m] using Nat.coprime_div_gcd_div_gcd (m := j) (n := m)
      (Nat.gcd_comm j m ▸ Nat.pos_of_dvd_of_pos hg_dvd hm)
  conv_lhs => rw [(Nat.mul_div_cancel' (Nat.gcd_dvd_right m j)).symm, pow_mul]
  exact (hω.pow hm (Nat.mul_div_cancel' hg_dvd).symm).pow_of_coprime (j / g) hcop

private noncomputable def shiftPerm (k : ℕ) {m : ℕ} (a : ZMod m) :
    Equiv.Perm (Fin k × ZMod m) where
  toFun p := (p.1, a + p.2)
  invFun p := (p.1, p.2 - a)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by change a + (_ - a) = _; ring)

private lemma mul_div_cancel_gcd {k m : ℕ} (hm : 0 < m) (a : ZMod m) :
    k * m / (m / Nat.gcd m a.val) = k * Nat.gcd m a.val := by
  set d := Nat.gcd m a.val; have hd_dvd : d ∣ m := Nat.gcd_dvd_left m a.val
  have hr_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hm)
  rw [show k * m = (k * d) * (m / d) by rw [mul_assoc, Nat.mul_div_cancel' hd_dvd]]
  exact Nat.mul_div_cancel _ hr_pos

private lemma card_fixedBy_zmodSymMulAction {k m n : ℕ} (hm : 0 < m)
    (c : Multiplicative (ZMod m)) :
    Nat.card (@MulAction.fixedBy (Multiplicative (ZMod m)) (Sym (Fin k × ZMod m) n) _
      (zmodSymMulAction k m n) c) =
      if orderOf c ∣ n then Nat.choose (n / orderOf c + k * m / orderOf c - 1) (n / orderOf c)
      else 0 := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let a := Multiplicative.toAdd c; let d := Nat.gcd m a.val; let r := m / d
  have hd_dvd : d ∣ m := Nat.gcd_dvd_left m a.val
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hm)
  rw [orderOf_multiplicative_zmod hm c]
  have hfix : (@MulAction.fixedBy (Multiplicative (ZMod m)) (Sym (Fin k × ZMod m) n) _
      (zmodSymMulAction k m n) c) ≃ { Q : Fin k × Fin d → ℕ // r * ∑ u, Q u = n } :=
    (fixedBySymMapEquiv n (shiftPerm k a)).trans
      { toFun := fun ⟨P, hsum, hinv⟩ ↦ ⟨shiftInvariantEquiv k hm a ⟨P, hinv⟩, by
          have h := sum_shiftInvariantEquiv_symm k a (shiftInvariantEquiv k hm a ⟨P, hinv⟩)
          rw [Equiv.symm_apply_apply] at h; exact h.symm.trans hsum⟩
        invFun := fun ⟨Q, hQ⟩ ↦ ⟨((shiftInvariantEquiv k hm a).symm Q).1,
          (sum_shiftInvariantEquiv_symm k a Q).trans hQ, ((shiftInvariantEquiv k hm a).symm Q).2⟩
        left_inv := fun ⟨P, _, hinv⟩ ↦ by
          ext x; exact congrArg
            (fun q : { Q : Fin k × ZMod m → ℕ // ∀ p, Q (p.1, a + p.2) = Q p } ↦ q.1 x)
            ((shiftInvariantEquiv k hm a).symm_apply_apply ⟨P, hinv⟩)
        right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext ((shiftInvariantEquiv k hm a).apply_symm_apply Q) }
  rw [Nat.card_congr hfix]
  by_cases hrn : r ∣ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrn h]
    have hbijQ : { Q : Fin k × Fin d → ℕ // r * ∑ u, Q u = n } ≃
        { Q : Fin k × Fin d → ℕ // ∑ u, Q u = n / r } := Equiv.subtypeEquivRight fun Q ↦
      ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hr_pos (h.trans (Nat.mul_div_cancel' hrn).symm),
       fun h ↦ by rw [h, Nat.mul_div_cancel' hrn]⟩
    rw [Nat.card_congr (hbijQ.trans (Sym.equivNatSumOfFintype (Fin k × Fin d) (n / r)).symm),
      Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_div_cancel_gcd hm a, add_comm (k * d) (n / r)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrn]
    have _ : IsEmpty { Q : Fin k × Fin d → ℕ // r * ∑ u, Q u = n } :=
      ⟨fun ⟨Q, hQ⟩ ↦ hrn ⟨∑ u, Q u, hQ.symm⟩⟩
    exact Nat.card_of_isEmpty

/-- **Reiner–Stanton–White free-action multiset CSP** (RSW04, Theorem 1.1):
for $k, m > 0$ and any $n \in \mathbb{N}$, the triple
`(Sym (Fin k × ZMod m) n, Multiplicative (ZMod m), hsymmPrincipalPoly (k * m) n)`
exhibits the cyclic sieving phenomenon under `zmodSymMulAction k m n`. -/
theorem exhibitsCSP_sym_zmod_hsymmPrincipalPoly {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    @ExhibitsCSP (Sym (Fin k × ZMod m) n) (Multiplicative (ZMod m)) _ (zmodSymMulAction k m n)
      (hsymmPrincipalPoly (k * m) n) := by
  let _ : NeZero m := ⟨hm.ne'⟩; let _ := zmodSymMulAction k m n; rw [exhibitsCSP_iff]; intro c
  have hζ := Complex.isPrimitiveRoot_exp (orderOf c) (orderOf_pos c).ne'
  rw [eval_hsymmPrincipalPoly_primitiveRoot (Nat.mul_pos hk hm) (orderOf_pos c)
    (dvd_mul_of_dvd_right (orderOf_dvd_zmod hm c) k) hζ n, card_fixedBy_zmodSymMulAction hm c]
  split_ifs <;> simp

private lemma card_fixedBy_zmodSymOptionMulAction (k : ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ)
    (c : Multiplicative (ZMod m)) :
    Nat.card (@MulAction.fixedBy (Multiplicative (ZMod m)) (Sym (Option (Fin k × ZMod m)) n) _
      (zmodSymOptionMulAction k m n) c) =
      Nat.choose (n / orderOf c + (k * m) / orderOf c) (n / orderOf c) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let a := Multiplicative.toAdd c; let d := Nat.gcd m a.val; let r := m / d
  have hd_dvd : d ∣ m := Nat.gcd_dvd_left m a.val
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hm)
  rw [orderOf_multiplicative_zmod hm c]
  have hfix : (@MulAction.fixedBy (Multiplicative (ZMod m)) (Sym (Option (Fin k × ZMod m)) n) _
      (zmodSymOptionMulAction k m n) c) ≃
        { R : Option (Fin k × Fin d) → ℕ // ∑ x, R x = n / r } :=
    (fixedBySymMapEquiv n (Equiv.optionCongr (shiftPerm k a))).trans
      { toFun := fun ⟨P, hsum, hinv⟩ ↦
          let Q := shiftInvariantEquiv k hm a ⟨fun p ↦ P (some p), fun p ↦ hinv (some p)⟩
          have hQ : r * ∑ u, Q u = ∑ p, P (some p) := by
            have h := (sum_shiftInvariantEquiv_symm k a Q).symm
            dsimp only [Q] at h ⊢; rw [Equiv.symm_apply_apply] at h; exact h
          have hle : ∑ u, Q u ≤ n / r := (Nat.le_div_iff_mul_le hr_pos).mpr (by
            rw [mul_comm, hQ]; rw [Fintype.sum_option] at hsum
            exact (Nat.le_add_left _ _).trans_eq hsum)
          ⟨fun x ↦ Option.elim x (n / r - ∑ u, Q u) Q, by
            rw [Fintype.sum_option]; exact Nat.sub_add_cancel hle⟩
        invFun := fun ⟨R, hR⟩ ↦
          let P' := (shiftInvariantEquiv k hm a).symm (fun u ↦ R (some u))
          have hle : ∑ u, R (some u) ≤ n / r := by
            rw [Fintype.sum_option] at hR; exact (Nat.le_add_left _ _).trans_eq hR
          have hmul : r * ∑ u, R (some u) ≤ n :=
            (Nat.mul_le_mul_left r hle).trans (Nat.mul_div_le n r)
          ⟨fun x ↦ Option.elim x (n - r * ∑ u, R (some u)) P'.1, by
            rw [Fintype.sum_option]; dsimp only [Option.elim_none, Option.elim_some]
            rw [sum_shiftInvariantEquiv_symm k a]; exact Nat.sub_add_cancel hmul,
            fun x ↦ by cases x with | none => rfl | some p => exact P'.2 p⟩
        left_inv := fun ⟨P, hsum, hinv⟩ ↦ by
          ext x; cases x with
          | none =>
            dsimp only [Option.elim_none, Option.elim_some]
            have h := (sum_shiftInvariantEquiv_symm k a
              (shiftInvariantEquiv k hm a ⟨fun p ↦ P (some p), fun p ↦ hinv (some p)⟩)).symm
            rw [Equiv.symm_apply_apply] at h; change r * _ = _ at h
            rw [Fintype.sum_option] at hsum; rw [h, ← hsum, Nat.add_sub_cancel_right]
          | some p =>
            exact congrArg
              (fun f : { f : Fin k × ZMod m → ℕ // ∀ q, f (q.1, a + q.2) = f q } ↦ f.1 p)
              ((shiftInvariantEquiv k hm a).symm_apply_apply
                ⟨fun q ↦ P (some q), fun q ↦ hinv (some q)⟩)
        right_inv := fun ⟨R, hR⟩ ↦ by
          ext x
          have h : ∀ v, (shiftInvariantEquiv k hm a)
              ((shiftInvariantEquiv k hm a).symm (fun u ↦ R (some u))) v = R (some v) :=
            congrFun (Equiv.apply_symm_apply _ _)
          cases x with
          | none =>
            dsimp only [Option.elim_none, Option.elim_some]
            simp_rw [h]; rw [Fintype.sum_option] at hR; rw [← hR, Nat.add_sub_cancel_right]
          | some u => exact h u }
  rw [Nat.card_congr (hfix.trans (Sym.equivNatSumOfFintype (Option (Fin k × Fin d))
    (n / r)).symm), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_div_cancel_gcd hm a]
  dsimp only [r, d, a]; rw [add_right_comm, Nat.add_sub_cancel, add_comm]

/-- **Reiner–Stanton–White nearly-free multiset CSP** (RSW04, Theorem 1.1):
for $m > 0$, $k, n \in \mathbb{N}$, the triple
`(Sym (Option (Fin k × ZMod m)) n, Multiplicative (ZMod m), hsymmPrincipalPoly (k * m + 1) n)`
exhibits the cyclic sieving phenomenon under `zmodSymOptionMulAction k m n`. -/
theorem exhibitsCSP_sym_option_zmod_hsymmPrincipalPoly {m : ℕ} (k : ℕ) (hm : 0 < m) (n : ℕ) :
    @ExhibitsCSP (Sym (Option (Fin k × ZMod m)) n) (Multiplicative (ZMod m)) _
      (zmodSymOptionMulAction k m n) (hsymmPrincipalPoly (k * m + 1) n) := by
  let _ : NeZero m := ⟨hm.ne'⟩; let _ := zmodSymOptionMulAction k m n
  rw [exhibitsCSP_iff]; intro c
  have hord_dvd : orderOf c ∣ (k * m + 1) - 1 := by
    rw [Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (orderOf_dvd_zmod hm c) k
  have hζ := Complex.isPrimitiveRoot_exp (orderOf c) (orderOf_pos c).ne'
  rw [eval_hsymmPrincipalPoly_primitiveRoot_add_one (Nat.succ_pos _) (orderOf_pos c) hord_dvd hζ n,
    card_fixedBy_zmodSymOptionMulAction k hm n c]
  simp

end RSWTheorem

/-! ### Orbit-Sum Nonnegativity and Divisor Reduction -/

section OrbitSumAndReduction

private lemma aeval_map_natCast_int (p : ℕ[X]) (z : ℂ) :
    Polynomial.aeval z (p.map (Nat.castRingHom ℤ)) = Polynomial.aeval z p := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]; congr 1

private lemma aeval_hsymmPrincipalPoly_primitiveRoot_pow {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {ω : ℂ} (hω : IsPrimitiveRoot ω m) (n j : ℕ) :
    Polynomial.aeval (ω ^ j) (hsymmPrincipalPoly (k * m) n) =
      ((if (m / Nat.gcd m j) ∣ n then
        Nat.choose (n / (m / Nat.gcd m j) + k * m / (m / Nat.gcd m j) - 1)
          (n / (m / Nat.gcd m j)) else 0 : ℕ) : ℂ) := by
  have hg_dvd : Nat.gcd m j ∣ m := Nat.gcd_dvd_left m j
  have hr_pos : 0 < m / Nat.gcd m j :=
    Nat.div_pos (Nat.le_of_dvd hm hg_dvd) (Nat.pos_of_dvd_of_pos hg_dvd hm)
  rw [eval_hsymmPrincipalPoly_primitiveRoot (Nat.mul_pos hk hm) hr_pos
    (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hg_dvd) k) (isPrimitiveRoot_pow_gcd hm hω j) n]
  split_ifs <;> simp

private lemma aeval_hsymmPrincipalPoly_add_one_primitiveRoot_pow (k : ℕ) {m : ℕ} (hm : 0 < m)
    {ω : ℂ} (hω : IsPrimitiveRoot ω m) (n j : ℕ) :
    Polynomial.aeval (ω ^ j) (hsymmPrincipalPoly (k * m + 1) n) =
      (Nat.choose (n / (m / Nat.gcd m j) + (k * m) / (m / Nat.gcd m j))
        (n / (m / Nat.gcd m j)) : ℂ) := by
  have hg_dvd : Nat.gcd m j ∣ m := Nat.gcd_dvd_left m j
  have hr_pos : 0 < m / Nat.gcd m j :=
    Nat.div_pos (Nat.le_of_dvd hm hg_dvd) (Nat.pos_of_dvd_of_pos hg_dvd hm)
  have hr_dvd_km : (m / Nat.gcd m j) ∣ (k * m + 1) - 1 := by
    rw [Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hg_dvd) k
  rw [eval_hsymmPrincipalPoly_primitiveRoot_add_one (Nat.succ_pos _) hr_pos hr_dvd_km
    (isPrimitiveRoot_pow_gcd hm hω j) n]
  simp

private lemma orbitSum_dvd_of_aeval_nat {m : ℕ} (hm : 0 < m) {ω : ℂ} (hω : IsPrimitiveRoot ω m)
    {f : ℕ[X]} {N : ℕ → ℕ}
    (hN : ∀ j ∈ Finset.Icc 1 m, Polynomial.aeval (ω ^ j) f = (N j : ℂ)) :
    (Polynomial.X ^ m - 1 : ℤ[X]) ∣
      (f.map (Nat.castRingHom ℤ) -
        ∑ d ∈ m.divisors, Polynomial.C (orbitCoeff m d (f.map (Nat.castRingHom ℤ))) *
          orbitSumPoly m d) := by
  refine exists_orbitSum_expansion_of_aeval_int hm hω fun j hj ↦ ⟨(N j : ℤ), ?_⟩
  rw [aeval_map_natCast_int, hN j (Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hj, Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hj)⟩)]; simp

private lemma orbitCoeff_nonneg_of_exhibitsCSP {m d : ℕ} (hm : 0 < m) (hd : d ∣ m)
    {f : ℕ[X]} {N : ℕ → ℕ} (hN : ∀ j ∈ Finset.Icc 1 m,
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j) f = (N j : ℂ))
    {X : Type*} [Fintype X] (hcard : Fintype.card X = f.eval 1)
    (inst : MulAction (Multiplicative (ZMod m)) X)
    (hCSP : @ExhibitsCSP X (Multiplicative (ZMod m)) _ inst f) :
    0 ≤ orbitCoeff m d (f.map (Nat.castRingHom ℤ)) := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hmob := (exists_mulAction_zmod_exhibitsCSP_iff hm hω hN
    (by rw [Nat.card_eq_fintype_card, hcard])).mp ⟨inst, hCSP⟩ d
    (Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩)
  have hC_eq := moebius_sum_aeval_eq_mul_orbitCoeff hm hd (orbitSum_dvd_of_aeval_nat hm hω hN) hω
  have hterm :
      ∑ j ∈ d.divisors, ((μ (d / j) : ℤ) : ℂ) *
          Polynomial.aeval (ω ^ j) (f.map (Nat.castRingHom ℤ)) =
        (((∑ j ∈ d.divisors, (μ (d / j) : ℤ) * (N j : ℤ)) : ℤ) : ℂ) := by
    rw [Int.cast_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [aeval_map_natCast_int, hN j (Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hj, Nat.le_of_dvd hm ((Nat.dvd_of_mem_divisors hj).trans hd)⟩)]
    push_cast; rfl
  rw [hterm] at hC_eq
  have hZ : ∑ j ∈ d.divisors, (μ (d / j) : ℤ) * (N j : ℤ) =
      (d : ℤ) * orbitCoeff m d (f.map (Nat.castRingHom ℤ)) := by exact_mod_cast hC_eq
  rw [hZ] at hmob
  have hd_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hm)
  nlinarith

/-- Nonnegativity of every orbit-sum coefficient of $h_n(1, q, \dots, q^{k m - 1})$
modulo $q^m - 1$ for $k, m > 0$ and $d \mid m$. -/
theorem orbitCoeff_hsymmPrincipalPoly_nonneg {k m d : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hd : d ∣ m) (n : ℕ) :
    0 ≤ orbitCoeff m d ((hsymmPrincipalPoly (k * m) n).map (Nat.castRingHom ℤ)) := by
  let _ : NeZero m := ⟨hm.ne'⟩; have hω := Complex.isPrimitiveRoot_exp m hm.ne'
  have hcard : Fintype.card (Sym (Fin k × ZMod m) n) = (hsymmPrincipalPoly (k * m) n).eval 1 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      eval_hsymmPrincipalPoly_one (Or.inl (Nat.mul_pos hk hm))]; congr 1; omega
  exact orbitCoeff_nonneg_of_exhibitsCSP hm hd
    (fun j _ ↦ aeval_hsymmPrincipalPoly_primitiveRoot_pow hk hm hω n j) hcard
    (zmodSymMulAction k m n) (exhibitsCSP_sym_zmod_hsymmPrincipalPoly hk hm n)

/-- Nonnegativity of every orbit-sum coefficient of $h_n(1, q, \dots, q^{k m})$
modulo $q^m - 1$ for $k \in \mathbb{N}$, $m > 0$, and $d \mid m$. -/
theorem orbitCoeff_hsymmPrincipalPoly_add_one_nonneg {m d : ℕ} (k : ℕ) (hm : 0 < m)
    (hd : d ∣ m) (n : ℕ) :
    0 ≤ orbitCoeff m d ((hsymmPrincipalPoly (k * m + 1) n).map (Nat.castRingHom ℤ)) := by
  let _ : NeZero m := ⟨hm.ne'⟩; have hω := Complex.isPrimitiveRoot_exp m hm.ne'
  have hcard : Fintype.card (Sym (Option (Fin k × ZMod m)) n) =
      (hsymmPrincipalPoly (k * m + 1) n).eval 1 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      eval_hsymmPrincipalPoly_one (Or.inl (Nat.succ_pos _))]; congr 1; omega
  exact orbitCoeff_nonneg_of_exhibitsCSP hm hd
    (fun j _ ↦ aeval_hsymmPrincipalPoly_add_one_primitiveRoot_pow k hm hω n j) hcard
    (zmodSymOptionMulAction k m n) (exhibitsCSP_sym_option_zmod_hsymmPrincipalPoly k hm n)

private lemma orbitSum_dvd_hsymmPrincipalPoly {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    (Polynomial.X ^ m - 1 : ℤ[X]) ∣
      ((hsymmPrincipalPoly (k * m) n).map (Nat.castRingHom ℤ) -
        ∑ b ∈ m.divisors, Polynomial.C (orbitCoeff m b
          ((hsymmPrincipalPoly (k * m) n).map (Nat.castRingHom ℤ))) * orbitSumPoly m b) :=
  orbitSum_dvd_of_aeval_nat hm (Complex.isPrimitiveRoot_exp m hm.ne')
    fun j _ ↦ aeval_hsymmPrincipalPoly_primitiveRoot_pow hk hm
      (Complex.isPrimitiveRoot_exp m hm.ne') n j

private lemma aeval_hsymmPrincipalPoly_div {k m d e : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hd : d ∣ m) (hed : e ∣ d) {ω : ℂ} (hω : IsPrimitiveRoot ω m) (n : ℕ) :
    Polynomial.aeval (ω ^ e) ((hsymmPrincipalPoly (k * m) n).map (Nat.castRingHom ℤ)) =
      if (m / e) ∣ n then ((Nat.choose (n / (m / e) + k * e - 1) (n / (m / e)) : ℕ) : ℂ)
      else 0 := by
  have hem : e ∣ m := hed.trans hd
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hem hm
  have hr_pos : 0 < m / e := Nat.div_pos (Nat.le_of_dvd hm hem) he_pos
  have hkm_div : k * m / (m / e) = k * e := by
    obtain ⟨w, hw⟩ := hem; have hw_pos : 0 < w := by subst hw; exact Nat.pos_of_mul_pos_left hm
    rw [hw, Nat.mul_div_cancel_left w he_pos, show k * (e * w) = (k * e) * w by ring,
      Nat.mul_div_cancel _ hw_pos]
  rw [aeval_map_natCast_int, eval_hsymmPrincipalPoly_primitiveRoot (Nat.mul_pos hk hm) hr_pos
    (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hem) k) (hω.pow hm (Nat.mul_div_cancel' hem).symm)
    n, hkm_div]

/-- **Divisor-reduction recurrence for orbit-sum coefficients**: for positive integers
`k, m`, `n : ℕ`, and any divisor `d ∣ m`,
$$
\mathrm{orbitCoeff}\ m\ d\ \bigl(h_n(1, q, \dots, q^{k m - 1})\bigr) =
\begin{cases}
  \mathrm{orbitCoeff}\ d\ d\ \bigl(h_{n d / m}(1, q, \dots, q^{k d - 1})\bigr)
    & \text{if } (m / d) \mid n, \\
  0 & \text{otherwise.}
\end{cases}
$$ -/
theorem orbitCoeff_hsymmPrincipalPoly_dvd {k m d : ℕ} (hk : 0 < k) (hm : 0 < m) (hd : d ∣ m)
    (n : ℕ) :
    orbitCoeff m d ((hsymmPrincipalPoly (k * m) n).map (Nat.castRingHom ℤ)) =
      if (m / d) ∣ n then
        orbitCoeff d d ((hsymmPrincipalPoly (k * d) (n * d / m)).map (Nat.castRingHom ℤ))
      else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  let ωm := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hωm : IsPrimitiveRoot ωm m := Complex.isPrimitiveRoot_exp m hm.ne'
  let ωd := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hωd : IsPrimitiveRoot ωd d := Complex.isPrimitiveRoot_exp d hd_pos.ne'
  have hmob_m := moebius_sum_aeval_eq_mul_orbitCoeff hm hd
    (orbitSum_dvd_hsymmPrincipalPoly hk hm n) hωm
  have hdiv_me : ∀ {e}, e ∣ d → m / e = (d / e) * (m / d) := fun {e} hed ↦ by
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed hd_pos
    obtain ⟨u, hu⟩ := hd; obtain ⟨v, hv⟩ := hed
    rw [show d / e = v by rw [hv, Nat.mul_div_cancel_left v he_pos],
      show m / d = u by rw [hu, Nat.mul_div_cancel_left u hd_pos]]
    conv_lhs => rw [hu, hv, mul_assoc]
    exact Nat.mul_div_cancel_left (v * u) he_pos
  by_cases hmd_dvd : (m / d) ∣ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmd_dvd h]
    have hmob_d := moebius_sum_aeval_eq_mul_orbitCoeff hd_pos dvd_rfl
      (orbitSum_dvd_hsymmPrincipalPoly hk hd_pos (n * d / m)) hωd
    have hndm_mul : (n * d / m) * (m / d) = n := by
      obtain ⟨u, hu⟩ := hd; obtain ⟨q, hq⟩ := hmd_dvd
      have hdu_pos : 0 < d * u := hu ▸ hm
      rw [hu, Nat.mul_div_cancel_left u hd_pos] at hq ⊢
      rw [hq, show u * q * d = q * (d * u) by ring, Nat.mul_div_cancel _ hdu_pos, mul_comm]
    have hsum_eq :
        ∑ e ∈ d.divisors, ((μ (d / e) : ℤ) : ℂ) *
            Polynomial.aeval (ωm ^ e) ((hsymmPrincipalPoly (k * m) n).map (Nat.castRingHom ℤ)) =
          ∑ e ∈ d.divisors, ((μ (d / e) : ℤ) : ℂ) *
            Polynomial.aeval (ωd ^ e)
              ((hsymmPrincipalPoly (k * d) (n * d / m)).map (Nat.castRingHom ℤ)) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      rw [aeval_hsymmPrincipalPoly_div hk hm hd hed hωm n,
        aeval_hsymmPrincipalPoly_div hk hd_pos dvd_rfl hed hωd (n * d / m)]
      have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd) hd_pos
      have hiff : (m / e) ∣ n ↔ (d / e) ∣ (n * d / m) := by
        rw [hdiv_me hed]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, Nat.eq_of_mul_eq_mul_right hmd_pos (by rw [hndm_mul, ht]; ring)⟩,
          fun ⟨t, ht⟩ ↦ ⟨t, by rw [← hndm_mul, ht]; ring⟩⟩
      have hquot : n / (m / e) = (n * d / m) / (d / e) := by
        rw [hdiv_me hed]; conv_lhs => rw [← hndm_mul]
        exact Nat.mul_div_mul_right (n * d / m) (d / e) hmd_pos
      simp_rw [hiff, hquot]
    rw [hsum_eq, hmob_d] at hmob_m
    exact_mod_cast (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne') hmob_m).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmd_dvd]
    have hzero :
        ∑ e ∈ d.divisors, ((μ (d / e) : ℤ) : ℂ) *
            Polynomial.aeval (ωm ^ e) ((hsymmPrincipalPoly (k * m) n).map (Nat.castRingHom ℤ)) =
          0 := Finset.sum_eq_zero fun e he ↦ by
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      have hnot : ¬ (m / e) ∣ n := fun hdiv ↦
        hmd_dvd ((hdiv_me hed ▸ dvd_mul_left (m / d) (d / e)).trans hdiv)
      rw [aeval_hsymmPrincipalPoly_div hk hm hd hed hωm n,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
    rw [hzero] at hmob_m
    exact_mod_cast (mul_eq_zero.mp hmob_m.symm).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')

end OrbitSumAndReduction

/-! ### Modular $q$-Binomial Coefficients (Reiner–Stanton–White Corollary 1.3) -/

section QBinomModCoeff

private lemma hsymmPrincipalPoly_eq_qBinom {k n : ℕ} (hkn : 1 ≤ k ∨ n = 0) :
    hsymmPrincipalPoly k n = QAnalogue.qBinom (Polynomial.X : ℕ[X]) (n + k - 1) n := by
  rw [hsymmPrincipalPoly_def, eval_pow_hsymm_eq_qBinom hkn]

/-- Nonnegativity of `remCoeff` on `(hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)`. -/
theorem remCoeff_hsymmPrincipalPoly_nonneg (m k n r : ℕ) :
    0 ≤ remCoeff m ((hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)) r := by
  rw [remCoeff_def]; exact Finset.sum_nonneg fun i _ ↦ by simp

/-- The coefficient $A_l(k, n)$ of $q^{l \bmod k}$ in
$h_n(1, q, \dots, q^{k - 1}) = \binom{n + k - 1}{n}_q$ reduced modulo $q^k - 1$. -/
noncomputable def qBinomModCoeff (k n l : ℕ) : ℕ :=
  (remCoeff k ((hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)) (l % k)).toNat

/-- Definitional expansion of `CyclicSieving.qBinomModCoeff`. -/
theorem qBinomModCoeff_def (k n l : ℕ) :
    qBinomModCoeff k n l =
      (remCoeff k ((hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)) (l % k)).toNat := by rfl

private lemma coe_qBinomModCoeff (k n l : ℕ) :
    (qBinomModCoeff k n l : ℤ) =
      remCoeff k ((hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)) (l % k) := by
  rw [qBinomModCoeff_def]
  exact Int.toNat_of_nonneg (remCoeff_hsymmPrincipalPoly_nonneg k k n (l % k))

private lemma orbitCoeff_self_eq_remCoeff {m : ℕ} (hm : 0 < m) (f : ℤ[X]) :
    orbitCoeff m m f = remCoeff m f (1 % m) := by
  rw [orbitCoeff_def, ite_eq_left_iff.mpr fun h0 ↦ absurd dvd_rfl h0, Nat.div_self hm]
  simp [Nat.divisorsAntidiagonal_one]

/-- Base value $A_l(1, n) = 1$ for all $n, l \in \mathbb{N}$. -/
@[simp]
theorem qBinomModCoeff_one_left (n l : ℕ) : qBinomModCoeff 1 n l = 1 := by
  have hpoly : hsymmPrincipalPoly 1 n = 1 := by
    simpa [QAnalogue.qBinom_self] using hsymmPrincipalPoly_eq_qBinom (k := 1) (n := n)
      (Or.inl (le_refl 1))
  rw [qBinomModCoeff_def, hpoly, Polynomial.map_one, Nat.mod_one,
    remCoeff_of_natDegree_lt (by simp) zero_lt_one]; simp

/-- **Divisor-sum formula for modular $q$-binomial coefficients** (RSW04, Corollary 1.3):
for $k > 0$ and all $n, l \in \mathbb{N}$,
$A_l(k, n) = \sum_{d \mid \gcd(k, n, l)} A_1(k / d, n / d)$. -/
theorem qBinomModCoeff_eq_sum_divisors {k : ℕ} (hk : 0 < k) (n l : ℕ) :
    qBinomModCoeff k n l =
      ∑ d ∈ k.divisors.filter (fun d ↦ d ∣ n ∧ d ∣ l), qBinomModCoeff (k / d) (n / d) 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_qBinomModCoeff, Nat.cast_sum]
  set f : ℤ[X] := (hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)
  have hdvd_sub := orbitSum_dvd_hsymmPrincipalPoly one_pos hk n; rw [one_mul] at hdvd_sub
  have h1 : remCoeff k f (l % k) =
      ∑ b ∈ k.divisors.filter (fun b ↦ (k / b) ∣ l), orbitCoeff k b f := by
    rw [remCoeff_eq_of_dvd_sub hdvd_sub, remCoeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [remCoeff_C_mul, remCoeff_orbitSumPoly hk (Nat.dvd_of_mem_divisors hb) l]
    split_ifs <;> simp [f]
  have h2 :
      (∑ b ∈ k.divisors.filter (fun b ↦ (k / b) ∣ l), orbitCoeff k b f) =
        ∑ d ∈ k.divisors.filter (fun d ↦ d ∣ l), orbitCoeff k (k / d) f :=
    Finset.sum_bij' (fun b _ ↦ k / b) (fun d _ ↦ k / d)
      (fun b hb ↦ by rw [Finset.mem_filter, Nat.mem_divisors] at hb ⊢
                     exact ⟨⟨Nat.div_dvd_of_dvd hb.1.1, hk.ne'⟩, hb.2⟩)
      (fun d hd ↦ by rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
                     refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hk.ne'⟩, ?_⟩
                     rw [Nat.div_div_self hd.1.1 hk.ne']; exact hd.2)
      (fun b hb ↦ by rw [Finset.mem_filter, Nat.mem_divisors] at hb
                     exact Nat.div_div_self hb.1.1 hk.ne')
      (fun d hd ↦ by rw [Finset.mem_filter, Nat.mem_divisors] at hd
                     exact Nat.div_div_self hd.1.1 hk.ne')
      fun b hb ↦ by rw [Finset.mem_filter, Nat.mem_divisors] at hb
                    rw [Nat.div_div_self hb.1.1 hk.ne']
  have h3 :
      (∑ d ∈ k.divisors.filter (fun d ↦ d ∣ l), orbitCoeff k (k / d) f) =
        ∑ d ∈ k.divisors.filter (fun d ↦ d ∣ n ∧ d ∣ l),
          (qBinomModCoeff (k / d) (n / d) 1 : ℤ) := by
    have hfilt : k.divisors.filter (fun d ↦ d ∣ n ∧ d ∣ l) =
        (k.divisors.filter (fun d ↦ d ∣ l)).filter (fun d ↦ d ∣ n) := by
      ext d; simp only [Finset.mem_filter]; tauto
    conv_rhs => rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hkd_dvd : (k / d) ∣ k := Nat.div_dvd_of_dvd hd_dvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hk
    have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) hd_pos
    have hmul_div : n * (k / d) / k = n / d := by
      obtain ⟨q, hq⟩ := hd_dvd
      have hq_eq : k / d = q := by rw [hq, Nat.mul_div_cancel_left q hd_pos]
      rw [hq_eq]; conv_lhs => rw [hq]; exact Nat.mul_div_mul_right n d (hq_eq ▸ hkd_pos)
    have hdvd := orbitCoeff_hsymmPrincipalPoly_dvd one_pos hk hkd_dvd n
    rw [one_mul, Nat.div_div_self hd_dvd hk.ne'] at hdvd
    change orbitCoeff k (k / d) f = _; rw [hdvd]
    split_ifs with hdn
    · rw [one_mul, hmul_div, orbitCoeff_self_eq_remCoeff hkd_pos, coe_qBinomModCoeff]
    · rfl
  exact h1.trans (h2.trans h3)

end QBinomModCoeff

/-! ### Non-Vacuity and Sharpness Witness -/

section Witness

/-- Concrete non-vacuity and sharpness witness for `MultisetCyclicSieving`:
1. In the free case (`k = 2, m = 3`), `zmodSymMulAction 2 3 3` exhibits CSP with
   `hsymmPrincipalPoly (2 * 3) 3`, with `orbitCoeff 3 1 = 2` at `n = 3` (`3 ∣ 3`) and
   `orbitCoeff 3 1 = 0` at `n = 2` (`3 ∤ 2`).
2. In the nearly-free case (`k = 1, m = 3, n = 2`), `zmodSymOptionMulAction 1 3 2` exhibits CSP
   with `hsymmPrincipalPoly (1 * 3 + 1) 2`, and `orbitCoeff 3 1 = 1 ≠ 0` even though `3 ∤ 2`.
3. For `qBinomModCoeff`,
   `qBinomModCoeff 4 2 2 = 3 = 2 + 1 = qBinomModCoeff 4 2 1 + qBinomModCoeff 2 1 1`,
   instantiating `qBinomModCoeff_eq_sum_divisors`. -/
theorem multisetCyclicSieving_witness :
    @ExhibitsCSP (Sym (Fin 2 × ZMod 3) 3) (Multiplicative (ZMod 3)) _
        (zmodSymMulAction 2 3 3) (hsymmPrincipalPoly (2 * 3) 3) ∧
      orbitCoeff 3 1 ((hsymmPrincipalPoly (2 * 3) 3).map (Nat.castRingHom ℤ)) = 2 ∧
      orbitCoeff 3 1 ((hsymmPrincipalPoly (2 * 3) 2).map (Nat.castRingHom ℤ)) = 0 ∧
      @ExhibitsCSP (Sym (Option (Fin 1 × ZMod 3)) 2) (Multiplicative (ZMod 3)) _
        (zmodSymOptionMulAction 1 3 2) (hsymmPrincipalPoly (1 * 3 + 1) 2) ∧
      orbitCoeff 3 1 ((hsymmPrincipalPoly (1 * 3 + 1) 2).map (Nat.castRingHom ℤ)) = 1 ∧
      (qBinomModCoeff 4 2 1 = 2 ∧ qBinomModCoeff 2 1 1 = 1 ∧ qBinomModCoeff 4 2 2 = 3) := by
  have h21 : hsymmPrincipalPoly 2 1 = 1 + Polynomial.X := by
    rw [hsymmPrincipalPoly_eq_qBinom (Or.inl (by norm_num))]
    simp [QAnalogue.qBinom_one_right, QAnalogue.qInt_def, Finset.sum_range_succ]
  have hfree := exhibitsCSP_sym_zmod_hsymmPrincipalPoly (k := 2) (m := 3) (by norm_num)
    (by norm_num) 3
  have hoc_free3 :
      orbitCoeff 3 1 ((hsymmPrincipalPoly (2 * 3) 3).map (Nat.castRingHom ℤ)) = 2 := by
    rw [orbitCoeff_hsymmPrincipalPoly_dvd (by norm_num) (by norm_num) (one_dvd 3) 3,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (3 / 1) ∣ 3) h,
      show 3 * 1 / 3 = 1 by decide, show 2 * 1 = 2 by decide,
      orbitCoeff_self_eq_remCoeff (by norm_num), Nat.mod_one, h21]
    have hmap : ((1 + Polynomial.X : ℕ[X]).map (Nat.castRingHom ℤ)) = 1 + Polynomial.X := by simp
    rw [hmap, remCoeff_eq_of_dvd_sub (g := Polynomial.C 2) ⟨1, by simp; ring⟩,
      remCoeff_of_natDegree_lt (by simp) (by norm_num)]; simp
  have hoc_free2 :
      orbitCoeff 3 1 ((hsymmPrincipalPoly (2 * 3) 2).map (Nat.castRingHom ℤ)) = 0 := by
    rw [orbitCoeff_hsymmPrincipalPoly_dvd (by norm_num) (by norm_num) (one_dvd 3) 2]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hnf := exhibitsCSP_sym_option_zmod_hsymmPrincipalPoly (m := 3) 1 (by norm_num) 2
  have hoc_nf :
      orbitCoeff 3 1 ((hsymmPrincipalPoly (1 * 3 + 1) 2).map (Nat.castRingHom ℤ)) = 1 := by
    have hω3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hmob := moebius_sum_aeval_eq_mul_orbitCoeff (m := 3) (d := 1) (by norm_num) (one_dvd 3)
      (orbitSum_dvd_of_aeval_nat (m := 3) (by norm_num) hω3 fun j _ ↦
        aeval_hsymmPrincipalPoly_add_one_primitiveRoot_pow 1 (by norm_num) hω3 2 j) hω3
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.div_self zero_lt_one,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, pow_one, Nat.cast_one] at hmob
    rw [aeval_map_natCast_int, eval_hsymmPrincipalPoly_primitiveRoot_add_one (by norm_num)
      (by norm_num) (by norm_num) hω3 2] at hmob; norm_num at hmob; exact_mod_cast hmob.symm
  have hq21 : qBinomModCoeff 2 1 1 = 1 := by
    have hmap : ((1 + Polynomial.X : ℕ[X]).map (Nat.castRingHom ℤ)) = 1 + Polynomial.X := by simp
    have hdeg : (1 + Polynomial.X : ℤ[X]).natDegree < 2 :=
      (Polynomial.natDegree_add_le _ _).trans_lt (by simp)
    rw [qBinomModCoeff_def, h21, hmap, remCoeff_of_natDegree_lt hdeg (by norm_num)]
    simp [Polynomial.coeff_one]
  have hq421 : qBinomModCoeff 4 2 1 = 2 := by
    have h42 : hsymmPrincipalPoly 4 2 =
        1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
      rw [hsymmPrincipalPoly_eq_qBinom (Or.inl (by norm_num))]
      simp only [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_zero_right,
        QAnalogue.qBinom_zero_left_succ, QAnalogue.qBinom_self]; ring
    have hmap : ((hsymmPrincipalPoly 4 2).map (Nat.castRingHom ℤ) -
        (3 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 : ℤ[X])) =
        (Polynomial.X ^ 4 - 1) * (2 + Polynomial.X + Polynomial.X ^ 2) := by
      rw [h42]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]; ring
    have hdeg : (3 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 +
        2 * Polynomial.X ^ 3 : ℤ[X]).natDegree < 4 := by
      have hle : ∀ a b : ℤ[X], a.natDegree < 4 → b.natDegree < 4 → (a + b).natDegree < 4 :=
        fun a b ha hb ↦ (Polynomial.natDegree_add_le a b).trans_lt (max_lt ha hb)
      exact hle _ _ (hle _ _ (hle _ _ (by simp) (by simp)) (by simp)) (by simp)
    rw [qBinomModCoeff_def, remCoeff_eq_of_dvd_sub ⟨2 + Polynomial.X + Polynomial.X ^ 2, hmap⟩,
      remCoeff_of_natDegree_lt hdeg (by norm_num)]; simp [Polynomial.coeff_X_pow]
  have hq422 : qBinomModCoeff 4 2 2 = 3 := by
    rw [qBinomModCoeff_eq_sum_divisors (by norm_num)]
    have hfilt : (4 : ℕ).divisors.filter (fun d ↦ d ∣ 2 ∧ d ∣ 2) = {1, 2} := by decide
    rw [hfilt, Finset.sum_pair (by decide), Nat.div_one, Nat.div_one,
      Nat.div_self (by norm_num), hq421, hq21]
  exact ⟨hfree, hoc_free3, hoc_free2, hnf, hoc_nf, hq421, hq21, hq422⟩

end Witness

end CyclicSieving
