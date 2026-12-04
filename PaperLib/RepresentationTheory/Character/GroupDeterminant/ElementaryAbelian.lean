module

public import PaperLib.RepresentationTheory.Character.GroupDeterminant.DedekindFactorization

import PaperLib.NumberTheory.Cyclotomic.Trace
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Elementary Abelian Group Determinants: DeSilva–Pinner and Mossinghoff–Pinner

This module proves the DeSilva–Pinner characterization of `p`-coprime integral group determinants
for elementary abelian `p`-groups `Fin n → Multiplicative (ZMod p)` (for odd primes `p`) and the
Mossinghoff–Pinner extra-divisibility theorem (`p ∣ d → p ^ (p + 3) ∣ d`) for rank-two elementary
abelian `p`-groups `Multiplicative (ZMod p) × Multiplicative (ZMod p)` (for odd primes `p`).

## Main results

* `PaperLib.Group.pow_sub_one_eq_one_of_mem_intGroupDetImage_elemAbelian`: DeSilva–Pinner
  necessity for odd primes `p`.
* `PaperLib.Group.mem_intGroupDetImage_elemAbelian_of_pow_sub_one_eq_one`: DeSilva–Pinner
  sufficiency for all primes `p`.
* `PaperLib.Group.intGroupDetImage_elemAbelian_inter_not_dvd`,
  `PaperLib.Group.intGroupDetImage_elemAbelian_inter_not_dvd_of_pos`, and
  `PaperLib.Group.intGroupDetImage_prod_zmod_inter_not_dvd`: combined characterizations of the
  `p`-coprime integral group determinant image.
* `PaperLib.MvPolynomial.pow_add_three_dvd_biPolyGroupDet_of_dvd` and
  `PaperLib.Group.pow_add_three_dvd_of_mem_intGroupDetImage_prod_zmod`: Mossinghoff–Pinner
  divisibility theorem for odd primes `p`.

## References

* K. W. Johnson, *Group Matrices, Group Determinants and Representation Theory*, Springer, 2019,
  DOI: `10.1007/978-3-030-28300-1`.
* C. DeSilva and C. Pinner, *The Lind–Lehmer constant for $\mathbb{Z}_p^n$*, Proc. Amer. Math.
  Soc. **142** (2014), 1935–1941, DOI: `10.1090/s0002-9939-2014-11954-x`.
* C. DeSilva, M. J. Mossinghoff, V. Pigno, and C. Pinner, *The Lind–Lehmer constant for certain
  $p$-groups*, Math. Comp. **88** (2018), 953–972, DOI: `10.1090/mcom/3350`.
-/

public section

namespace PaperLib.Group

section DeSilvaPinnerNecessity

private lemma binomial_lift_odd_prime {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 1 ≤ n) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hcong : a ^ p ≡ b ^ p [ZMOD (p ^ (n + 1) : ℤ)]) :
    a ≡ b [ZMOD (p ^ n : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hmodp : (a : ZMod p) = (b : ZMod p) := by
    have hdvd : (p : ℤ) ∣ b ^ p - a ^ p :=
      (dvd_pow_self (p : ℤ) (by omega)).trans hcong.dvd
    have h0 : ((b ^ p - a ^ p : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at h0
    have hpow : (a : ZMod p) ^ p = (b : ZMod p) ^ p := (sub_eq_zero.mp h0).symm
    rw [← ZMod.pow_card (a : ZMod p), ← ZMod.pow_card (b : ZMod p), hpow]
  have hdvd1 : (p : ℤ) ^ 1 ∣ b - a := by
    rw [pow_one]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    push_cast
    rw [hmodp, sub_self]
  have hlift : ∀ k : ℕ, 1 ≤ k → k ≤ n → (p : ℤ) ^ k ∣ b - a := by
    intro k hk1 hkn
    induction k, hk1 using Nat.le_induction with
    | base => exact hdvd1
    | succ k hk1 ih =>
      have hkn_lt : k < n := by omega
      obtain ⟨q, hq⟩ := ih hkn_lt.le
      set d : ℤ := b - a
      have hexp : b ^ p - a ^ p =
          (p : ℤ) * d * a ^ (p - 1) +
            ∑ i ∈ Finset.Ico 2 (p + 1), d ^ i * a ^ (p - i) * ((p.choose i : ℕ) : ℤ) := by
        rw [show b = a + d by ring, add_comm a d, add_pow]
        have hsplit : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
          show p - 0 = p by omega, pow_one, Nat.choose_one_right]
        ring
      have hpow_dvd : (p : ℤ) ^ (k + 2) ∣ b ^ p - a ^ p :=
        (pow_dvd_pow (p : ℤ) (by omega : k + 2 ≤ n + 1)).trans hcong.dvd
      have hsum_dvd : (p : ℤ) ^ (k + 2) ∣
          ∑ i ∈ Finset.Ico 2 (p + 1), d ^ i * a ^ (p - i) * ((p.choose i : ℕ) : ℤ) := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi.2) with hip_eq | hip
        · have hd_pow : (p : ℤ) ^ (k * p) ∣ d ^ p := by
            rw [hq, mul_pow, ← pow_mul]; exact dvd_mul_right _ _
          rw [hip_eq]
          exact (pow_dvd_pow (p : ℤ) (by nlinarith : k + 2 ≤ p * k)).trans
            (by
              rw [mul_comm k p] at hd_pow
              exact hd_pow.trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
        · have hch : (p : ℤ) ∣ ((p.choose i : ℕ) : ℤ) := by
            exact_mod_cast hp.dvd_choose_self (by omega) hip
          have hd2 : (p : ℤ) ^ (2 * k) ∣ d ^ i := by
            have hpk2 : (p : ℤ) ^ (2 * k) ∣ d ^ 2 := by
              rw [hq, mul_pow, ← pow_mul, mul_comm k 2]; exact dvd_mul_right _ _
            exact hpk2.trans (pow_dvd_pow d hi.1)
          have hmul : (p : ℤ) ^ (2 * k + 1) ∣ d ^ i * a ^ (p - i) * ((p.choose i : ℕ) : ℤ) := by
            rw [pow_add, pow_one, mul_assoc]; exact mul_dvd_mul hd2 (dvd_mul_of_dvd_right hch _)
          exact (pow_dvd_pow (p : ℤ) (by omega : k + 2 ≤ 2 * k + 1)).trans hmul
      have hterm_dvd : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) * d * a ^ (p - 1) := by
        rw [show (p : ℤ) * d * a ^ (p - 1) = (b ^ p - a ^ p) -
            ∑ i ∈ Finset.Ico 2 (p + 1),
              d ^ i * a ^ (p - i) * ((p.choose i : ℕ) : ℤ) by linarith [hexp]]
        exact dvd_sub hpow_dvd hsum_dvd
      rw [hq, show (p : ℤ) * ((p : ℤ) ^ k * q) * a ^ (p - 1) =
        (p : ℤ) ^ (k + 1) * (q * a ^ (p - 1)) by rw [pow_succ']; ring,
        show (p : ℤ) ^ (k + 2) = (p : ℤ) ^ (k + 1) * (p : ℤ) from pow_succ _ _] at hterm_dvd
      have hpq : (p : ℤ) ∣ q * a ^ (p - 1) :=
        (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hterm_dvd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_dvd_q : (p : ℤ) ∣ q :=
        (hp_int.dvd_or_dvd hpq).resolve_right fun ha' ↦ ha (hp_int.dvd_of_dvd_pow ha')
      obtain ⟨r, rfl⟩ := hp_dvd_q
      exact ⟨r, by rw [hq, pow_succ']; ring⟩
  exact Int.modEq_iff_dvd.mpr (hlift n hn le_rfl)

private lemma pow_add_one_dvd_pow_mul_of_pow_dvd {p n k : ℕ} (hp : p.Prime)
    (hk1 : 1 ≤ k) {e : ℤ} (hdvd : (p ^ n : ℤ) ∣ (k : ℤ) * e) :
    (p ^ (n + 1) : ℤ) ∣ (p : ℤ) ^ k * e := by
  by_cases hkn : n + 1 ≤ k
  · exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hkn) e
  · have hkle : k ≤ n := by omega
    have hk_ne : k ≠ 0 := by omega
    have : Fact p.Prime := ⟨hp⟩
    set v := multiplicity p k
    have hpow_le_k : p ^ v ≤ k := Nat.le_of_dvd hk1 (pow_multiplicity_dvd p k)
    obtain ⟨q, hkq, hq_not_dvd⟩ :=
      (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hk1⟩).exists_eq_pow_mul_and_not_dvd
    have hv_lt_pow : v < p ^ v :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le v)
    have hvn : v ≤ n := le_trans (lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left hp.two_le v)) hpow_le_k).le hkle
    have hdvd_split : (p : ℤ) ^ v * (p : ℤ) ^ (n - v) ∣ (p : ℤ) ^ v * ((q : ℤ) * e) := by
      rw [← pow_add, Nat.add_sub_cancel' hvn, ← mul_assoc,
        show (p : ℤ) ^ v * (q : ℤ) = (k : ℤ) from mod_cast hkq.symm]
      exact hdvd
    have hdvd_e_mul : (p : ℤ) ^ (n - v) ∣ (q : ℤ) * e :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd_split
    have hcop : IsCoprime ((p : ℤ) ^ (n - v)) (q : ℤ) := by
      exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hq_not_dvd).pow_left (n - v)).isCoprime
    have hmul : (p : ℤ) ^ (k + (n - v)) ∣ (p : ℤ) ^ k * e := by
      rw [pow_add]; exact mul_dvd_mul_left _ (hcop.dvd_of_dvd_mul_left hdvd_e_mul)
    exact (pow_dvd_pow (p : ℤ) (by omega : n + 1 ≤ k + (n - v))).trans hmul

private lemma exists_pow_prime_eq_smul_one_add {p n : ℕ} [NeZero p] (hp : p.Prime)
    (x : MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p))) :
    ∃ γ : MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p)),
      x ^ p = (∑ g : Fin n → Multiplicative (ZMod p), x.coeff g ^ p) •
        (1 : MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p))) + (p : ℤ) • γ ∧
      (∑ g : Fin n → Multiplicative (ZMod p), x.coeff g ^ p : ZMod p) =
        ((∑ g : Fin n → Multiplicative (ZMod p), x.coeff g : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let G := Fin n → Multiplicative (ZMod p)
  let φ : MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod p) G :=
    MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p))
  have hchar : CharP (MonoidAlgebra (ZMod p) G) p := ⟨fun k ↦ by
    have hk_eq : (k : MonoidAlgebra (ZMod p) G) = MonoidAlgebra.single (1 : G) (k : ZMod p) := by
      rw [← nsmul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, nsmul_eq_mul, mul_one]
    constructor
    · intro hk
      have hc := congrArg (fun z : MonoidAlgebra (ZMod p) G ↦ z.coeff 1) hk
      rw [hk_eq, MonoidAlgebra.coeff_single] at hc
      exact (ZMod.natCast_eq_zero_iff k p).mp (by simpa using hc)
    · intro hk
      rw [hk_eq, (ZMod.natCast_eq_zero_iff k p).mpr hk, MonoidAlgebra.single_zero]⟩
  have hx_sum : x = ∑ g : G, MonoidAlgebra.single g (x.coeff g) := by
    ext h; simp [MonoidAlgebra.coeff_sum]
  have hφx : φ x = ∑ g : G, MonoidAlgebra.single g ((x.coeff g : ℤ) : ZMod p) := by
    conv_lhs => rw [hx_sum]
    rw [map_sum]; exact Finset.sum_congr rfl fun g _ ↦ by simp [φ]
  have hg_pow (g : G) : g ^ p = 1 := by
    ext i; rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (g i), ← ofAdd_nsmul, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, ofAdd_zero]
  let t : ℤ := ∑ g : G, x.coeff g ^ p
  have hφ_pow : φ (x ^ p) = MonoidAlgebra.single (1 : G) (t : ZMod p) := by
    rw [map_pow, hφx, sum_pow_char]
    have hterm (g : G) : (MonoidAlgebra.single g ((x.coeff g : ℤ) : ZMod p)) ^ p =
        MonoidAlgebra.single (1 : G) (((x.coeff g : ℤ) : ZMod p) ^ p) := by
      rw [MonoidAlgebra.single_pow, hg_pow g]
    simp_rw [hterm]; ext h
    simp [t, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hdiff_zero : φ (x ^ p - MonoidAlgebra.single (1 : G) t) = 0 := by
    rw [map_sub, hφ_pow]; simp [φ]
  have hcoeff_dvd (g : G) : (p : ℤ) ∣ (x ^ p - MonoidAlgebra.single (1 : G) t).coeff g := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    have hc : (φ (x ^ p - MonoidAlgebra.single (1 : G) t)).coeff g = 0 :=
      congrArg (fun z : MonoidAlgebra (ZMod p) G ↦ z.coeff g) hdiff_zero
    rwa [MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom] at hc
  let γ : MonoidAlgebra ℤ G := MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm fun g ↦ (x ^ p - MonoidAlgebra.single (1 : G) t).coeff g / p)
  refine ⟨γ, ?_, by simp [ZMod.pow_card]⟩
  ext g
  have hp_mul := Int.mul_ediv_cancel' (hcoeff_dvd g)
  have h1 : (t • (1 : MonoidAlgebra ℤ G)).coeff g = (MonoidAlgebra.single (1 : G) t).coeff g := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change (x ^ p).coeff g = (t • (1 : MonoidAlgebra ℤ G)).coeff g + ((p : ℤ) • γ).coeff g
  rw [h1, show ((p : ℤ) • γ).coeff g =
    (p : ℤ) * ((x ^ p - MonoidAlgebra.single (1 : G) t).coeff g / p) from rfl, hp_mul]
  change (x ^ p).coeff g = (MonoidAlgebra.single (1 : G) t).coeff g +
    ((x ^ p).coeff g - (MonoidAlgebra.single (1 : G) t).coeff g)
  ring

private lemma groupDet_smul_one_add_smul_modEq {p n : ℕ} [NeZero p] (hp : p.Prime)
    (t : ℤ) (γ : MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p))) :
    PaperLib.MonoidAlgebra.groupDet
        (t • (1 : MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p))) + (p : ℤ) • γ) ≡
      t ^ (p ^ n) [ZMOD (p ^ (n + 1) : ℤ)] := by
  let G := Fin n → Multiplicative (ZMod p)
  let a : G → ℤ := fun g ↦ γ.coeff g
  let B : Matrix G G ℤ := groupMatrix a
  let N : ℕ := Fintype.card G
  have hN : N = p ^ n := by
    simp [N, G, Fintype.card_fin, Fintype.card_multiplicative, ZMod.card]
  let lam : (G →* ℂˣ) → ℂ := fun χ ↦ ∑ g : G, (a g : ℂ) * (χ g : ℂ)
  have hcharpoly :
      (-B).charpoly.map (Int.castRingHom ℂ) =
        ∏ χ : G →* ℂˣ, (Polynomial.X + Polynomial.C (lam χ)) :=
    charpoly_neg_groupMatrix_map_complex a
  have hcard_hom : Fintype.card (G →* ℂˣ) = N := by
    have hdeg_lhs : ((-B).charpoly.map (Int.castRingHom ℂ)).natDegree = N := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Matrix.charpoly_natDegree_eq_dim]
    have hdeg_rhs :
        (∏ χ : G →* ℂˣ, (Polynomial.X + Polynomial.C (lam χ))).natDegree =
          Fintype.card (G →* ℂˣ) := by
      rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
        (f := fun χ ↦ Polynomial.X + Polynomial.C (lam χ))
        (fun χ _ ↦ Polynomial.monic_X_add_C _)]
      simp
    rw [← hdeg_rhs, ← hcharpoly, hdeg_lhs]
  let e : ℕ → ℤ := fun k ↦ (-B).charpoly.coeff (N - k)
  have he_zero : e 0 = 1 := by
    change (-B).charpoly.coeff (N - 0) = 1
    dsimp only [N]
    rw [Nat.sub_zero, ← Matrix.charpoly_natDegree_eq_dim (-B)]
    exact (Matrix.charpoly_monic (-B)).leadingCoeff
  have hdet_poly :
      PaperLib.MonoidAlgebra.groupDet (t • (1 : MonoidAlgebra ℤ G) + (p : ℤ) • γ) =
        ∑ k ∈ Finset.range (N + 1), t ^ (N - k) * (p : ℤ) ^ k * e k := by
    apply Int.cast_injective (α := ℂ)
    rw [PaperLib.MonoidAlgebra.groupDet_def, intCast_groupDet_eq_prod_complex]
    have hfac (χ : G →* ℂˣ) :
        ∑ g : G, (((t • (1 : MonoidAlgebra ℤ G) + (p : ℤ) • γ).coeff g : ℤ) : ℂ) * (χ g : ℂ) =
          (t : ℂ) + (p : ℂ) * lam χ := by
      have hterm (g : G) :
          (((t • (1 : MonoidAlgebra ℤ G) + (p : ℤ) • γ).coeff g : ℤ) : ℂ) * (χ g : ℂ) =
            (if g = 1 then (t : ℂ) else 0) + (p : ℂ) * ((a g : ℂ) * (χ g : ℂ)) := by
        have hcoeff : (t • (1 : MonoidAlgebra ℤ G) + (p : ℤ) • γ).coeff g =
            t * (if g = 1 then (1 : ℤ) else 0) + (p : ℤ) * a g := by
          have hpγ : ((p : ℤ) • γ).coeff g = (p : ℤ) * a g := rfl
          rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          change (MonoidAlgebra.single (1 : G) t).coeff g + ((p : ℤ) • γ).coeff g = _
          rw [hpγ, MonoidAlgebra.coeff_single]
          by_cases hg : g = 1
          · subst hg; simp
          · simp [hg]
        rw [hcoeff]
        split_ifs with hg1
        · subst hg1; simp
        · simp [mul_assoc]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
      simp [lam]
    simp_rw [hfac]
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hprod_eval :
        ∏ χ : G →* ℂˣ, ((t : ℂ) + (p : ℂ) * lam χ) =
          (p : ℂ) ^ N *
            ((-B).charpoly.map (Int.castRingHom ℂ)).eval ((t : ℂ) / (p : ℂ)) := by
      rw [hcharpoly, Polynomial.eval_prod]
      have hrewrite :
          ∏ χ : G →* ℂˣ, ((t : ℂ) + (p : ℂ) * lam χ) = ∏ χ : G →* ℂˣ,
            ((p : ℂ) * ((Polynomial.X + Polynomial.C (lam χ)).eval ((t : ℂ) / (p : ℂ)))) :=
        Finset.prod_congr rfl fun χ _ ↦ by
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; field_simp [hp_c]
      rw [hrewrite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_hom]
    have hdeg_char : ((-B).charpoly.map (Int.castRingHom ℂ)).natDegree < N + 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Matrix.charpoly_natDegree_eq_dim]
      exact Nat.lt_succ_self N
    rw [hprod_eval, Polynomial.eval_eq_sum_range' hdeg_char ((t : ℂ) / (p : ℂ)), Finset.mul_sum,
      ← Finset.sum_range_reflect _ (N + 1)]
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_map, Int.coe_castRingHom]
    change (p : ℂ) ^ N * ((e k : ℂ) * ((t : ℂ) / (p : ℂ)) ^ (N - k)) = _
    rw [div_pow, show (p : ℂ) ^ N = (p : ℂ) ^ (N - k) * (p : ℂ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk_le]]
    field_simp [hp_c]
  have htrace_dvd (r : ℕ) : (p ^ n : ℤ) ∣ (B ^ r).trace := by
    have hN_int : (N : ℤ) = (p : ℤ) ^ n := by exact_mod_cast hN
    change (p : ℤ) ^ n ∣ (groupMatrix (fun g ↦ γ.coeff g) ^ r).trace
    rw [← hN_int, groupMatrix_pow, trace_groupMatrix, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have he_dvd (k : ℕ) (hk : k ≤ N) : (p ^ n : ℤ) ∣ (k : ℤ) * e k := by
    have heval_esymm (j : ℕ) (hj : j ≤ N) :
        MvPolynomial.aeval lam (MvPolynomial.esymm (G →* ℂˣ) ℂ j) = (e j : ℂ) := by
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,
        show (Finset.univ.val.map lam).esymm j =
          ∑ s ∈ Finset.univ.powersetCard j, ∏ χ ∈ s, lam χ from
            (Finset.esymm_map_val lam (Finset.univ : Finset (G →* ℂˣ)) j)]
      have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff (N - j)) hcharpoly
      rw [Polynomial.coeff_map, Int.coe_castRingHom] at hcoeff
      have hcard_le : N - j ≤ (Finset.univ : Finset (G →* ℂˣ)).card := by
        rw [Finset.card_univ, hcard_hom]; omega
      rw [Finset.prod_X_add_C_coeff Finset.univ lam hcard_le, Finset.card_univ, hcard_hom,
        Nat.sub_sub_self hj] at hcoeff
      exact hcoeff.symm
    have heval_psum (r : ℕ) :
        MvPolynomial.aeval lam (MvPolynomial.psum (G →* ℂˣ) ℂ r) =
          (((B ^ r).trace : ℤ) : ℂ) := by
      simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
      exact (intCast_trace_groupMatrix_pow_eq_sum_complex a r).symm
    have hnewton_eval :=
      congrArg (MvPolynomial.aeval lam) (MvPolynomial.mul_esymm_eq_sum (G →* ℂˣ) ℂ k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnewton_eval
    rw [heval_esymm k hk] at hnewton_eval
    have hint_id : (k : ℤ) * e k = (-1) ^ (k + 1) *
        ∑ y ∈ Finset.antidiagonal k with y.1 < k, (-1 : ℤ) ^ y.1 * e y.1 * (B ^ y.2).trace := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      have hsum_eq :
          (∑ x ∈ Finset.antidiagonal k with x.1 < k,
              (-1 : ℂ) ^ x.1 * MvPolynomial.aeval lam (MvPolynomial.esymm (G →* ℂˣ) ℂ x.1) *
                MvPolynomial.aeval lam (MvPolynomial.psum (G →* ℂˣ) ℂ x.2)) =
            ∑ x ∈ Finset.antidiagonal k with x.1 < k,
              (-1 : ℂ) ^ x.1 * (e x.1 : ℂ) * (((B ^ x.2).trace : ℤ) : ℂ) :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [heval_esymm y.1 ((Finset.mem_filter.mp hy).2.le.trans hk), heval_psum y.2]
      rw [hnewton_eval, hsum_eq]
    rw [hint_id]
    exact dvd_mul_of_dvd_right (Finset.dvd_sum fun y _ ↦ dvd_mul_of_dvd_right (htrace_dvd y.2) _) _
  rw [Int.modEq_iff_dvd, ← hN]
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hdet_poly, hsplit, Finset.sum_insert (by simp), Nat.sub_zero, pow_zero, mul_one, he_zero,
    mul_one, sub_add_cancel_left, dvd_neg]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right
    (pow_add_one_dvd_pow_mul_of_pow_dvd hp hk.1 (he_dvd k (Nat.lt_succ_iff.mp hk.2))) _

/-- **DeSilva–Pinner necessity**: for an odd prime `p`, any integer `m` not divisible by `p`
that arises as an integral group determinant of the elementary abelian `p`-group
`Fin n → Multiplicative (ZMod p)` satisfies `m ^ (p - 1) ≡ 1 [MOD p ^ n]`. -/
theorem pow_sub_one_eq_one_of_mem_intGroupDetImage_elemAbelian {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) {m : ℤ}
    (hm : m ∈ intGroupDetImage (Fin n → Multiplicative (ZMod p)))
    (hndvd : ¬ (p : ℤ) ∣ m) :
    (m : ZMod (p ^ n)) ^ (p - 1) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]; exact Subsingleton.elim _ _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, rfl⟩ := (mem_intGroupDetImage_iff_monoidAlgebra m).mp hm
  let s : ℤ := ∑ g : Fin n → Multiplicative (ZMod p), x.coeff g
  have hs_ndvd : ¬ (p : ℤ) ∣ s := fun h ↦
    hndvd (h.trans (by rw [PaperLib.MonoidAlgebra.groupDet_def]; exact sum_dvd_groupDet _))
  obtain ⟨γ, hxpow_eq, ht_mod_s⟩ := exists_pow_prime_eq_smul_one_add hp x
  let t : ℤ := ∑ g : Fin n → Multiplicative (ZMod p), x.coeff g ^ p
  have ht_ndvd : ¬ (p : ℤ) ∣ t := by
    intro hpt
    apply hs_ndvd
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp ?_
    change ((∑ g : Fin n → Multiplicative (ZMod p), x.coeff g : ℤ) : ZMod p) = 0
    rw [← ht_mod_s]
    have ht_z : (t : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mpr hpt
    simpa [t] using ht_z
  have hmod_pow :
      PaperLib.MonoidAlgebra.groupDet x ^ p ≡ (t ^ (p ^ (n - 1))) ^ p [ZMOD (p ^ (n + 1) : ℤ)] := by
    have hdet := groupDet_smul_one_add_smul_modEq hp t γ
    rw [← hxpow_eq, PaperLib.MonoidAlgebra.groupDet_pow] at hdet
    have ht_pow_eq : t ^ (p ^ n) = (t ^ (p ^ (n - 1))) ^ p := by
      rw [← pow_mul]
      congr 1
      calc p ^ n = p ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
        _ = p ^ (n - 1) * p := pow_succ p (n - 1)
    rwa [ht_pow_eq] at hdet
  have hm_mod := binomial_lift_odd_prime hp hp2 hn hndvd hmod_pow
  have hm_zmod :
      ((PaperLib.MonoidAlgebra.groupDet x : ℤ) : ZMod (p ^ n)) =
        ((t : ZMod (p ^ n)) ^ (p ^ (n - 1))) := by
    simpa using (ZMod.intCast_eq_intCast_iff (PaperLib.MonoidAlgebra.groupDet x)
      (t ^ (p ^ (n - 1))) (p ^ n)).mpr hm_mod
  rw [hm_zmod, ← pow_mul]
  have hcop : Nat.Coprime t.natAbs (p ^ n) :=
    ((hp.coprime_iff_not_dvd.mpr fun h ↦ ht_ndvd (Int.natCast_dvd.mpr h)).symm).pow_right n
  have hunit : IsUnit (t : ZMod (p ^ n)) := by
    have hu := (ZMod.isUnit_iff_coprime t.natAbs (p ^ n)).mpr hcop
    rcases Int.natAbs_eq t with h | h
    · rw [h]; simpa using hu
    · rw [h]; simpa using hu.neg
  obtain ⟨u, hu⟩ := hunit
  rw [← hu, ← Units.val_pow_eq_pow_val, ← Nat.totient_prime_pow hp hn, ZMod.pow_totient u,
    Units.val_one]

end DeSilvaPinnerNecessity

section DeSilvaPinnerSufficiency

private noncomputable def uPoly (a : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range a, Polynomial.X ^ r

private noncomputable def phiPoly (p : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range p, Polynomial.X ^ r

private noncomputable def reduceModPow (p : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  f %ₘ (Polynomial.X ^ p - 1)

private lemma modByMonic_eq_of_dvd_sub {R : Type*} [CommRing R] {M f g : Polynomial R}
    (hM : M.Monic) (hdvd : M ∣ f - g) : f %ₘ M = g %ₘ M := by
  nontriviality R
  obtain ⟨q, hq⟩ := hdvd
  refine (Polynomial.div_modByMonic_unique (g /ₘ M + q) (g %ₘ M) hM ⟨?_, ?_⟩).2
  · rw [mul_add, ← add_assoc, Polynomial.modByMonic_add_div, ← hq]; ring
  · exact Polynomial.degree_modByMonic_lt g hM

private lemma reduceModPow_eval₂ {p : ℕ} {R : Type*} [CommRing R]
    (f : Polynomial ℤ) {w : R} (hw : w ^ p = 1) :
    (reduceModPow p f).eval₂ (Int.castRingHom R) w = f.eval₂ (Int.castRingHom R) w := by
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom R) w)
    (Polynomial.modByMonic_add_div f (Polynomial.X ^ p - 1))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, hw, sub_self, zero_mul,
    add_zero] at heval
  exact heval

private lemma reduceModPow_pow {p : ℕ} (hp : 0 < p) (f : Polynomial ℤ) (m : ℕ) :
    reduceModPow p (f ^ m) = reduceModPow p (reduceModPow p f ^ m) := by
  have hM : (Polynomial.X ^ p - 1 : Polynomial ℤ).Monic := Polynomial.monic_X_pow_sub_C 1 hp.ne'
  have hdvd : (Polynomial.X ^ p - 1 : Polynomial ℤ) ∣ f ^ m - reduceModPow p f ^ m := by
    have hsub : (Polynomial.X ^ p - 1 : Polynomial ℤ) ∣ f - reduceModPow p f := by
      rw [reduceModPow]
      simpa [neg_sub] using (Polynomial.dvd_modByMonic_sub f (Polynomial.X ^ p - 1)).neg_right
    exact hsub.trans ((Commute.all f (reduceModPow p f)).sub_dvd_pow_sub_pow m)
  exact modByMonic_eq_of_dvd_sub hM hdvd

private lemma reduceModPow_C_add_C_mul {p : ℕ} (hp : 0 < p) (c d : ℤ) (R : Polynomial ℤ) :
    reduceModPow p (Polynomial.C c + Polynomial.C d * R) =
      Polynomial.C c + Polynomial.C d * reduceModPow p R := by
  have hM : (Polynomial.X ^ p - 1 : Polynomial ℤ).Monic := Polynomial.monic_X_pow_sub_C 1 hp.ne'
  have hsub : (Polynomial.X ^ p - 1 : Polynomial ℤ) ∣
      (Polynomial.C c + Polynomial.C d * R) -
        (Polynomial.C c + Polynomial.C d * reduceModPow p R) := by
    rw [show (Polynomial.C c + Polynomial.C d * R) -
        (Polynomial.C c + Polynomial.C d * reduceModPow p R) =
          -(Polynomial.C d * (reduceModPow p R - R)) by ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (Polynomial.dvd_modByMonic_sub R _) _)
  rw [reduceModPow, modByMonic_eq_of_dvd_sub hM hsub]
  refine (Polynomial.modByMonic_eq_self_iff hM).mpr ?_
  rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hp (1 : ℤ)]
  have hdegR : (reduceModPow p R).degree < (p : WithBot ℕ) := by
    rw [← Polynomial.degree_X_pow_sub_C hp (1 : ℤ), Polynomial.C_1]
    exact Polynomial.degree_modByMonic_lt R hM
  exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
    (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hp))
    ((Polynomial.degree_mul_le _ _).trans_lt (lt_of_le_of_lt
      (by simpa using add_le_add (Polynomial.degree_C_le (a := d)) le_rfl) hdegR)))

private lemma exists_reduceModPow_uPoly_pow {p a : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ Q : Polynomial ℤ,
        reduceModPow p (uPoly a ^ (p ^ k)) =
          Polynomial.C ((a : ℤ) ^ (p ^ (k - 1))) + Polynomial.C (p ^ k : ℤ) * Q := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let f : Polynomial ℤ := uPoly a ^ p
    have hM_zmod : (Polynomial.X ^ p - 1 : Polynomial (ZMod p)).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
    have hf_map : f.map (Int.castRingHom (ZMod p)) =
        ∑ r ∈ Finset.range a, (Polynomial.X : Polynomial (ZMod p)) ^ (p * r) := by
      simp only [f, uPoly, Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_X, sum_pow_char]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    have hred_map :
        (reduceModPow p f).map (Int.castRingHom (ZMod p)) = Polynomial.C (a : ZMod p) := by
      have hM : (Polynomial.X ^ p - Polynomial.C (1 : ℤ) : Polynomial ℤ).Monic :=
        Polynomial.monic_X_pow_sub_C (1 : ℤ) hp.ne_zero
      rw [reduceModPow, ← Polynomial.C_1, Polynomial.map_modByMonic _ hM]
      simp_rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      rw [map_one, Polynomial.C_1, hf_map]
      have hdvd : (Polynomial.X ^ p - 1 : Polynomial (ZMod p)) ∣
          (∑ r ∈ Finset.range a, (Polynomial.X : Polynomial (ZMod p)) ^ (p * r)) -
            Polynomial.C (a : ZMod p) := by
        rw [show (∑ r ∈ Finset.range a, (Polynomial.X : Polynomial (ZMod p)) ^ (p * r)) -
              Polynomial.C (a : ZMod p) =
            ∑ r ∈ Finset.range a, ((Polynomial.X ^ p : Polynomial (ZMod p)) ^ r - 1) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            ← map_natCast Polynomial.C]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul]]
        exact Finset.dvd_sum fun r _ ↦ sub_one_dvd_pow_sub_one _ r
      obtain ⟨q, hq⟩ := hdvd
      refine (Polynomial.div_modByMonic_unique q (Polynomial.C (a : ZMod p)) hM_zmod
        ⟨by linear_combination -hq, ?_⟩).2
      rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hp.pos (1 : ZMod p)]
      exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hp.pos)
    let P : Polynomial ℤ := reduceModPow p f - Polynomial.C (a : ℤ)
    have hP_dvd (j : ℕ) : (p : ℤ) ∣ P.coeff j := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
      change (Int.castRingHom (ZMod p)) (P.coeff j) = 0
      rw [← Polynomial.coeff_map, Polynomial.map_sub, hred_map, Polynomial.map_C]
      simp
    let Q : Polynomial ℤ :=
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff j / p) * Polynomial.X ^ j
    refine ⟨Q, ?_⟩
    have hPQ : P = Polynomial.C (p : ℤ) * Q := by
      ext j
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j < P.natDegree + 1
      · rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm])
          (fun hmem ↦ absurd (Finset.mem_range.mpr hj) hmem)]
        simp only [ite_true]
        exact (Int.mul_ediv_cancel' (hP_dvd j)).symm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
          Finset.sum_eq_zero (fun i hi ↦ by
            have := Finset.mem_range.mp hi; simp [show j ≠ i by omega]), mul_zero]
    simp only [pow_one, Nat.sub_self, pow_zero]
    rw [← hPQ]
    simp [P, f]
  | succ k hk1 ih =>
    obtain ⟨Q, hQ⟩ := ih
    let A : ℤ := (a : ℤ) ^ (p ^ (k - 1))
    have hred_eq :
        reduceModPow p (uPoly a ^ (p ^ (k + 1))) =
          reduceModPow p ((Polynomial.C A + Polynomial.C (p ^ k : ℤ) * Q) ^ p) := by
      rw [pow_succ, pow_mul, reduceModPow_pow hp.pos, hQ]
    have hsum_div : Polynomial.C (p ^ (k + 1) : ℤ) ∣
        ∑ i ∈ Finset.Ico 1 (p + 1),
          (Polynomial.C (p ^ k : ℤ) * Q) ^ i * Polynomial.C A ^ (p - i) *
            ((p.choose i : ℕ) : Polynomial ℤ) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [show (Polynomial.C (p ^ k : ℤ) * Q) ^ i * Polynomial.C A ^ (p - i) *
            ((p.choose i : ℕ) : Polynomial ℤ) =
          Polynomial.C ((p ^ k : ℤ) ^ i * (p.choose i : ℤ)) *
            (Q ^ i * Polynomial.C (A ^ (p - i))) by
        rw [mul_pow, ← map_pow, ← map_pow, ← map_natCast Polynomial.C, map_mul, map_pow]; ring]
      refine dvd_mul_of_dvd_left (map_dvd Polynomial.C ?_) _
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi.2) with hip | hip
      · rw [hip, ← pow_mul]
        exact (pow_dvd_pow (p : ℤ) (by have := hp.two_le; nlinarith : k + 1 ≤ k * p)).trans
          (dvd_mul_right _ _)
      · have hch : (p : ℤ) ∣ (p.choose i : ℤ) := by
          exact_mod_cast hp.dvd_choose_self (by omega) hip
        have hpk : (p ^ k : ℤ) ∣ (p ^ k : ℤ) ^ i := by simpa using pow_dvd_pow (p ^ k : ℤ) hi.1
        rw [pow_succ']
        exact (mul_dvd_mul hch hpk).trans (by rw [mul_comm])
    obtain ⟨R, hR⟩ := hsum_div
    have hexp :
        (Polynomial.C A + Polynomial.C (p ^ k : ℤ) * Q) ^ p =
          Polynomial.C (A ^ p) + Polynomial.C (p ^ (k + 1) : ℤ) * R := by
      rw [add_comm (Polynomial.C A), add_pow]
      have hsplit : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_zero, one_mul, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, ← map_pow, hR]
    rw [hred_eq, hexp, reduceModPow_C_add_C_mul hp.pos]
    refine ⟨reduceModPow p R, ?_⟩
    have hA : A ^ p = (a : ℤ) ^ (p ^ ((k + 1) - 1)) := by
      simp only [A, Nat.add_sub_cancel, ← pow_mul]
      congr 1; nth_rewrite 2 [← pow_one p]; rw [← pow_add, Nat.sub_add_cancel hk1]
    rw [hA]

private noncomputable def evalUnivar {n : ℕ} (i : Fin n) (P : Polynomial ℤ) :
    MvPolynomial (Fin n) ℤ :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) P

private lemma aeval_evalUnivar {n : ℕ} {K : Type*} [CommRing K] (f : Fin n → K)
    (i : Fin n) (P : Polynomial ℤ) :
    MvPolynomial.aeval f (evalUnivar i P) = P.eval₂ (Int.castRingHom K) (f i) := by
  rw [evalUnivar, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

private lemma phiPoly_eval₂_zeta_pow {p : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (j : Fin p) :
    (phiPoly p).eval₂ (Int.castRingHom ℂ) (ζ ^ (j : ℕ)) = if j = 0 then (p : ℂ) else 0 := by
  rw [phiPoly, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X]
  by_cases hj : j = 0
  · subst hj; simp
  · rw [ite_eq_right hj]
    have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
    have hmul : (ζ ^ (j : ℕ) - 1) * ∑ r ∈ Finset.range p, (ζ ^ (j : ℕ)) ^ r = 0 := by
      rw [mul_geom_sum, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hj_pos.ne' j.isLt))

private lemma prod_uPoly_eval₂_zeta_pow {p a : ℕ} [NeZero p] (hp : p.Prime) (ha1 : 1 ≤ a)
    (hap : a < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ j : Fin p, (uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (j : ℕ)) = (a : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  let ua : (ZMod p)ˣ := ZMod.unitOfCoprime a
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 hap)).symm
  let e : (ZMod p)ˣ ≃ {j : Fin p // j ≠ 0} :=
    { toFun := fun u ↦ ⟨⟨(u : ZMod p).val, ZMod.val_lt _⟩, fun h ↦ Units.ne_zero u (by
        have h0 : (u : ZMod p).val = 0 := by simpa using congrArg Fin.val h
        rw [← ZMod.natCast_zmod_val (u : ZMod p), h0]; simp)⟩
      invFun := fun j ↦ ZMod.unitOfCoprime j.1.val
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
          (Nat.pos_of_ne_zero (fun h ↦ j.2 (Fin.ext h))) j.1.isLt)).symm
      left_inv := fun u ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp [Nat.mod_eq_of_lt j.1.isLt] }
  have hprod_ne : ∏ u : (ZMod p)ˣ, (1 - ζ ^ (u : ZMod p).val) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro u _
    have hu_pos : 0 < (u : ZMod p).val := Nat.pos_of_ne_zero (fun h ↦ Units.ne_zero u
      (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h]; simp))
    exact sub_ne_zero.mpr (Ne.symm (hζ.pow_ne_one_of_pos_of_lt hu_pos.ne' (ZMod.val_lt _)))
  have hmul_eq (u : (ZMod p)ˣ) :
      (1 - ζ ^ (u : ZMod p).val) *
          (uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (u : ZMod p).val) =
        1 - ζ ^ ((u * ua : (ZMod p)ˣ) : ZMod p).val := by
    rw [uPoly, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [mul_neg_geom_sum, ← pow_mul]
    congr 1
    exact pow_eq_pow_of_modEq
      (by rw [← ZMod.natCast_eq_natCast_iff]; simp [ua]) hζ.pow_eq_one
  have hprod_units :
      ∏ u : (ZMod p)ˣ, (uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (u : ZMod p).val) = 1 := by
    have hmul_prod :
        (∏ u : (ZMod p)ˣ, (1 - ζ ^ (u : ZMod p).val)) *
            (∏ u : (ZMod p)ˣ, (uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (u : ZMod p).val)) =
          ∏ u : (ZMod p)ˣ, (1 - ζ ^ (u : ZMod p).val) := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun u _ ↦ hmul_eq u]
      exact Fintype.prod_equiv (Equiv.mulRight ua) _ _ fun _ ↦ rfl
    exact mul_left_cancel₀ hprod_ne (hmul_prod.trans (mul_one _).symm)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ (0 : Fin p),
    ← Fintype.prod_equiv e (fun u ↦ (uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (u : ZMod p).val))
      (fun j ↦ (uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (j.1 : ℕ))) (fun _ ↦ rfl),
    hprod_units, mul_one]
  simp [uPoly]

private noncomputable def buildF (n p a : ℕ) (hn : 0 < n) (Q : ℕ → Polynomial ℤ) :
    ℕ → MvPolynomial (Fin n) ℤ
  | 0 => 0
  | 1 => evalUnivar ⟨0, hn⟩ (uPoly a)
  | k + 2 =>
    let r := k + 1
    if hr : r < n then
      buildF n p a hn Q (k + 1) +
        (∏ j : Fin r, evalUnivar ⟨j.1, j.2.trans hr⟩ (phiPoly p)) * evalUnivar ⟨r, hr⟩ (Q r)
    else buildF n p a hn Q (k + 1)

private lemma card_subtype_gt (n k : ℕ) :
    Fintype.card {i : Fin n // k < (i : ℕ)} = n - (k + 1) := by
  let eqvTail : {i : Fin n // k < (i : ℕ)} ≃ Fin (n - (k + 1)) :=
    { toFun := fun i ↦ ⟨i.1.1 - (k + 1), by have := i.1.isLt; have := i.2; omega⟩
      invFun := fun j ↦ ⟨⟨k + 1 + j.1, by have := j.isLt; omega⟩, by dsimp; omega⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.2; dsimp; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  rw [Fintype.card_congr eqvTail, Fintype.card_fin]

private lemma eval_buildF {n p a : ℕ} [NeZero p] (hp : p.Prime) (hn : 0 < n) (ha1 : 1 ≤ a)
    (hap : a < p) (Q : ℕ → Polynomial ℤ)
    (hQ : ∀ k : ℕ, 1 ≤ k → reduceModPow p (uPoly a ^ (p ^ k)) =
      Polynomial.C ((a : ℤ) ^ (p ^ (k - 1))) + Polynomial.C (p ^ k : ℤ) * Q k)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    (∀ v : Fin n → Fin p, (∀ i : Fin n, (i : ℕ) < n → v i = 0) →
      MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q n) =
        ((a : ℤ) : ℂ) ^ (p ^ (n - 1))) ∧
    (∏ v : Fin n → Fin p,
      MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q n) =
        ((a : ℤ) : ℂ) ^ (p ^ (n - 1))) := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (∀ v : Fin n → Fin p, (∀ i : Fin n, (i : ℕ) < k → v i = 0) →
        MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q k) =
          ((a : ℤ) : ℂ) ^ (p ^ (k - 1))) ∧
      (∏ v : Fin n → Fin p,
        MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q k) =
          ((a : ℤ) : ℂ) ^ (p ^ (n - 1))) from h n hn le_rfl
  intro k hk1 hkn
  induction k, hk1 using Nat.le_induction with
  | base =>
    have h0 : ∀ v : Fin n → Fin p, (∀ i : Fin n, (i : ℕ) < 1 → v i = 0) →
        MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q 1) =
          ((a : ℤ) : ℂ) ^ (p ^ (1 - 1)) := by
      intro v hv
      rw [buildF, aeval_evalUnivar, hv ⟨0, hn⟩ (by simp)]
      simp [uPoly]
    refine ⟨h0, ?_⟩
    let i0 : Fin n := ⟨0, hn⟩
    let eqv : (Fin n → Fin p) ≃ Fin p × ({i : Fin n // i ≠ i0} → Fin p) :=
      { toFun := fun v ↦ (v i0, fun i ↦ v i.1)
        invFun := fun cw i ↦ if h : i = i0 then cw.1 else cw.2 ⟨i, h⟩
        left_inv := fun v ↦ by ext i; by_cases h : i = i0 <;> simp [h]
        right_inv := fun cw ↦ Prod.ext (by simp) (funext fun x ↦ by simp [x.2]) }
    rw [Fintype.prod_equiv eqv _ (fun cw ↦ (uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (cw.1 : ℕ)))
      (fun v ↦ by rw [buildF, aeval_evalUnivar]; rfl), Fintype.prod_prod_type]
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin]
    rw [Finset.prod_pow, prod_uPoly_eval₂_zeta_pow hp ha1 hap hζ]
    push_cast; rfl
  | succ k hk1 ih =>
    have hkn_lt : k < n := by omega
    obtain ⟨ih_zero, ih_prod⟩ := ih hkn_lt.le
    have hstep_val (v : Fin n → Fin p) :
        MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q (k + 1)) =
          if ∀ i : Fin n, (i : ℕ) < k → v i = 0 then
            ((uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (v ⟨k, hkn_lt⟩ : ℕ))) ^ (p ^ k)
          else MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q k) := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hbuild :
          buildF n p a hn Q (k + 1) =
            buildF n p a hn Q k +
              (∏ j : Fin k, evalUnivar ⟨j.1, j.2.trans hkn_lt⟩ (phiPoly p)) *
                evalUnivar ⟨k, hkn_lt⟩ (Q k) := by
        subst hk'; simp [buildF, hkn_lt]
      rw [hbuild, map_add, map_mul, map_prod]
      simp_rw [aeval_evalUnivar, phiPoly_eval₂_zeta_pow hζ]
      split_ifs with hv
      · rw [show (∏ j : Fin k, (if v ⟨j.1, j.2.trans hkn_lt⟩ = 0 then (p : ℂ) else 0)) =
            (p : ℂ) ^ k by
          trans ∏ _j : Fin k, (p : ℂ)
          · exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hv ⟨j.1, j.2.trans hkn_lt⟩ j.2)
          · simp, ih_zero v hv]
        have hpow_z : (ζ ^ (v ⟨k, hkn_lt⟩ : ℕ)) ^ p = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        have heval := congrArg (fun P : Polynomial ℤ ↦
          P.eval₂ (Int.castRingHom ℂ) (ζ ^ (v ⟨k, hkn_lt⟩ : ℕ))) (hQ k hk1)
        rw [reduceModPow_eval₂ _ hpow_z, Polynomial.eval₂_pow] at heval
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast] at heval
        exact heval.symm
      · push Not at hv
        obtain ⟨i0, hi0_lt, hi0_ne⟩ := hv
        rw [Finset.prod_eq_zero (Finset.mem_univ (⟨i0.1, hi0_lt⟩ : Fin k)) (ite_eq_right hi0_ne),
          zero_mul, add_zero]
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [hstep_val v, ite_eq_left (fun i hi ↦ hv i (Nat.lt_succ_of_lt hi)),
        hv ⟨k, hkn_lt⟩ (Nat.lt_succ_self k)]
      simp [uPoly]
    · rw [← ih_prod]
      classical
      let pred : (Fin n → Fin p) → Prop := fun v ↦ ∀ i : Fin n, (i : ℕ) < k → v i = 0
      have hcompl :
          ∏ v ∈ Finset.univ.filter (fun v ↦ ¬ pred v),
              MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q (k + 1)) =
            ∏ v ∈ Finset.univ.filter (fun v ↦ ¬ pred v),
              MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q k) :=
        Finset.prod_congr rfl fun v hv ↦ by
          rw [hstep_val v, ite_eq_right (Finset.mem_filter.mp hv).2]
      let evalK1 : (Fin n → Fin p) → ℂ :=
        fun v ↦ MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q (k + 1))
      let evalK : (Fin n → Fin p) → ℂ :=
        fun v ↦ MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) (buildF n p a hn Q k)
      let eqvS : {v : Fin n → Fin p // pred v} ≃
          Fin p × ({i : Fin n // k < (i : ℕ)} → Fin p) :=
        { toFun := fun v ↦ (v.1 ⟨k, hkn_lt⟩, fun i ↦ v.1 i.1)
          invFun := fun cw ↦ ⟨fun i ↦
            if h1 : (i : ℕ) < k then 0 else if h2 : (i : ℕ) = k then cw.1 else cw.2 ⟨i, by omega⟩,
            fun i hi ↦ by simp [hi]⟩
          left_inv := fun v ↦ by
            ext i
            rcases lt_trichotomy (i : ℕ) k with hlt | heq | hgt
            · simp [hlt, v.2 i hlt]
            · have hieq : i = ⟨k, hkn_lt⟩ := Fin.ext heq; subst hieq; simp
            · simp [not_lt_of_gt hgt, hgt.ne']
          right_inv := fun cw ↦
            Prod.ext (by simp) (funext fun x ↦ by simp [not_lt_of_gt x.2, x.2.ne']) }
      have hmain :
          (∏ v ∈ Finset.univ.filter pred, evalK1 v) =
            ∏ v ∈ Finset.univ.filter pred, evalK v := by
        have hsub1 : ∏ v ∈ Finset.univ.filter pred, evalK1 v =
            ∏ v : {v : Fin n → Fin p // pred v}, evalK1 v.1 :=
          Finset.prod_subtype (Finset.univ.filter pred) (p := pred) (by simp) evalK1
        have hsub2 : ∏ v ∈ Finset.univ.filter pred, evalK v =
            ∏ v : {v : Fin n → Fin p // pred v}, evalK v.1 :=
          Finset.prod_subtype (Finset.univ.filter pred) (p := pred) (by simp) evalK
        rw [hsub1, hsub2]
        have hlhs_S : ∏ v : {v : Fin n → Fin p // pred v}, evalK1 v.1 =
            ((a : ℤ) : ℂ) ^ (p ^ (n - 1)) := by
          rw [Fintype.prod_equiv eqvS _ (fun cw ↦
              ((uPoly a).eval₂ (Int.castRingHom ℂ) (ζ ^ (cw.1 : ℕ))) ^ (p ^ k))
            (fun v ↦ by dsimp only [evalK1]; rw [hstep_val v.1, ite_eq_left v.2]; rfl),
            Fintype.prod_prod_type]
          dsimp only
          simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            card_subtype_gt]
          rw [Finset.prod_pow, Finset.prod_pow, prod_uPoly_eval₂_zeta_pow hp ha1 hap hζ,
            ← pow_mul, ← pow_add, show k + (n - (k + 1)) = n - 1 by omega]
          push_cast; rfl
        have hrhs_S : ∏ v : {v : Fin n → Fin p // pred v}, evalK v.1 =
            ((a : ℤ) : ℂ) ^ (p ^ (n - 1)) := by
          simp_rw [show ∀ v : {v : Fin n → Fin p // pred v}, evalK v.1 =
              ((a : ℤ) : ℂ) ^ (p ^ (k - 1)) from fun v ↦ ih_zero v.1 v.2,
            Finset.prod_const, Finset.card_univ]
          rw [Fintype.card_congr eqvS, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
            Fintype.card_fin, card_subtype_gt, ← pow_mul, ← pow_succ', ← pow_add,
            show k - 1 + (n - (k + 1) + 1) = n - 1 by omega]
        rw [hlhs_S, hrhs_S]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ pred,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ pred evalK,
        hcompl, hmain]

private lemma pow_prime_pow_modEq_one {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hz : z ≡ 1 [ZMOD (p : ℤ)]) (k : ℕ) :
    z ^ (p ^ k) ≡ 1 [ZMOD (p ^ (k + 1) : ℤ)] := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    conv_lhs => rw [pow_succ, pow_mul]
    rw [Int.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp ih.symm
    have hpow : (z ^ (p ^ k)) ^ p =
        1 + ∑ i ∈ Finset.Ico 1 (p + 1),
          ((p ^ (k + 1) : ℤ) * c) ^ i * ((p.choose i : ℕ) : ℤ) := by
      rw [hc, add_comm 1, add_pow]
      have hsplit : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [hpow, sub_add_cancel_left, dvd_neg]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [mul_pow]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi.2) with hip | hip
    · have hdvd_p : (p ^ (k + 2) : ℤ) ∣ ((p ^ (k + 1) : ℤ)) ^ p := by
        rw [← pow_mul]
        exact_mod_cast pow_dvd_pow p (by have := hp.two_le; nlinarith : k + 2 ≤ (k + 1) * p)
      rw [hip]; exact hdvd_p.trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · have hch : (p : ℤ) ∣ ((p.choose i : ℕ) : ℤ) := by
        exact_mod_cast hp.dvd_choose_self (by omega) hip
      have hmul : (p ^ (k + 2) : ℤ) ∣ (p ^ (k + 1) : ℤ) ^ i * ((p.choose i : ℕ) : ℤ) := by
        rw [pow_succ]; exact mul_dvd_mul (by simpa using pow_dvd_pow (p ^ (k + 1) : ℤ) hi.1) hch
      rw [show ((p ^ (k + 1) : ℤ) ^ i * c ^ i) * ((p.choose i : ℕ) : ℤ) =
        ((p ^ (k + 1) : ℤ) ^ i * ((p.choose i : ℕ) : ℤ)) * c ^ i by ring]
      exact dvd_mul_of_dvd_left hmul _

private lemma zmod_unit_and_ne_zero_of_pow_eq_one {p n : ℕ} [NeZero p] (hp : p.Prime)
    (hn : 0 < n) {m : ℤ} (hm : (m : ZMod (p ^ n)) ^ (p - 1) = 1) :
    IsUnit (m : ZMod (p ^ n)) ∧ (m : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hm_unit : IsUnit (m : ZMod (p ^ n)) := by
    refine IsUnit.of_mul_eq_one ((m : ZMod (p ^ n)) ^ (p - 2)) ?_
    rw [← pow_succ', show p - 2 + 1 = p - 1 by have := hp.two_le; omega, hm]
  have hm_ne : (m : ZMod p) ≠ 0 := by
    simpa using (hm_unit.map (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p))).ne_zero
  exact ⟨hm_unit, hm_ne⟩

private lemma modEq_val_pow_prime_pow {p n : ℕ} [NeZero p] (hp : p.Prime) (hn : 0 < n)
    {m : ℤ} (hm : (m : ZMod (p ^ n)) ^ (p - 1) = 1) :
    m ≡ ((m : ZMod p).val : ℤ) ^ (p ^ (n - 1)) [ZMOD (p ^ n : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hm_unit, hm_modp_ne⟩ := zmod_unit_and_ne_zero_of_pow_eq_one hp hn hm
  let a : ℕ := (m : ZMod p).val
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h ↦ hm_modp_ne (by
    rw [← ZMod.natCast_zmod_val (m : ZMod p)]; simp [a, h]))
  have ha_cop : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 (ZMod.val_lt _))).symm
  let ua : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime a (ha_cop.pow_right n)
  let um : (ZMod (p ^ n))ˣ := hm_unit.unit
  let u : (ZMod (p ^ n))ˣ := um * (ua ^ (p ^ (n - 1)))⁻¹
  let z : ℤ := ((u : ZMod (p ^ n)).val : ℤ)
  have hz_modp : z ≡ 1 [ZMOD (p : ℤ)] := by
    let castU : (ZMod (p ^ n))ˣ →* (ZMod p)ˣ :=
      Units.map (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)).toMonoidHom
    rw [← ZMod.intCast_eq_intCast_iff,
      show (z : ZMod p) = ((castU u : (ZMod p)ˣ) : ZMod p) by simp [z, castU]]
    dsimp only [u]
    rw [map_mul, map_inv, map_pow, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
    have ha_pow_p (k : ℕ) : (a : ZMod p) ^ (p ^ k) = (a : ZMod p) := by
      induction k with
      | zero => simp
      | succ k ihk => rw [pow_succ, pow_mul, ihk, ZMod.pow_card]
    simp only [castU, um, ua, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      IsUnit.unit_spec, ZMod.coe_unitOfCoprime, map_intCast, map_natCast, ha_pow_p]
    dsimp only [a]
    rw [ZMod.natCast_zmod_val (m : ZMod p), Int.cast_one]
    exact mul_inv_cancel₀ hm_modp_ne
  have hz_pow : z ^ (p ^ (n - 1)) ≡ 1 [ZMOD (p ^ n : ℤ)] := by
    simpa [Nat.sub_add_cancel hn] using pow_prime_pow_modEq_one hp hz_modp (n - 1)
  have hu_pow_pn : u ^ (p ^ (n - 1)) = 1 :=
    Units.ext (by
      simpa [z] using (ZMod.intCast_eq_intCast_iff (z ^ (p ^ (n - 1))) 1 (p ^ n)).mpr hz_pow)
  have hu_pow_p1 : u ^ (p - 1) = 1 := by
    rw [mul_pow, inv_pow, ← pow_mul,
      show p ^ (n - 1) * (p - 1) = Nat.totient (p ^ n) from (Nat.totient_prime_pow hp hn).symm,
      ZMod.pow_totient ua, inv_one, mul_one]
    exact Units.ext (by simpa [um] using hm)
  have hcop_ord : Nat.Coprime (p - 1) (p ^ (n - 1)) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos Nat.one_pos))).symm.pow_right (n - 1)
  have hu_one : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp
    (hcop_ord ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_pow_p1)
      (orderOf_dvd_of_pow_eq_one hu_pow_pn)))
  have hum_eq : (um : ZMod (p ^ n)) = (ua : ZMod (p ^ n)) ^ (p ^ (n - 1)) := by
    rw [mul_inv_eq_one.mp hu_one, Units.val_pow_eq_pow_val]
  exact (ZMod.intCast_eq_intCast_iff m ((a : ℤ) ^ (p ^ (n - 1))) (p ^ n)).mp
    (by simpa [um, ua] using hum_eq)

/-- **DeSilva–Pinner sufficiency**: for any prime `p`, every integer `m` satisfying
`m ^ (p - 1) ≡ 1 [MOD p ^ n]` lies in the integral group determinant image of the elementary
abelian `p`-group `Fin n → Multiplicative (ZMod p)`. -/
theorem mem_intGroupDetImage_elemAbelian_of_pow_sub_one_eq_one {p n : ℕ} [NeZero p]
    (hp : p.Prime) {m : ℤ} (hm : (m : ZMod (p ^ n)) ^ (p - 1) = 1) :
    m ∈ intGroupDetImage (Fin n → Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [PaperLib.MvPolynomial.intGroupDetImage_fin_elemAbelian_eq_range n p]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨MvPolynomial.C m, ?_⟩
    rw [PaperLib.MvPolynomial.elemAbelianGroupDet_def, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one, PaperLib.MonoidAlgebra.groupDet_single_one]
    simp
  obtain ⟨_, hm_modp_ne⟩ := zmod_unit_and_ne_zero_of_pow_eq_one hp hn hm
  let a : ℕ := (m : ZMod p).val
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h ↦ hm_modp_ne (by
    rw [← ZMod.natCast_zmod_val (m : ZMod p)]; simp [a, h]))
  have hap : a < p := ZMod.val_lt _
  have hQ : ∀ k : ℕ, ∃ Q : Polynomial ℤ, 1 ≤ k →
      reduceModPow p (uPoly a ^ (p ^ k)) =
        Polynomial.C ((a : ℤ) ^ (p ^ (k - 1))) + Polynomial.C (p ^ k : ℤ) * Q := fun k ↦ by
    by_cases hk : 1 ≤ k
    · obtain ⟨Q, hQ⟩ := exists_reduceModPow_uPoly_pow (a := a) hp k hk; exact ⟨Q, fun _ ↦ hQ⟩
    · exact ⟨0, fun hk' ↦ absurd hk' hk⟩
  choose Q hQ using hQ
  let Fn := buildF n p a hn Q n
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨hFn_zero, hFn_prod⟩ := eval_buildF hp hn ha1 hap Q hQ hζ
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp (modEq_val_pow_prime_pow hp hn hm).symm
  let F : MvPolynomial (Fin n) ℤ :=
    Fn + MvPolynomial.C c * ∏ i : Fin n, evalUnivar i (phiPoly p)
  refine ⟨F, ?_⟩
  apply Int.cast_injective (α := ℂ)
  rw [PaperLib.MvPolynomial.intCast_elemAbelianGroupDet_eq_prod_of_isPrimitiveRoot hζ F]
  have hF_eval (v : Fin n → Fin p) :
      MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) F =
        if v = 0 then (m : ℂ) else MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) Fn := by
    simp only [F, map_add, map_mul, map_prod, map_intCast, eq_intCast]
    simp_rw [aeval_evalUnivar, phiPoly_eval₂_zeta_pow hζ]
    by_cases hv : v = 0
    · subst hv
      have hphi_pn : (∏ i : Fin n, if (0 : Fin n → Fin p) i = 0 then (p : ℂ) else 0) =
          (p : ℂ) ^ n := by simp
      rw [ite_eq_left rfl, hphi_pn, hFn_zero 0 (fun _ _ ↦ rfl),
        show (m : ℂ) = ((a : ℤ) : ℂ) ^ (p ^ (n - 1)) + (c : ℂ) * (p : ℂ) ^ n by
          exact_mod_cast (by linarith [hc] : m = (a : ℤ) ^ (p ^ (n - 1)) + c * (p ^ n : ℤ))]
    · rw [ite_eq_right hv]
      obtain ⟨i0, hi0⟩ : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0), mul_zero, add_zero]
  simp_rw [hF_eval]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → Fin p)), ite_eq_left rfl,
    Finset.prod_congr rfl fun v hv ↦ ite_eq_right (Finset.mem_erase.mp hv).1]
  have ha_ne0 : ((a : ℤ) : ℂ) ^ (p ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr (by omega))
  have htail_one :
      ∏ v ∈ Finset.univ.erase (0 : Fin n → Fin p),
          MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) Fn = 1 := by
    have hsplit_Fn := hFn_prod
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → Fin p)),
      hFn_zero 0 (fun _ _ ↦ rfl)] at hsplit_Fn
    exact mul_left_cancel₀ ha_ne0 (hsplit_Fn.trans (mul_one _).symm)
  rw [htail_one, mul_one]

end DeSilvaPinnerSufficiency

section DeSilvaPinnerCharacterizations

/-- **DeSilva–Pinner characterization** of the `p`-coprime integral group determinant image of
`Fin n → Multiplicative (ZMod p)` for an odd prime `p`. -/
theorem intGroupDetImage_elemAbelian_inter_not_dvd {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    {m : ℤ | m ∈ intGroupDetImage (Fin n → Multiplicative (ZMod p)) ∧ ¬ (p : ℤ) ∣ m} =
      {m : ℤ | ¬ (p : ℤ) ∣ m ∧ (m : ZMod (p ^ n)) ^ (p - 1) = 1} := by
  ext m
  refine ⟨fun ⟨hm, hndvd⟩ ↦ ⟨hndvd,
      pow_sub_one_eq_one_of_mem_intGroupDetImage_elemAbelian hp hp2 hm hndvd⟩,
    fun ⟨hndvd, hpow⟩ ↦ ⟨mem_intGroupDetImage_elemAbelian_of_pow_sub_one_eq_one hp hpow, hndvd⟩⟩

/-- For `0 < n` and an odd prime `p`, the `p`-coprime integral group determinant image of
`Fin n → Multiplicative (ZMod p)` is `{m : ℤ | (m : ZMod (p ^ n)) ^ (p - 1) = 1}`. -/
theorem intGroupDetImage_elemAbelian_inter_not_dvd_of_pos {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 0 < n) :
    {m : ℤ | m ∈ intGroupDetImage (Fin n → Multiplicative (ZMod p)) ∧ ¬ (p : ℤ) ∣ m} =
      {m : ℤ | (m : ZMod (p ^ n)) ^ (p - 1) = 1} := by
  rw [intGroupDetImage_elemAbelian_inter_not_dvd hp hp2]
  ext m
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  have hne0 : (m : ZMod p) ≠ 0 := (zmod_unit_and_ne_zero_of_pow_eq_one hp hn h).2
  exact fun hdvd ↦ hne0 ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd)

/-- For an odd prime `p`, the `p`-coprime integral group determinant image of
`Multiplicative (ZMod p) × Multiplicative (ZMod p)` is
`{m : ℤ | (m : ZMod (p ^ 2)) ^ (p - 1) = 1}`. -/
theorem intGroupDetImage_prod_zmod_inter_not_dvd {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    {m : ℤ |
      m ∈ intGroupDetImage (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∧
        ¬ (p : ℤ) ∣ m} =
      {m : ℤ | (m : ZMod (p ^ 2)) ^ (p - 1) = 1} := by
  have himg :
      intGroupDetImage (Multiplicative (ZMod p) × Multiplicative (ZMod p)) =
        intGroupDetImage (Fin 2 → Multiplicative (ZMod p)) := by
    rw [PaperLib.MvPolynomial.intGroupDetImage_prod_zmod_eq_range,
      PaperLib.MvPolynomial.intGroupDetImage_fin_elemAbelian_eq_range]
    ext d
    simp [PaperLib.MvPolynomial.biPolyGroupDet_eq_elemAbelianGroupDet]
  rw [himg]
  exact intGroupDetImage_elemAbelian_inter_not_dvd_of_pos hp hp2 (by decide)

end DeSilvaPinnerCharacterizations

end PaperLib.Group

namespace PaperLib.MvPolynomial

section MossinghoffPinner

open scoped PaperLib.Cyclotomic

private noncomputable def lineRep (p : ℕ) : Option (ZMod p) → ZMod p × ZMod p
  | .none => (0, 1)
  | .some k => (1, k)

private noncomputable def lineEquiv (p : ℕ) (hp : p.Prime) :
    Option (ZMod p) × (ZMod p)ˣ ≃ {w : ZMod p × ZMod p // w ≠ 0} :=
  have : Fact p.Prime := ⟨hp⟩
  { toFun := fun ⟨ℓ, u⟩ ↦ match ℓ with
      | .none => ⟨(0, (u : ZMod p)), fun h ↦ Units.ne_zero u (congrArg Prod.snd h)⟩
      | .some k => ⟨((u : ZMod p), (u : ZMod p) * k), fun h ↦
          Units.ne_zero u (congrArg Prod.fst h)⟩
    invFun := fun w ↦
      if hx : w.1.1 = 0 then
        (.none, (Ne.isUnit (fun hy0 ↦ w.2 (Prod.ext hx hy0))).unit)
      else (.some (w.1.2 * w.1.1⁻¹), (Ne.isUnit hx).unit)
    left_inv := fun ⟨ℓ, u⟩ ↦ by
      cases ℓ with
      | none =>
        dsimp only; rw [dite_eq_left rfl]; exact Prod.ext rfl (Units.ext rfl)
      | some k =>
        dsimp only; rw [dite_eq_right (Units.ne_zero u)]
        exact Prod.ext (congrArg Option.some
          (by rw [mul_comm (u : ZMod p) k, mul_assoc, mul_inv_cancel₀ (Units.ne_zero u), mul_one]))
          (Units.ext rfl)
    right_inv := fun w ↦ by
      ext1; dsimp only
      by_cases hx : w.1.1 = 0
      · rw [dite_eq_left hx]; exact Prod.ext hx.symm rfl
      · rw [dite_eq_right hx]; dsimp only; rw [IsUnit.unit_spec]
        exact Prod.ext rfl (by rw [mul_comm w.1.1, mul_assoc, inv_mul_cancel₀ hx, mul_one]) }

private lemma lineEquiv_modEq (p : ℕ) (hp : p.Prime)
    (ℓ : Option (ZMod p)) (u : (ZMod p)ˣ) :
    ((lineEquiv p hp (ℓ, u)).1.1.val ≡ (u : ZMod p).val * (lineRep p ℓ).1.val [MOD p]) ∧
      ((lineEquiv p hp (ℓ, u)).1.2.val ≡ (u : ZMod p).val * (lineRep p ℓ).2.val [MOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  cases ℓ <;> simp [lineEquiv, lineRep]

private noncomputable def evalCyclo (p a b : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    TauCeti.Cyclotomic p :=
  MvPolynomial.aeval ![TauCeti.Cyclotomic.zeta p ^ a, TauCeti.Cyclotomic.zeta p ^ b] F

private lemma norm_one_sub_zeta {p : ℕ} [NeZero p] (hp : p.Prime) :
    Algebra.norm ℤ (1 - TauCeti.Cyclotomic.zeta p) = p := by
  have : Fact p.Prime := ⟨hp⟩
  apply Int.cast_injective (α := ℂ)
  rw [PaperLib.Cyclotomic.intCast_norm_complex]
  simp_rw [show ∀ u : (ZMod p)ˣ, TauCeti.Cyclotomic.complexEmbedding
      (PaperLib.Cyclotomic.unitRingEquiv u (1 - TauCeti.Cyclotomic.zeta p)) =
      1 - TauCeti.Cyclotomic.complexRoot p ^ (u : ZMod p).val from fun u ↦ by
    rw [map_sub, map_one, PaperLib.Cyclotomic.unitRingEquiv_zeta, map_sub, map_one, map_pow,
      TauCeti.Cyclotomic.complexEmbedding_zeta]]
  let f : (ZMod p)ˣ → ℂ := fun u ↦ TauCeti.Cyclotomic.complexRoot p ^ (u : ZMod p).val
  have hprod :
      ∏ u : (ZMod p)ˣ, (1 - TauCeti.Cyclotomic.complexRoot p ^ (u : ZMod p).val) =
        ∏ η ∈ primitiveRoots p ℂ, (1 - η) := by
    refine Finset.prod_bij (fun u _ ↦ f u)
      (fun u _ ↦ (mem_primitiveRoots hp.pos).mpr
        ((TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := p)).pow_of_coprime _
          (ZMod.val_coe_unit_coprime u)))
      (fun u₁ _ u₂ _ h ↦ Units.ext (ZMod.val_injective p
        ((TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := p)).pow_inj
          (ZMod.val_lt _) (ZMod.val_lt _) h)))
      (fun η hη ↦ ?_) (fun _ _ ↦ rfl)
    rw [mem_primitiveRoots hp.pos] at hη
    obtain ⟨k, hk_lt, hk_eq⟩ :=
      (TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := p)).eq_pow_of_pow_eq_one hη.pow_eq_one
    have hk_cop : k.Coprime p :=
      ((TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := p)).pow_iff_coprime hp.pos k).mp
        (hk_eq ▸ hη)
    let u := ZMod.unitOfCoprime k hk_cop
    exact ⟨u, Finset.mem_univ u, by
      simpa [f, u, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt] using hk_eq⟩
  rw [hprod]
  have heval := congrArg (Polynomial.eval (1 : ℂ))
    (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots
      (TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := p)))
  rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at heval
  simpa using heval.symm

private lemma prod_add_pi_mul {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (x pi : R) (g : ι → R) :
    ∃ δ : R, ∏ i ∈ s, (x + pi * g i) = x ^ s.card + pi * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    rw [Finset.prod_insert ha, hδ, Finset.card_insert_of_notMem ha]
    exact ⟨g a * x ^ t.card + x * δ + pi * g a * δ, by ring⟩

private lemma one_sub_zeta_pow_dvd_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    (1 - TauCeti.Cyclotomic.zeta p) ^ (p - 1) ∣ (p : TauCeti.Cyclotomic p) := by
  have : Fact p.Prime := ⟨hp⟩
  let R := TauCeti.Cyclotomic p
  let ζ : R := TauCeti.Cyclotomic.zeta p
  obtain ⟨u, hu⟩ := (PaperLib.Cyclotomic.isPrimitiveRoot_zeta p).associated_sub_one_pow_prime
  have hpow : (ζ - 1) ^ (p - 1) = (-1 : R) ^ (p - 1) * (1 - ζ) ^ (p - 1) := by
    rw [← mul_pow, neg_one_mul, neg_sub]
  refine ⟨(-1 : R) ^ (p - 1) * (u : R), ?_⟩
  rw [← mul_assoc, mul_comm ((1 - ζ) ^ (p - 1)), ← hpow, hu]

private lemma one_sub_zeta_dvd_intCast_iff {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℤ) :
    1 - TauCeti.Cyclotomic.zeta p ∣ (k : TauCeti.Cyclotomic p) ↔ (p : ℤ) ∣ k := by
  let R := TauCeti.Cyclotomic p
  let π : R := 1 - TauCeti.Cyclotomic.zeta p
  have hpi_dvd_p : π ∣ (p : R) :=
    (dvd_pow_self π (Nat.sub_ne_zero_of_lt hp.one_lt)).trans (one_sub_zeta_pow_dvd_prime hp)
  refine ⟨fun hk ↦ ?_, fun hpk ↦ hpi_dvd_p.trans (map_dvd (Int.castRingHom R) hpk)⟩
  have hnorm : Algebra.norm ℤ π ∣ Algebra.norm ℤ (k : R) := map_dvd (Algebra.norm ℤ) hk
  rw [norm_one_sub_zeta hp, show Algebra.norm ℤ (k : R) = k ^ (p - 1) by
    change Algebra.norm ℤ (algebraMap ℤ R k) = k ^ (p - 1)
    rw [Algebra.norm_algebraMap, PaperLib.Cyclotomic.finrank_int, Nat.totient_prime hp]] at hnorm
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hnorm

private lemma one_sub_zeta_dvd_iff_dvd_norm {p : ℕ} [NeZero p] (hp : p.Prime)
    (α : TauCeti.Cyclotomic p) :
    1 - TauCeti.Cyclotomic.zeta p ∣ α ↔ (p : ℤ) ∣ Algebra.norm ℤ α := by
  have : Fact p.Prime := ⟨hp⟩
  let R := TauCeti.Cyclotomic p
  let ζ : R := TauCeti.Cyclotomic.zeta p
  let π : R := 1 - ζ
  refine ⟨fun hα ↦ by simpa [norm_one_sub_zeta hp] using map_dvd (Algebra.norm ℤ) hα,
    fun hnorm ↦ ?_⟩
  let c : ℤ := ∑ j : Fin p.totient, α.coeff j
  have hα_decomp : ∃ β : R, α = (c : R) + π * β := by
    have hterm (j : Fin p.totient) :
        ∃ βj : R, α.coeff j • ζ ^ (j : ℕ) = (α.coeff j : R) + π * βj := by
      obtain ⟨q, hq⟩ := one_sub_dvd_one_sub_pow ζ (j : ℕ)
      refine ⟨-(α.coeff j : R) * q, ?_⟩
      rw [zsmul_eq_mul, show ζ ^ (j : ℕ) = 1 - π * q by linear_combination -hq]; ring
    choose βj hβj using hterm
    refine ⟨∑ j : Fin p.totient, βj j, ?_⟩
    calc
      α = ∑ j : Fin p.totient, α.coeff j • ζ ^ (j : ℕ) :=
            (PaperLib.Cyclotomic.sum_coeff_zsmul_zeta_pow α).symm
      _ = ∑ j : Fin p.totient, ((α.coeff j : R) + π * βj j) := Finset.sum_congr rfl fun j _ ↦ hβj j
      _ = (c : R) + π * ∑ j : Fin p.totient, βj j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [c]
  obtain ⟨β, hβ⟩ := hα_decomp
  have hunit_α (u : (ZMod p)ˣ) :
      ∃ γu : R, PaperLib.Cyclotomic.unitRingEquiv u α = (c : R) + π * γu := by
    obtain ⟨qu, hqu⟩ : ∃ qu : R, PaperLib.Cyclotomic.unitRingEquiv u π = π * qu := by
      change ∃ qu : R, PaperLib.Cyclotomic.unitRingEquiv u (1 - ζ) = π * qu
      rw [map_sub, map_one, PaperLib.Cyclotomic.unitRingEquiv_zeta]
      exact one_sub_dvd_one_sub_pow ζ (u : ZMod p).val
    exact ⟨qu * PaperLib.Cyclotomic.unitRingEquiv u β,
      by rw [hβ, map_add, map_intCast, map_mul, hqu]; ring⟩
  choose γu hγu using hunit_α
  obtain ⟨δ, hδ⟩ := prod_add_pi_mul (Finset.univ : Finset (ZMod p)ˣ) (c : R) π γu
  have hnorm_eq : (Algebra.norm ℤ α : R) = (c : R) ^ (p - 1) + π * δ := by
    rw [← PaperLib.Cyclotomic.prod_unitRingEquiv_eq_norm α]
    simp_rw [hγu]
    rw [hδ, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hpi_dvd_p : π ∣ (p : R) :=
    (dvd_pow_self π (Nat.sub_ne_zero_of_lt hp.one_lt)).trans (one_sub_zeta_pow_dvd_prime hp)
  have hpi_c_pow : π ∣ ((c ^ (p - 1) : ℤ) : R) := by
    rw [show ((c ^ (p - 1) : ℤ) : R) = (Algebra.norm ℤ α : R) - π * δ by
      push_cast; linear_combination -hnorm_eq]
    exact dvd_sub (hpi_dvd_p.trans (map_dvd (Int.castRingHom R) hnorm)) (dvd_mul_right π δ)
  have hp_dvd_c : (p : ℤ) ∣ c :=
    (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
      ((one_sub_zeta_dvd_intCast_iff hp _).mp hpi_c_pow)
  rw [hβ]
  exact dvd_add ((one_sub_zeta_dvd_intCast_iff hp c).mpr hp_dvd_c) (dvd_mul_right π β)

private lemma zeta_pow_mod_one_sub_zeta_sq (p : ℕ) (k : ℕ) :
    ∃ q : TauCeti.Cyclotomic p,
      TauCeti.Cyclotomic.zeta p ^ k =
        1 - (k : TauCeti.Cyclotomic p) * (1 - TauCeti.Cyclotomic.zeta p) +
          (1 - TauCeti.Cyclotomic.zeta p) ^ 2 * q := by
  let π : TauCeti.Cyclotomic p := 1 - TauCeti.Cyclotomic.zeta p
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (1 - π) + (k : TauCeti.Cyclotomic p), ?_⟩
    rw [pow_succ, hq, show TauCeti.Cyclotomic.zeta p = 1 - π by simp [π]]
    push_cast; ring

private lemma evalCyclo_mod_one_sub_zeta_sq (p : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    ∃ c₁ c₂ : ℤ, ∀ a b : ℕ, ∃ q : TauCeti.Cyclotomic p,
      evalCyclo p a b F =
        (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) F : TauCeti.Cyclotomic p) -
          (((a : ℤ) * c₁ + (b : ℤ) * c₂ : ℤ) : TauCeti.Cyclotomic p) *
            (1 - TauCeti.Cyclotomic.zeta p) +
          (1 - TauCeti.Cyclotomic.zeta p) ^ 2 * q := by
  let R := TauCeti.Cyclotomic p
  let π : R := 1 - TauCeti.Cyclotomic.zeta p
  induction F using MvPolynomial.induction_on with
  | C d => exact ⟨0, 0, fun a b ↦ ⟨0, by simp [evalCyclo]⟩⟩
  | add F₁ F₂ ih₁ ih₂ =>
    obtain ⟨c₁, c₂, h₁⟩ := ih₁
    obtain ⟨d₁, d₂, h₂⟩ := ih₂
    refine ⟨c₁ + d₁, c₂ + d₂, fun a b ↦ ?_⟩
    obtain ⟨q₁, hq₁⟩ := h₁ a b; obtain ⟨q₂, hq₂⟩ := h₂ a b
    refine ⟨q₁ + q₂, ?_⟩
    simp only [evalCyclo, map_add, Int.cast_add] at hq₁ hq₂ ⊢
    rw [hq₁, hq₂]; push_cast; ring
  | mul_X F i ih =>
    obtain ⟨c₁, c₂, hF⟩ := ih
    let F0 : ℤ := MvPolynomial.eval (fun _ ↦ (1 : ℤ)) F
    rw [show MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (F * MvPolynomial.X i) = F0 by simp [F0]]
    fin_cases i
    · refine ⟨c₁ + F0, c₂, fun a b ↦ ?_⟩
      obtain ⟨q₁, hq₁⟩ := hF a b; obtain ⟨q₂, hq₂⟩ := zeta_pow_mod_one_sub_zeta_sq p a
      refine ⟨q₂ * (F0 : R) - q₂ * ((a * c₁ + b * c₂ : ℤ) : R) * π +
          q₁ * (1 - (a : R) * π + π ^ 2 * q₂) + (a : R) * ((a * c₁ + b * c₂ : ℤ) : R), ?_⟩
      simp only [evalCyclo, map_mul, MvPolynomial.aeval_X] at hq₁ ⊢
      rw [hq₁, hq₂]; push_cast; ring
    · refine ⟨c₁, c₂ + F0, fun a b ↦ ?_⟩
      obtain ⟨q₁, hq₁⟩ := hF a b; obtain ⟨q₂, hq₂⟩ := zeta_pow_mod_one_sub_zeta_sq p b
      refine ⟨q₂ * (F0 : R) - q₂ * ((a * c₁ + b * c₂ : ℤ) : R) * π +
          q₁ * (1 - (b : R) * π + π ^ 2 * q₂) + (b : R) * ((a * c₁ + b * c₂ : ℤ) : R), ?_⟩
      simp only [evalCyclo, map_mul, MvPolynomial.aeval_X] at hq₁ ⊢
      rw [hq₁, hq₂]; push_cast; ring

private lemma biPolyGroupDet_eq_eval_one_mul_prod_norm {p : ℕ} [NeZero p] (hp : p.Prime)
    (F : MvPolynomial (Fin 2) ℤ) :
    biPolyGroupDet p F =
      MvPolynomial.eval (fun _ ↦ 1) F *
        ∏ ℓ : Option (ZMod p),
          Algebra.norm ℤ
            (evalCyclo p (lineRep p ℓ).1.val (lineRep p ℓ).2.val F) := by
  let R := TauCeti.Cyclotomic p
  let rep := lineRep p
  apply Int.cast_injective (α := ℂ)
  rw [intCast_biPolyGroupDet_eq_prod_of_isPrimitiveRoot
    (TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := p)) F]
  let g : ZMod p × ZMod p → ℂ := fun v ↦
    MvPolynomial.aeval
      ![TauCeti.Cyclotomic.complexRoot p ^ v.1.val,
        TauCeti.Cyclotomic.complexRoot p ^ v.2.val] F
  let eFin : Fin p ≃ ZMod p :=
    { toFun := fun i ↦ (i : ZMod p)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun i ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  have heFin_val (i : Fin p) : (eFin i).val = (i : ℕ) := by
    simp [eFin, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  have hprod_zmod :
      (∏ i : Fin p, ∏ j : Fin p,
          MvPolynomial.aeval
            ![TauCeti.Cyclotomic.complexRoot p ^ (i : ℕ),
              TauCeti.Cyclotomic.complexRoot p ^ (j : ℕ)] F) =
        g (0, 0) * ∏ w : {w : ZMod p × ZMod p // w ≠ 0}, g w.1 := by
    rw [Fintype.prod_equiv eFin _ (fun x ↦ ∏ y : ZMod p, g (x, y))
      (fun i ↦ Fintype.prod_equiv eFin _ (fun y ↦ g (eFin i, y))
        (fun j ↦ by simp [g, heFin_val])),
      ← Fintype.prod_prod_type]
    exact Fintype.prod_eq_mul_prod_subtype_ne g 0
  have heval_one : g (0, 0) = ((MvPolynomial.eval (fun _ ↦ (1 : ℤ)) F : ℤ) : ℂ) := by
    have hvec :
        (![TauCeti.Cyclotomic.complexRoot p ^ (0 : ZMod p).val,
          TauCeti.Cyclotomic.complexRoot p ^ (0 : ZMod p).val] : Fin 2 → ℂ) = fun _ ↦ 1 := by
      ext k; fin_cases k <;> simp
    simp only [g, hvec]
    symm
    change (Int.castRingHom ℂ) (MvPolynomial.eval₂ (RingHom.id ℤ) (fun _ ↦ (1 : ℤ)) F) =
      MvPolynomial.aeval (fun _ : Fin 2 ↦ (1 : ℂ)) F
    rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def,
      RingHom.ext_int ((Int.castRingHom ℂ).comp (RingHom.id ℤ)) (algebraMap ℤ ℂ)]
    simp
  have hline_prod (pℓu : Option (ZMod p) × (ZMod p)ˣ) :
      g (lineEquiv p hp pℓu).1 =
        TauCeti.Cyclotomic.complexEmbedding
          (PaperLib.Cyclotomic.unitRingEquiv pℓu.2
            (evalCyclo p (rep pℓu.1).1.val (rep pℓu.1).2.val F)) := by
    let φ : R →+* ℂ :=
      TauCeti.Cyclotomic.complexEmbedding.comp (PaperLib.Cyclotomic.unitRingEquiv pℓu.2).toRingHom
    change g (lineEquiv p hp pℓu).1 = φ (evalCyclo p (rep pℓu.1).1.val (rep pℓu.1).2.val F)
    rw [evalCyclo, MvPolynomial.map_aeval,
      RingHom.ext_int (φ.comp (algebraMap ℤ R)) (algebraMap ℤ ℂ)]
    refine congrArg (fun v : Fin 2 → ℂ ↦ MvPolynomial.aeval v F) (funext fun k ↦ ?_)
    have hmod := lineEquiv_modEq p hp pℓu.1 pℓu.2
    have hprim := TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := p)
    have hφ_zeta : φ (TauCeti.Cyclotomic.zeta p) =
        TauCeti.Cyclotomic.complexRoot p ^ (pℓu.2 : ZMod p).val := by
      change TauCeti.Cyclotomic.complexEmbedding
          (PaperLib.Cyclotomic.unitRingEquiv pℓu.2 (TauCeti.Cyclotomic.zeta p)) = _
      rw [PaperLib.Cyclotomic.unitRingEquiv_zeta, map_pow, TauCeti.Cyclotomic.complexEmbedding_zeta]
    fin_cases k
    · change TauCeti.Cyclotomic.complexRoot p ^ (lineEquiv p hp pℓu).1.1.val =
          φ (TauCeti.Cyclotomic.zeta p ^ (rep pℓu.1).1.val)
      rw [map_pow, hφ_zeta, ← pow_mul]
      exact pow_eq_pow_of_modEq hmod.1 hprim.pow_eq_one
    · change TauCeti.Cyclotomic.complexRoot p ^ (lineEquiv p hp pℓu).1.2.val =
          φ (TauCeti.Cyclotomic.zeta p ^ (rep pℓu.1).2.val)
      rw [map_pow, hφ_zeta, ← pow_mul]
      exact pow_eq_pow_of_modEq hmod.2 hprim.pow_eq_one
  rw [hprod_zmod, heval_one]
  push_cast; congr 1
  rw [(Fintype.prod_equiv (lineEquiv p hp)
      (fun pℓu ↦ TauCeti.Cyclotomic.complexEmbedding
        (PaperLib.Cyclotomic.unitRingEquiv pℓu.2
          (evalCyclo p (rep pℓu.1).1.val (rep pℓu.1).2.val F)))
      (fun w ↦ g w.1) (fun pℓu ↦ (hline_prod pℓu).symm)).symm,
    Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun ℓ _ ↦ by
    dsimp only; exact (PaperLib.Cyclotomic.intCast_norm_complex _).symm

/-- **Mossinghoff–Pinner divisibility** for bivariate group determinants over
`Multiplicative (ZMod p) × Multiplicative (ZMod p)`: if an odd prime `p` divides
`biPolyGroupDet p F`, then `p ^ (p + 3)` divides `biPolyGroupDet p F`. -/
theorem pow_add_three_dvd_biPolyGroupDet_of_dvd {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (F : MvPolynomial (Fin 2) ℤ) (hdvd : (p : ℤ) ∣ biPolyGroupDet p F) :
    (p ^ (p + 3) : ℤ) ∣ biPolyGroupDet p F := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let R := TauCeti.Cyclotomic p
  let π : R := 1 - TauCeti.Cyclotomic.zeta p
  let rep := lineRep p
  have hfactor := biPolyGroupDet_eq_eval_one_mul_prod_norm hp F
  let F0 : ℤ := MvPolynomial.eval (fun _ ↦ 1) F
  obtain ⟨c₁, c₂, hmod2⟩ := evalCyclo_mod_one_sub_zeta_sq p F
  have hpi_diff (a b : ℕ) : π ∣ evalCyclo p a b F - (F0 : R) := by
    obtain ⟨q, hq⟩ := hmod2 a b
    exact ⟨-(((a : ℤ) * c₁ + (b : ℤ) * c₂ : ℤ) : R) + π * q, by linear_combination hq⟩
  have hp_dvd_F0 : (p : ℤ) ∣ F0 := by
    rw [hfactor] at hdvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hdvd with h0 | hprod
    · exact h0
    · obtain ⟨ℓ₁, -, hℓ₁⟩ := (Prime.dvd_finsetProd_iff hp_int _).mp hprod
      have hpi_line := (one_sub_zeta_dvd_iff_dvd_norm hp _).mpr hℓ₁
      have hpi_F0 : π ∣ (F0 : R) := by
        rw [show (F0 : R) = evalCyclo p (rep ℓ₁).1.val (rep ℓ₁).2.val F -
            (evalCyclo p (rep ℓ₁).1.val (rep ℓ₁).2.val F - (F0 : R)) by ring]
        exact dvd_sub hpi_line (hpi_diff _ _)
      exact (one_sub_zeta_dvd_intCast_iff hp F0).mp hpi_F0
  have hpi_dvd_p : π ∣ (p : R) :=
    (dvd_pow_self π (Nat.sub_ne_zero_of_lt hp.one_lt)).trans (one_sub_zeta_pow_dvd_prime hp)
  have hpi2_dvd_p : π ^ 2 ∣ (p : R) :=
    (pow_dvd_pow π (show 2 ≤ p - 1 by omega)).trans (one_sub_zeta_pow_dvd_prime hp)
  have hpi_dvd_F0 : π ∣ (F0 : R) := (one_sub_zeta_dvd_intCast_iff hp F0).mpr hp_dvd_F0
  have hpi2_dvd_F0 : π ^ 2 ∣ (F0 : R) := hpi2_dvd_p.trans (map_dvd (Int.castRingHom R) hp_dvd_F0)
  have hnorm_dvd_all (ℓ : Option (ZMod p)) :
      (p : ℤ) ∣ Algebra.norm ℤ (evalCyclo p (rep ℓ).1.val (rep ℓ).2.val F) := by
    rw [← one_sub_zeta_dvd_iff_dvd_norm hp,
      show evalCyclo p (rep ℓ).1.val (rep ℓ).2.val F =
        (F0 : R) + (evalCyclo p (rep ℓ).1.val (rep ℓ).2.val F - (F0 : R)) by ring]
    exact dvd_add hpi_dvd_F0 (hpi_diff _ _)
  let ℓ₀ : Option (ZMod p) :=
    if (c₂ : ZMod p) = 0 then .none else .some (-(c₁ : ZMod p) * (c₂ : ZMod p)⁻¹)
  have hp_dvd_lin :
      (p : ℤ) ∣ ((rep ℓ₀).1.val : ℤ) * c₁ + ((rep ℓ₀).2.val : ℤ) * c₂ := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    push_cast; by_cases hc2 : (c₂ : ZMod p) = 0 <;> simp [ℓ₀, hc2, rep, lineRep]
  have hpi2_dvd_ℓ₀ : π ^ 2 ∣ evalCyclo p (rep ℓ₀).1.val (rep ℓ₀).2.val F := by
    obtain ⟨q, hq⟩ := hmod2 (rep ℓ₀).1.val (rep ℓ₀).2.val
    have hlin : π ^ 2 ∣
        ((((rep ℓ₀).1.val : ℤ) * c₁ + ((rep ℓ₀).2.val : ℤ) * c₂ : ℤ) : R) * π := by
      rw [sq]; exact mul_dvd_mul (hpi_dvd_p.trans (map_dvd (Int.castRingHom R) hp_dvd_lin)) dvd_rfl
    rw [hq]; exact dvd_add (dvd_sub hpi2_dvd_F0 hlin) (dvd_mul_right _ _)
  have hp2_dvd_norm_ℓ₀ :
      (p ^ 2 : ℤ) ∣ Algebra.norm ℤ (evalCyclo p (rep ℓ₀).1.val (rep ℓ₀).2.val F) := by
    obtain ⟨β, hβ⟩ := hpi2_dvd_ℓ₀
    rw [hβ, map_mul, map_pow, norm_one_sub_zeta hp]; exact dvd_mul_right _ _
  have hprod_rest :
      (p ^ p : ℤ) ∣
        ∏ ℓ ∈ Finset.univ.erase ℓ₀,
          Algebra.norm ℤ (evalCyclo p (rep ℓ).1.val (rep ℓ).2.val F) := by
    have hcard : (Finset.univ.erase ℓ₀ : Finset (Option (ZMod p))).card = p := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ₀), Finset.card_univ, Fintype.card_option,
        ZMod.card, Nat.add_sub_cancel]
    calc
      (p ^ p : ℤ) = (p : ℤ) ^ (Finset.univ.erase ℓ₀).card := by rw [hcard]
      _ = ∏ _ℓ ∈ Finset.univ.erase ℓ₀, (p : ℤ) := (Finset.prod_const _).symm
      _ ∣ ∏ ℓ ∈ Finset.univ.erase ℓ₀,
            Algebra.norm ℤ (evalCyclo p (rep ℓ).1.val (rep ℓ).2.val F) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun ℓ _ ↦ hnorm_dvd_all ℓ
  rw [hfactor, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀),
    show (p ^ (p + 3) : ℤ) = (p : ℤ) * ((p ^ 2 : ℤ) * (p ^ p : ℤ)) by ring]
  exact mul_dvd_mul hp_dvd_F0 (mul_dvd_mul hp2_dvd_norm_ℓ₀ hprod_rest)

end MossinghoffPinner

end PaperLib.MvPolynomial

namespace PaperLib.Group

/-- **Mossinghoff–Pinner divisibility** for the integral group determinant image of
`Multiplicative (ZMod p) × Multiplicative (ZMod p)` at an odd prime `p`. -/
theorem pow_add_three_dvd_of_mem_intGroupDetImage_prod_zmod {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) {m : ℤ}
    (hm : m ∈ intGroupDetImage (Multiplicative (ZMod p) × Multiplicative (ZMod p)))
    (hdvd : (p : ℤ) ∣ m) :
    (p ^ (p + 3) : ℤ) ∣ m := by
  rw [PaperLib.MvPolynomial.intGroupDetImage_prod_zmod_eq_range] at hm
  obtain ⟨F, rfl⟩ := hm
  exact PaperLib.MvPolynomial.pow_add_three_dvd_biPolyGroupDet_of_dvd hp hp2 F hdvd

section ElemAbelianWitnesses

/-- Concrete non-vacuity witness: `7` lies in the integral group determinant image of
`Multiplicative (ZMod 5) × Multiplicative (ZMod 5)` since `7 ^ 4 ≡ 1 [MOD 25]`. -/
theorem seven_mem_intGroupDetImage_five_sq :
    (7 : ℤ) ∈ intGroupDetImage (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) := by
  have hmem : (7 : ℤ) ∈ {m : ℤ |
      m ∈ intGroupDetImage (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) ∧
        ¬ ((5 : ℕ) : ℤ) ∣ m} := by
    rw [intGroupDetImage_prod_zmod_inter_not_dvd Nat.prime_five (by decide)]; decide
  exact hmem.1

/-- Concrete exclusion witness: `2` does not lie in the integral group determinant image of
`Multiplicative (ZMod 5) × Multiplicative (ZMod 5)` since `2 ^ 4 = 16 ≠ 1 [MOD 25]`. -/
theorem two_notMem_intGroupDetImage_five_sq :
    (2 : ℤ) ∉ intGroupDetImage (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) := by
  intro h2
  have hmem : (2 : ℤ) ∈ {m : ℤ |
      m ∈ intGroupDetImage (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) ∧
        ¬ ((5 : ℕ) : ℤ) ∣ m} := ⟨h2, by decide⟩
  rw [intGroupDetImage_prod_zmod_inter_not_dvd Nat.prime_five (by decide)] at hmem
  exact (by decide : ((2 : ℤ) : ZMod (5 ^ 2)) ^ (5 - 1) ≠ 1) hmem

end ElemAbelianWitnesses

end PaperLib.Group

namespace PaperLib.MvPolynomial

section ElemAbelianWitnesses

/-- Explicit evaluation at `p = 2`:
`biPolyGroupDet 2 (4 + 2 * X 0 + 2 * X 1 + 2 * X 0 * X 1) = 80`. -/
private theorem biPolyGroupDet_two_witness_eq_eighty :
    biPolyGroupDet 2 (4 + 2 * MvPolynomial.X 0 + 2 * MvPolynomial.X 1 +
      2 * MvPolynomial.X 0 * MvPolynomial.X 1) = 80 := by
  apply Int.cast_injective (α := ℂ)
  rw [intCast_biPolyGroupDet_eq_prod_of_isPrimitiveRoot
    (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm)]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, map_add, map_mul,
    map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- Sharpness witness for `p ≠ 2` in
`PaperLib.MvPolynomial.pow_add_three_dvd_biPolyGroupDet_of_dvd`: at `p = 2`,
`4 + 2 * X 0 + 2 * X 1 + 2 * X 0 * X 1` has `biPolyGroupDet 2 F = 80`, which is divisible by `2`
but not by `2 ^ 5 = 32`. -/
private theorem not_pow_five_dvd_biPolyGroupDet_two_witness :
    ∃ F : MvPolynomial (Fin 2) ℤ,
      (2 : ℤ) ∣ biPolyGroupDet 2 F ∧ ¬ (2 ^ 5 : ℤ) ∣ biPolyGroupDet 2 F :=
  ⟨4 + 2 * MvPolynomial.X 0 + 2 * MvPolynomial.X 1 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1,
    by rw [biPolyGroupDet_two_witness_eq_eighty]; decide⟩

end ElemAbelianWitnesses

end PaperLib.MvPolynomial
