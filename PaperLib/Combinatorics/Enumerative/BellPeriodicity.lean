module

public import PaperLib.Combinatorics.Enumerative.BellUmbral

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Touchard Congruences, Hall Periodicity, and Minimal Periods of Bell Numbers

This module establishes the modular periodicity theory of ordinary Bell numbers `Nat.bell` and
integer-indexed $r$-Bell numbers `Int.rBell` modulo any prime $p$:

- `Int.rBell_add_prime_pow_modEq`, `Nat.bell_add_prime_pow_modEq`: the generalized Touchard
  congruence $B_{n + p^a, r} \equiv B_{n + 1, r} + a B_{n, r} \pmod{p}$ for all $r \in \mathbb{Z}$
  and its classical specialization $B_{n + p^a} \equiv B_{n + 1} + a B_n \pmod{p}$.
- `Nat.bellPeriod`, `Nat.bellPeriod_def`, `Nat.bellPeriod_mul_sub_one`,
  `Nat.bellPeriod_modEq_one`, `Nat.not_dvd_bellPeriod`, `Nat.bellPeriod_pos`: Hall's period
  $N_p = \sum_{k=0}^{p - 1} p^k$ satisfying $N_p (p - 1) = p^p - 1$, $N_p \equiv 1 \pmod{p}$, and
  $p \nmid N_p$.
- `Int.rBell_add_bellPeriod_modEq`, `Int.rBell_add_mul_bellPeriod_modEq`,
  `Nat.bell_add_bellPeriod_modEq`, `Nat.bell_add_mul_bellPeriod_modEq`: Hall--Mező--Ramírez
  periodicity $B_{n + q N_p, r} \equiv B_{n, r} \pmod{p}$ and $B_{n + q N_p} \equiv B_n \pmod{p}$.
- `Nat.bellMinPeriod`, `Nat.bellMinPeriod_def`, `Nat.bellMinPeriod_pos`,
  `Nat.bell_add_bellMinPeriod_modEq`, `Nat.bellMinPeriod_dvd_iff`,
  `Nat.bellMinPeriod_dvd_bellPeriod`, `Nat.not_dvd_bellMinPeriod`,
  `Nat.bell_isPeriod_div_prime_pow`: the minimal positive period $m_p$ of the Bell numbers modulo
  $p$, its divisibility characterization $m_p \mid d \iff (\forall n,\; B_{n + d} \equiv B_n
  \pmod{p})$, coprimality $p \nmid m_p$, and removal of prime-power factors from any period.
- `Bell.exists_bellPeriodicity_witness`: concrete non-vacuity witness at $p = 3$.
-/

public section

open Finset Polynomial

/-! ### Generalized and classical Touchard congruences -/

section TouchardCongruence

private lemma descPochhammer_eq_prod_range {R : Type*} [CommRing R] (n : ℕ) :
    descPochhammer R n = ∏ j ∈ Finset.range n, ((X : R[X]) - C (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, ih, Polynomial.C_eq_natCast]

private lemma descPochhammer_zmod_eq_X_pow_sub_X (p : ℕ) [Fact p.Prime] :
    descPochhammer (ZMod p) p = (X : (ZMod p)[X]) ^ p - X := by
  have hp : p.Prime := Fact.out
  have hprod : descPochhammer (ZMod p) p = ∏ a : ZMod p, (X - C a) := by
    rw [descPochhammer_eq_prod_range]
    refine Finset.prod_bij (fun j _ ↦ (j : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro i hi j hj hij
      have hi' : i < p := Finset.mem_range.mp hi
      have hj' : j < p := Finset.mem_range.mp hj
      have hval := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hval
    · intro a _
      exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
  have hroots : (X ^ p - X : (ZMod p)[X]) = ∏ a : ZMod p, (X - C a) := by
    have hmon : Monic (X ^ p - X : (ZMod p)[X]) :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.one_lt)
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hsp : Splits (X ^ p - X : (ZMod p)[X]) := by
      have h := FiniteField.splits_X_pow_card_sub_X (p := p) (K := ZMod p)
      simpa [hcard] using h
    have hrt : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
      simpa [hcard] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
    have heq := hsp.eq_prod_roots_of_monic hmon
    rw [hrt] at heq
    exact heq
  exact hprod.trans hroots.symm

private lemma umbralEval_mul_X_pow_sub_X_sub_one (p : ℕ) (hp : p.Prime) (Q : ℤ[X]) :
    (p : ℤ) ∣ Bell.umbralEval (Q * ((X : ℤ[X]) ^ p - X - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmap : ∀ n : ℕ,
      Polynomial.map (Int.castRingHom (ZMod p))
        (descPochhammer ℤ (n + p) - descPochhammer ℤ n -
          descPochhammer ℤ n * ((X : ℤ[X]) ^ p - X - 1)) = 0 := by
    intro n
    have hmul : descPochhammer ℤ (n + p) =
        descPochhammer ℤ n * (descPochhammer ℤ p).comp (X - (n : ℤ[X])) :=
      (descPochhammer_mul ℤ n p).symm
    have hcomp_zmod :
        (descPochhammer (ZMod p) p).comp ((X : (ZMod p)[X]) - (n : (ZMod p)[X])) =
          (X : (ZMod p)[X]) ^ p - X := by
      have hnp : ((n : (ZMod p)[X]) ^ p) = (n : (ZMod p)[X]) := by
        rw [← map_natCast (C (R := ZMod p)), ← map_pow, ZMod.pow_card]
      rw [descPochhammer_zmod_eq_X_pow_sub_X, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, sub_pow_char, hnp]
      ring
    rw [hmul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_comp, descPochhammer_map, descPochhammer_map, Polynomial.map_sub,
      Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_natCast, Polynomial.map_one, hcomp_zmod]
    ring
  have hdesc_dvd : ∀ n : ℕ,
      (p : ℤ) ∣ Bell.umbralEval (descPochhammer ℤ n * ((X : ℤ[X]) ^ p - X - 1)) := by
    intro n
    let D : ℤ[X] := descPochhammer ℤ (n + p) - descPochhammer ℤ n -
      descPochhammer ℤ n * ((X : ℤ[X]) ^ p - X - 1)
    have hD0 : Bell.umbralEval D =
        -Bell.umbralEval (descPochhammer ℤ n * ((X : ℤ[X]) ^ p - X - 1)) := by
      simp [D]
    have hD_dvd : (p : ℤ) ∣ Bell.umbralEval D := by
      rw [Bell.umbralEval_def]
      refine Finset.dvd_sum fun m _ ↦ ?_
      have hc0 : (D.coeff m : ZMod p) = 0 := by
        have hm := congrArg (fun f : (ZMod p)[X] ↦ f.coeff m) (hmap n)
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
        exact hm
      exact dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hc0) _
    rw [hD0, dvd_neg] at hD_dvd
    exact hD_dvd
  have hmon_dvd : ∀ n : ℕ,
      (p : ℤ) ∣ Bell.umbralEval ((X : ℤ[X]) ^ n * ((X : ℤ[X]) ^ p - X - 1)) := by
    intro n
    have hxp := X_add_pow_eq_sum_rStirlingSecond_descPochhammer ℤ 0 n
    simp only [Nat.cast_zero, C_0, add_zero] at hxp
    rw [hxp, Finset.sum_mul, map_sum]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    exact dvd_mul_of_dvd_right (hdesc_dvd k) _
  rw [Q.as_sum_range_C_mul_X_pow, Finset.sum_mul, map_sum]
  refine Finset.dvd_sum fun n _ ↦ ?_
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  exact dvd_mul_of_dvd_right (hmon_dvd n) _

private lemma X_pow_prime_pow_sub_dvd_zmod (p : ℕ) [Fact p.Prime] (a : ℕ) :
    ((X : (ZMod p)[X]) ^ p - X - 1) ∣
      ((X : (ZMod p)[X]) ^ (p ^ a) - X - (a : (ZMod p)[X])) := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨q, hq⟩ := ih
    have hstep :
        (X : (ZMod p)[X]) ^ (p ^ (a + 1)) - X - ((a + 1 : ℕ) : (ZMod p)[X]) =
          ((X : (ZMod p)[X]) ^ (p ^ a) - X - (a : (ZMod p)[X])) ^ p +
            ((X : (ZMod p)[X]) ^ p - X - 1) := by
      have ha_pow : ((a : (ZMod p)[X]) ^ p) = (a : (ZMod p)[X]) := by
        rw [← map_natCast (C (R := ZMod p)), ← map_pow, ZMod.pow_card]
      rw [pow_succ, pow_mul, sub_pow_char, sub_pow_char, ha_pow, Nat.cast_succ]
      ring
    rw [hstep, hq, mul_pow]
    have hp : p.Prime := Fact.out
    have hpow_dvd :
        ((X : (ZMod p)[X]) ^ p - X - 1) ∣ ((X : (ZMod p)[X]) ^ p - X - 1) ^ p :=
      dvd_pow_self _ hp.ne_zero
    exact dvd_add (dvd_mul_of_dvd_left hpow_dvd _) (dvd_refl _)

/-- Generalized Touchard congruence for integer-indexed $r$-Bell numbers: for every prime $p$,
$a, n \in \mathbb{N}$, and $r \in \mathbb{Z}$,
$B_{n + p^a, r} \equiv B_{n + 1, r} + a B_{n, r} \pmod{p}$. -/
theorem Int.rBell_add_prime_pow_modEq {p : ℕ} (hp : p.Prime) (a n : ℕ) (r : ℤ) :
    Int.rBell (n + p ^ a) r ≡
      Int.rBell (n + 1) r + (a : ℤ) * Int.rBell n r [ZMOD (p : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := X_pow_prime_pow_sub_dvd_zmod p a
  have hcomp :
      ((X : (ZMod p)[X]) ^ p - X - 1) ∣
        (((X : (ZMod p)[X]) + C (r : ZMod p)) ^ (p ^ a) -
          ((X : (ZMod p)[X]) + C (r : ZMod p)) - (a : (ZMod p)[X])) := by
    have h1 := congrArg (fun f : (ZMod p)[X] ↦ f.comp (X + C (r : ZMod p))) hq
    have hinv : ((X : (ZMod p)[X]) ^ p - X - 1).comp (X + C (r : ZMod p)) =
        (X : (ZMod p)[X]) ^ p - X - 1 := by
      simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
        add_pow_char, ← map_pow, ZMod.pow_card]
      ring
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, Polynomial.mul_comp, hinv] at h1
    exact ⟨q.comp (X + C (r : ZMod p)), h1⟩
  obtain ⟨Q_mod, hQ_mod⟩ := hcomp
  let Q_lift : ℤ[X] :=
    ∑ i ∈ Q_mod.support, Polynomial.monomial i ((Q_mod.coeff i).val : ℤ)
  have hQ_lift_map : Polynomial.map (Int.castRingHom (ZMod p)) Q_lift = Q_mod := by
    ext m
    simp only [Q_lift, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, eq_intCast, Int.cast_sum]
    by_cases hm : m ∈ Q_mod.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm
        simp [hbm]
      · intro hnot; exact absurd hm hnot
    · rw [Polynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
      simp [hbm]
  let F : ℤ[X] := ((X : ℤ[X]) + C r) ^ n *
    (((X : ℤ[X]) + C r) ^ (p ^ a) - ((X : ℤ[X]) + C r) - (a : ℤ[X]))
  let G : ℤ[X] := ((X : ℤ[X]) + C r) ^ n * Q_lift * ((X : ℤ[X]) ^ p - X - 1)
  have hFG_mod : Polynomial.map (Int.castRingHom (ZMod p)) (F - G) = 0 := by
    simp only [F, G, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.map_natCast,
      Polynomial.map_one, hQ_lift_map]
    change ((X : (ZMod p)[X]) + C (r : ZMod p)) ^ n *
        (((X : (ZMod p)[X]) + C (r : ZMod p)) ^ (p ^ a) -
          ((X : (ZMod p)[X]) + C (r : ZMod p)) - (a : (ZMod p)[X])) -
      ((X : (ZMod p)[X]) + C (r : ZMod p)) ^ n * Q_mod * ((X : (ZMod p)[X]) ^ p - X - 1) = 0
    rw [hQ_mod]
    ring
  have hFG_dvd : (p : ℤ) ∣ Bell.umbralEval (F - G) := by
    rw [Bell.umbralEval_def]
    refine Finset.dvd_sum fun m _ ↦ ?_
    have hc0 : ((F - G).coeff m : ZMod p) = 0 := by
      have hm := congrArg (fun f : (ZMod p)[X] ↦ f.coeff m) hFG_mod
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
      exact hm
    have hdiv : (p : ℤ) ∣ (F - G).coeff m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hc0
    exact Int.dvd_mul_of_dvd_left hdiv
  have hG_dvd : (p : ℤ) ∣ Bell.umbralEval G :=
    umbralEval_mul_X_pow_sub_X_sub_one p hp (((X : ℤ[X]) + C r) ^ n * Q_lift)
  have hF_dvd : (p : ℤ) ∣ Bell.umbralEval F := by
    have hsub := dvd_add hFG_dvd hG_dvd
    simpa [map_sub] using hsub
  have hFeval : Bell.umbralEval F =
      Int.rBell (n + p ^ a) r - Int.rBell (n + 1) r - (a : ℤ) * Int.rBell n r := by
    have hFexp : F = ((X : ℤ[X]) + C r) ^ (n + p ^ a) - ((X : ℤ[X]) + C r) ^ (n + 1) -
        (a : ℤ) • ((X : ℤ[X]) + C r) ^ n := by
      simp only [F, pow_add, pow_one, zsmul_eq_mul, Int.cast_natCast]
      ring
    rw [hFexp, map_sub, map_sub, map_smul, Bell.umbralEval_X_add_pow, Bell.umbralEval_X_add_pow,
      Bell.umbralEval_X_add_pow, smul_eq_mul]
  rw [hFeval, sub_sub] at hF_dvd
  exact Int.modEq_iff_dvd.mpr (by rwa [← dvd_neg, neg_sub])

/-- Classical Touchard congruence for Bell numbers: for every prime $p$ and $a, n \in \mathbb{N}$,
$B_{n + p^a} \equiv B_{n + 1} + a B_n \pmod{p}$. -/
theorem Nat.bell_add_prime_pow_modEq {p : ℕ} (hp : p.Prime) (a n : ℕ) :
    (n + p ^ a).bell ≡ (n + 1).bell + a * n.bell [MOD p] := by
  have h := Int.rBell_add_prime_pow_modEq hp a n 0
  simp only [Int.rBell_zero_right] at h
  exact Int.natCast_modEq_iff.mp (by simpa using h)

end TouchardCongruence

/-! ### Hall's period $N_p = (p^p - 1)/(p - 1)$ and periodicity -/

namespace Nat

/-- Hall's period $N_p = \sum_{k=0}^{p - 1} p^k = (p^p - 1) / (p - 1)$ of the Bell and $r$-Bell
numbers modulo a prime $p$. -/
def bellPeriod (p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range p, p ^ k

/-- Definitional unfolding of `Nat.bellPeriod`. -/
theorem bellPeriod_def (p : ℕ) : bellPeriod p = ∑ k ∈ Finset.range p, p ^ k := by
  rfl

/-- Geometric identity $N_p (p - 1) = p^p - 1$ for every $p \ge 1$. -/
theorem bellPeriod_mul_sub_one {p : ℕ} (hp : 1 ≤ p) :
    bellPeriod p * (p - 1) = p ^ p - 1 := by
  have h : ((bellPeriod p : ℤ) * ((p : ℤ) - 1)) = (p : ℤ) ^ p - 1 := by
    rw [bellPeriod_def, Nat.cast_sum]
    simpa [Nat.cast_pow] using geom_sum_mul (p : ℤ) p
  have hpow : 1 ≤ p ^ p := Nat.one_le_pow p p hp
  have hcast : ((bellPeriod p * (p - 1) : ℕ) : ℤ) = ((p ^ p - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one]
    exact h
  exact_mod_cast hcast

/-- For every prime $p$, $N_p \equiv 1 \pmod{p}$. -/
theorem bellPeriod_modEq_one {p : ℕ} (hp : p.Prime) : bellPeriod p ≡ 1 [MOD p] := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [bellPeriod_def, ← Nat.sub_add_cancel hp_pos, Finset.sum_range_succ', pow_zero]
  rw [Nat.sub_add_cancel hp_pos]
  have hdvd : p ∣ ∑ k ∈ Finset.range (p - 1), p ^ (k + 1) :=
    Finset.dvd_sum fun k _ ↦ dvd_pow_self p (Nat.succ_ne_zero k)
  rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]

/-- For every prime $p$, $p \nmid N_p$. -/
theorem not_dvd_bellPeriod {p : ℕ} (hp : p.Prime) : ¬ p ∣ bellPeriod p := by
  intro hdvd
  have h := bellPeriod_modEq_one hp
  rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt hp.one_lt] at h
  omega

/-- Hall's period $N_p$ is positive for every $p \ge 1$. -/
theorem bellPeriod_pos {p : ℕ} (hp : 1 ≤ p) : 0 < bellPeriod p := by
  rw [bellPeriod_def, ← Nat.sub_add_cancel hp, Finset.sum_range_succ', pow_zero]
  omega

end Nat

/-- Hall--Mező--Ramírez periodicity: for every prime $p$, $n \in \mathbb{N}$, and
$r \in \mathbb{Z}$, $B_{n + N_p, r} \equiv B_{n, r} \pmod{p}$. -/
theorem Int.rBell_add_bellPeriod_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) (r : ℤ) :
    Int.rBell (n + Nat.bellPeriod p) r ≡ Int.rBell n r [ZMOD (p : ℤ)] := by
  have hstep : ∀ (m k : ℕ),
      Int.rBell (m + p ^ k) (-(k : ℤ)) ≡ Int.rBell m (-(k : ℤ) + 1) [ZMOD (p : ℤ)] := by
    intro m k
    have ht := Int.rBell_add_prime_pow_modEq hp k m (-(k : ℤ))
    have hshift := Int.rBell_add_one_right m (-(k : ℤ))
    have heq : Int.rBell (m + 1) (-(k : ℤ)) + (k : ℤ) * Int.rBell m (-(k : ℤ)) =
        Int.rBell m (-(k : ℤ) + 1) := by linarith
    rwa [heq] at ht
  have hiter : ∀ (t m : ℕ),
      Int.rBell (m + ∑ k ∈ Finset.Icc 1 t, p ^ k) (-(t : ℤ)) ≡ Int.rBell m 0 [ZMOD (p : ℤ)] := by
    intro t
    induction t with
    | zero => intro m; simp
    | succ t ih =>
      intro m
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
      rw [hIcc, Finset.sum_insert hnot, ← Nat.add_assoc,
        show m + p ^ (t + 1) + ∑ k ∈ Finset.Icc 1 t, p ^ k =
          (m + ∑ k ∈ Finset.Icc 1 t, p ^ k) + p ^ (t + 1) by omega]
      refine (hstep (m + ∑ k ∈ Finset.Icc 1 t, p ^ k) (t + 1)).trans ?_
      rw [show -((t + 1 : ℕ) : ℤ) + 1 = -(t : ℤ) by push_cast; ring]
      exact ih m
  have hbell0 : ∀ m : ℕ, Int.rBell (m + Nat.bellPeriod p) 0 ≡ Int.rBell m 0 [ZMOD (p : ℤ)] := by
    intro m
    have hNp : Nat.bellPeriod p = 1 + ∑ k ∈ Finset.Icc 1 (p - 1), p ^ k := by
      have hp_pos : 1 ≤ p := hp.pos
      calc
        Nat.bellPeriod p = ∑ k ∈ Finset.range (p - 1 + 1), p ^ k := by
          rw [Nat.bellPeriod_def, Nat.sub_add_cancel hp_pos]
        _ = (∑ k ∈ Finset.range (p - 1), p ^ (k + 1)) + 1 := by
          rw [Finset.sum_range_succ', pow_zero]
        _ = 1 + ∑ k ∈ Finset.range (p - 1), p ^ (1 + k) := by
          rw [add_comm]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm k 1]
        _ = 1 + ∑ k ∈ Finset.Icc 1 (p - 1), p ^ k := by
          congr 1
          rw [show Finset.Icc 1 (p - 1) = Finset.Ico 1 p from by
            ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
            Finset.sum_Ico_eq_sum_range]
    have hmod_idx : Int.rBell (m + Nat.bellPeriod p - 1) (1 : ℤ) ≡
        Int.rBell (m + Nat.bellPeriod p - 1) (1 - (p : ℤ)) [ZMOD (p : ℤ)] := by
      have h := Int.rBell_add_modEq p (m + Nat.bellPeriod p - 1) (1 - (p : ℤ))
      simpa using h
    have hpos : 1 ≤ Nat.bellPeriod p := Nat.bellPeriod_pos hp.pos
    have h1 : Int.rBell (m + Nat.bellPeriod p) 0 = Int.rBell (m + Nat.bellPeriod p - 1) 1 := by
      rw [Int.rBell_one_right, Int.rBell_zero_right,
        show m + Nat.bellPeriod p - 1 + 1 = m + Nat.bellPeriod p by omega]
    have h2 : Int.rBell (m + Nat.bellPeriod p - 1) (1 - (p : ℤ)) ≡
        Int.rBell m 0 [ZMOD (p : ℤ)] := by
      rw [show m + Nat.bellPeriod p - 1 = m + ∑ k ∈ Finset.Icc 1 (p - 1), p ^ k by omega,
        show (1 : ℤ) - (p : ℤ) = -((p - 1 : ℕ) : ℤ) by
          have := hp.pos; omega]
      exact hiter (p - 1) m
    rw [h1]
    exact hmod_idx.trans h2
  have hshift_nat : ∀ (s : ℕ) (m : ℕ),
      Int.rBell (m + Nat.bellPeriod p) (s : ℤ) ≡ Int.rBell m (s : ℤ) [ZMOD (p : ℤ)] := by
    intro s
    induction s with
    | zero => exact hbell0
    | succ s ih =>
      intro m
      rw [Nat.cast_succ, Int.rBell_add_one_right, Int.rBell_add_one_right,
        show m + Nat.bellPeriod p + 1 = (m + 1) + Nat.bellPeriod p by omega]
      exact (ih (m + 1)).sub ((Int.ModEq.refl _).mul (ih m))
  let s : ℕ := Int.toNat (r % (p : ℤ))
  have hs_mod : (s : ℤ) ≡ r [ZMOD (p : ℤ)] := by
    have hnonneg : 0 ≤ r % (p : ℤ) := Int.emod_nonneg r (by exact_mod_cast hp.ne_zero)
    rw [Int.toNat_of_nonneg hnonneg]
    exact Int.mod_modEq r (p : ℤ)
  have hr_congr : ∀ m : ℕ, Int.rBell m r ≡ Int.rBell m (s : ℤ) [ZMOD (p : ℤ)] := by
    intro m
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.rBell_def, Int.rBell_def,
      Int.cast_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hs_zmod : (r : ZMod p) = (s : ZMod p) := by
      have h := (ZMod.intCast_eq_intCast_iff (s : ℤ) r p).mpr hs_mod
      simpa using h.symm
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, hs_zmod]
  exact ((hr_congr (n + Nat.bellPeriod p)).trans (hshift_nat s n)).trans (hr_congr n).symm

/-- Iterated Hall--Mező--Ramírez periodicity for $r$-Bell numbers: for every prime $p$,
$q, n \in \mathbb{N}$, and $r \in \mathbb{Z}$,
$B_{n + q N_p, r} \equiv B_{n, r} \pmod{p}$. -/
theorem Int.rBell_add_mul_bellPeriod_modEq {p : ℕ} (hp : p.Prime) (q n : ℕ) (r : ℤ) :
    Int.rBell (n + q * Nat.bellPeriod p) r ≡ Int.rBell n r [ZMOD (p : ℤ)] := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc]
    exact (Int.rBell_add_bellPeriod_modEq hp (n + q * Nat.bellPeriod p) r).trans ih

/-- Hall periodicity for ordinary Bell numbers: for every prime $p$ and $n \in \mathbb{N}$,
$B_{n + N_p} \equiv B_n \pmod{p}$. -/
theorem Nat.bell_add_bellPeriod_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n + Nat.bellPeriod p).bell ≡ n.bell [MOD p] := by
  have h := Int.rBell_add_bellPeriod_modEq hp n 0
  simp only [Int.rBell_zero_right] at h
  exact Int.natCast_modEq_iff.mp h

/-- Iterated Hall periodicity for ordinary Bell numbers: for every prime $p$ and
$q, n \in \mathbb{N}$, $B_{n + q N_p} \equiv B_n \pmod{p}$. -/
theorem Nat.bell_add_mul_bellPeriod_modEq {p : ℕ} (hp : p.Prime) (q n : ℕ) :
    (n + q * Nat.bellPeriod p).bell ≡ n.bell [MOD p] := by
  have h := Int.rBell_add_mul_bellPeriod_modEq hp q n 0
  simp only [Int.rBell_zero_right] at h
  exact Int.natCast_modEq_iff.mp h

/-! ### Minimal period modulo $p$ and prime-power division -/

namespace Nat

/-- The minimal positive period $m_p$ of the Bell numbers modulo $p$ (or $0$ if no positive
period exists; for every prime $p$, $0 < m_p \le N_p$). -/
noncomputable def bellMinPeriod (p : ℕ) : ℕ :=
  @dite _ (∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, (n + d).bell ≡ n.bell [MOD p])
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `Nat.bellMinPeriod`. -/
theorem bellMinPeriod_def (p : ℕ) :
    bellMinPeriod p =
      @dite _ (∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, (n + d).bell ≡ n.bell [MOD p])
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  rfl

private lemma bell_add_mul_modEq_of_modEq {p d : ℕ}
    (hd : ∀ n : ℕ, (n + d).bell ≡ n.bell [MOD p]) (q n : ℕ) :
    (n + q * d).bell ≡ n.bell [MOD p] := by
  induction q with
  | zero =>
    simp
    rfl
  | succ q ih =>
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc]
    exact (hd (n + q * d)).trans ih

private lemma bellMinPeriod_spec {p : ℕ} (hp : p.Prime) :
    0 < bellMinPeriod p ∧ ∀ n : ℕ, (n + bellMinPeriod p).bell ≡ n.bell [MOD p] := by
  have hEx : ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, (n + d).bell ≡ n.bell [MOD p] :=
    ⟨bellPeriod p, bellPeriod_pos hp.pos, bell_add_bellPeriod_modEq hp⟩
  rw [bellMinPeriod_def, dite_eq_left hEx]
  exact @Nat.find_spec _ (Classical.decPred _) hEx

private lemma bellMinPeriod_le_of_pos_of_modEq {p d : ℕ} (hd : 0 < d)
    (hper : ∀ n : ℕ, (n + d).bell ≡ n.bell [MOD p]) :
    bellMinPeriod p ≤ d := by
  have hEx : ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, (n + m).bell ≡ n.bell [MOD p] := ⟨d, hd, hper⟩
  rw [bellMinPeriod_def, dite_eq_left hEx]
  exact @Nat.find_min' _ (Classical.decPred _) hEx _ ⟨hd, hper⟩

/-- For every prime $p$, the minimal period `Nat.bellMinPeriod p` is positive. -/
theorem bellMinPeriod_pos {p : ℕ} (hp : p.Prime) : 0 < bellMinPeriod p :=
  (bellMinPeriod_spec hp).1

/-- For every prime $p$ and $n \in \mathbb{N}$,
$B_{n + m_p} \equiv B_n \pmod{p}$. -/
theorem bell_add_bellMinPeriod_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n + bellMinPeriod p).bell ≡ n.bell [MOD p] :=
  (bellMinPeriod_spec hp).2 n

/-- Divisibility characterization of the minimal period modulo $p$: for every prime $p$ and
$d \in \mathbb{N}$, $m_p \mid d$ if and only if $B_{n + d} \equiv B_n \pmod{p}$ for all
$n \in \mathbb{N}$. -/
theorem bellMinPeriod_dvd_iff {p : ℕ} (hp : p.Prime) (d : ℕ) :
    bellMinPeriod p ∣ d ↔ ∀ n : ℕ, (n + d).bell ≡ n.bell [MOD p] := by
  constructor
  · rintro ⟨q, rfl⟩ n
    rw [mul_comm]
    exact bell_add_mul_modEq_of_modEq (bell_add_bellMinPeriod_modEq hp) q n
  · intro hper
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hr_pos : 0 < d % bellMinPeriod p := Nat.pos_of_ne_zero hne
    have hr_lt : d % bellMinPeriod p < bellMinPeriod p := Nat.mod_lt d (bellMinPeriod_pos hp)
    have hr_per : ∀ n : ℕ, (n + d % bellMinPeriod p).bell ≡ n.bell [MOD p] := by
      intro n
      have hmul : ((n + d % bellMinPeriod p) + (d / bellMinPeriod p) * bellMinPeriod p).bell ≡
          (n + d % bellMinPeriod p).bell [MOD p] :=
        bell_add_mul_modEq_of_modEq (bell_add_bellMinPeriod_modEq hp) (d / bellMinPeriod p)
          (n + d % bellMinPeriod p)
      have heq : (n + d % bellMinPeriod p) + (d / bellMinPeriod p) * bellMinPeriod p = n + d := by
        have hdm := Nat.div_add_mod d (bellMinPeriod p)
        rw [mul_comm] at hdm
        omega
      rw [heq] at hmul
      exact hmul.symm.trans (hper n)
    have hle := bellMinPeriod_le_of_pos_of_modEq hr_pos hr_per
    omega

/-- For every prime $p$, the minimal period divides Hall's period: $m_p \mid N_p$. -/
theorem bellMinPeriod_dvd_bellPeriod {p : ℕ} (hp : p.Prime) :
    bellMinPeriod p ∣ bellPeriod p :=
  (bellMinPeriod_dvd_iff hp (bellPeriod p)).mpr (bell_add_bellPeriod_modEq hp)

/-- For every prime $p$, $p \nmid m_p$. -/
theorem not_dvd_bellMinPeriod {p : ℕ} (hp : p.Prime) : ¬ p ∣ bellMinPeriod p :=
  fun hdvd ↦ not_dvd_bellPeriod hp (hdvd.trans (bellMinPeriod_dvd_bellPeriod hp))

/-- Prime-power factor removal from any period: if $p$ is prime, $p^k \mid d$, and
$B_{n + d} \equiv B_n \pmod{p}$ for all $n \in \mathbb{N}$, then
$B_{n + d / p^k} \equiv B_n \pmod{p}$ for all $n \in \mathbb{N}$. -/
theorem bell_isPeriod_div_prime_pow {p k d : ℕ} (hp : p.Prime) (hdvd : p ^ k ∣ d)
    (hper : ∀ n : ℕ, (n + d).bell ≡ n.bell [MOD p]) :
    ∀ n : ℕ, (n + d / p ^ k).bell ≡ n.bell [MOD p] := by
  have hm_dvd_d : bellMinPeriod p ∣ d := (bellMinPeriod_dvd_iff hp d).mpr hper
  have hm_dvd_mul : bellMinPeriod p ∣ p ^ k * (d / p ^ k) := by
    rwa [Nat.mul_div_cancel' hdvd]
  have hcop : Nat.Coprime (bellMinPeriod p) (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr (not_dvd_bellMinPeriod hp)).symm.pow_right k
  have hm_dvd_quot : bellMinPeriod p ∣ d / p ^ k := hcop.dvd_of_dvd_mul_left hm_dvd_mul
  exact (bellMinPeriod_dvd_iff hp (d / p ^ k)).mp hm_dvd_quot

end Nat

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity witness for Touchard congruence, Hall periodicity, minimal period,
and prime-power period removal at $p = 3$: verifies `Nat.Prime 3`, $N_3 = 13$,
$B_{3, 0} \equiv B_{1, 0} + B_{0, 0} \pmod{3}$, $m_3 \mid 13$, and the period-division instance
with $p = 3$, $k = 1$, and $d = 3 \cdot 13$. -/
theorem Bell.exists_bellPeriodicity_witness :
    Nat.Prime 3 ∧
      Nat.bellPeriod 3 = 13 ∧
      Int.rBell 3 0 ≡ Int.rBell 1 0 + Int.rBell 0 0 [ZMOD 3] ∧
      Nat.bellMinPeriod 3 ∣ 13 ∧
      (∀ n : ℕ, (n + 3 * 13).bell ≡ n.bell [MOD 3]) ∧
      (∀ n : ℕ, (n + (3 * 13) / 3 ^ 1).bell ≡ n.bell [MOD 3]) := by
  have hp3 : Nat.Prime 3 := by decide
  have hN3 : Nat.bellPeriod 3 = 13 := by
    rw [Nat.bellPeriod_def]
    decide
  have hper39 : ∀ n : ℕ, (n + 3 * 13).bell ≡ n.bell [MOD 3] := by
    intro n
    simpa [hN3] using Nat.bell_add_mul_bellPeriod_modEq hp3 3 n
  refine ⟨hp3, hN3, ?_, ?_, hper39, ?_⟩
  · simpa using Int.rBell_add_prime_pow_modEq hp3 1 0 0
  · simpa [hN3] using Nat.bellMinPeriod_dvd_bellPeriod hp3
  · exact Nat.bell_isPeriod_div_prime_pow hp3 (by decide : 3 ^ 1 ∣ 3 * 13) hper39

end
