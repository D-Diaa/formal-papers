/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.FiniteFreeProbability.Basic
public import PaperLib.Probability.FiniteFreeProbability.RootDistribution

import PaperLib.Analysis.Complex.RoucheDisk
import PaperLib.Analysis.Polynomial.PolarDerivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Rootedness of Finite Free Convolution and Rouché Perturbation Bounds

This module establishes the two analytic pillars governing the real zeros of finite free additive
convolutions and polynomial perturbations in finite free probability:

1. **Walsh--Marcus--Spielman--Srivastava formulas and real-rootedness**:
   - Multi-affine polarization `PaperLib.Polynomial.multiaffinePolarization` and its
     upper-half-plane nonvanishing via Laguerre polar-derivative chains
     (`PaperLib.Polynomial.multiaffinePolarization_ne_zero_of_im_pos`).
   - Differential identity
     `PaperLib.Polynomial.finiteFreeAddConv_eq_sum_eval_zero_iterate_derivative`,
     polarization identity `PaperLib.Polynomial.eval_finiteFreeAddConv_eq_multiaffinePolarization`,
     and Marcus--Spielman--Srivastava permutation-average identity
     `PaperLib.Polynomial.finiteFreeAddConv_eq_sum_perm_prod_X_sub_C`.
   - Real-rootedness preservation `PaperLib.Polynomial.splits_finiteFreeAddConv`,
     `PaperLib.Polynomial.card_roots_finiteFreeAddConv`,
     `PaperLib.Polynomial.splits_finiteFreeAddConvPow`,
     `PaperLib.Polynomial.card_roots_finiteFreeAddConvPow`,
     `PaperLib.Polynomial.splits_dilate`, and
     `PaperLib.Polynomial.splits_dilate_finiteFreeAddConvPow`.
2. **Rouché real-root perturbation and Lévy distance control**:
   - Disk-isolation perturbation theorem
     `PaperLib.Polynomial.splits_and_nodup_and_polyLevyDist_lt_of_norm_sub_lt` for all `1 ≤ d` and
     `0 < ε ≤ δ` via Rouché's theorem on closed disks (`PaperLib.Analysis.Complex.RoucheDisk`).
   - Boundary lower bound `PaperLib.Polynomial.norm_aeval_ge_mul_pow_of_mem_sphere` and
     signed-coefficient perturbation bound
     `PaperLib.Polynomial.splits_and_nodup_and_polyLevyDist_lt_of_signedCoeff_sub_le` using
     `(|z i| + ε) ^ (d - j)` for `1 ≤ d` and `0 < ε ≤ δ`.
-/

public section

noncomputable section

open Finset
open scoped Nat ComplexConjugate
open _root_.Polynomial

namespace PaperLib.Polynomial

/-! ### 1. Multi-affine polarization, explicit formulas, and Walsh--MSS real-rootedness -/

section WalshMSS

private lemma algebraMap_real_complex (x : ℝ) : algebraMap ℝ ℂ x = Complex.ofReal x := rfl

private lemma aeval_conj_real_poly (f : ℝ[X]) (z : ℂ) :
    aeval (conj z) f = conj (aeval z f) := by
  induction f using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [aeval_monomial, algebraMap_real_complex]

private lemma aeval_ofReal_real_poly (f : ℝ[X]) (x : ℝ) :
    aeval (x : ℂ) f = Complex.ofReal (f.eval x) := by
  induction f using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [aeval_monomial, eval_monomial, algebraMap_real_complex]

private lemma splits_multiset_prod_X_sub_C {R : Type*} [CommRing R] (s : Multiset R) :
    (s.map fun r ↦ X - C r).prod.Splits := by
  induction s using Multiset.induction_on with
  | empty => simp [Splits.one]
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]; exact Splits.mul (Splits.X_sub_C a) ih

private lemma splits_X_pow_real (d : ℕ) : (X ^ d : ℝ[X]).Splits := by
  induction d with
  | zero => simp [Splits.one]
  | succ k ih => rw [pow_succ]; exact Splits.mul ih Splits.X

private lemma splits_of_aeval_complex_im_pos_ne_zero {f : ℝ[X]}
    (hf : ∀ z : ℂ, 0 < z.im → aeval z f ≠ 0) : f.Splits := by
  by_cases hf0 : f = 0
  · subst hf0; exact Splits.zero
  let fC : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
  have hfC_ne : fC ≠ 0 := _root_.Polynomial.map_ne_zero hf0
  have hsplitsC : fC.Splits := IsAlgClosed.splits fC
  have him_zero : ∀ z ∈ fC.roots, z.im = 0 := fun z hz ↦ by
    have hev : aeval z f = 0 := by rw [aeval_def, ← eval_map]; exact (mem_roots hfC_ne).mp hz
    have hle : z.im ≤ 0 := le_of_not_gt fun hpos ↦ hf z hpos hev
    have hconj : aeval (conj z) f = 0 := by rw [aeval_conj_real_poly, hev, map_zero]
    have hge : 0 ≤ z.im := by
      by_contra hlt; push Not at hlt
      exact hf (conj z) (by simp; linarith) hconj
    exact le_antisymm hle hge
  let g : ℝ[X] := C f.leadingCoeff * (fC.roots.map fun z ↦ X - C z.re).prod
  have hg_splits : g.Splits := by
    simpa [g, Multiset.map_map] using
      Splits.mul (Splits.C _) (splits_multiset_prod_X_sub_C (fC.roots.map Complex.re))
  have hg_map : g.map (algebraMap ℝ ℂ) = fC := by
    dsimp only [g]
    rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_C,
      _root_.Polynomial.map_multiset_prod, Multiset.map_map,
      ← leadingCoeff_map_of_injective hinj f]
    have hfactors :
        fC.roots.map ((_root_.Polynomial.map (algebraMap ℝ ℂ)) ∘ fun z : ℂ ↦ X - C z.re) =
          fC.roots.map (fun z : ℂ ↦ X - C z) :=
      Multiset.map_congr rfl fun z hz ↦ by
        simp only [Function.comp_apply, _root_.Polynomial.map_sub, map_X,
          _root_.Polynomial.map_C]
        exact congrArg (X - ·) (congrArg C (Complex.ext rfl (by simp [him_zero z hz])))
    rw [hfactors]
    exact hsplitsC.eq_prod_roots.symm
  exact _root_.Polynomial.map_injective (algebraMap ℝ ℂ) hinj hg_map ▸ hg_splits

private lemma prod_X_sub_C_eq_sum_powerset {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∏ k : Fin d, (X - C (f k))) =
      ∑ S : Finset (Fin d), C ((-1 : R) ^ S.card * ∏ k ∈ S, f k) * X ^ (d - S.card) := by
  have hsub : (∏ k : Fin d, (X - C (f k))) =
      ∏ k ∈ (Finset.univ : Finset (Fin d)), ((-C (f k)) + X) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_; ring
  rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsdiff : (Finset.univ \ S).card = d - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_const, hsdiff, Finset.prod_neg, ← map_prod C f S]
  rw [map_mul, map_pow, map_neg, map_one]

private lemma prod_X_add_C_eq_sum_powerset {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∏ k : Fin d, (X + C (f k))) =
      ∑ S : Finset (Fin d), C (∏ k ∈ S, f k) * X ^ (d - S.card) := by
  have hadd : (∏ k : Fin d, (X + C (f k))) =
      ∏ k ∈ (Finset.univ : Finset (Fin d)), (C (f k) + X) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_; ring
  rw [hadd, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsdiff : (Finset.univ \ S).card = d - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_const, hsdiff, ← map_prod C f S]

private lemma multiset_esymm_cons {R : Type*} [CommRing R] (r : R) (s : Multiset R) (k : ℕ) :
    (r ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + r * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

private lemma coeff_finset_sum {ι R : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (lcoeff R n) f s

private lemma esymm_val_map {ι R : Type*} [CommRing R]
    (t : Finset ι) (f : ι → R) (m : ℕ) :
    (t.val.map f).esymm m = ∑ S ∈ t.powersetCard m, ∏ i ∈ S, f i := by
  classical
  induction t using Finset.induction_on generalizing m with
  | empty =>
    rcases m with _ | m
    · simp
    · rw [Finset.empty_val, Multiset.map_zero,
        Multiset.esymm_of_card_lt (by simp : (0 : Multiset R).card < m + 1)]
      symm
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      exfalso
      have hsub := (Finset.mem_powersetCard.mp hS).1
      have hcard := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
      exact Nat.zero_ne_add_one m hcard
  | @insert a t ha ih =>
    rcases m with _ | m
    · simp
    · rw [Finset.insert_val, Multiset.ndinsert_of_notMem (mt Finset.mem_val.mp ha),
        Multiset.map_cons, multiset_esymm_cons, ih (m + 1), ih m,
        Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image, Finset.mul_sum]
      · congr 1
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hS).1 hmem)
        rw [Finset.prod_insert haS]
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : a ∉ S₁ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hS₁).1 hmem)
        have h2 : a ∉ S₂ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hS₂).1 hmem)
        rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, heq]
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_image] at hS2
        obtain ⟨T, _, rfl⟩ := hS2
        exact ha ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self a T))

private lemma esymm_val_map_fin {d : ℕ} {R : Type*} [CommRing R]
    (t : Finset (Fin d)) (f : Fin d → R) (m : ℕ) :
    (t.val.map f).esymm m = ∑ S ∈ t.powersetCard m, ∏ i ∈ S, f i :=
  esymm_val_map t f m

private lemma filter_card_eq_powersetCard_univ {d : ℕ} (m : ℕ) :
    (Finset.univ : Finset (Finset (Fin d))).filter (fun S ↦ S.card = m) =
      Finset.univ.powersetCard m := by
  ext S; simp [Finset.mem_powersetCard]

private lemma coeff_prod_X_sub_C_eq_esymm {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R)
    {i : ℕ} (hi : i ≤ d) :
    (∏ k : Fin d, (X - C (f k))).coeff (d - i) =
      (-1 : R) ^ i * ((Finset.univ : Finset (Fin d)).val.map f).esymm i := by
  rw [prod_X_sub_C_eq_sum_powerset, coeff_finset_sum]
  have hterm : ∀ S : Finset (Fin d),
      (C ((-1 : R) ^ S.card * ∏ k ∈ S, f k) * X ^ (d - S.card)).coeff (d - i) =
        if S.card = i then (-1 : R) ^ i * ∏ k ∈ S, f k else 0 := fun S ↦ by
    rw [coeff_C_mul_X_pow]
    have hcard_le : S.card ≤ d := by
      simpa using Finset.card_le_univ S
    split_ifs with h1 h2
    · subst h2; rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter, filter_card_eq_powersetCard_univ, ← Finset.mul_sum,
    ← esymm_val_map_fin]

private lemma coeff_prod_X_add_C_eq_esymm {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R)
    {i : ℕ} (hi : i ≤ d) :
    (∏ k : Fin d, (X + C (f k))).coeff i =
      ((Finset.univ : Finset (Fin d)).val.map f).esymm (d - i) := by
  rw [prod_X_add_C_eq_sum_powerset, coeff_finset_sum]
  have hterm : ∀ S : Finset (Fin d),
      (C (∏ k ∈ S, f k) * X ^ (d - S.card)).coeff i =
        if S.card = d - i then ∏ k ∈ S, f k else 0 := fun S ↦ by
    rw [coeff_C_mul_X_pow]
    have hcard_le : S.card ≤ d := by simpa using Finset.card_le_univ S
    split_ifs with h1 h2
    · rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter, filter_card_eq_powersetCard_univ, ← esymm_val_map_fin]

private lemma esymm_const_univ {R : Type*} [CommRing R] (d : ℕ) (x : R) (m : ℕ) :
    ((Finset.univ : Finset (Fin d)).val.map (fun _ ↦ x)).esymm m =
      (d.choose m : R) * x ^ m := by
  rw [esymm_val_map_fin]
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
      ∏ _k ∈ S, x = x ^ m := fun S hS ↦ by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- The symmetric multi-affine polarization
`P_p(z_1, ..., z_d) = ∑_{i=0}^d (-1)^i * binom(d, i)⁻¹ * a_i^p * e_{d-i}(z_1, ..., z_d)`
of a polynomial `p : K[X]` at degree `d`. -/
@[expose] def multiaffinePolarization {K : Type*} [Field K] (d : ℕ) (p : K[X])
    (z : Fin d → K) : K :=
  ∑ i ∈ range (d + 1),
    (-1 : K) ^ i / (d.choose i : K) * signedCoeff d p i *
      ((Finset.univ : Finset (Fin d)).val.map z).esymm (d - i)

/-- Definitional unfolding of `PaperLib.Polynomial.multiaffinePolarization`. -/
theorem multiaffinePolarization_def {K : Type*} [Field K] (d : ℕ) (p : K[X]) (z : Fin d → K) :
    multiaffinePolarization d p z =
      ∑ i ∈ range (d + 1),
        (-1 : K) ^ i / (d.choose i : K) * signedCoeff d p i *
          ((Finset.univ : Finset (Fin d)).val.map z).esymm (d - i) := rfl

/-- Evaluating the multi-affine polarization on the diagonal `(x, ..., x)` recovers `p.eval x`
whenever `p.natDegree ≤ d`. -/
theorem multiaffinePolarization_diag {K : Type*} [Field K] [CharZero K] {d : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ d) (x : K) :
    multiaffinePolarization d p (fun _ ↦ x) = p.eval x := by
  rw [multiaffinePolarization_def, eval_eq_sum_signedCoeff hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [esymm_const_univ d x (d - i), Nat.choose_symm hid]
  have hch_ne : (d.choose i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hid).ne'
  field_simp [hch_ne]

private noncomputable def polarChain {R : Type*} [CommRing R] : List R → R[X] →ₗ[R] R[X]
  | [] => LinearMap.id
  | w :: rest => (polarChain rest).comp (polarDeriv (rest.length + 1) w)

private lemma polarDeriv_X_pow {R : Type*} [CommRing R] (n : ℕ) (w : R) {k : ℕ}
    (hk : k ≤ n + 1) :
    polarDeriv (n + 1) w (X ^ k) =
      ((n + 1 - k : ℕ) : R) • X ^ k + ((k : R) * w) • X ^ (k - 1) := by
  rcases k with _ | m
  · simp [polarDeriv_one, smul_eq_C_mul]
  · rw [polarDeriv_apply, derivative_X_pow, smul_eq_C_mul, smul_eq_C_mul, Nat.add_sub_cancel]
    have hpow : (X : R[X]) ^ (m + 1) = X * X ^ m := by ring
    rw [hpow, ← C_eq_natCast, Nat.cast_sub hk, C_sub, C_mul, C_eq_natCast]
    push_cast; ring

private lemma polarChain_X_pow {R : Type*} [CommRing R] (l : List R) {k : ℕ}
    (hk : k ≤ l.length) :
    polarChain l ((X : R[X]) ^ k) =
      C ((k ! : R) * ((l.length - k)! : R) * (Multiset.ofList l).esymm k) := by
  induction l generalizing k with
  | nil =>
    have hk0 := Nat.le_zero.mp hk
    subst hk0
    simp [polarChain]
  | cons w rest ih =>
    have hlen : (w :: rest).length = rest.length + 1 := rfl
    rw [hlen] at hk ⊢
    set n := rest.length
    change polarChain rest (polarDeriv (n + 1) w (X ^ k)) = _
    rw [polarDeriv_X_pow n w hk, map_add, map_smul, map_smul]
    rcases k with _ | m
    · have ih0 := ih (Nat.zero_le n)
      rw [pow_zero] at ih0
      rw [pow_zero, Nat.cast_zero, zero_mul, zero_smul, add_zero, ih0, smul_eq_C_mul, ← C_mul]
      simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
        Multiset.esymm_zero, Nat.factorial_succ]
      congr 1; push_cast; ring
    · rcases eq_or_lt_of_le hk with htop | hlt
      · have hmn := Nat.succ.inj htop
        subst hmn
        have hzero_esymm : (Multiset.ofList rest).esymm (n + 1) = 0 :=
          Multiset.esymm_of_card_lt (by simp [n])
        rw [Nat.sub_self, Nat.cast_zero, zero_smul, zero_add, Nat.add_sub_cancel,
          ih (le_rfl : n ≤ n), smul_eq_C_mul, ← C_mul]
        congr 1
        have hes : (Multiset.ofList (w :: rest)).esymm (n + 1) =
            w * (Multiset.ofList rest).esymm n := by
          change (w ::ₘ Multiset.ofList rest).esymm (n + 1) = _
          rw [multiset_esymm_cons, hzero_esymm, zero_add]
        rw [hes, Nat.sub_self, Nat.factorial_zero, Nat.factorial_succ]
        push_cast; ring
      · have hm1_le : m + 1 ≤ n := Nat.lt_succ_iff.mp hlt
        rw [Nat.add_sub_cancel, ih hm1_le, ih (Nat.le_of_succ_le hm1_le),
          smul_eq_C_mul, smul_eq_C_mul, ← C_mul, ← C_mul, ← C_add]
        congr 1
        have hes : (Multiset.ofList (w :: rest)).esymm (m + 1) =
            (Multiset.ofList rest).esymm (m + 1) + w * (Multiset.ofList rest).esymm m := by
          change (w ::ₘ Multiset.ofList rest).esymm (m + 1) = _
          exact multiset_esymm_cons w _ m
        have hfac_nm : ((n : R) - (m : R)) * ((n - (m + 1))! : R) = ((n - m)! : R) := by
          have hstep : n - m = (n - (m + 1)) + 1 := by omega
          rw [← Nat.cast_sub (Nat.le_of_lt (Nat.lt_of_succ_le hm1_le))]
          conv_rhs => rw [hstep, Nat.factorial_succ]
          rw [← hstep]; push_cast; rfl
        have hcast_sub : ((n + 1 - (m + 1) : ℕ) : R) = (n : R) - (m : R) := by
          rw [Nat.succ_sub_succ, Nat.cast_sub (Nat.le_of_lt (Nat.lt_of_succ_le hm1_le))]
        rw [hes, hcast_sub, Nat.succ_sub_succ n m, Nat.factorial_succ m]
        push_cast
        calc
          ((n : R) - (m : R)) * (((m : R) + 1) * (m ! : R) * ((n - (m + 1))! : R) *
              (Multiset.ofList rest).esymm (m + 1)) +
            ((m : R) + 1) * w * ((m ! : R) * ((n - m)! : R) * (Multiset.ofList rest).esymm m)
          _ = ((m : R) + 1) * (m ! : R) *
                (((n : R) - (m : R)) * ((n - (m + 1))! : R)) *
                (Multiset.ofList rest).esymm (m + 1) +
              ((m : R) + 1) * (m ! : R) * ((n - m)! : R) *
                (w * (Multiset.ofList rest).esymm m) := by ring
          _ = ((m : R) + 1) * (m ! : R) * ((n - m)! : R) *
                ((Multiset.ofList rest).esymm (m + 1) + w * (Multiset.ofList rest).esymm m) := by
            rw [hfac_nm]; ring

private lemma multiset_ofList_ofFn {α : Type*} {d : ℕ} (z : Fin d → α) :
    Multiset.ofList (List.ofFn z) = (Finset.univ : Finset (Fin d)).val.map z := by
  rw [List.ofFn_eq_map, Fin.univ_def]
  rfl

private lemma polarChain_ofFn_eq_C_mul_multiaffinePolarization {K : Type*} [Field K] [CharZero K]
    {d : ℕ} {p : K[X]} (hp : p.natDegree ≤ d) (z : Fin d → K) :
    polarChain (List.ofFn z) p = C ((d ! : K) * multiaffinePolarization d p z) := by
  conv_lhs => rw [eq_sum_signedCoeff hp]
  have hp_smul :
      (∑ i ∈ range (d + 1), C ((-1 : K) ^ i * signedCoeff d p i) * X ^ (d - i)) =
        ∑ i ∈ range (d + 1), ((-1 : K) ^ i * signedCoeff d p i) • (X : K[X]) ^ (d - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_eq_C_mul]
  rw [hp_smul, map_sum, multiaffinePolarization_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hlen : (List.ofFn z).length = d := List.length_ofFn
  have hsub_len : d - i ≤ (List.ofFn z).length := by omega
  rw [map_smul, polarChain_X_pow (List.ofFn z) hsub_len, hlen,
    show d - (d - i) = i by omega, multiset_ofList_ofFn, smul_eq_C_mul, ← C_mul]
  congr 1
  have hch_eq : ((d - i)! : K) * (i ! : K) = (d ! : K) / (d.choose i : K) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hid).ne')]
    have hnat := Nat.choose_mul_factorial_mul_factorial hid
    have hnat' : (d - i)! * i ! * d.choose i = d ! := by linarith
    exact_mod_cast hnat'
  have hch_ne : (d.choose i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hid).ne'
  calc
    (-1 : K) ^ i * signedCoeff d p i *
        (((d - i)! : K) * (i ! : K) *
          ((Finset.univ : Finset (Fin d)).val.map z).esymm (d - i))
    _ = (-1 : K) ^ i * signedCoeff d p i *
          (((d ! : K) / (d.choose i : K)) *
            ((Finset.univ : Finset (Fin d)).val.map z).esymm (d - i)) := by rw [hch_eq]
    _ = (d ! : K) * ((-1 : K) ^ i / (d.choose i : K) * signedCoeff d p i *
          ((Finset.univ : Finset (Fin d)).val.map z).esymm (d - i)) := by
      field_simp [hch_ne]

private lemma coeff_pred_prod_X_sub_C {s : Multiset ℂ} (hs : 1 ≤ s.card) :
    ((s.map fun α ↦ X - C α).prod).coeff (s.card - 1) = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Multiset.card_pos.mpr ht).ne'
      let qt : ℂ[X] := (t.map fun α ↦ X - C α).prod
      have hqt_monic : qt.Monic := monic_multiset_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x
      have hqt_deg : qt.natDegree = k + 1 := by
        dsimp only [qt]; rw [natDegree_multiset_prod_X_sub_C_eq_card, hk]
      have hqt_lead : qt.coeff (k + 1) = 1 := hqt_deg ▸ hqt_monic.leadingCoeff
      have hqt_sub : qt.coeff k = -t.sum := by simpa [qt, hk] using ih (Multiset.card_pos.mpr ht)
      simp only [Multiset.card_cons, hk, Nat.add_sub_cancel, Multiset.map_cons,
        Multiset.prod_cons, Multiset.sum_cons]
      change ((X - C a) * qt).coeff (k + 1) = -(a + t.sum)
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, hqt_sub, hqt_lead]; ring

private lemma im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma re_conj_I_mul (w : ℂ) : (conj Complex.I * w).re = w.im := by simp

private lemma polarChain_ne_zero_and_natDegree_eq_zero (l : List ℂ) (hl : ∀ w ∈ l, 0 < w.im)
    {P : ℂ[X]} (hP0 : P ≠ 0) (hPdeg : P.natDegree = l.length)
    (hProots : ∀ α ∈ P.rootSet ℂ, α.im ≤ 0) :
    polarChain l P ≠ 0 ∧ (polarChain l P).natDegree = 0 := by
  induction l generalizing P with
  | nil => exact ⟨hP0, hPdeg⟩
  | cons ζ rest ih =>
    set m := rest.length + 1
    set Q : ℂ[X] := polarDeriv m ζ P
    have hζ : 0 < ζ.im := hl ζ (List.mem_cons_self)
    have hrest : ∀ w ∈ rest, 0 < w.im := fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)
    have hm1 : 1 ≤ m := Nat.le_add_left 1 rest.length
    have hPdeg_m : P.natDegree = m := hPdeg
    have hQ_deg_le : Q.natDegree ≤ rest.length := by
      simpa [m] using natDegree_le_of_degree_le
        (degree_polarDeriv_le hm1 ζ (degree_le_of_natDegree_le hPdeg_m.le))
    have hsplitsP : P.Splits := IsAlgClosed.splits P
    have hcardP : P.roots.card = m := hsplitsP.natDegree_eq_card_roots.symm.trans hPdeg_m
    have hQ_coeff : Q.coeff rest.length = P.coeff m * (P.roots.map fun α ↦ ζ - α).sum := by
      have hc := coeff_polarDeriv m ζ P rest.length
      have hsub : ((m : ℤ) - (rest.length : ℤ) : ℂ) = 1 := by dsimp only [m]; push_cast; ring
      rw [hsub, one_mul] at hc
      have hprodP : P = C (P.coeff m) * (P.roots.map fun α ↦ X - C α).prod := by
        have hp := hsplitsP.eq_prod_roots; rwa [leadingCoeff, hPdeg_m] at hp
      have hP_prev : P.coeff rest.length = P.coeff m * (-P.roots.sum) := by
        conv_lhs => rw [hprodP]
        rw [coeff_C_mul]
        have hpred := coeff_pred_prod_X_sub_C (s := P.roots) (by omega)
        rw [show P.roots.card - 1 = rest.length by omega] at hpred
        rw [hpred]
      have hsum_diff : (P.roots.map fun α ↦ ζ - α).sum = (m : ℂ) * ζ - P.roots.sum := by
        rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcardP,
          nsmul_eq_mul, Multiset.map_id']
      change (polarDeriv m ζ P).coeff rest.length = _
      rw [hc, show rest.length + 1 = m from rfl, hP_prev, hsum_diff]; ring
    have hsum_im_pos : 0 < ((P.roots.map fun α ↦ ζ - α).sum).im := by
      rw [im_multiset_sum, Multiset.map_map]
      have hle_sum :
          (P.roots.map fun _ ↦ ζ.im).sum ≤
            (P.roots.map (Complex.im ∘ fun α ↦ ζ - α)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun α hα ↦ by
          have hα_im := hProots α
            ((mem_rootSet_of_ne hP0).mpr (by simpa using (mem_roots hP0).mp hα))
          simp only [Function.comp_apply, Complex.sub_im]; linarith
      rw [Multiset.map_const', Multiset.sum_replicate, hcardP, nsmul_eq_mul] at hle_sum
      exact lt_of_lt_of_le (mul_pos (by positivity : (0 : ℝ) < m) hζ) hle_sum
    have hsum_ne : (P.roots.map fun α ↦ ζ - α).sum ≠ 0 := fun hzero ↦
      lt_irrefl (0 : ℝ) (by rwa [hzero, Complex.zero_im] at hsum_im_pos)
    have hQ_coeff_ne : Q.coeff rest.length ≠ 0 := by
      rw [hQ_coeff]; exact mul_ne_zero (hPdeg_m ▸ leadingCoeff_ne_zero.mpr hP0) hsum_ne
    have hQ0 : Q ≠ 0 := fun hzero ↦ hQ_coeff_ne (by simp [hzero])
    have hQdeg : Q.natDegree = rest.length :=
      le_antisymm hQ_deg_le (le_natDegree_of_ne_zero hQ_coeff_ne)
    have hQroots : ∀ α ∈ Q.rootSet ℂ, α.im ≤ 0 := fun α hα ↦ by
      have hQ_eq : Q = polarDeriv P.natDegree ζ P := by dsimp only [Q]; rw [hPdeg_m]
      rw [hQ_eq] at hα
      have hζ_im : 0 < (conj Complex.I * ζ).re := by rw [re_conj_I_mul]; exact hζ
      have hle := re_star_mul_le_of_mem_rootSet_polarDeriv hP0
        (by omega : 1 ≤ P.natDegree) Complex.I_ne_zero
        (fun w hw ↦ by rw [re_conj_I_mul]; exact hProots w hw) hζ_im hα
      rwa [re_conj_I_mul] at hle
    exact ih hrest hQ0 hQdeg hQroots

/-- **Upper-half-plane nonvanishing of multi-affine polarization**: if `p : ℝ[X]` is nonzero of
degree `d` and splits over `ℝ`, then `multiaffinePolarization d (p.map (algebraMap ℝ ℂ)) z ≠ 0`
for every tuple `z : Fin d → ℂ` with `0 < (z i).im` for all `i`. -/
theorem multiaffinePolarization_ne_zero_of_im_pos {d : ℕ} {p : ℝ[X]} (hp0 : p ≠ 0)
    (hpdeg : p.natDegree = d) (hps : p.Splits) {z : Fin d → ℂ} (hz : ∀ i : Fin d, 0 < (z i).im) :
    multiaffinePolarization d (p.map (algebraMap ℝ ℂ)) z ≠ 0 := by
  let P : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := _root_.Polynomial.map_ne_zero hp0
  have hPdeg_d : P.natDegree = d := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hpdeg]
  have hPdeg : P.natDegree = (List.ofFn z).length := by
    rw [hPdeg_d, List.length_ofFn]
  have hProots : ∀ α ∈ P.rootSet ℂ, α.im ≤ 0 := by
    have hp_prod : p = C p.leadingCoeff * (p.roots.map fun x ↦ X - C x).prod :=
      hps.eq_prod_roots
    have hP_prod : P = C (p.leadingCoeff : ℂ) *
        ((p.roots.map (algebraMap ℝ ℂ)).map fun α ↦ X - C α).prod := by
      dsimp only [P]; conv_lhs => rw [hp_prod]
      rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_C,
        _root_.Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl fun x _ ↦ by simp
    intro α hα
    have hmem : α ∈ P.roots :=
      (mem_roots hP0).mpr (by simpa using (mem_rootSet_of_ne hP0).mp hα)
    rw [hP_prod, roots_C_mul _ (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0)),
      roots_multiset_prod_X_sub_C] at hmem
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hmem
    simp
  have hl : ∀ w ∈ List.ofFn z, 0 < w.im := fun w hw ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hz i
  have hchain_ne := (polarChain_ne_zero_and_natDegree_eq_zero (List.ofFn z) hl hP0 hPdeg hProots).1
  rw [polarChain_ofFn_eq_C_mul_multiaffinePolarization hPdeg_d.le z] at hchain_ne
  intro hzero
  rw [hzero, mul_zero, C_0] at hchain_ne
  exact hchain_ne rfl

private lemma coeff_iterate_derivative_eq {R : Type*} [CommSemiring R] (p : R[X])
    (k m : ℕ) :
    (_root_.Polynomial.derivative^[k] p).coeff m =
      ((m + k).descFactorial k : R) * p.coeff (m + k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih (m + 1),
      show m + 1 + k = m + (k + 1) by ring, Nat.descFactorial_succ,
      show m + (k + 1) - k = m + 1 by omega]
    push_cast; ring

/-- **Differential formula for finite free additive convolution**: for `p, q : K[X]` with
`p.natDegree ≤ d` over a characteristic-zero field `K`,
`finiteFreeAddConv d p q = (d !)⁻¹ * ∑_{k=0}^d q^{(d - k)}(0) * p^{(k)}`. -/
theorem finiteFreeAddConv_eq_sum_eval_zero_iterate_derivative {K : Type*} [Field K] [CharZero K]
    {d : ℕ} {p : K[X]} (hp : p.natDegree ≤ d) (q : K[X]) :
    finiteFreeAddConv d p q =
      C ((d ! : K)⁻¹) *
        ∑ k ∈ range (d + 1),
          C ((_root_.Polynomial.derivative^[d - k] q).eval 0) *
            (_root_.Polynomial.derivative^[k] p) := by
  ext m
  rw [coeff_C_mul, coeff_finset_sum]
  rcases lt_or_ge d m with hm | hm
  · have hlhs : (finiteFreeAddConv d p q).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_finiteFreeAddConv_le d p q) hm)
    have hrhs : ∀ k ∈ range (d + 1),
        (C ((_root_.Polynomial.derivative^[d - k] q).eval 0) *
          (_root_.Polynomial.derivative^[k] p)).coeff m = 0 := fun k _ ↦ by
      rw [coeff_C_mul, coeff_iterate_derivative_eq,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + k), mul_zero, mul_zero]
    rw [hlhs, Finset.sum_eq_zero hrhs, mul_zero]
  · set r := d - m
    have hdr : d - r = m := Nat.sub_sub_self hm
    have hsc : signedCoeff d (finiteFreeAddConv d p q) r =
        (-1 : K) ^ r * (finiteFreeAddConv d p q).coeff m := by
      rw [signedCoeff_def, hdr]
    have hlhs : (finiteFreeAddConv d p q).coeff m =
        (-1 : K) ^ r *
          ∑ i ∈ range (r + 1),
            (((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * m ! : ℕ) : K) *
              signedCoeff d p i * signedCoeff d q (r - i) := by
      have h1 := signedCoeff_finiteFreeAddConv d p q (Nat.sub_le d m)
      rw [hsc, hdr] at h1
      have h2 := congrArg ((-1 : K) ^ r * ·) h1
      simpa [← mul_assoc, ← pow_add, ← two_mul] using h2
    have hrhs_term : ∀ k ∈ range (d + 1),
        (C ((_root_.Polynomial.derivative^[d - k] q).eval 0) *
          (_root_.Polynomial.derivative^[k] p)).coeff m =
          if k ≤ r then
            ((d - k)! : K) * ((m + k).descFactorial k : K) * q.coeff (d - k) * p.coeff (m + k)
          else 0 := fun k _ ↦ by
      rw [coeff_C_mul, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative_eq q (d - k) 0,
        zero_add, Nat.descFactorial_self, coeff_iterate_derivative_eq p k m]
      split_ifs with hk
      · ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + k), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hrhs_term, ← Finset.sum_filter,
      show (range (d + 1)).filter (· ≤ r) = range (r + 1) by
        ext k; simp only [mem_filter, mem_range]; omega,
      ← Finset.sum_range_reflect (fun k ↦
        ((d - k)! : K) * ((m + k).descFactorial k : K) * q.coeff (d - k) * p.coeff (m + k)) (r + 1)]
    rw [hlhs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hsub_add : m + (r - i) = d - i := by omega
    have hdesc : ((d - i).descFactorial (r - i) : K) * (m ! : K) = ((d - i)! : K) := by
      have hnat : ∀ b ≤ d - i, (d - i).descFactorial b * (d - i - b)! = (d - i)! := by
        intro b hb
        induction b with
        | zero => simp
        | succ b ih =>
          have hstep : d - i - b = (d - i - (b + 1)) + 1 := by omega
          have hfac : (d - i - b) * (d - i - (b + 1))! = (d - i - b)! := by
            conv_rhs => rw [hstep, Nat.factorial_succ]
            rw [hstep]
          calc
            (d - i).descFactorial (b + 1) * (d - i - (b + 1))!
              = (d - i - b) * (d - i).descFactorial b * (d - i - (b + 1))! := by
                rw [Nat.descFactorial_succ]
            _ = (d - i).descFactorial b * ((d - i - b) * (d - i - (b + 1))!) := by ring
            _ = (d - i).descFactorial b * (d - i - b)! := by rw [hfac]
            _ = (d - i)! := ih (by omega)
      have hnat' := hnat (r - i) (by omega)
      rw [show d - i - (r - i) = m by omega] at hnat'
      exact_mod_cast hnat'
    have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hdf_ne : (d ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hp_sc : p.coeff (d - i) = (-1 : K) ^ i * signedCoeff d p i := by
      rw [signedCoeff_def, ← mul_assoc, ← pow_add, ← two_mul]; simp
    have hq_sc : q.coeff (d - (r - i)) = (-1 : K) ^ (r - i) * signedCoeff d q (r - i) := by
      rw [signedCoeff_def, ← mul_assoc, ← pow_add, ← two_mul]; simp
    rw [show r + 1 - 1 - i = r - i by omega, hsub_add, hp_sc, hq_sc]
    have hsign : (-1 : K) ^ i * (-1 : K) ^ (r - i) = (-1 : K) ^ r := by
      rw [← pow_add, Nat.add_sub_of_le hir]
    calc
      (-1 : K) ^ r * ((((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * m ! : ℕ) : K) *
          signedCoeff d p i * signedCoeff d q (r - i))
      _ = (d ! : K)⁻¹ * (((d - (r - i))! : K) * (((d - i)! : K) / (m ! : K)) *
            ((-1 : K) ^ (r - i) * signedCoeff d q (r - i)) *
            ((-1 : K) ^ i * signedCoeff d p i)) := by
        rw [← hsign]; push_cast; field_simp [hdf_ne, hm_ne]
      _ = (d ! : K)⁻¹ * (((d - (r - i))! : K) * ((d - i).descFactorial (r - i) : K) *
            ((-1 : K) ^ (r - i) * signedCoeff d q (r - i)) *
            ((-1 : K) ^ i * signedCoeff d p i)) := by
        rw [← hdesc, mul_div_cancel_right₀ _ hm_ne]

/-- **Polarization identity for finite free additive convolution**: for `p : K[X]` and
`q(x) = ∏ l, (x - μ l)` over a characteristic-zero field `K`,
`(p ⊞_d q)(x) = P_p(x - μ_0, ..., x - μ_{d-1})`. -/
theorem eval_finiteFreeAddConv_eq_multiaffinePolarization {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (p : K[X]) (μ : Fin d → K) (x : K) :
    (finiteFreeAddConv d p (∏ l : Fin d, (X - C (μ l)))).eval x =
      multiaffinePolarization d p (fun l ↦ x - μ l) := by
  let q : K[X] := ∏ l : Fin d, (X - C (μ l))
  have hq_deg : q.natDegree ≤ d := by
    refine (natDegree_prod_le _ _).trans ?_
    simp
  have hq_comp : q.comp (X + C x) = ∏ l : Fin d, (X + C (x - μ l)) := by
    dsimp only [q]
    rw [_root_.Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp only [sub_comp, X_comp, C_comp, C_sub]; ring
  have hesymm_comp : ∀ i ≤ d,
      ((Finset.univ : Finset (Fin d)).val.map fun l ↦ x - μ l).esymm (d - i) =
        ∑ j ∈ range (d - i + 1),
          (-1 : K) ^ j * signedCoeff d q j * (((d - j).choose i : ℕ) : K) *
            x ^ (d - i - j) := fun i hi ↦ by
    rw [← coeff_prod_X_add_C_eq_esymm (fun l ↦ x - μ l) hi, ← hq_comp]
    conv_lhs => rw [eq_sum_signedCoeff hq_deg]
    rw [_root_.Polynomial.sum_comp, coeff_finset_sum]
    have hterm : ∀ j ∈ range (d + 1),
        ((C ((-1 : K) ^ j * signedCoeff d q j) * X ^ (d - j)).comp (X + C x)).coeff i =
          if j ≤ d - i then
            (-1 : K) ^ j * signedCoeff d q j * (((d - j).choose i : ℕ) : K) * x ^ (d - i - j)
          else 0 := fun j hj_mem ↦ by
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj_mem)
      rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
      have hpow : ((X + C x : K[X]) ^ (d - j)).coeff i =
          if i ≤ d - j then (((d - j).choose i : ℕ) : K) * x ^ (d - j - i) else 0 := by
        rw [add_pow, coeff_finset_sum]
        have hbin : ∀ m ∈ range (d - j + 1),
            (X ^ m * C x ^ (d - j - m) * (((d - j).choose m : ℕ) : K[X])).coeff i =
              if m = i then (((d - j).choose i : ℕ) : K) * x ^ (d - j - i) else 0 := fun m _ ↦ by
          rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ m), coeff_C_mul_X_pow]
          by_cases hmi : m = i
          · subst hmi; simp [mul_comm]
          · simp [hmi, Ne.symm hmi]
        rw [Finset.sum_congr rfl hbin, ← Finset.sum_filter]
        split_ifs with hidj
        · rw [show (range (d - j + 1)).filter (· = i) = {i} by
              ext m; simp only [mem_filter, mem_range, mem_singleton]; omega,
            Finset.sum_singleton]
        · rw [show (range (d - j + 1)).filter (· = i) = ∅ by
              ext m; simp only [mem_filter, mem_range, notMem_empty, iff_false]; omega,
            Finset.sum_empty]
      rw [hpow]
      split_ifs with h1 h2
      · rw [show d - j - i = d - i - j by omega]; ring
      · exfalso; exact h2 (by omega)
      · exfalso; exact h1 (by omega)
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      show (range (d + 1)).filter (· ≤ d - i) = range (d - i + 1) by
        ext j; simp only [mem_filter, mem_range]; omega]
  rw [multiaffinePolarization_def]
  have hrhs_rewr :
      (∑ i ∈ range (d + 1), (-1 : K) ^ i / (d.choose i : K) * signedCoeff d p i *
        ((Finset.univ : Finset (Fin d)).val.map fun l ↦ x - μ l).esymm (d - i)) =
      ∑ i ∈ range (d + 1), (-1 : K) ^ i / (d.choose i : K) * signedCoeff d p i *
        ∑ j ∈ range (d - i + 1),
          (-1 : K) ^ j * signedCoeff d q j * (((d - j).choose i : ℕ) : K) *
            x ^ (d - i - j) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hesymm_comp i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [hrhs_rewr]
  have hrhs_expand :
      (∑ i ∈ range (d + 1), (-1 : K) ^ i / (d.choose i : K) * signedCoeff d p i *
        ∑ j ∈ range (d - i + 1),
          (-1 : K) ^ j * signedCoeff d q j * (((d - j).choose i : ℕ) : K) * x ^ (d - i - j)) =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1),
        (-1 : K) ^ (i + j) *
          ((((d - i)! * (d - j)! : ℕ) : K) / ((d ! * (d - (i + j))! : ℕ) : K)) *
          signedCoeff d p i * signedCoeff d q j * x ^ (d - (i + j)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hjdi : j ≤ d - i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hij : i + j ≤ d := by omega
    have hidj : i ≤ d - j := by omega
    have hch_d : (d.choose i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hid).ne'
    have hfac_d : (d ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hfac_ij : ((d - (i + j))! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : (d.choose i : K) * (i ! : K) * ((d - i)! : K) = (d ! : K) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hid
      have hnat' : d.choose i * i ! * (d - i)! = d ! := by linarith
      exact_mod_cast hnat'
    have h2 : (((d - j).choose i : ℕ) : K) * (i ! : K) * ((d - (i + j))! : K) =
        ((d - j)! : K) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hidj
      rw [show d - j - i = d - (i + j) by omega] at hnat
      have hnat' : (d - j).choose i * i ! * (d - (i + j))! = (d - j)! := by linarith
      exact_mod_cast hnat'
    have hratio : (((d - j).choose i : ℕ) : K) / (d.choose i : K) =
        (((d - i)! * (d - j)! : ℕ) : K) / ((d ! * (d - (i + j))! : ℕ) : K) := by
      push_cast
      rw [div_eq_div_iff hch_d (mul_ne_zero hfac_d hfac_ij)]
      calc
        (((d - j).choose i : ℕ) : K) * ((d ! : K) * ((d - (i + j))! : K))
        _ = (((d - j).choose i : ℕ) : K) * (d.choose i * (i ! : K) * ((d - i)! : K)) *
              ((d - (i + j))! : K) := by rw [h1]; ring
        _ = ((((d - j).choose i : ℕ) * (i ! : K) * ((d - (i + j))! : K))) *
              ((d - i)! : K) * (d.choose i : K) := by ring
        _ = ((d - i)! : K) * ((d - j)! : K) * (d.choose i : K) := by rw [h2]; ring
    rw [show d - i - j = d - (i + j) by omega, pow_add]
    calc
      (-1 : K) ^ i / (d.choose i : K) * signedCoeff d p i *
          ((-1 : K) ^ j * signedCoeff d q j * (((d - j).choose i : ℕ) : K) * x ^ (d - (i + j)))
      _ = ((-1 : K) ^ i * (-1 : K) ^ j) * ((((d - j).choose i : ℕ) : K) / (d.choose i : K)) *
            signedCoeff d p i * signedCoeff d q j * x ^ (d - (i + j)) := by ring
      _ = ((-1 : K) ^ i * (-1 : K) ^ j) *
            ((((d - i)! * (d - j)! : ℕ) : K) / ((d ! * (d - (i + j))! : ℕ) : K)) *
            signedCoeff d p i * signedCoeff d q j * x ^ (d - (i + j)) := by rw [hratio]
  rw [hrhs_expand]
  rw [eval_eq_sum_signedCoeff (natDegree_finiteFreeAddConv_le d p q)]
  have hconv_sum :
      (∑ r ∈ range (d + 1),
        (-1 : K) ^ r * signedCoeff d (finiteFreeAddConv d p q) r * x ^ (d - r)) =
      ∑ r ∈ range (d + 1), ∑ i ∈ range (r + 1),
        (-1 : K) ^ (i + (r - i)) *
          ((((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * (d - (i + (r - i)))! : ℕ) : K)) *
          signedCoeff d p i * signedCoeff d q (r - i) * x ^ (d - (i + (r - i))) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [signedCoeff_finiteFreeAddConv d p q (Nat.lt_succ_iff.mp (mem_range.mp hr)),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.add_sub_of_le hir]; ring
  rw [hconv_sum,
    Finset.sum_sigma' (range (d + 1)) (fun i ↦ range (d - i + 1))
      (fun i j ↦ (-1 : K) ^ (i + j) *
        ((((d - i)! * (d - j)! : ℕ) : K) / ((d ! * (d - (i + j))! : ℕ) : K)) *
        signedCoeff d p i * signedCoeff d q j * x ^ (d - (i + j))),
    Finset.sum_sigma' (range (d + 1)) (fun r ↦ range (r + 1))
      (fun r i ↦ (-1 : K) ^ (i + (r - i)) *
        ((((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * (d - (i + (r - i)))! : ℕ) : K)) *
        signedCoeff d p i * signedCoeff d q (r - i) * x ^ (d - (i + (r - i))))]
  symm
  refine Finset.sum_bij (fun ij _ ↦ ⟨ij.1 + ij.2, ij.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij; simp only [mem_sigma, mem_range] at hij ⊢; omega
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    simp only [Sigma.mk.injEq] at heq; obtain ⟨h1, rfl⟩ := heq
    exact Sigma.ext rfl (heq_of_eq (Nat.add_left_cancel h1))
  · rintro ⟨r, i⟩ hri; simp only [mem_sigma, mem_range] at hri
    exact ⟨⟨i, r - i⟩, by simp only [mem_sigma, mem_range]; omega,
      Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
  · rintro ⟨i, j⟩ _; simp only [Nat.add_sub_cancel_left]

private lemma exists_perm_image_eq {d : ℕ} {U V : Finset (Fin d)} (hcard : U.card = V.card) :
    ∃ σ : Equiv.Perm (Fin d), U.image (⇑σ) = V := by
  have hcard_c : Uᶜ.card = Vᶜ.card := by
    simp only [Finset.card_compl, hcard]
  obtain ⟨eU⟩ := Fintype.truncEquivOfCardEq (by simpa using hcard : Fintype.card U = Fintype.card V)
  obtain ⟨eUc⟩ := Fintype.truncEquivOfCardEq
    (by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact hcard_c : Fintype.card (Uᶜ : Finset (Fin d)) = Fintype.card (Vᶜ : Finset (Fin d)))
  refine ⟨⟨
    fun x ↦ if hx : x ∈ U then (eU ⟨x, hx⟩ : Fin d) else
      (eUc ⟨x, Finset.mem_compl.mpr hx⟩ : Fin d),
    fun y ↦ if hy : y ∈ V then (eU.symm ⟨y, hy⟩ : Fin d) else
      (eUc.symm ⟨y, Finset.mem_compl.mpr hy⟩ : Fin d),
    fun x ↦ by
      by_cases hx : x ∈ U
      · simp [hx, (eU ⟨x, hx⟩).2]
      · have hnot : (eUc ⟨x, Finset.mem_compl.mpr hx⟩ : Fin d) ∉ V :=
          Finset.mem_compl.mp (eUc ⟨x, Finset.mem_compl.mpr hx⟩).2
        simp [hx, hnot],
    fun y ↦ by
      by_cases hy : y ∈ V
      · simp [hy, (eU.symm ⟨y, hy⟩).2]
      · have hnot : (eUc.symm ⟨y, Finset.mem_compl.mpr hy⟩ : Fin d) ∉ U :=
          Finset.mem_compl.mp (eUc.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
        simp [hy, hnot]⟩, ?_⟩
  ext y
  simp only [Finset.mem_image, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [hx, (eU ⟨x, hx⟩).2]
  · intro hy
    refine ⟨(eU.symm ⟨y, hy⟩ : Fin d), (eU.symm ⟨y, hy⟩).2, ?_⟩
    simp [(eU.symm ⟨y, hy⟩).2]

private lemma card_perm_image_eq {d : ℕ} {U V : Finset (Fin d)} (hcard : U.card = V.card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin d))).filter
        fun σ : Equiv.Perm (Fin d) ↦ U.image (⇑σ) = V).card =
      U.card ! * (d - U.card)! := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_image_eq hcard
  have hbij :
      ((Finset.univ : Finset (Equiv.Perm (Fin d))).filter
          fun σ : Equiv.Perm (Fin d) ↦ U.image (⇑σ) = V).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin d))).filter
          fun τ : Equiv.Perm (Fin d) ↦ U.image (⇑τ) = U).card := by
    refine Finset.card_bij (fun (σ : Equiv.Perm (Fin d)) _ ↦ σ₀⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmemV : σ u ∈ V := by rw [← hσ]; exact Finset.mem_image_of_mem _ hu
        rw [← hσ₀, Finset.mem_image] at hmemV
        obtain ⟨u', hu', hu'eq⟩ := hmemV
        have hact : (σ₀⁻¹ * σ) u = u' := by
          rw [Equiv.Perm.mul_apply, ← hu'eq, ← Equiv.Perm.mul_apply, inv_mul_cancel,
            Equiv.Perm.one_apply]
        exact hact ▸ hu'
      · intro hx
        have hxV : σ₀ x ∈ V := by rw [← hσ₀]; exact Finset.mem_image_of_mem _ hx
        rw [← hσ, Finset.mem_image] at hxV
        obtain ⟨u, hu, hueq⟩ := hxV
        refine ⟨u, hu, ?_⟩
        rw [Equiv.Perm.mul_apply, hueq, ← Equiv.Perm.mul_apply, inv_mul_cancel,
          Equiv.Perm.one_apply]
    · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel heq
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨σ₀ * τ, ?_, inv_mul_cancel_left σ₀ τ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmemU : τ u ∈ U := by rw [← hτ]; exact Finset.mem_image_of_mem _ hu
        rw [← hσ₀]
        exact Finset.mem_image_of_mem _ hmemU
      · intro hy
        rw [← hσ₀, Finset.mem_image] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        rw [← hτ, Finset.mem_image] at hu
        obtain ⟨u', hu', rfl⟩ := hu
        exact ⟨u', hu', rfl⟩
  rw [hbij]
  have hiff : ∀ τ : Equiv.Perm (Fin d), U.image (⇑τ) = U ↔ ∀ x, x ∈ U ↔ τ x ∈ U := fun τ ↦ by
    constructor
    · intro h x
      constructor
      · intro hx; rw [← h]; exact Finset.mem_image_of_mem _ hx
      · intro htx
        have htx' : τ x ∈ U.image (⇑τ) := by rwa [h]
        obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp htx'
        exact τ.injective hueq ▸ hu
    · intro h
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (h x).mp hx
      · intro hy
        refine ⟨τ⁻¹ y, ?_, by simp⟩
        exact (h (τ⁻¹ y)).mpr (by simpa using hy)
  let F : Finset (Equiv.Perm (Fin d)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin d))).filter fun τ ↦ U.image (⇑τ) = U
  have hF_card : F.card = Fintype.card {τ : Equiv.Perm (Fin d) // U.image (⇑τ) = U} := by
    dsimp only [F]
    rw [Fintype.card_subtype]
  change F.card = _
  rw [hF_card]
  have heq_type : {τ : Equiv.Perm (Fin d) // U.image (⇑τ) = U} ≃
      (Equiv.Perm U × Equiv.Perm (Uᶜ : Finset (Fin d))) :=
    { toFun := fun ⟨τ, hτ⟩ ↦
        (⟨fun u ↦ ⟨τ u.1, ((hiff τ).mp hτ u.1).mp u.2⟩,
          fun u ↦ ⟨τ⁻¹ u.1, ((hiff τ).mp hτ (τ⁻¹ u.1)).mpr (by simp [u.2])⟩,
          fun u ↦ Subtype.ext (by simp), fun u ↦ Subtype.ext (by simp)⟩,
         ⟨fun v ↦ ⟨τ v.1, Finset.mem_compl.mpr fun hmem ↦
            Finset.mem_compl.mp v.2 (((hiff τ).mp hτ v.1).mpr hmem)⟩,
          fun v ↦ ⟨τ⁻¹ v.1, Finset.mem_compl.mpr fun hmem ↦
            Finset.mem_compl.mp v.2 (by simpa using ((hiff τ).mp hτ (τ⁻¹ v.1)).mp hmem)⟩,
          fun v ↦ Subtype.ext (by simp), fun v ↦ Subtype.ext (by simp)⟩)
      invFun := fun ⟨α, β⟩ ↦ ⟨⟨
        fun x ↦ if hx : x ∈ U then (α ⟨x, hx⟩ : Fin d) else
          (β ⟨x, Finset.mem_compl.mpr hx⟩ : Fin d),
        fun y ↦ if hy : y ∈ U then (α.symm ⟨y, hy⟩ : Fin d) else
          (β.symm ⟨y, Finset.mem_compl.mpr hy⟩ : Fin d),
        fun x ↦ by
          by_cases hx : x ∈ U
          · simp [hx, (α ⟨x, hx⟩).2]
          · have hnot : (β ⟨x, Finset.mem_compl.mpr hx⟩ : Fin d) ∉ U :=
              Finset.mem_compl.mp (β ⟨x, Finset.mem_compl.mpr hx⟩).2
            simp [hx, hnot],
        fun y ↦ by
          by_cases hy : y ∈ U
          · simp [hy, (α.symm ⟨y, hy⟩).2]
          · have hnot : (β.symm ⟨y, Finset.mem_compl.mpr hy⟩ : Fin d) ∉ U :=
              Finset.mem_compl.mp (β.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
            simp [hy, hnot]⟩,
        by
          ext y
          rw [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩; simp [hx, (α ⟨x, hx⟩).2]
          · intro hy
            refine ⟨(α.symm ⟨y, hy⟩ : Fin d), (α.symm ⟨y, hy⟩).2, ?_⟩
            simp [(α.symm ⟨y, hy⟩).2]⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x ∈ U <;> simp
      right_inv := fun ⟨α, β⟩ ↦ Prod.ext
        (Equiv.ext fun u ↦ Subtype.ext (by simp))
        (Equiv.ext fun v ↦ Subtype.ext (by simp [Finset.mem_compl.mp v.2])) }
  rw [Fintype.card_congr heq_type, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

private lemma sum_perm_prod_eq {K : Type*} [CommRing K] {d : ℕ}
    (U : Finset (Fin d)) (s : Fin d → K) :
    ∑ σ : Equiv.Perm (Fin d), ∏ k ∈ U, s (σ k) =
      ((U.card ! * (d - U.card)! : ℕ) : K) *
        ∑ V ∈ Finset.univ.powersetCard U.card, ∏ v ∈ V, s v := by
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
    (t := (Finset.univ : Finset (Fin d)).powersetCard U.card)
    (g := fun σ : Equiv.Perm (Fin d) ↦ U.image (⇑σ))
    (fun σ _ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_image_of_injective U σ.injective⟩)
    (fun σ ↦ ∏ k ∈ U, s (σ k))
  rw [← hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  have hVc : U.card = V.card := (Finset.mem_powersetCard.mp hV).2.symm
  have hconst : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter
      (fun σ : Equiv.Perm (Fin d) ↦ U.image (⇑σ) = V),
      ∏ k ∈ U, s (σ k) = ∏ v ∈ V, s v := fun σ hσ ↦ by
    have hV_eq : U.image (⇑σ) = V := (Finset.mem_filter.mp hσ).2
    rw [← hV_eq, Finset.prod_image (fun x _ y _ hxy ↦ σ.injective hxy)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_perm_image_eq hVc]

/-- **Permutation-average formula for finite free additive convolution** (Marcus--Spielman--
Srivastava): for roots `r, s : Fin d → K` over a characteristic-zero field `K`,
`finiteFreeAddConv d (∏ k, (X - C (r k))) (∏ l, (X - C (s l)))` equals
`(d !)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∏ k : Fin d, (X - C (r k + s (σ k)))`. -/
theorem finiteFreeAddConv_eq_sum_perm_prod_X_sub_C {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (r s : Fin d → K) :
    finiteFreeAddConv d (∏ k : Fin d, (X - C (r k))) (∏ l : Fin d, (X - C (s l))) =
      C ((d ! : K)⁻¹) *
        ∑ σ : Equiv.Perm (Fin d), ∏ k : Fin d, (X - C (r k + s (σ k))) := by
  let p : K[X] := ∏ k : Fin d, (X - C (r k))
  let q : K[X] := ∏ l : Fin d, (X - C (s l))
  have hr_sc : ∀ i ≤ d, signedCoeff d p i = ∑ T ∈ Finset.univ.powersetCard i, ∏ k ∈ T, r k :=
    fun i hi ↦ by
      dsimp only [p]
      rw [signedCoeff_def, coeff_prod_X_sub_C_eq_esymm r hi, ← mul_assoc, ← pow_add, ← two_mul]
      simp only [pow_mul, neg_one_sq, one_pow, one_mul, esymm_val_map_fin]
  have hs_sc : ∀ j ≤ d, signedCoeff d q j = ∑ V ∈ Finset.univ.powersetCard j, ∏ v ∈ V, s v :=
    fun j hj ↦ by
      dsimp only [q]
      rw [signedCoeff_def, coeff_prod_X_sub_C_eq_esymm s hj, ← mul_assoc, ← pow_add, ← two_mul]
      simp only [pow_mul, neg_one_sq, one_pow, one_mul, esymm_val_map_fin]
  have hperm_exp : ∀ σ : Equiv.Perm (Fin d),
      (∏ k : Fin d, (X - C (r k + s (σ k)))) =
        ∑ m ∈ range (d + 1),
          C ((-1 : K) ^ m *
            ∑ S ∈ Finset.univ.powersetCard m, ∑ T ∈ S.powerset,
              (∏ k ∈ T, r k) * (∏ k ∈ S \ T, s (σ k))) * X ^ (d - m) := fun σ ↦ by
    rw [prod_X_sub_C_eq_sum_powerset (fun k ↦ r k + s (σ k))]
    have hsplit :
        (∑ S : Finset (Fin d),
          C ((-1 : K) ^ S.card * ∏ k ∈ S, (r k + s (σ k))) * X ^ (d - S.card)) =
        ∑ m ∈ range (d + 1), ∑ S ∈ Finset.univ.powersetCard m,
          C ((-1 : K) ^ m * ∏ k ∈ S, (r k + s (σ k))) * X ^ (d - m) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Finset (Fin d))))
        (t := range (d + 1))
        (g := fun S : Finset (Fin d) ↦ S.card)
        (fun S _ ↦ mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
        (fun S ↦ C ((-1 : K) ^ S.card * ∏ k ∈ S, (r k + s (σ k))) * X ^ (d - S.card))
      rw [← hfib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfil : (Finset.univ : Finset (Finset (Fin d))).filter (fun S ↦ S.card = m) =
          Finset.univ.powersetCard m := by
        ext S; simp [Finset.mem_powersetCard]
      rw [hfil]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hsplit]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
    congr 3
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_add]
  simp_rw [hperm_exp]
  rw [Finset.sum_comm, Finset.mul_sum, finiteFreeAddConv_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [← Finset.sum_mul, ← map_sum, ← mul_assoc, ← C_mul]
  congr 2
  have hrhs_pull :
      (d ! : K)⁻¹ *
        ∑ x : Equiv.Perm (Fin d), (-1 : K) ^ m *
          ∑ S ∈ Finset.univ.powersetCard m, ∑ T ∈ S.powerset,
            (∏ k ∈ T, r k) * ∏ k ∈ S \ T, s (x k) =
      (-1 : K) ^ m * ((∑ x : Equiv.Perm (Fin d), ∑ S ∈ Finset.univ.powersetCard m,
        ∑ T ∈ S.powerset, (∏ k ∈ T, r k) * ∏ k ∈ S \ T, s (x k)) * (d ! : K)⁻¹) := by
    rw [← Finset.mul_sum]; ring
  rw [hrhs_pull]
  congr 1
  have hinner :
      (∑ σ : Equiv.Perm (Fin d), ∑ S ∈ Finset.univ.powersetCard m, ∑ T ∈ S.powerset,
        (∏ k ∈ T, r k) * (∏ k ∈ S \ T, s (σ k))) =
      ∑ S ∈ Finset.univ.powersetCard m, ∑ T ∈ S.powerset,
        (∏ k ∈ T, r k) *
          (((S \ T).card ! * (d - (S \ T).card)! : ℕ) : K) *
            ∑ V ∈ Finset.univ.powersetCard (S \ T).card, ∏ v ∈ V, s v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.mul_sum, sum_perm_prod_eq (S \ T) s, mul_assoc]
  rw [hinner]
  let fpair (T U : Finset (Fin d)) : K :=
    (∏ k ∈ T, r k) * (((U.card ! * (d - U.card)! : ℕ) : K) *
      ∑ V ∈ Finset.univ.powersetCard U.card, ∏ v ∈ V, s v)
  have hbij :
      (∑ S ∈ Finset.univ.powersetCard m, ∑ T ∈ S.powerset, fpair T (S \ T)) =
        ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset.filter (fun T ↦ T.card ≤ m),
          ∑ U ∈ (Finset.univ \ T).powersetCard (m - T.card), fpair T U := by
    rw [Finset.sum_sigma' (Finset.univ.powersetCard m) (fun S ↦ S.powerset),
      Finset.sum_sigma' ((Finset.univ : Finset (Fin d)).powerset.filter (fun T ↦ T.card ≤ m))
        (fun T ↦ (Finset.univ \ T).powersetCard (m - T.card))]
    refine Finset.sum_bij (fun ST _ ↦ ⟨ST.2, ST.1 \ ST.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨S, T⟩ hST
      simp only [mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
        Finset.mem_filter, Finset.subset_univ, true_and] at hST ⊢
      obtain ⟨hSm, hTS⟩ := hST
      refine ⟨(Finset.card_le_card hTS).trans_eq hSm, ⟨fun x hx ↦ ?_, ?_⟩⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · rw [Finset.card_sdiff_of_subset hTS, hSm]
    · rintro ⟨S₁, T₁⟩ hST1 ⟨S₂, T₂⟩ hST2 heq
      simp only [Sigma.mk.injEq] at heq
      obtain ⟨rfl, hdiff⟩ := heq
      have hdiff' : S₁ \ T₁ = S₂ \ T₁ := eq_of_heq hdiff
      simp only [mem_sigma, Finset.mem_powerset] at hST1 hST2
      have h1 : S₁ = T₁ ∪ (S₁ \ T₁) := (Finset.union_sdiff_of_subset hST1.2).symm
      have h2 : S₂ = T₁ ∪ (S₂ \ T₁) := (Finset.union_sdiff_of_subset hST2.2).symm
      rw [h1, hdiff', ← h2]
    · rintro ⟨T, U⟩ hTU
      simp only [mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and, Finset.mem_powersetCard] at hTU
      obtain ⟨hTm, hUs, hUc⟩ := hTU
      have hdisj : Disjoint T U := Finset.disjoint_left.mpr fun x hxT hxU ↦
        (Finset.mem_sdiff.mp (hUs hxU)).2 hxT
      refine ⟨⟨T ∪ U, T⟩, ?_, ?_⟩
      · simp only [mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_powerset, Finset.subset_union_left, and_true]
        rw [Finset.card_union_of_disjoint hdisj, hUc, Nat.add_sub_of_le hTm]
      · exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
    · rintro ⟨S, T⟩ _; rfl
  have hgroup_eq :
      (∑ S ∈ Finset.univ.powersetCard m, ∑ T ∈ S.powerset,
        (∏ k ∈ T, r k) * (((S \ T).card ! * (d - (S \ T).card)! : ℕ) : K) *
          ∑ V ∈ Finset.univ.powersetCard (S \ T).card, ∏ v ∈ V, s v) =
      ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset.filter (fun T ↦ T.card ≤ m),
        ∑ U ∈ (Finset.univ \ T).powersetCard (m - T.card), fpair T U := by
    simpa [fpair, mul_assoc] using hbij
  rw [hgroup_eq]
  have hfib_T := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin d)).powerset.filter (fun T ↦ T.card ≤ m))
    (t := range (m + 1))
    (g := fun T : Finset (Fin d) ↦ T.card)
    (fun T hT ↦ mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))
    (fun T ↦ ∑ U ∈ (Finset.univ \ T).powersetCard (m - T.card), fpair T U)
  rw [← hfib_T, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hid : i ≤ d := him.trans hmd
  have hfil : ((Finset.univ : Finset (Fin d)).powerset.filter (fun T ↦ T.card ≤ m)).filter
      (fun T ↦ T.card = i) = Finset.univ.powersetCard i := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, hTi⟩; exact hTi
    · intro hTi; exact ⟨hTi ▸ him, hTi⟩
  rw [hfil]
  have hinner_T : ∀ T ∈ Finset.univ.powersetCard i,
      (∑ U ∈ (Finset.univ \ T).powersetCard (m - T.card), fpair T U) =
        (∏ k ∈ T, r k) * (((d - i).choose (m - i) : ℕ) : K) *
          (((m - i)! * (d - (m - i))! : ℕ) : K) * signedCoeff d q (m - i) := by
    intro T hT
    have hTc : T.card = i := (Finset.mem_powersetCard.mp hT).2
    have hconst : ∀ U ∈ (Finset.univ \ T).powersetCard (m - T.card),
        fpair T U = (∏ k ∈ T, r k) * (((m - i)! * (d - (m - i))! : ℕ) : K) *
          signedCoeff d q (m - i) := fun U hU ↦ by
      have hUc : U.card = m - i := (Finset.mem_powersetCard.mp hU).2.trans (by rw [hTc])
      dsimp only [fpair]
      rw [hUc, hs_sc (m - i) (by omega), mul_assoc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTc]
    ring
  rw [Finset.sum_congr rfl hinner_T, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← hr_sc i hid]
  have hdf_ne : (d ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hdm_ne : ((d - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_eq : (((d - i).choose (m - i) : ℕ) : K) * ((m - i)! : K) * ((d - m)! : K) =
      ((d - i)! : K) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : m - i ≤ d - i)
    rw [show d - i - (m - i) = d - m by omega] at hnat
    have hnat' : (d - i).choose (m - i) * (m - i)! * (d - m)! = (d - i)! := by linarith
    exact_mod_cast hnat'
  have hratio : (((d - i).choose (m - i) : ℕ) : K) * (((m - i)! * (d - (m - i))! : ℕ) : K) *
      (d ! : K)⁻¹ = (((d - i)! * (d - (m - i))! : ℕ) : K) / ((d ! * (d - m)! : ℕ) : K) := by
    push_cast
    rw [eq_div_iff (mul_ne_zero hdf_ne hdm_ne)]
    calc
      (((d - i).choose (m - i) : ℕ) : K) * (((m - i)! : K) * ((d - (m - i))! : K)) *
          (d ! : K)⁻¹ * ((d ! : K) * ((d - m)! : K))
      _ = ((((d - i).choose (m - i) : ℕ) : K) * ((m - i)! : K) * ((d - m)! : K)) *
            ((d - (m - i))! : K) * ((d ! : K)⁻¹ * (d ! : K)) := by ring
      _ = ((d - i)! : K) * ((d - (m - i))! : K) := by rw [hch_eq, inv_mul_cancel₀ hdf_ne, mul_one]
  dsimp only [p, q]
  calc
    (((d - i)! * (d - (m - i))! : ℕ) : K) / ((d ! * (d - m)! : ℕ) : K) *
        signedCoeff d (∏ k : Fin d, (X - C (r k))) i *
        signedCoeff d (∏ l : Fin d, (X - C (s l))) (m - i)
    _ = ((((d - i).choose (m - i) : ℕ) : K) * (((m - i)! * (d - (m - i))! : ℕ) : K) *
          (d ! : K)⁻¹) * signedCoeff d (∏ k : Fin d, (X - C (r k))) i *
          signedCoeff d (∏ l : Fin d, (X - C (s l))) (m - i) := by rw [← hratio]
    _ = signedCoeff d (∏ k : Fin d, (X - C (r k))) i * (((d - i).choose (m - i) : ℕ) : K) *
        (((m - i)! * (d - (m - i))! : ℕ) : K) *
        signedCoeff d (∏ l : Fin d, (X - C (s l))) (m - i) * (d ! : K)⁻¹ := by ring

/-- **Walsh--Marcus--Spielman--Srivastava Real-Rootedness Theorem**: if `p` and `q` are monic
degree-`d` real polynomials that split over `ℝ`, then their finite free additive convolution
`finiteFreeAddConv d p q` splits over `ℝ`. -/
theorem splits_finiteFreeAddConv {d : ℕ} {p q : ℝ[X]} (hp : p.Monic) (hpd : p.natDegree = d)
    (hps : p.Splits) (hq : q.Monic) (hqd : q.natDegree = d) (hqs : q.Splits) :
    (finiteFreeAddConv d p q).Splits := by
  refine splits_of_aeval_complex_im_pos_ne_zero fun z₀ hz₀ ↦ ?_
  have hq_card : q.roots.card = d := hqs.natDegree_eq_card_roots.symm.trans hqd
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin d → ℝ, (Finset.univ : Finset (Fin d)).val.map μ = q.roots := by
    have hlen : q.roots.toList.length = d := by simp [hq_card]
    refine ⟨fun i ↦ q.roots.toList[i.1]' (hlen ▸ i.2), ?_⟩
    rw [← multiset_ofList_ofFn]
    conv_rhs => rw [← Multiset.coe_toList q.roots]
    congr 1
    exact List.ext_get (by simp [hlen]) fun i hi1 hi2 ↦ by simp
  have hq_prod : q = ∏ l : Fin d, (X - C (μ l)) := by
    have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq (hq_card.trans hqd.symm)
    rw [← hμ] at hprod
    simpa [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using hprod.symm
  have hqC_prod : q.map (algebraMap ℝ ℂ) = ∏ l : Fin d, (X - C (μ l : ℂ)) := by
    conv_lhs => rw [hq_prod]
    rw [_root_.Polynomial.map_prod]
    exact Finset.prod_congr rfl fun l _ ↦ by simp [algebraMap_real_complex]
  have hconv_map : (finiteFreeAddConv d p q).map (algebraMap ℝ ℂ) =
      finiteFreeAddConv d (p.map (algebraMap ℝ ℂ)) (q.map (algebraMap ℝ ℂ)) :=
    map_finiteFreeAddConv (algebraMap ℝ ℂ) d p q
  rw [aeval_def, ← eval_map, hconv_map, hqC_prod,
    eval_finiteFreeAddConv_eq_multiaffinePolarization (p.map (algebraMap ℝ ℂ))
      (fun l ↦ (μ l : ℂ)) z₀]
  exact multiaffinePolarization_ne_zero_of_im_pos hp.ne_zero hpd hps fun l ↦ by simp [hz₀]

/-- If `p` and `q` are monic degree-`d` real polynomials that split over `ℝ`, then
`finiteFreeAddConv d p q` has `d` real roots counted with multiplicity. -/
theorem card_roots_finiteFreeAddConv {d : ℕ} {p q : ℝ[X]} (hp : p.Monic) (hpd : p.natDegree = d)
    (hps : p.Splits) (hq : q.Monic) (hqd : q.natDegree = d) (hqs : q.Splits) :
    (finiteFreeAddConv d p q).roots.card = d :=
  (splits_finiteFreeAddConv hp hpd hps hq hqd hqs).natDegree_eq_card_roots.symm.trans
    (natDegree_finiteFreeAddConv hp hpd hq hqd)

/-- For a monic degree-`d` real polynomial `p` that splits over `ℝ`, every iterated finite free
additive convolution power `finiteFreeAddConvPow d p n` splits over `ℝ`. -/
theorem splits_finiteFreeAddConvPow {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hps : p.Splits) (n : ℕ) : (finiteFreeAddConvPow d p n).Splits := by
  induction n with
  | zero => rw [finiteFreeAddConvPow_zero]; exact splits_X_pow_real d
  | succ k ih =>
    rw [finiteFreeAddConvPow_succ]
    exact splits_finiteFreeAddConv (finiteFreeAddConvPow_monic hp hd k)
      (natDegree_finiteFreeAddConvPow hp hd k) ih hp hd hps

/-- For a monic degree-`d` real polynomial `p` that splits over `ℝ`, every iterated finite free
additive convolution power `finiteFreeAddConvPow d p n` has `d` real roots counted with
multiplicity. -/
theorem card_roots_finiteFreeAddConvPow {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hps : p.Splits) (n : ℕ) : (finiteFreeAddConvPow d p n).roots.card = d :=
  (splits_finiteFreeAddConvPow hp hd hps n).natDegree_eq_card_roots.symm.trans
    (natDegree_finiteFreeAddConvPow hp hd n)

/-- Degree-`d` polynomial dilation `dilate d a p` preserves splitting for monic degree-`d`
polynomials over any field `K`. -/
theorem splits_dilate {K : Type*} [Field K] {d : ℕ} {p : K[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hps : p.Splits) (a : K) : (dilate d a p).Splits := by
  have hcard : p.roots.card = d := hps.natDegree_eq_card_roots.symm.trans hd
  rw [dilate_eq_prod_roots hp hd hcard a]
  exact splits_multiset_prod_X_sub_C _

/-- Every dilation `dilate d a (finiteFreeAddConvPow d p n)` of an iterated finite free additive
convolution power of a monic splitting real polynomial splits over `ℝ`. -/
theorem splits_dilate_finiteFreeAddConvPow {d : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hps : p.Splits) (n : ℕ) (a : ℝ) :
    (dilate d a (finiteFreeAddConvPow d p n)).Splits :=
  splits_dilate (finiteFreeAddConvPow_monic hp hd n)
    (natDegree_finiteFreeAddConvPow hp hd n) (splits_finiteFreeAddConvPow hp hd hps n) a

end WalshMSS

/-! ### 2. Rouché real-root perturbation and Lévy distance bounds -/

section RouchePerturbation

private lemma eq_prod_X_sub_C_of_roots_map {d : ℕ} {h : ℝ[X]} (hh_monic : h.Monic)
    (hh_deg : h.natDegree = d) {z : Fin d → ℝ}
    (hz_roots : (Finset.univ : Finset (Fin d)).val.map z = h.roots) :
    h = ∏ k : Fin d, (X - C (z k)) := by
  have hcard : h.roots.card = d := by
    rw [← hz_roots, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hh_monic (hcard.trans hh_deg.symm)
  rw [← hz_roots] at hprod
  simpa [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using hprod.symm

private lemma range_succ_eq_insert_zero_Icc (d : ℕ) :
    Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
  ext j; simp only [mem_range, mem_insert, mem_Icc]; omega

private lemma pow_card_le_prod_norm {d : ℕ} (s : Finset (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ)
    (ζ : ℂ) (z : Fin d → ℝ) (hs : ∀ k ∈ s, δ ≤ ‖ζ - (z k : ℂ)‖) :
    δ ^ s.card ≤ ∏ k ∈ s, ‖ζ - (z k : ℂ)‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    exact mul_le_mul (hs a (Finset.mem_insert_self a t))
      (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)) (pow_nonneg hδ _) (norm_nonneg _)

private lemma le_norm_add_norm_of_abs_sub {a b c : ℝ} (hab : c ≤ |a - b|) (u : ℂ) :
    c ≤ ‖u - (a : ℂ)‖ + ‖u - (b : ℂ)‖ := by
  have hc : c ≤ ‖(a : ℂ) - (b : ℂ)‖ := by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖(a : ℂ) - (b : ℂ)‖ ≤ ‖(a : ℂ) - u‖ + ‖u - (b : ℂ)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le ((a : ℂ) - u) (u - (b : ℂ))
  rw [norm_sub_rev (a : ℂ) u] at htri
  exact hc.trans htri

/-- **Rouché Disk-Isolation Real-Root Perturbation Theorem**: suppose `1 ≤ d` and `h, q : ℝ[X]`
are monic polynomials of degree `d`, where `h` has strictly increasing simple real roots
`z : Fin d → ℝ` separated by at least `2 * δ > 0`. If `0 < ε ≤ δ` and
`‖aeval ζ q - aeval ζ h‖ < ‖aeval ζ h‖` for every `i : Fin d` and `ζ ∈ Metric.sphere (z i : ℂ) ε`,
then `q` splits into `d` distinct simple real roots `w : Fin d → ℝ` satisfying `|w i - z i| < ε`
for every `i`, and `polyLevyDist q h < ε`. -/
theorem splits_and_nodup_and_polyLevyDist_lt_of_norm_sub_lt {d : ℕ} (hd1 : 1 ≤ d)
    {h q : ℝ[X]} (hh_monic : h.Monic) (hh_deg : h.natDegree = d)
    (hq_monic : q.Monic) (hq_deg : q.natDegree = d)
    {z : Fin d → ℝ} (hz_mono : StrictMono z)
    (hz_roots : (Finset.univ : Finset (Fin d)).val.map z = h.roots)
    {δ ε : ℝ} (hδ : 0 < δ) (hsep : ∀ i j : Fin d, i ≠ j → 2 * δ ≤ |z i - z j|)
    (hε_pos : 0 < ε) (hεδ : ε ≤ δ)
    (hrouche : ∀ i : Fin d, ∀ ζ ∈ Metric.sphere (z i : ℂ) ε,
      ‖aeval ζ q - aeval ζ h‖ < ‖aeval ζ h‖) :
    q.Splits ∧ q.roots.card = d ∧ q.roots.Nodup ∧
      (∃ w : Fin d → ℝ, StrictMono w ∧
        (Finset.univ : Finset (Fin d)).val.map w = q.roots ∧
        ∀ i : Fin d, |w i - z i| < ε) ∧
      polyLevyDist q h < ε := by
  let hC : ℂ[X] := h.map (algebraMap ℝ ℂ)
  let qC : ℂ[X] := q.map (algebraMap ℝ ℂ)
  let rC : ℂ[X] := (q - h).map (algebraMap ℝ ℂ)
  have hC_sum : hC + rC = qC := by
    dsimp only [hC, qC, rC]
    rw [← _root_.Polynomial.map_add, add_sub_cancel]
  have hh_prod : h = ∏ k : Fin d, (X - C (z k)) :=
    eq_prod_X_sub_C_of_roots_map hh_monic hh_deg hz_roots
  have hC_roots : hC.roots = (Finset.univ : Finset (Fin d)).val.map fun k ↦ (z k : ℂ) := by
    have hhC_prod : hC = (((Finset.univ : Finset (Fin d)).val.map fun k ↦ (z k : ℂ)).map
        fun α ↦ X - C α).prod := by
      dsimp only [hC]
      conv_lhs => rw [hh_prod]
      rw [_root_.Polynomial.map_prod, Multiset.map_map, Finset.prod_eq_multiset_prod]
      congr 1
      exact Multiset.map_congr rfl fun k _ ↦ by simp [algebraMap_real_complex]
    rw [hhC_prod, roots_multiset_prod_X_sub_C]
  have hcount_eq : ∀ i : Fin d,
      qC.roots.countP (fun ζ ↦ ‖ζ - (z i : ℂ)‖ < ε) = 1 := fun i ↦ by
    have hlt_sph : ∀ ζ ∈ Metric.sphere (z i : ℂ) ε, ‖rC.eval ζ‖ < ‖hC.eval ζ‖ := fun ζ hζ ↦ by
      have hr : rC.eval ζ = aeval ζ q - aeval ζ h := by
        dsimp only [rC]; rw [eval_map, ← aeval_def, map_sub]
      have hh : hC.eval ζ = aeval ζ h := by dsimp only [hC]; rw [eval_map, ← aeval_def]
      rw [hr, hh]; exact hrouche i ζ hζ
    have hrc := roots_countP_norm_lt_add_eq hε_pos hlt_sph
    rw [hC_sum, hC_roots, Multiset.countP_map] at hrc
    have hfilter : ((Finset.univ : Finset (Fin d)).val.filter
        fun k ↦ ‖(z k : ℂ) - (z i : ℂ)‖ < ε) = ({i} : Finset (Fin d)).val := by
      rw [← Finset.filter_val]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlt
        by_contra hne
        have hs := hsep k i hne
        have hnorm_ge : 2 * δ ≤ ‖(z k : ℂ) - (z i : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hs
        linarith
      · rintro rfl; simpa using hε_pos
    rw [hfilter, Finset.singleton_val, Multiset.card_singleton] at hrc
    exact hrc
  have hex : ∀ i : Fin d, ∃ ζ ∈ qC.roots, ‖ζ - (z i : ℂ)‖ < ε := fun i ↦ by
    have hpos : 0 < qC.roots.countP (fun ζ ↦ ‖ζ - (z i : ℂ)‖ < ε) := by
      rw [hcount_eq i]; omega
    exact Multiset.countP_pos.mp hpos
  choose ζ hζ_root hζ_ball using hex
  have hζ_im : ∀ i : Fin d, (ζ i).im = 0 := fun i ↦ by
    by_contra him
    have hconj_ne : conj (ζ i) ≠ ζ i := fun h ↦ him (Complex.conj_eq_iff_im.mp h)
    have hqC_ne : qC ≠ 0 := (hq_monic.map (algebraMap ℝ ℂ)).ne_zero
    have hq_zero : aeval (ζ i) q = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hqC_ne).mp (hζ_root i)
    have hconj_zero : aeval (conj (ζ i)) q = 0 := by
      rw [aeval_conj_real_poly, hq_zero, map_zero]
    have hconj_root : conj (ζ i) ∈ qC.roots := by
      rw [mem_roots hqC_ne]; rwa [aeval_def, ← eval_map] at hconj_zero
    have hconj_ball : ‖conj (ζ i) - (z i : ℂ)‖ < ε := by
      rw [show conj (ζ i) - (z i : ℂ) = conj (ζ i - (z i : ℂ)) by simp, Complex.norm_conj]
      exact hζ_ball i
    let pair : Multiset ℂ := ζ i ::ₘ {conj (ζ i)}
    have hpair_nodup : pair.Nodup := by
      simp [pair, hconj_ne.symm]
    have hpair_le : pair ≤ qC.roots := by
      rw [Multiset.le_iff_subset hpair_nodup]
      intro u hu
      simp only [pair, Multiset.mem_cons, Multiset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hζ_root i
      · exact hconj_root
    have h2 : 2 ≤ qC.roots.countP (fun u ↦ ‖u - (z i : ℂ)‖ < ε) := by
      have hsub := Multiset.countP_le_of_le (fun u ↦ ‖u - (z i : ℂ)‖ < ε) hpair_le
      have hpair_count : pair.countP (fun u ↦ ‖u - (z i : ℂ)‖ < ε) = 2 := by
        change (ζ i ::ₘ (conj (ζ i) ::ₘ 0)).countP (fun u ↦ ‖u - (z i : ℂ)‖ < ε) = 2
        rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
        simp [hζ_ball i, hconj_ball]
      omega
    linarith [hcount_eq i]
  let w : Fin d → ℝ := fun i ↦ (ζ i).re
  have hw_coe : ∀ i : Fin d, (w i : ℂ) = ζ i := fun i ↦ Complex.ext rfl (by simp [hζ_im i])
  have hw_dist : ∀ i : Fin d, |w i - z i| < ε := fun i ↦ by
    have hb := hζ_ball i
    rwa [← hw_coe i, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
  have hw_root : ∀ i : Fin d, q.eval (w i) = 0 := fun i ↦ by
    have hqC_ne : qC ≠ 0 := (hq_monic.map (algebraMap ℝ ℂ)).ne_zero
    have hz0 : aeval (ζ i) q = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hqC_ne).mp (hζ_root i)
    rwa [← hw_coe i, aeval_ofReal_real_poly, Complex.ofReal_eq_zero] at hz0
  have hw_mono : StrictMono w := fun i j hij ↦ by
    have hz_lt : z i < z j := hz_mono hij
    have hs := hsep i j hij.ne
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hz_lt)] at hs
    linarith [(abs_lt.mp (hw_dist i)).2, (abs_lt.mp (hw_dist j)).1]
  let sw : Multiset ℝ := (Finset.univ : Finset (Fin d)).val.map w
  have hsw_nodup : sw.Nodup := Multiset.Nodup.map hw_mono.injective Finset.univ.nodup
  have hsw_sub : sw ≤ q.roots := by
    rw [Multiset.le_iff_subset hsw_nodup]
    intro x hx; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots hq_monic.ne_zero).mpr (hw_root i)
  have hsw_card : sw.card = d := by simp [sw]
  have hsw_eq : sw = q.roots := Multiset.eq_of_le_of_card_le hsw_sub
    ((card_roots' q).trans_eq (hq_deg.trans hsw_card.symm))
  have hq_card : q.roots.card = d := hsw_eq ▸ hsw_card
  have hq_splits : q.Splits := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_monic (hq_card.trans hq_deg.symm)]
    exact splits_multiset_prod_X_sub_C q.roots
  have hlevy : polyLevyDist q h < ε := by
    rw [polyLevyDist_def, rootDistribution_eq_empiricalRootMeasure hq_deg hsw_eq,
      rootDistribution_eq_empiricalRootMeasure hh_deg hz_roots]
    exact ProbabilityTheory.levyDist_empiricalRootMeasure_lt_of_equiv hd1
      (Equiv.refl (Fin d)) hw_dist
  exact ⟨hq_splits, hq_card, hsw_eq ▸ hsw_nodup, ⟨w, hw_mono, hsw_eq, hw_dist⟩, hlevy⟩

/-- Boundary lower bound on `|h(ζ)|` for a monic degree-`d` polynomial `h` whose roots
`z : Fin d → ℝ` are separated by at least `2 * δ > 0`: for every `i : Fin d`, `0 < ε ≤ δ`, and
`ζ ∈ Metric.sphere (z i : ℂ) ε`, we have `ε * δ ^ (d - 1) ≤ ‖aeval ζ h‖`. -/
theorem norm_aeval_ge_mul_pow_of_mem_sphere {d : ℕ} {h : ℝ[X]}
    (hh_monic : h.Monic) (hh_deg : h.natDegree = d) {z : Fin d → ℝ}
    (hz_roots : (Finset.univ : Finset (Fin d)).val.map z = h.roots)
    {δ ε : ℝ} (hδ : 0 < δ) (hsep : ∀ i j : Fin d, i ≠ j → 2 * δ ≤ |z i - z j|)
    (hε_pos : 0 < ε) (hεδ : ε ≤ δ) {i : Fin d} {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (z i : ℂ) ε) :
    ε * δ ^ (d - 1) ≤ ‖aeval ζ h‖ := by
  have hh_prod : h = ∏ k : Fin d, (X - C (z k)) :=
    eq_prod_X_sub_C_of_roots_map hh_monic hh_deg hz_roots
  have hhC_eval : aeval ζ h = ∏ k : Fin d, (ζ - (z k : ℂ)) := by
    conv_lhs => rw [hh_prod]
    rw [map_prod]; exact Finset.prod_congr rfl fun k _ ↦ by simp
  have hζ_norm : ‖ζ - (z i : ℂ)‖ = ε := mem_sphere_iff_norm.mp hζ
  rw [hhC_eval, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hζ_norm]
  refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
  rw [← show (Finset.univ.erase i).card = d - 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]]
  refine pow_card_le_prod_norm (Finset.univ.erase i) hδ.le ζ z fun k hk ↦ ?_
  have htri := le_norm_add_norm_of_abs_sub (hsep i k (Finset.mem_erase.mp hk).1.symm) ζ
  linarith

/-- **Rouché Real-Root Perturbation and Lévy Distance Theorem**: suppose `1 ≤ d` and `h, q : ℝ[X]`
are monic polynomials of degree `d`, where `h` has strictly increasing simple real roots
`z : Fin d → ℝ` separated by at least `2 * δ > 0`. If `0 < ε ≤ δ`, `0 ≤ B`,
`|signedCoeff d q j - signedCoeff d h j| ≤ B` for `1 ≤ j ≤ d`, and
`B * max_i ∑_{j=1}^d (|z i| + ε)^{d - j} < ε * δ^{d - 1}`, then `q` splits into `d` simple real
roots `w : Fin d → ℝ` satisfying `|w i - z i| < ε` for every `i`, and `polyLevyDist q h < ε`. -/
theorem splits_and_nodup_and_polyLevyDist_lt_of_signedCoeff_sub_le {d : ℕ} (hd1 : 1 ≤ d)
    {h q : ℝ[X]} (hh_monic : h.Monic) (hh_deg : h.natDegree = d)
    (hq_monic : q.Monic) (hq_deg : q.natDegree = d)
    {z : Fin d → ℝ} (hz_mono : StrictMono z)
    (hz_roots : (Finset.univ : Finset (Fin d)).val.map z = h.roots)
    {δ ε B : ℝ} (hδ : 0 < δ) (hsep : ∀ i j : Fin d, i ≠ j → 2 * δ ≤ |z i - z j|)
    (hε_pos : 0 < ε) (hεδ : ε ≤ δ) (hB_nonneg : 0 ≤ B)
    (hcoeff : ∀ j, 1 ≤ j → j ≤ d → |signedCoeff d q j - signedCoeff d h j| ≤ B)
    (hbound :
      B * ((Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd1⟩, Finset.mem_univ _⟩ fun i ↦
        ∑ j ∈ Finset.Icc 1 d, (|z i| + ε) ^ (d - j)) < ε * δ ^ (d - 1)) :
    q.Splits ∧ q.roots.card = d ∧ q.roots.Nodup ∧
      (∃ w : Fin d → ℝ, StrictMono w ∧
        (Finset.univ : Finset (Fin d)).val.map w = q.roots ∧
        ∀ i : Fin d, |w i - z i| < ε) ∧
      polyLevyDist q h < ε := by
  refine splits_and_nodup_and_polyLevyDist_lt_of_norm_sub_lt hd1 hh_monic hh_deg
    hq_monic hq_deg hz_mono hz_roots hδ hsep hε_pos hεδ fun i ζ hζ ↦ ?_
  have hdiff_eval : aeval ζ q - aeval ζ h = ∑ j ∈ Finset.Icc 1 d,
      (-1 : ℂ) ^ j * Complex.ofReal (signedCoeff d q j - signedCoeff d h j) * ζ ^ (d - j) := by
    conv_lhs => rw [eq_sum_signedCoeff hq_deg.le, eq_sum_signedCoeff hh_deg.le]
    rw [map_sum, map_sum, range_succ_eq_insert_zero_Icc d, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), signedCoeff_zero_of_monic hq_monic hq_deg,
      signedCoeff_zero_of_monic hh_monic hh_deg]
    simp only [pow_zero, one_mul, Nat.sub_zero, map_mul, aeval_C, map_pow, aeval_X, map_one,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [algebraMap_real_complex, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_sub]
    ring
  have hζ_norm : ‖ζ - (z i : ℂ)‖ = ε := mem_sphere_iff_norm.mp hζ
  have hζ_abs : ‖ζ‖ ≤ |z i| + ε := by
    have h1 := norm_add_le (z i : ℂ) (ζ - (z i : ℂ))
    rw [add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, hζ_norm] at h1
    exact h1
  have hupper : ‖aeval ζ q - aeval ζ h‖ < ε * δ ^ (d - 1) := by
    rw [hdiff_eval]
    have h1 : ‖∑ j ∈ Finset.Icc 1 d,
        (-1 : ℂ) ^ j * Complex.ofReal (signedCoeff d q j - signedCoeff d h j) * ζ ^ (d - j)‖ ≤
        B * ∑ j ∈ Finset.Icc 1 d, (|z i| + ε) ^ (d - j) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [mem_Icc] at hj
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_mul (hcoeff j hj.1 hj.2)
        (pow_le_pow_left₀ (norm_nonneg _) hζ_abs _) (by positivity) hB_nonneg
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun k ↦ ∑ j ∈ Finset.Icc 1 d, (|z k| + ε) ^ (d - j)) (Finset.mem_univ i))
      hB_nonneg)) hbound
  exact lt_of_lt_of_le hupper
    (norm_aeval_ge_mul_pow_of_mem_sphere hh_monic hh_deg hz_roots hδ hsep hε_pos hεδ hζ)

end RouchePerturbation

end PaperLib.Polynomial

end
