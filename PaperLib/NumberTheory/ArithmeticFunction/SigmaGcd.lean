/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Powered

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import PaperLib.NumberTheory.ArithmeticFunction.ShiftedPrimeDivisor
import PaperLib.NumberTheory.SmoothNumbers.SmoothRoughPart

/-!
# Pollack's Bound on $\gcd(n, \sigma_1(n))$ and Minimal Threshold Divisors

This module establishes the minimal-divisor threshold lemma, the acyclic prime-divisibility
2-coloring lemma for squarefree integers, the Erdős–Szekeres counting bound for integers with
large powerful part, Pollack's power-saving upper bound on integers
$1 \le n \le \lfloor X \rfloor_+$ with $\gcd(n, \sigma_1(n)) > G$, and concrete divisor-gcd
witnesses. All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.Nat.exists_dvd_gt_le_mul`: minimal divisor $D \mid n$ with $T < D \le T P$.
- `PaperLib.Nat.exists_coprime_mul_dvd_sigma_of_squarefree`: acyclic prime-divisibility 2-coloring
  for squarefree $b$ and $d \mid \gcd(b, \sigma_1(b))$ with all prime factors $\ge 4$.
- `PaperLib.Nat.card_filter_powerfulPart_gt_le`: Erdős–Szekeres counting bound
  $\#\{1 \le n \le \lfloor X \rfloor_+ : \mathrm{powerfulPart}(n) > T\} \le 14 X / \sqrt{T}$.
- `PaperLib.Nat.exists_rho_card_filter_gcd_sigma_gt_le`: Pollack's bound
  $\#\{1 \le n \le \lfloor X \rfloor_+ : \gcd(n, \sigma_1(n)) > G\} \le X / G^\rho$.
- `PaperLib.Nat.gcd_sigma_one_six`, `PaperLib.Nat.gcd_sigma_one_120`,
  `PaperLib.Nat.gcd_sigma_one_seven`: concrete witnesses.

## References

- P. Pollack, *On the greatest common divisor of a number and its sum of divisors*,
  Michigan Math. J. **60** (2011), no. 1, 199–214, doi:10.1307/mmj/1301586311.
- S. W. Golomb, *Powerful numbers*, Amer. Math. Monthly **77** (1970), no. 8, 848–852,
  doi:10.1080/00029890.1970.11992598.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics **163**, AMS, 2015, doi:10.1090/gsm/163.
- R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics **90**,
  Cambridge University Press, 1988, doi:10.1017/cbo9780511566004.

## Tags

divisor sum, greatest common divisor, powerful numbers, smooth numbers, Pollack's bound
-/

public section

open Finset
open scoped Nat

namespace PaperLib.Nat

/-! ### Minimal Divisor Exceeding a Threshold and Acyclic 2-Coloring -/

/-- Minimal divisor exceeding a threshold: for `0 < n`, `1 ≤ T < (n : ℝ)`, and every prime factor
`p ∈ n.primeFactors` bounded by `P`, there exists a divisor `D ∣ n` with `T < (D : ℝ)` and
`(D : ℝ) ≤ T * P`. -/
theorem exists_dvd_gt_le_mul {n : ℕ} (hn : 0 < n) {T P : ℝ} (hT1 : 1 ≤ T) (hTn : T < (n : ℝ))
    (hP : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ P) :
    ∃ D : ℕ, D ∣ n ∧ T < (D : ℝ) ∧ (D : ℝ) ≤ T * P := by
  classical
  let S : Finset ℕ := n.divisors.filter (fun d ↦ T < (d : ℝ))
  let D : ℕ := S.min' ⟨n, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩, hTn⟩⟩
  have hD_mem := S.min'_mem ⟨n, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩, hTn⟩⟩
  have hD_dvd : D ∣ n := (Nat.mem_divisors.mp (mem_filter.mp hD_mem).1).1
  have hTD : T < (D : ℝ) := (mem_filter.mp hD_mem).2
  have hD_gt1 : 1 < D := by exact_mod_cast lt_of_le_of_lt hT1 hTD
  obtain ⟨q, hq_prime, hqD⟩ := Nat.exists_prime_and_dvd (by omega : D ≠ 1)
  have hqP : (q : ℝ) ≤ P := hP q (Nat.mem_primeFactors.mpr ⟨hq_prime, hqD.trans hD_dvd, hn.ne'⟩)
  have hDq_leT : ((D / q : ℕ) : ℝ) ≤ T := by
    by_contra hgt; push Not at hgt
    have hmem : D / q ∈ S :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hqD).trans hD_dvd, hn.ne'⟩, hgt⟩
    exact (not_le_of_gt (Nat.div_lt_self (by omega) hq_prime.one_lt)) (S.min'_le _ hmem)
  have hD_eq : (D : ℝ) = ((D / q : ℕ) : ℝ) * (q : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hqD).symm
  exact ⟨D, hD_dvd, hTD, hD_eq ▸ mul_le_mul hDq_leT hqP (Nat.cast_nonneg q) (by linarith)⟩

private def primeColor (b d : ℕ) (f : ℕ → ℕ) (p : ℕ) : Bool :=
  if _ : p ∈ d.primeFactors ∧ p < f p ∧ f p ≤ b then !(primeColor b d f (f p)) else false
termination_by b - p
decreasing_by
  omega

private lemma primeColor_of_mem {b d : ℕ} {f : ℕ → ℕ} {p : ℕ} (hp : p ∈ d.primeFactors)
    (hlt : p < f p) (hle : f p ≤ b) :
    primeColor b d f p = !(primeColor b d f (f p)) := by
  rw [primeColor]; simp [hp, hlt, hle]

/-- Acyclic prime-divisibility 2-coloring lemma for squarefree integers: if `b` is squarefree,
`d ∣ b`, `d ∣ ArithmeticFunction.sigma 1 b`, and every prime factor `q ∈ d.primeFactors` satisfies
`4 ≤ q`, then there exist `u m D₀ : ℕ` with `b = u * m`, `u.Coprime m`, `D₀ ∣ u`, `D₀ ∣ d`,
`D₀ ∣ ArithmeticFunction.sigma 1 m`, and `d ≤ D₀ ^ 2`. -/
theorem exists_coprime_mul_dvd_sigma_of_squarefree {b d : ℕ} (hb : Squarefree b) (hdb : d ∣ b)
    (hds : d ∣ ArithmeticFunction.sigma 1 b) (hge : ∀ q ∈ d.primeFactors, 4 ≤ q) :
    ∃ u m D₀ : ℕ, b = u * m ∧ u.Coprime m ∧ D₀ ∣ u ∧ D₀ ∣ d ∧
      D₀ ∣ ArithmeticFunction.sigma 1 m ∧ d ≤ D₀ ^ 2 := by
  classical
  have hb0 : b ≠ 0 := hb.ne_zero
  have hd_sf : Squarefree d := hb.squarefree_of_dvd hdb
  have hsig_b : ArithmeticFunction.sigma 1 b = ∏ p ∈ b.primeFactors, (p + 1) :=
    ArithmeticFunction.sigma_one_eq_prod_add_one_of_squarefree hb
  have hstep : ∀ q : ℕ, q ∈ d.primeFactors → ∃ p ∈ b.primeFactors, q ∣ p + 1 ∧ q < p := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨p, hp_mem, hqp⟩ := hq_prime.prime.dvd_finsetProd_iff _ |>.mp
      (hsig_b ▸ (Nat.dvd_of_mem_primeFactors hq).trans hds)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq_le : q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hqp
    have hqp_ne : q ≠ p := fun heq ↦ by
      subst heq; exact hq_prime.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hqp)
    have hp1_ne : p + 1 ≠ q := fun heq ↦ by
      have hq4 : 4 ≤ q := hge q hq
      have hq_odd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
      have hp_eq2 : p = 2 := (Nat.Prime.even_iff hp_prime).mp ⟨(q - 1) / 2, by omega⟩
      omega
    exact ⟨p, hp_mem, hqp, by omega⟩
  let f : ℕ → ℕ := fun q ↦ if hq : q ∈ d.primeFactors then (hstep q hq).choose else 0
  let c : ℕ → Bool := primeColor b d f
  have hfq_mem : ∀ q ∈ d.primeFactors, f q ∈ b.primeFactors := fun q hq ↦ by
    dsimp [f]; split_ifs; exact (hstep q hq).choose_spec.1
  have hfq_dvd : ∀ q ∈ d.primeFactors, q ∣ f q + 1 := fun q hq ↦ by
    dsimp [f]; split_ifs; exact (hstep q hq).choose_spec.2.1
  have hc_flip : ∀ q ∈ d.primeFactors, c q = !(c (f q)) := fun q hq ↦ by
    have hlt : q < f q := by dsimp [f]; split_ifs; exact (hstep q hq).choose_spec.2.2
    exact primeColor_of_mem hq hlt
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.dvd_of_mem_primeFactors (hfq_mem q hq)))
  let C : Bool → Finset ℕ := fun b₀ ↦ b.primeFactors.filter (fun p ↦ c p = b₀)
  let u : Bool → ℕ := fun b₀ ↦ ∏ p ∈ C b₀, p
  let d' : Bool → ℕ := fun b₀ ↦ ∏ q ∈ d.primeFactors.filter (fun q ↦ c q = b₀), q
  have hbu : u false * u true = b := by
    have hnot : C true = b.primeFactors.filter (fun p ↦ ¬ (c p = false)) := by ext p; simp [C]
    dsimp [u]; rw [hnot, prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hb]
  have hcop : (u false).Coprime (u true) := by
    refine Nat.coprime_of_dvd fun p hp hpu₀ hpu₁ ↦ ?_
    obtain ⟨p₀, hp₀, hpp₀⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hpu₀
    obtain ⟨p₁, hp₁, hpp₁⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hpu₁
    have heq₀ : p = p₀ := ((Nat.prime_of_mem_primeFactors
      (mem_filter.mp hp₀).1).dvd_iff_eq hp.ne_one |>.mp hpp₀).symm
    have heq₁ : p = p₁ := ((Nat.prime_of_mem_primeFactors
      (mem_filter.mp hp₁).1).dvd_iff_eq hp.ne_one |>.mp hpp₁).symm
    exact Bool.false_ne_true
      ((heq₀ ▸ (mem_filter.mp hp₀).2).symm.trans (heq₁ ▸ (mem_filter.mp hp₁).2))
  have hdd : d' false * d' true = d := by
    have hnot : d.primeFactors.filter (fun q ↦ c q = true) =
        d.primeFactors.filter (fun q ↦ ¬ (c q = false)) := by ext q; simp
    dsimp [d']
    rw [hnot, prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hd_sf]
  have hd_dvd_u : ∀ b₀ : Bool, d' b₀ ∣ u b₀ := fun b₀ ↦ prod_dvd_prod_of_subset _ _ id
    fun q hq ↦ mem_filter.mpr ⟨Nat.primeFactors_mono hdb hb0 (mem_filter.mp hq).1,
      (mem_filter.mp hq).2⟩
  have hu_sf : ∀ b₀ : Bool, Squarefree (u b₀)
    | false => hb.squarefree_of_dvd ⟨u true, hbu.symm⟩
    | true => hb.squarefree_of_dvd ⟨u false, by rw [mul_comm, hbu]⟩
  have hd_sf' : ∀ b₀ : Bool, Squarefree (d' b₀)
    | false => hd_sf.squarefree_of_dvd ⟨d' true, hdd.symm⟩
    | true => hd_sf.squarefree_of_dvd ⟨d' false, by rw [mul_comm, hdd]⟩
  have hd_sig : ∀ b₀ : Bool, d' b₀ ∣ ArithmeticFunction.sigma 1 (u (!b₀)) := fun b₀ ↦ by
    have hsig_u : ArithmeticFunction.sigma 1 (u (!b₀)) = ∏ p ∈ C (!b₀), (p + 1) := by
      rw [ArithmeticFunction.sigma_one_eq_prod_add_one_of_squarefree (hu_sf (!b₀)),
        Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1]
    have hsig_ne : ArithmeticFunction.sigma 1 (u (!b₀)) ≠ 0 :=
      (ArithmeticFunction.sigma_pos 1 _ (hu_sf (!b₀)).ne_zero).ne'
    rw [← Nat.prod_primeFactors_of_squarefree (hd_sf' b₀), Nat.prod_primeFactors_dvd_iff hsig_ne]
    intro q hq
    have hq_mem : q ∈ d.primeFactors.filter (fun q ↦ c q = b₀) := by
      rwa [Nat.primeFactors_prod fun r hr ↦
        Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1] at hq
    rcases mem_filter.mp hq_mem with ⟨hqd, hcq⟩
    have hcfq : c (f q) = !b₀ := by rw [← hcq, hc_flip q hqd, Bool.not_not]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hsig_u ▸ (hfq_dvd q hqd).trans
      (dvd_prod_of_mem (fun p ↦ p + 1) (mem_filter.mpr ⟨hfq_mem q hqd, hcfq⟩)), hsig_ne⟩
  rcases le_total (d' false) (d' true) with hle | hle
  · refine ⟨u true, u false, d' true, by rw [mul_comm, hbu], hcop.symm, hd_dvd_u true,
      ⟨d' false, by rw [mul_comm, hdd]⟩, hd_sig true, ?_⟩
    exact hdd ▸ (Nat.mul_le_mul_right _ hle).trans_eq (sq _).symm
  · refine ⟨u false, u true, d' false, hbu.symm, hcop, hd_dvd_u false, ⟨d' true, hdd.symm⟩,
      hd_sig false, ?_⟩
    exact hdd ▸ (Nat.mul_le_mul_left _ hle).trans_eq (sq _).symm

/-! ### Pollack's Tail Bound for `gcd n (σ₁ n)` -/

private lemma gcd_mul_dvd_mul_gcd (x y z : ℕ) : Nat.gcd (x * y) z ∣ x * Nat.gcd y z :=
  Nat.gcd_mul_left x y z ▸
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left z x))

private lemma le_floor_div_of_mul_eq {Y : ℝ} (hY : 0 ≤ Y) {a b n : ℕ} (ha : 0 < a)
    (hn : n ≤ ⌊Y⌋₊) (hab : a * b = n) : b ≤ ⌊Y / (a : ℝ)⌋₊ := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  refine (Nat.le_floor_iff (div_nonneg hY haR.le)).mpr ?_
  rw [le_div_iff₀' haR]
  have hcast : (a : ℝ) * (b : ℝ) = (n : ℝ) := by exact_mod_cast hab
  linarith [(Nat.le_floor_iff hY).mp hn]

private lemma card_le_sum_of_subset_biUnion_image_Icc {S U : Finset ℕ} {f : ℕ → ℕ}
    {g : ℕ → ℕ → ℕ} (hsub : S ⊆ U.biUnion fun u ↦ (Icc 1 (f u)).image (g u)) :
    S.card ≤ ∑ u ∈ U, f u :=
  (card_le_card hsub).trans <| card_biUnion_le.trans <| sum_le_sum fun _ _ ↦
    Finset.card_image_le.trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])

private lemma le_rpow_of_le_mul_log {G c d : ℝ} (hG_pos : 0 < G) (hdc : d ≤ c * Real.log G) :
    d ≤ G ^ c := by
  rw [Real.rpow_def_of_pos hG_pos, mul_comm]
  exact hdc.trans ((Real.add_one_le_exp (c * Real.log G)).trans' (by linarith))

private lemma gcd_mul_sigma_one_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Nat.gcd (a * b) (ArithmeticFunction.sigma 1 (a * b)) ≤
      a ^ 3 * Nat.gcd b (ArithmeticFunction.sigma 1 b) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab]
  have h1 := gcd_mul_dvd_mul_gcd a b (ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b)
  have h2 : Nat.gcd b (ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b) ∣
      ArithmeticFunction.sigma 1 a * Nat.gcd b (ArithmeticFunction.sigma 1 b) := by
    rw [Nat.gcd_comm, Nat.gcd_comm b (ArithmeticFunction.sigma 1 b)]
    exact gcd_mul_dvd_mul_gcd (ArithmeticFunction.sigma 1 a) (ArithmeticFunction.sigma 1 b) b
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha (ArithmeticFunction.sigma_pos 1 a ha.ne'))
    (Nat.gcd_pos_of_pos_left _ hb)) (h1.trans (by rw [mul_assoc]; exact Nat.mul_dvd_mul_left a h2))
  exact hle.trans ((Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left a (ArithmeticFunction.sigma_one_le_sq a))).trans_eq (by ring))

private lemma sum_Icc_rpow_sub_one_le (M : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∑ k ∈ Icc 1 M, (k : ℝ) ^ (σ - 1) ≤ 1 + (M : ℝ) ^ σ / σ := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp [Real.zero_rpow hσ0.ne']
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
  have hstep : ∀ k : ℕ, 1 ≤ k →
      σ * ((k + 1 : ℕ) : ℝ) ^ (σ - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ σ - (k : ℝ) ^ σ := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted hσ0.le (sub_nonneg.mpr hσ1)
      (div_nonneg hk_pos.le hk1_pos.le) zero_le_one (by ring : σ + (1 - σ) = 1)
    rw [Real.one_rpow, mul_one, Real.div_rpow hk_pos.le hk1_pos.le] at hgm
    have hk1_pow_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ σ := Real.rpow_pos_of_pos hk1_pos σ
    have hmul := mul_le_mul_of_nonneg_right hgm hk1_pow_pos.le
    rw [div_mul_cancel₀ _ hk1_pow_pos.ne'] at hmul
    have hk1_inv : ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ σ =
        ((k + 1 : ℕ) : ℝ) ^ (σ - 1) := by rw [← Real.rpow_add hk1_pos, neg_add_eq_sub]
    rw [Real.rpow_neg_one] at hk1_inv
    have hcoef : σ * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) + (1 - σ) * 1 =
        1 - σ * ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp [hk1_pos.ne']; ring
    rw [hcoef, sub_mul, one_mul] at hmul
    linarith [show σ * ((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ σ =
      σ * ((k + 1 : ℕ) : ℝ) ^ (σ - 1) by rw [mul_assoc, hk1_inv]]
  have htele : ∀ N : ℕ, 1 ≤ N →
      σ * ∑ k ∈ Ico 1 N, ((k + 1 : ℕ) : ℝ) ^ (σ - 1) ≤ (N : ℝ) ^ σ - (1 : ℝ) ^ σ := by
    intro N hN; induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [sum_Ico_succ_top hk, mul_add]; linarith [hstep k hk]
  have hIcc : Icc 1 M = insert 1 (Icc 2 M) := by ext k; simp only [mem_Icc, mem_insert]; omega
  have hmap : Icc 2 M = (Ico 1 M).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k; simp only [mem_Icc, mem_map, mem_Ico, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨j, ⟨h1, _⟩, hj⟩ ↦ ⟨by omega, by omega⟩⟩
  have hsum_Ico : ∑ j ∈ Ico 1 M, ((j + 1 : ℕ) : ℝ) ^ (σ - 1) ≤ (M : ℝ) ^ σ / σ := by
    rw [le_div_iff₀' hσ0]; have h1_nn : (0 : ℝ) ≤ (1 : ℝ) ^ σ := by positivity
    linarith [htele M hM1]
  rw [hIcc, sum_insert (by simp), hmap, sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.cast_one, Real.one_rpow]; linarith

private lemma card_filter_smooth_gt_le {Y H y A : ℝ} (hY : 0 ≤ Y) (hH1 : 1 < H)
    (hlogH1 : 1 < Real.log H) (hA : 10 < A) (hy_eq : y = (Real.log H) ^ A)
    (hlogH_bd : 1 + 2 * A * Real.sqrt (Real.log H) ≤ (1 / (8 * A)) * Real.log H) :
    (((Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
      H < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) ∧
      Real.sqrt H <
        (PaperLib.Nat.smoothPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b)) : ℝ))).card : ℝ) ≤
      Y * H ^ (-(1 / (8 * A))) := by
  classical
  let σ : ℝ := 1 / (2 * A)
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let U : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter
    (fun u ↦ Squarefree u ∧ Real.sqrt H < (u : ℝ) ∧ ∀ p ∈ u.primeFactors, (p : ℝ) ≤ y)
  let S : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
    H < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) ∧
    Real.sqrt H < (PaperLib.Nat.smoothPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b)) : ℝ))
  -- Step 1: cover `S` by multiples of the `y`-smooth part `u` of `gcd b (σ₁ b)`.
  have hcov : S ⊆ U.biUnion (fun u ↦ (Icc 1 ⌊Y / (u : ℝ)⌋₊).image (u * ·)) := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hbIcc, hb_sf, _, hb_sm⟩
    rcases mem_Icc.mp hbIcc with ⟨hb1, hbY⟩
    set u := PaperLib.Nat.smoothPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b))
    have hu_dvd : u ∣ b := (Nat.smoothPart_dvd y _).trans (Nat.gcd_dvd_left b _)
    have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) hu_dvd)
    let k := b / u
    have huk : u * k = b := Nat.mul_div_cancel' hu_dvd
    have hk_le : k ≤ ⌊Y / (u : ℝ)⌋₊ := le_floor_div_of_mul_eq hY hu1 hbY huk
    exact mem_biUnion.mpr ⟨u, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hu1, (Nat.le_of_dvd hb1 hu_dvd).trans hbY⟩, hb_sf.squarefree_of_dvd hu_dvd,
      hb_sm, fun p hp ↦ Nat.le_of_mem_primeFactors_smoothPart hp⟩,
      mem_image.mpr ⟨k, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (huk.symm ▸ hb1), hk_le⟩, huk⟩⟩
  have hcard_le : (S.card : ℝ) ≤ Y * ∑ u ∈ U, (1 / (u : ℝ)) := by
    have hnat : S.card ≤ ∑ u ∈ U, ⌊Y / (u : ℝ)⌋₊ :=
      card_le_sum_of_subset_biUnion_image_Icc hcov
    calc (S.card : ℝ) ≤ ∑ u ∈ U, (⌊Y / (u : ℝ)⌋₊ : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ u ∈ U, Y / (u : ℝ) := sum_le_sum fun u hu ↦ Nat.floor_le (div_nonneg hY
          (Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hu).1).1).le)
      _ = Y * ∑ u ∈ U, (1 / (u : ℝ)) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [mul_one_div]
  -- Step 2: apply Rankin's trick with exponent `σ = 1 / (2 * A)` and bound via the Euler product.
  have hH_pos : 0 < H := zero_lt_one.trans hH1
  have hy_nn : 0 ≤ y := by rw [hy_eq]; positivity
  let P : Finset ℕ := Nat.primesLE ⌊y⌋₊
  have hU_sum : ∑ u ∈ U, (1 / (u : ℝ)) ≤ H ^ (-σ / 2) * ∑ u ∈ U, (u : ℝ) ^ (σ - 1) := by
    rw [mul_sum]; refine sum_le_sum fun u hu ↦ ?_
    rcases mem_filter.mp hu with ⟨huIcc, _, hu_gt, _⟩
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp huIcc).1
    have hinv : (1 / (u : ℝ)) = (u : ℝ) ^ (-σ) * (u : ℝ) ^ (σ - 1) := by
      rw [← Real.rpow_add hu_pos, show -σ + (σ - 1) = -1 by ring, Real.rpow_neg_one, one_div]
    have hpow_le : (u : ℝ) ^ (-σ) ≤ H ^ (-σ / 2) := by
      have hsq : H ^ (1 / 2 : ℝ) < (u : ℝ) := by rwa [← Real.sqrt_eq_rpow]
      have h1 := Real.rpow_le_rpow_of_nonpos
        (Real.rpow_pos_of_pos hH_pos _) hsq.le (by linarith : -σ ≤ 0)
      rwa [← Real.rpow_mul hH_pos.le, show (1 / 2 : ℝ) * (-σ) = -σ / 2 by ring] at h1
    rw [hinv]; exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hU_euler : ∑ u ∈ U, (u : ℝ) ^ (σ - 1) ≤ ∏ p ∈ P, (1 + (p : ℝ) ^ (σ - 1)) := by
    have hinj : Set.InjOn (fun u : ℕ ↦ u.primeFactors) (U : Set ℕ) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      dsimp only at heq
      rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hu₁).2.1,
        ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hu₂).2.1, heq]
    have hsum_eq : ∑ u ∈ U, (u : ℝ) ^ (σ - 1) =
        ∑ s ∈ U.image (fun u : ℕ ↦ u.primeFactors), ∏ p ∈ s, (p : ℝ) ^ (σ - 1) := by
      rw [sum_image hinj]; refine sum_congr rfl fun u hu ↦ ?_
      have hprod : (u : ℝ) = ∏ p ∈ u.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast (Nat.prod_primeFactors_of_squarefree (mem_filter.mp hu).2.1).symm
      rw [hprod, Real.finsetProd_rpow _ _ fun _ _ ↦ by positivity]
    rw [hsum_eq, prod_one_add]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun u hu ↦ mem_powerset.mpr
      fun p hp ↦ Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hy_nn).mpr
        ((mem_filter.mp hu).2.2.2 p hp), Nat.prime_of_mem_primeFactors hp⟩)
      fun _ _ _ ↦ prod_nonneg fun _ _ ↦ by positivity
  have hexp_euler : ∏ p ∈ P, (1 + (p : ℝ) ^ (σ - 1)) ≤
      Real.exp (∑ k ∈ Icc 1 ⌊y⌋₊, (k : ℝ) ^ (σ - 1)) :=
    (Real.prod_one_add_le_exp_sum P fun p : ℕ ↦ (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (σ - 1))).trans
      (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩)
        fun _ _ _ ↦ by positivity))
  have hsum_Icc : ∑ k ∈ Icc 1 ⌊y⌋₊, (k : ℝ) ^ (σ - 1) ≤ (1 / (8 * A)) * Real.log H := by
    have hfl_le : ((⌊y⌋₊ : ℝ) ^ σ) ≤ Real.sqrt (Real.log H) := calc
      ((⌊y⌋₊ : ℝ) ^ σ) ≤ y ^ σ := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hy_nn) hσ0.le
      _ = (Real.log H) ^ (A * σ) := by rw [hy_eq, ← Real.rpow_mul (by linarith)]
      _ = Real.sqrt (Real.log H) := by
          rw [Real.sqrt_eq_rpow]; congr 1; dsimp [σ]; field_simp [show A ≠ 0 by linarith]
    have hdiv : (⌊y⌋₊ : ℝ) ^ σ / σ = 2 * A * (⌊y⌋₊ : ℝ) ^ σ := by
      dsimp [σ]; field_simp [show A ≠ 0 by linarith]
    linarith [sum_Icc_rpow_sub_one_le ⌊y⌋₊ hσ0 hσ1,
      mul_le_mul_of_nonneg_left hfl_le (by positivity : 0 ≤ 2 * A)]
  have hpow_exp : H ^ (-σ / 2) * Real.exp ((1 / (8 * A)) * Real.log H) = H ^ (-(1 / (8 * A))) := by
    rw [Real.rpow_def_of_pos hH_pos, Real.rpow_def_of_pos hH_pos, ← Real.exp_add]
    congr 1; dsimp [σ]; ring
  calc (S.card : ℝ) ≤ Y * ∑ u ∈ U, (1 / (u : ℝ)) := hcard_le
    _ ≤ Y * (H ^ (-σ / 2) * ∑ u ∈ U, (u : ℝ) ^ (σ - 1)) := mul_le_mul_of_nonneg_left hU_sum hY
    _ ≤ Y * (H ^ (-σ / 2) * ∏ p ∈ P, (1 + (p : ℝ) ^ (σ - 1))) := by gcongr
    _ ≤ Y * (H ^ (-σ / 2) * Real.exp (∑ k ∈ Icc 1 ⌊y⌋₊, (k : ℝ) ^ (σ - 1))) := by gcongr
    _ ≤ Y * (H ^ (-σ / 2) * Real.exp ((1 / (8 * A)) * Real.log H)) := by gcongr
    _ = Y * H ^ (-(1 / (8 * A))) := by rw [hpow_exp]

private lemma rpow_le_const_mul_exp {c α : ℝ} (hc : 0 < c) {t : ℝ} (ht : 1 ≤ t) :
    t ^ α ≤ (((Nat.ceil α)! : ℝ) / c ^ Nat.ceil α) * Real.exp (c * t) := by
  let m : ℕ := Nat.ceil α
  have hexp : (c * t) ^ m / (m ! : ℝ) ≤ Real.exp (c * t) :=
    Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le (zero_le_one.trans ht)) m
  rw [mul_pow, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)] at hexp
  have ht_le : t ^ m ≤ ((m ! : ℝ) / c ^ m) * Real.exp (c * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hc m)]; linarith
  exact ((Real.rpow_natCast t m).symm ▸ Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil α)).trans
    ht_le

private lemma card_filter_rough_large_prime_le {Y X H : ℝ} (y : ℝ) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hX : Real.exp (Real.exp 1) ≤ X) (hH : 1 ≤ H) :
    (((Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
      ∃ p ∈ (PaperLib.Nat.roughPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b))).primeFactors,
        H ^ (1 / 4 : ℝ) < (p : ℝ))).card : ℝ) ≤
      Y * (444 * Real.log (Real.log X) / H ^ (1 / 4 : ℝ)) := by
  classical
  let Pbig : Finset ℕ := (Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ H ^ (1 / 4 : ℝ) < (p : ℝ))
  let Qbig : ℕ → Finset ℕ := fun p ↦ (Nat.primesLE ⌊X⌋₊).filter (fun q ↦ p ∣ q + 1)
  let S : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
    ∃ p ∈ (PaperLib.Nat.roughPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b))).primeFactors,
      H ^ (1 / 4 : ℝ) < (p : ℝ))
  -- Step 1: cover `S` by multiples of `p * q` where `p ∣ q + 1` and `p > H ^ (1 / 4)`.
  have hcov : S ⊆ Pbig.biUnion (fun p ↦ (Qbig p).biUnion
      (fun q ↦ (Icc 1 ⌊Y / ((p : ℝ) * (q : ℝ))⌋₊).image (fun k ↦ (p * q) * k))) := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hbIcc, hb_sf, p, hp_mem, hp_gt⟩
    rcases mem_Icc.mp hbIcc with ⟨hb1, hbY⟩
    set d := Nat.gcd b (ArithmeticFunction.sigma 1 b)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd_d : p ∣ d := (Nat.dvd_of_mem_primeFactors hp_mem).trans (Nat.roughPart_dvd y d)
    have hp_dvd_b : p ∣ b := hp_dvd_d.trans (Nat.gcd_dvd_left b _)
    have hp_dvd_s : p ∣ ArithmeticFunction.sigma 1 b := hp_dvd_d.trans (Nat.gcd_dvd_right b _)
    rw [ArithmeticFunction.sigma_one_eq_prod_add_one_of_squarefree hb_sf] at hp_dvd_s
    obtain ⟨q, hq_mem, hpq⟩ := hp_prime.prime.dvd_finsetProd_iff _ |>.mp hp_dvd_s
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_b : q ∣ b := Nat.dvd_of_mem_primeFactors hq_mem
    have hpq_ne : p ≠ q := fun heq ↦ by
      subst heq; exact hp_prime.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hpq)
    have hpq_dvd : p * q ∣ b :=
      ((Nat.coprime_primes hp_prime hq_prime).mpr hpq_ne).mul_dvd_of_dvd_of_dvd hp_dvd_b hq_dvd_b
    let k := b / (p * q)
    have hmul : (p * q) * k = b := Nat.mul_div_cancel' hpq_dvd
    have hk_le : k ≤ ⌊Y / ((p : ℝ) * (q : ℝ))⌋₊ := by
      simpa [Nat.cast_mul] using le_floor_div_of_mul_eq hY
        (Nat.mul_pos hp_prime.pos hq_prime.pos) hbY hmul
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_prime.one_le,
      ((Nat.le_of_dvd hb1 hp_dvd_b).trans hbY).trans (Nat.floor_mono hYX)⟩, hp_prime, hp_gt⟩,
      mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨((Nat.le_of_dvd hb1 hq_dvd_b).trans hbY).trans (Nat.floor_mono hYX), hq_prime⟩, hpq⟩,
        mem_image.mpr ⟨k, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hmul.symm ▸ hb1), hk_le⟩, hmul⟩⟩⟩
  -- Step 2: sum `⌊Y / (p * q)⌋₊` and apply the shifted-prime reciprocal bound and `∑ p⁻²`.
  have hcard_le : (S.card : ℝ) ≤
      Y * ∑ p ∈ Pbig, (1 / (p : ℝ)) * ∑ q ∈ Qbig p, (1 / (q : ℝ)) := by
    have hnat : S.card ≤ ∑ p ∈ Pbig, ∑ q ∈ Qbig p, ⌊Y / ((p : ℝ) * (q : ℝ))⌋₊ :=
      (card_le_card hcov).trans <| card_biUnion_le.trans <| sum_le_sum fun _ _ ↦
        card_biUnion_le.trans <| sum_le_sum fun _ _ ↦
          Finset.card_image_le.trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    calc (S.card : ℝ) ≤ ∑ p ∈ Pbig, ∑ q ∈ Qbig p, (⌊Y / ((p : ℝ) * (q : ℝ))⌋₊ : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ∑ p ∈ Pbig, ∑ q ∈ Qbig p, Y / ((p : ℝ) * (q : ℝ)) :=
          sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ Nat.floor_le (div_nonneg hY
            (mul_pos (Nat.cast_pos.mpr (mem_filter.mp hp).2.1.pos)
              (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos)).le)
      _ = Y * ∑ p ∈ Pbig, (1 / (p : ℝ)) * ∑ q ∈ Qbig p, (1 / (q : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ ↦ ?_
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hll_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans
      (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX))
  have hinner : ∑ p ∈ Pbig, (1 / (p : ℝ)) * ∑ q ∈ Qbig p, (1 / (q : ℝ)) ≤
      222 * Real.log (Real.log X) * ∑ p ∈ Pbig, (1 / (p : ℝ) ^ 2) := by
    rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := (mem_filter.mp hp).2.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have htot_eq : (p.totient : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.totient_prime hp_prime, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
    have hq_le : ∑ q ∈ Qbig p, (1 / (q : ℝ)) ≤ 222 * Real.log (Real.log X) / (p : ℝ) := calc
      ∑ q ∈ Qbig p, (1 / (q : ℝ))
          ≤ 111 * Real.log (Real.log X) / (p.totient : ℝ) :=
            Nat.sum_inv_primesLE_dvd_add_one_le hp_prime.one_le hX
      _ ≤ 111 * Real.log (Real.log X) / ((p : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ = 222 * Real.log (Real.log X) / (p : ℝ) := by ring
    exact (mul_le_mul_of_nonneg_left hq_le (by positivity)).trans_eq (by ring)
  have hsum_sq : ∑ p ∈ Pbig, (1 / (p : ℝ) ^ 2) ≤ 2 / H ^ (1 / 4 : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ mem_filter.mpr
      ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩) fun _ _ _ ↦ by positivity).trans
      (Real.sum_Icc_inv_sq_gt_le ⌊X⌋₊ (Real.one_le_rpow hH (by norm_num)))
  calc (S.card : ℝ) ≤ Y * ∑ p ∈ Pbig, (1 / (p : ℝ)) * ∑ q ∈ Qbig p, (1 / (q : ℝ)) := hcard_le
    _ ≤ Y * (222 * Real.log (Real.log X) * (2 / H ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hinner.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))) hY
    _ = Y * (444 * Real.log (Real.log X) / H ^ (1 / 4 : ℝ)) := by ring

private lemma pow_cardFactors_le_of_forall_gt {d : ℕ} (hd : d ≠ 0) {y : ℝ} (hy : 0 ≤ y)
    (hmin : ∀ p ∈ d.primeFactors, y < (p : ℝ)) :
    y ^ ArithmeticFunction.cardFactors d ≤ (d : ℝ) := by
  have hlist : ∀ L : List ℕ, (∀ p ∈ L, y ≤ (p : ℝ)) → y ^ L.length ≤ (L.prod : ℝ) := by
    intro L hL; induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.length_cons, pow_add, pow_one, mul_comm (y ^ L.length), List.prod_cons, Nat.cast_mul]
      exact mul_le_mul (hL p List.mem_cons_self)
        (ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)) (pow_nonneg hy _) (Nat.cast_nonneg p)
  rw [ArithmeticFunction.cardFactors_apply]
  calc y ^ d.primeFactorsList.length
      ≤ (d.primeFactorsList.prod : ℝ) := hlist d.primeFactorsList fun p hp ↦ by
        have hmem : p ∈ d.primeFactors := by
          rw [← Nat.toFinset_factors]; exact List.mem_toFinset.mpr hp
        exact (hmin p hmem).le
    _ = (d : ℝ) := by exact_mod_cast Nat.prod_primeFactorsList hd

private lemma rough_small_prime_multiplier_le {β H A L₂ : ℝ} (hβ : 0 < β)
    (hA_eq : A = 10 / β + 10) (hH1 : 1 < H) {J : ℕ} (hJ1 : 1 ≤ J)
    (hJ_le : (J : ℝ) ≤ Real.log H / (2 * A * Real.log (Real.log H)))
    (hL₂_ge : 1 ≤ L₂) (hL₂_le : L₂ ≤ (2 * Real.log H) ^ (1 / β))
    (hT1 : 1280 < Real.log H) (hT2 : (111 * (2 : ℝ) ^ (1 / β)) ^ 10 < Real.log H) :
    (111 * L₂) ^ J * (J : ℝ) ^ J * Real.exp (2 * (J : ℝ) / (Real.log H) ^ A) ≤ H ^ (1 / 8 : ℝ) := by
  let T := Real.log H; have hT_pos : 0 < T := by linarith
  have hH_pos : 0 < H := zero_lt_one.trans hH1
  have hA_gt10 : 10 < A := by rw [hA_eq]; linarith [_root_.div_pos (by norm_num : (0 : ℝ) < 10) hβ]
  have hlogT_gt1 : 1 < Real.log T := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (he1.trans (by linarith))
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans hlogT_gt1
  have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
  have h111_pos : 0 < 111 * L₂ := by linarith
  have hpow111 : (111 * L₂) ^ J ≤ Real.exp ((1 / 20 : ℝ) * T) := by
    have hT_tenth : 111 * (2 : ℝ) ^ (1 / β) ≤ T ^ (1 / 10 : ℝ) := by
      have h10 := Real.rpow_le_rpow (by positivity) hT2.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rwa [← Real.rpow_natCast (111 * (2 : ℝ) ^ (1 / β)) 10, ← Real.rpow_mul (by positivity),
        show (10 : ℕ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h10
    have h111_le : 111 * L₂ ≤ T ^ (1 / β + 1 / 10) := calc
      111 * L₂ ≤ 111 * (2 * T) ^ (1 / β) := by gcongr
      _ = (111 * (2 : ℝ) ^ (1 / β)) * T ^ (1 / β) := by
          rw [Real.mul_rpow (by norm_num) hT_pos.le]; ring
      _ ≤ T ^ (1 / 10 : ℝ) * T ^ (1 / β) := by gcongr
      _ = T ^ (1 / β + 1 / 10) := by rw [← Real.rpow_add hT_pos, add_comm]
    have hlog111 : Real.log (111 * L₂) ≤ (1 / β + 1 / 10) * Real.log T :=
      (Real.log_le_log h111_pos h111_le).trans_eq (Real.log_rpow hT_pos _)
    have hrate : (1 / β + 1 / 10) / (2 * A) ≤ 1 / 20 := by
      have h1 : 1 / β + 1 / 10 ≤ A / 10 := by rw [hA_eq]; ring_nf; linarith
      rw [div_le_iff₀ (by positivity)]; linarith
    have hexp_le : (J : ℝ) * Real.log (111 * L₂) ≤ (1 / 20 : ℝ) * T := calc
      (J : ℝ) * Real.log (111 * L₂)
          ≤ (T / (2 * A * Real.log T)) * ((1 / β + 1 / 10) * Real.log T) :=
            mul_le_mul hJ_le hlog111 (Real.log_nonneg (by linarith)) (by positivity)
      _ = ((1 / β + 1 / 10) / (2 * A)) * T := by field_simp [hA_gt10.ne', hlogT_pos.ne']
      _ ≤ (1 / 20 : ℝ) * T := mul_le_mul_of_nonneg_right hrate hT_pos.le
    rw [← Real.exp_log h111_pos, ← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hexp_le
  have hpowJ : (J : ℝ) ^ J ≤ Real.exp ((1 / 20 : ℝ) * T) := by
    have hJ_leT : (J : ℝ) ≤ T := hJ_le.trans (_root_.div_le_self hT_pos.le (by nlinarith))
    have hrate : 1 / (2 * A) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hexp_le : (J : ℝ) * Real.log (J : ℝ) ≤ (1 / 20 : ℝ) * T := calc
      (J : ℝ) * Real.log (J : ℝ) ≤ (T / (2 * A * Real.log T)) * Real.log T :=
          mul_le_mul hJ_le (Real.log_le_log hJ_posR hJ_leT)
            (Real.log_nonneg (by exact_mod_cast hJ1)) (by positivity)
      _ = (1 / (2 * A)) * T := by field_simp [hA_gt10.ne', hlogT_pos.ne']
      _ ≤ (1 / 20 : ℝ) * T := mul_le_mul_of_nonneg_right hrate hT_pos.le
    rw [← Real.exp_log hJ_posR, ← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hexp_le
  have hexp_tail : Real.exp (2 * (J : ℝ) / T ^ A) ≤ Real.exp ((1 / 40 : ℝ) * T) := by
    have hT_le_TA : T ≤ T ^ A :=
      (Real.rpow_one T).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h2J_le : 2 * (J : ℝ) ≤ T := by
      have := hJ_le.trans (div_le_div_of_nonneg_left hT_pos.le (by norm_num : (0 : ℝ) < 2)
        (by nlinarith))
      linarith
    exact Real.exp_le_exp.mpr (calc 2 * (J : ℝ) / T ^ A ≤ T / T := by gcongr
      _ = 1 := div_self hT_pos.ne'
      _ ≤ (1 / 40 : ℝ) * T := by linarith)
  calc (111 * L₂) ^ J * (J : ℝ) ^ J * Real.exp (2 * (J : ℝ) / T ^ A)
      ≤ Real.exp ((1 / 20 : ℝ) * T) * Real.exp ((1 / 20 : ℝ) * T) *
          Real.exp ((1 / 40 : ℝ) * T) := by gcongr
    _ = Real.exp ((1 / 8 : ℝ) * T) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = H ^ (1 / 8 : ℝ) := by rw [Real.rpow_def_of_pos hH_pos, mul_comm]

private lemma card_filter_rough_small_primes_le {β Y X H A : ℝ} (hβ : 0 < β)
    (hA_eq : A = 10 / β + 10) (hY : 0 ≤ Y) (hYX : Y ≤ X) (hX : Real.exp (Real.exp 1) ≤ X)
    (hH1 : 1 < H) (hL₂_ge : 1 ≤ Real.log (Real.log X))
    (hL₂_le : Real.log (Real.log X) ≤ (2 * Real.log H) ^ (1 / β))
    (hT1 : 1280 < Real.log H) (hT2 : (111 * (2 : ℝ) ^ (1 / β)) ^ 10 < Real.log H) :
    (((Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
      H < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) ∧
      Real.sqrt H < (PaperLib.Nat.roughPart ((Real.log H) ^ A)
        (Nat.gcd b (ArithmeticFunction.sigma 1 b)) : ℝ) ∧
      ∀ p ∈ (PaperLib.Nat.roughPart ((Real.log H) ^ A)
        (Nat.gcd b (ArithmeticFunction.sigma 1 b))).primeFactors,
        (p : ℝ) ≤ H ^ (1 / 4 : ℝ))).card : ℝ) ≤
      2 * Y * H ^ (-(1 / (8 : ℝ))) := by
  classical
  let y := (Real.log H) ^ A
  have hH_pos : 0 < H := zero_lt_one.trans hH1
  have hA_gt10 : 10 < A := by rw [hA_eq]; linarith [_root_.div_pos (by norm_num : (0 : ℝ) < 10) hβ]
  have hy_ge4 : 4 ≤ y := (by linarith : (4 : ℝ) ≤ Real.log H).trans <|
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  let Dset : Finset ℕ := (Icc 1 ⌊X⌋₊).filter (fun D₁ ↦ Squarefree D₁ ∧ H ^ (1 / 4 : ℝ) < (D₁ : ℝ) ∧
    (D₁ : ℝ) ≤ Real.sqrt H ∧ ∀ p ∈ D₁.primeFactors, y < (p : ℝ))
  let S : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
    H < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) ∧
    Real.sqrt H < (PaperLib.Nat.roughPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b)) : ℝ) ∧
    ∀ p ∈ (PaperLib.Nat.roughPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b))).primeFactors,
      (p : ℝ) ≤ H ^ (1 / 4 : ℝ))
  -- Step 1: use 2-coloring and minimal threshold divisor to factor `b = D₁ * V` with `D₁ ∣ σ₁(V)`.
  have hcov : S ⊆ Dset.biUnion (fun D₁ ↦ ((Icc 1 ⌊Y / (D₁ : ℝ)⌋₊).filter
      (fun V ↦ Squarefree V ∧ D₁ ∣ ArithmeticFunction.sigma 1 V)).image (D₁ * ·)) := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hbIcc, hb_sf, _, _, hr_le⟩
    rcases mem_Icc.mp hbIcc with ⟨hb1, hbY⟩
    set r := PaperLib.Nat.roughPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b))
    have hrb : r ∣ b := (Nat.roughPart_dvd y _).trans (Nat.gcd_dvd_left b _)
    have hrs : r ∣ ArithmeticFunction.sigma 1 b :=
      (Nat.roughPart_dvd y _).trans (Nat.gcd_dvd_right b _)
    obtain ⟨u, m, D₀, hbum, hum_cop, hD₀u, hD₀r, hD₀s, hrD₀⟩ :=
      Nat.exists_coprime_mul_dvd_sigma_of_squarefree hb_sf hrb hrs fun q hq ↦ by
        exact_mod_cast (hy_ge4.trans_lt (Nat.lt_of_mem_primeFactors_roughPart hq)).le
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) hrb)
    have hD₀_pos : 0 < D₀ := Nat.pos_of_dvd_of_pos hD₀r hr_pos
    have hH14_lt_D₀ : H ^ (1 / 4 : ℝ) < (D₀ : ℝ) := by
      have h1 : (H ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt H := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (H ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul hH_pos.le]; congr 1; norm_num
      have h2 : (r : ℝ) ≤ (D₀ : ℝ) ^ 2 := by exact_mod_cast hrD₀
      nlinarith [Real.rpow_nonneg hH_pos.le (1 / 4 : ℝ),
        (Nat.cast_nonneg D₀ : (0 : ℝ) ≤ (D₀ : ℝ))]
    obtain ⟨D₁, hD₁D₀, hD₁_gt, hD₁_le⟩ := Nat.exists_dvd_gt_le_mul hD₀_pos
      (Real.one_le_rpow hH1.le (by norm_num)) hH14_lt_D₀
      fun p hp ↦ hr_le p (Nat.primeFactors_mono hD₀r hr_pos.ne' hp)
    have hD₁_sqrt : (D₁ : ℝ) ≤ Real.sqrt H := by
      have hprod_eq : H ^ (1 / 4 : ℝ) * H ^ (1 / 4 : ℝ) = Real.sqrt H := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH_pos]; congr 1; norm_num
      linarith
    have hD₁r : D₁ ∣ r := hD₁D₀.trans hD₀r
    have hD₁b : D₁ ∣ b := hD₁r.trans hrb
    have hD₁_pos : 0 < D₁ := Nat.pos_of_dvd_of_pos hD₁r hr_pos
    let u' := u / D₁
    have hu_eq : D₁ * u' = u := Nat.mul_div_cancel' (hD₁D₀.trans hD₀u)
    let V := u' * m
    have hDV_eq : D₁ * V = b := by calc
      D₁ * V = (D₁ * u') * m := by dsimp [V]; ring
      _ = u * m := by rw [hu_eq]
      _ = b := hbum.symm
    have hD₁_sigV : D₁ ∣ ArithmeticFunction.sigma 1 V := by
      dsimp [V]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (hum_cop.coprime_dvd_left ⟨D₁, by rw [mul_comm, hu_eq]⟩)]
      exact (hD₁D₀.trans hD₀s).trans (dvd_mul_left _ _)
    have hV_le : V ≤ ⌊Y / (D₁ : ℝ)⌋₊ := le_floor_div_of_mul_eq hY hD₁_pos hbY hDV_eq
    exact mem_biUnion.mpr ⟨D₁, mem_filter.mpr ⟨mem_Icc.mpr ⟨hD₁_pos,
      ((Nat.le_of_dvd hb1 hD₁b).trans hbY).trans (Nat.floor_mono hYX)⟩,
      hb_sf.squarefree_of_dvd hD₁b, hD₁_gt, hD₁_sqrt, fun p hp ↦
      Nat.lt_of_mem_primeFactors_roughPart (Nat.primeFactors_mono hD₁r hr_pos.ne' hp)⟩,
      mem_image.mpr ⟨V, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hDV_eq.symm ▸ hb1),
        hV_le⟩,
      hb_sf.squarefree_of_dvd ⟨D₁, by rw [mul_comm, hDV_eq]⟩, hD₁_sigV⟩, hDV_eq⟩⟩
  -- Step 2: bound each `D₁`-fiber via `card_filter_squarefree_dvd_sigma_le` and sum `1 / D₁ ^ 2`.
  have hcard_le : (S.card : ℝ) ≤ ∑ D₁ ∈ Dset, (((Icc 1 ⌊Y / (D₁ : ℝ)⌋₊).filter
      (fun V ↦ Squarefree V ∧ D₁ ∣ ArithmeticFunction.sigma 1 V)).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans <| card_biUnion_le.trans <|
      sum_le_sum fun _ _ ↦ Finset.card_image_le
  have hterm_le : ∀ D₁ ∈ Dset, (((Icc 1 ⌊Y / (D₁ : ℝ)⌋₊).filter
      (fun V ↦ Squarefree V ∧ D₁ ∣ ArithmeticFunction.sigma 1 V)).card : ℝ) ≤
      Y * H ^ (1 / 8 : ℝ) * (1 / (D₁ : ℝ) ^ 2) := fun D₁ hD₁ ↦ by
    rcases mem_filter.mp hD₁ with ⟨hIcc, _, hD₁_gt, hD₁_sqrt, hD₁_min⟩
    have hD₁1 : 1 ≤ D₁ := (mem_Icc.mp hIcc).1
    have hbd := Nat.card_filter_squarefree_dvd_sigma_le hD₁1 (by linarith : (2 : ℝ) ≤ y)
      hD₁_min ((_root_.div_le_self hY (by exact_mod_cast hD₁1)).trans hYX) hX
      (div_nonneg hY (Nat.cast_nonneg D₁))
    have hD₁_ge2 : 2 ≤ D₁ := by
      exact_mod_cast lt_of_le_of_lt (Real.one_le_rpow hH1.le (by norm_num)) hD₁_gt
    have hJ1 : 1 ≤ ArithmeticFunction.cardFactors D₁ := by
      rw [ArithmeticFunction.cardFactors_apply, Nat.one_le_iff_ne_zero, ne_eq,
        List.length_eq_zero_iff]
      intro hemp; have := Nat.prod_primeFactorsList (by omega : D₁ ≠ 0)
      rw [hemp, List.prod_nil] at this; omega
    have hJ_le : (ArithmeticFunction.cardFactors D₁ : ℝ) ≤
        Real.log H / (2 * A * Real.log (Real.log H)) := by
      have hy_pos : 0 < y := by positivity
      have hlog_pow := Real.log_le_log (pow_pos hy_pos _)
        ((pow_cardFactors_le_of_forall_gt (by omega : D₁ ≠ 0) hy_pos.le hD₁_min).trans hD₁_sqrt)
      rw [Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow hH_pos,
        show Real.log y = A * Real.log (Real.log H) by
          dsimp [y]; rw [Real.log_rpow (by linarith), mul_comm]] at hlog_pow
      have hllH_pos : 0 < Real.log (Real.log H) := Real.log_pos (by linarith)
      rw [le_div_iff₀ (by positivity)]; linarith
    have hmult := rough_small_prime_multiplier_le hβ hA_eq hH1 hJ1 hJ_le hL₂_ge hL₂_le hT1 hT2
    calc (((Icc 1 ⌊Y / (D₁ : ℝ)⌋₊).filter
          (fun V ↦ Squarefree V ∧ D₁ ∣ ArithmeticFunction.sigma 1 V)).card : ℝ)
        ≤ Y * ((111 * Real.log (Real.log X)) ^ (ArithmeticFunction.cardFactors D₁) *
            ((ArithmeticFunction.cardFactors D₁ : ℝ) ^ (ArithmeticFunction.cardFactors D₁)) *
            Real.exp (2 * (ArithmeticFunction.cardFactors D₁ : ℝ) / y)) *
            (1 / (D₁ : ℝ) ^ 2) := hbd.trans_eq (by ring)
      _ ≤ Y * H ^ (1 / 8 : ℝ) * (1 / (D₁ : ℝ) ^ 2) := by gcongr
  have hsum_sq : ∑ D₁ ∈ Dset, (1 / (D₁ : ℝ) ^ 2) ≤ 2 / H ^ (1 / 4 : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (fun _ hD₁ ↦ mem_filter.mpr
      ⟨(mem_filter.mp hD₁).1, (mem_filter.mp hD₁).2.2.1⟩) fun _ _ _ ↦ by positivity).trans
      (Real.sum_Icc_inv_sq_gt_le ⌊X⌋₊ (Real.one_le_rpow hH1.le (by norm_num)))
  calc (S.card : ℝ) ≤ ∑ D₁ ∈ Dset, Y * H ^ (1 / 8 : ℝ) * (1 / (D₁ : ℝ) ^ 2) :=
        hcard_le.trans (sum_le_sum hterm_le)
    _ = Y * H ^ (1 / 8 : ℝ) * ∑ D₁ ∈ Dset, (1 / (D₁ : ℝ) ^ 2) := (mul_sum _ _ _).symm
    _ ≤ Y * H ^ (1 / 8 : ℝ) * (2 / H ^ (1 / 4 : ℝ)) := by gcongr
    _ = 2 * Y * (H ^ (1 / 8 : ℝ) / H ^ (1 / 4 : ℝ)) := by ring
    _ = 2 * Y * H ^ (-(1 / (8 : ℝ))) := by rw [← Real.rpow_sub hH_pos]; congr 2; norm_num

private lemma rpow_neg_le_inv_const_mul_rpow_neg {G e d ρ c : ℝ} (hG : 1 ≤ G) (hc : 0 < c)
    (hde : d ≤ e - ρ) (hcG : c ≤ G ^ d) :
    G ^ (-e) ≤ (1 / c) * G ^ (-ρ) := by
  have hG_pos : 0 < G := zero_lt_one.trans_le hG
  have hsplit : G ^ (-e) = G ^ (-(e - ρ)) * G ^ (-ρ) := by
    rw [← Real.rpow_add hG_pos]; congr 1; ring
  have h1 : G ^ (-(e - ρ)) ≤ G ^ (-d) := Real.rpow_le_rpow_of_exponent_le hG (by linarith)
  have h2 : G ^ (-d) ≤ 1 / c := by rw [Real.rpow_neg hG_pos.le, one_div]; exact inv_anti₀ hc hcG
  rw [hsplit]; exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)

private lemma card_filter_squarefree_gcd_sigma_gt_le {β X Y G A ρ C₁ : ℝ} (hβ : 0 < β)
    (hA_eq : A = 10 / β + 10) (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1 / 20)
    (hρ_le2 : ρ ≤ 1 / (32 * A))
    (hC₁_eq : C₁ = ((Nat.ceil (1 / β))! : ℝ) / (1 / 80 : ℝ) ^ Nat.ceil (1 / β))
    (hY : 0 ≤ Y) (hYX : Y ≤ X) (hX_ee : Real.exp (Real.exp 1) ≤ X) (hG1 : 1 ≤ G)
    (hL₂_ge : 1 ≤ Real.log (Real.log X))
    (hL₂_le : Real.log (Real.log X) ≤ (2 * Real.log (Real.sqrt G)) ^ (1 / β))
    (hT1 : 1280 < Real.log (Real.sqrt G))
    (hT_sqA : (32 * A ^ 2) ^ 2 + 256 * A < Real.log (Real.sqrt G))
    (hT_C₁ : 160 * 444 * C₁ < Real.log (Real.sqrt G))
    (hT_111 : (111 * (2 : ℝ) ^ (1 / β)) ^ 10 < Real.log (Real.sqrt G)) :
    (((Icc 1 ⌊Y⌋₊).filter (fun b ↦
      Squarefree b ∧ Real.sqrt G < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ))).card : ℝ) ≤
      (3 / 16 : ℝ) * Y / G ^ ρ := by
  classical
  let H : ℝ := Real.sqrt G
  let T : ℝ := Real.log H
  have hG_pos : 0 < G := zero_lt_one.trans_le hG1
  have hH_pos : 0 < H := Real.sqrt_pos.mpr hG_pos
  have hH1 : 1 < H := by rw [← Real.exp_log hH_pos]; exact Real.one_lt_exp_iff.mpr (by linarith)
  have hA_gt10 : 10 < A := by rw [hA_eq]; linarith [_root_.div_pos (by norm_num : (0 : ℝ) < 10) hβ]
  have hC₁_pos : 0 < C₁ := by
    rw [hC₁_eq]
    exact _root_.div_pos (by exact_mod_cast Nat.factorial_pos _) (pow_pos (by norm_num) _)
  have hlogG_eq : Real.log G = 2 * T := by
    rw [show T = Real.log H from rfl, show H = G ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow G,
      Real.log_rpow hG_pos]; ring
  have hexp_ge : ∀ c d : ℝ, d ≤ 2 * c * T → d ≤ G ^ c := fun c d hdc ↦
    le_rpow_of_le_mul_log hG_pos (by rw [hlogG_eq]; linarith)
  have hHG_pow : ∀ e : ℝ, H ^ (-(2 * e)) = G ^ (-e) := fun e ↦ by
    rw [show H = G ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow G, ← Real.rpow_mul hG_pos.le]; congr 1; ring
  -- Step 1: decompose `Bset` into smooth (`S21`), large-prime (`S22a`), and small-prime (`S22b`).
  let y := T ^ A
  let S21 : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
    H < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) ∧
    Real.sqrt H < (PaperLib.Nat.smoothPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b)) : ℝ))
  let S22a : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
    ∃ p ∈ (PaperLib.Nat.roughPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b))).primeFactors,
      H ^ (1 / 4 : ℝ) < (p : ℝ))
  let S22b : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter (fun b ↦ Squarefree b ∧
    H < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) ∧
    Real.sqrt H < (PaperLib.Nat.roughPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b)) : ℝ) ∧
    ∀ p ∈ (PaperLib.Nat.roughPart y (Nat.gcd b (ArithmeticFunction.sigma 1 b))).primeFactors,
      (p : ℝ) ≤ H ^ (1 / 4 : ℝ))
  let Bset : Finset ℕ := (Icc 1 ⌊Y⌋₊).filter
    (fun b ↦ Squarefree b ∧ H < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ))
  have hB_cov : Bset ⊆ S21 ∪ (S22a ∪ S22b) := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hbIcc, hb_sf, hb_gcd⟩
    set d := Nat.gcd b (ArithmeticFunction.sigma 1 b)
    have hd_ne : d ≠ 0 := by
      intro hd0; rw [hd0, Nat.cast_zero] at hb_gcd; linarith
    have hsr : Real.sqrt H < (PaperLib.Nat.smoothPart y d : ℝ) ∨
        Real.sqrt H < (PaperLib.Nat.roughPart y d : ℝ) := by
      by_contra hboth; push Not at hboth
      have hmul : (PaperLib.Nat.smoothPart y d : ℝ) * (PaperLib.Nat.roughPart y d : ℝ) =
          (d : ℝ) := by
        exact_mod_cast PaperLib.Nat.smoothPart_mul_roughPart hd_ne
      have hd_le : (d : ℝ) ≤ H := by
        rw [← hmul, ← Real.mul_self_sqrt hH_pos.le]
        exact mul_le_mul hboth.1 hboth.2 (Nat.cast_nonneg _) (Real.sqrt_nonneg H)
      linarith
    rcases hsr with h21 | h22
    · exact mem_union_left _ (mem_filter.mpr ⟨hbIcc, hb_sf, hb_gcd, h21⟩)
    · by_cases hbig :
          ∃ p ∈ (PaperLib.Nat.roughPart y d).primeFactors, H ^ (1 / 4 : ℝ) < (p : ℝ)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hbIcc, hb_sf, hbig⟩))
      · push Not at hbig
        exact mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨hbIcc, hb_sf, hb_gcd, h22, hbig⟩))
  have hB_split : (Bset.card : ℝ) ≤ (S21.card : ℝ) + (S22a.card : ℝ) + (S22b.card : ℝ) := by
    have hnat : Bset.card ≤ S21.card + (S22a.card + S22b.card) :=
      (card_le_card hB_cov).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    exact_mod_cast hnat.trans_eq (by omega)
  have hS21_le : (S21.card : ℝ) ≤ (1 / 16 : ℝ) * Y / G ^ ρ := by
    have hlogH_bd : 1 + 2 * A * Real.sqrt T ≤ (1 / (8 * A)) * T := by
      have h1 : 1 ≤ (1 / (16 * A)) * T := by
        rw [← div_le_iff₀' (by positivity : (0 : ℝ) < 1 / (16 * A))]
        linarith [sq_nonneg (32 * A ^ 2)]
      have hsq_ge : 32 * A ^ 2 ≤ Real.sqrt T := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * A ^ 2)]; exact Real.sqrt_le_sqrt (by linarith)
      have hsq := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg T)
      rw [Real.mul_self_sqrt (by linarith)] at hsq
      have h2 : 2 * A * Real.sqrt T ≤ (1 / (16 * A)) * T := calc
        2 * A * Real.sqrt T = (1 / (16 * A)) * (32 * A ^ 2 * Real.sqrt T) := by
            field_simp [show A ≠ 0 by linarith]; ring
        _ ≤ (1 / (16 * A)) * T := by gcongr
      exact (_root_.add_le_add h1 h2).trans_eq (by ring)
    have hsm := card_filter_smooth_gt_le hY hH1 (by linarith : 1 < T) hA_gt10 rfl hlogH_bd
    have hinv := rpow_neg_le_inv_const_mul_rpow_neg (e := 1 / (16 * A)) (ρ := ρ) hG1
      (by norm_num : (0 : ℝ) < 16)
      (by have : 1 / (16 * A) - 1 / (32 * A) = 1 / (32 * A) := by ring
          linarith)
      (hexp_ge (1 / (32 * A)) 16 (by
        rw [show 2 * (1 / (32 * A)) * T = T / (16 * A) by ring, le_div_iff₀ (by positivity)]
        linarith [sq_nonneg (32 * A ^ 2)]))
    calc (S21.card : ℝ) ≤ Y * G ^ (-(1 / (16 * A))) := by
          rwa [show -(1 / (8 * A)) = -(2 * (1 / (16 * A))) by ring, hHG_pow] at hsm
      _ ≤ Y * ((1 / 16 : ℝ) * G ^ (-ρ)) := by gcongr
      _ = (1 / 16 : ℝ) * Y / G ^ ρ := by rw [Real.rpow_neg hG_pos.le]; ring
  have hS22a_le : (S22a.card : ℝ) ≤ (1 / 16 : ℝ) * Y / G ^ ρ := by
    have h22a := card_filter_rough_large_prime_le y hY hYX hX_ee hH1.le
    have hL₂_exp : Real.log (Real.log X) ≤ C₁ * H ^ (1 / 40 : ℝ) := by
      have h1 := rpow_le_const_mul_exp (α := 1 / β) (by norm_num : (0 : ℝ) < 1 / 80)
        (by linarith : 1 ≤ 2 * T)
      rw [show Real.exp ((1 / 80 : ℝ) * (2 * T)) = H ^ (1 / 40 : ℝ) by
        rw [Real.rpow_def_of_pos hH_pos, show Real.log H = T from rfl]; congr 1; ring,
        ← hC₁_eq] at h1
      exact hL₂_le.trans h1
    have hratio : 444 * Real.log (Real.log X) / H ^ (1 / 4 : ℝ) ≤
        444 * C₁ * G ^ (-(1 / 10 : ℝ)) := calc
      444 * Real.log (Real.log X) / H ^ (1 / 4 : ℝ)
          ≤ 444 * (C₁ * H ^ (1 / 40 : ℝ)) / H ^ (1 / 4 : ℝ) := by gcongr
      _ = 444 * C₁ * (H ^ (1 / 40 : ℝ) / H ^ (1 / 4 : ℝ)) := by ring
      _ = 444 * C₁ * H ^ (-(9 / 40 : ℝ)) := by rw [← Real.rpow_sub hH_pos]; congr 2; norm_num
      _ ≤ 444 * C₁ * G ^ (-(1 / 10 : ℝ)) := by
          rw [← show H ^ (-(2 * (1 / 10 : ℝ))) = G ^ (-(1 / 10 : ℝ)) from hHG_pow _]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)) (by positivity)
    have hinv := rpow_neg_le_inv_const_mul_rpow_neg (e := 1 / 10) (ρ := ρ) hG1
      (by positivity : 0 < 16 * 444 * C₁) (by linarith)
      (hexp_ge (1 / 20) (16 * 444 * C₁) (by linarith))
    calc (S22a.card : ℝ) ≤ Y * (444 * C₁ * G ^ (-(1 / 10 : ℝ))) :=
          h22a.trans (mul_le_mul_of_nonneg_left hratio hY)
      _ ≤ Y * (444 * C₁ * ((1 / (16 * 444 * C₁)) * G ^ (-ρ))) := by gcongr
      _ = (1 / 16 : ℝ) * Y / G ^ ρ := by
          rw [Real.rpow_neg hG_pos.le]; field_simp [hC₁_pos.ne']
  have hS22b_le : (S22b.card : ℝ) ≤ (1 / 16 : ℝ) * Y / G ^ ρ := by
    have h22b := card_filter_rough_small_primes_le hβ hA_eq hY hYX hX_ee hH1
      hL₂_ge hL₂_le hT1 hT_111
    have hinv := rpow_neg_le_inv_const_mul_rpow_neg (e := 1 / 16) (ρ := ρ) hG1
      (by norm_num : (0 : ℝ) < 32) (by linarith) (hexp_ge (1 / 80) 32 (by linarith))
    calc (S22b.card : ℝ) ≤ 2 * Y * G ^ (-(1 / 16 : ℝ)) := by
          rwa [show -(1 / (8 : ℝ)) = -(2 * (1 / (16 : ℝ))) by ring, hHG_pow] at h22b
      _ ≤ 2 * Y * ((1 / 32 : ℝ) * G ^ (-ρ)) := by gcongr
      _ = (1 / 16 : ℝ) * Y / G ^ ρ := by rw [Real.rpow_neg hG_pos.le]; ring
  dsimp only [Bset, H] at hB_split
  calc (((Icc 1 ⌊Y⌋₊).filter (fun b ↦
          Squarefree b ∧ Real.sqrt G < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ))).card : ℝ)
      ≤ (S21.card : ℝ) + (S22a.card : ℝ) + (S22b.card : ℝ) := hB_split
    _ ≤ (1 / 16 : ℝ) * Y / G ^ ρ + (1 / 16 : ℝ) * Y / G ^ ρ + (1 / 16 : ℝ) * Y / G ^ ρ :=
        _root_.add_le_add (_root_.add_le_add hS21_le hS22a_le) hS22b_le
    _ = (3 / 16 : ℝ) * Y / G ^ ρ := by ring

/-- Erdős--Szekeres bound on integers with large powerful (squarefull) part: for all real `X ≥ 0`
and `T > 0`, the number of integers `1 ≤ n ≤ ⌊X⌋₊` with `T < (PaperLib.Nat.powerfulPart n : ℝ)`
is at most `14 * X / Real.sqrt T`. -/
theorem card_filter_powerfulPart_gt_le {X T : ℝ} (hX : 0 ≤ X) (hT : 0 < T) :
    (((Icc 1 ⌊X⌋₊).filter fun n ↦ T < (Nat.powerfulPart n : ℝ)).card : ℝ) ≤
      14 * X / Real.sqrt T := by
  classical
  let A : Finset ℕ := @Finset.filter ℕ (fun a ↦ Nat.IsRFull 2 a ∧ T < (a : ℝ))
    (Classical.decPred _) (Icc 1 ⌊X⌋₊)
  have hsub : (Icc 1 ⌊X⌋₊).filter (fun n ↦ T < (Nat.powerfulPart n : ℝ)) ⊆
      A.biUnion (fun a ↦ (Icc 1 (⌊X⌋₊ / a)).image (fun b ↦ a * b)) := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, hnT⟩ := hn
    have ha1 : 1 ≤ Nat.powerfulPart n := Nat.powerfulPart_pos hn1
    have haX : Nat.powerfulPart n ≤ ⌊X⌋₊ :=
      (Nat.le_of_dvd hn1 (Nat.powerfulPart_dvd n)).trans hnX
    have haA : Nat.powerfulPart n ∈ A :=
      (@mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨mem_Icc.mpr ⟨ha1, haX⟩, Nat.isRFull_two_powerfulPart n, hnT⟩
    have hb1 : 1 ≤ Nat.squarefreePart n := Nat.squarefreePart_pos n
    have hmul_le : Nat.powerfulPart n * Nat.squarefreePart n ≤ ⌊X⌋₊ := by
      rw [Nat.powerfulPart_mul_squarefreePart n]
      exact hnX
    have hb_le : Nat.squarefreePart n ≤ ⌊X⌋₊ / Nat.powerfulPart n :=
      (Nat.le_div_iff_mul_le ha1).mpr (by rw [mul_comm]; exact hmul_le)
    exact mem_biUnion.mpr ⟨Nat.powerfulPart n, haA,
      mem_image.mpr ⟨Nat.squarefreePart n, mem_Icc.mpr ⟨hb1, hb_le⟩,
        Nat.powerfulPart_mul_squarefreePart n⟩⟩
  have hcard :
      ((Icc 1 ⌊X⌋₊).filter (fun n ↦ T < (Nat.powerfulPart n : ℝ))).card ≤
        ∑ a ∈ A, ⌊X⌋₊ / a :=
    card_le_sum_of_subset_biUnion_image_Icc hsub
  have htail : ∑ a ∈ A, (1 / (a : ℝ)) ≤ 14 / Real.sqrt T := by
    by_cases hT1 : 1 ≤ T
    · exact Nat.sum_inv_isRFull_two_gt_le hT1 ⌊X⌋₊
    · push Not at hT1
      have hAsub : A ⊆ @Finset.filter ℕ (Nat.IsRFull 2) (Classical.decPred _) (Icc 1 ⌊X⌋₊) := by
        intro a ha
        rcases (@mem_filter _ _ (Classical.decPred _) _ _).mp ha with ⟨haI, haR, _⟩
        exact (@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨haI, haR⟩
      have hsum4 : ∑ a ∈ A, (1 / (a : ℝ)) ≤ 4 :=
        (sum_le_sum_of_subset_of_nonneg hAsub fun _ _ _ ↦ by positivity).trans
          (Nat.sum_inv_isRFull_two_le ⌊X⌋₊)
      have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
      have hsq_le1 : Real.sqrt T ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT1.le
      have h4_le : (4 : ℝ) ≤ 14 / Real.sqrt T := by
        rw [le_div_iff₀ hsq_pos]; linarith
      exact hsum4.trans h4_le
  calc (((Icc 1 ⌊X⌋₊).filter fun n ↦ T < (Nat.powerfulPart n : ℝ)).card : ℝ)
      ≤ ∑ a ∈ A, ((⌊X⌋₊ / a : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ a ∈ A, X / (a : ℝ) := by
        refine sum_le_sum fun a ha ↦ ?_
        have ha1 : 1 ≤ a := (mem_Icc.mp ((@mem_filter _ _ (Classical.decPred _) _ _).mp ha).1).1
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
        rw [le_div_iff₀ ha_pos]
        have hnat : ((⌊X⌋₊ / a : ℕ) : ℝ) * (a : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ a
        exact hnat.trans (Nat.floor_le hX)
    _ = X * ∑ a ∈ A, (1 / (a : ℝ)) := by
        simp_rw [div_eq_mul_inv, one_mul]; rw [← mul_sum]
    _ ≤ X * (14 / Real.sqrt T) := mul_le_mul_of_nonneg_left htail hX
    _ = 14 * X / Real.sqrt T := by ring

private lemma mem_biUnion_squarefree_of_gcd_gt {X G : ℝ} (hX_pos : 0 < X) (hG_pos : 0 < G)
    {n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ ⌊X⌋₊)
    (hnG : G < (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ))
    (hn_le : (Nat.powerfulPart n : ℝ) ≤ G ^ (1 / 6 : ℝ)) :
    n ∈ (@Finset.filter ℕ (Nat.IsRFull 2) (Classical.decPred _)
        (Icc 1 ⌊G ^ (1 / 6 : ℝ)⌋₊)).biUnion (fun a ↦
      ((Icc 1 ⌊X / (a : ℝ)⌋₊).filter (fun b ↦ Squarefree b ∧
        Real.sqrt G < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ))).image (a * ·)) := by
  let a := Nat.powerfulPart n
  let b := Nat.squarefreePart n
  have hab_eq : a * b = n := Nat.powerfulPart_mul_squarefreePart n
  have ha_sf : Nat.IsRFull 2 a := Nat.isRFull_two_powerfulPart n
  have ha_pos : 0 < a := Nat.powerfulPart_pos hn1
  have hb_sf : Squarefree b := Nat.squarefree_squarefreePart n
  have hb_pos : 0 < b := Nat.squarefreePart_pos n
  have hb_le : b ≤ ⌊X / (a : ℝ)⌋₊ := le_floor_div_of_mul_eq hX_pos.le ha_pos hnX hab_eq
  have ha_cube : (a : ℝ) ^ 3 ≤ Real.sqrt G := by
    have h1 : (a : ℝ) ^ 3 ≤ (G ^ (1 / 6 : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg a) hn_le 3
    have h2 : (G ^ (1 / 6 : ℝ)) ^ (3 : ℕ) = Real.sqrt G := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (G ^ (1 / 6 : ℝ)) 3,
        ← Real.rpow_mul hG_pos.le]; congr 1; norm_num
    linarith
  have hgcd_le : (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ) ≤
      Real.sqrt G * (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) :=
    (by exact_mod_cast (hab_eq ▸ gcd_mul_sigma_one_le ha_pos hb_pos
      (Nat.coprime_squarefreePart_powerfulPart n).symm) :
      (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ) ≤
      (a : ℝ) ^ 3 * (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ)).trans
      (mul_le_mul_of_nonneg_right ha_cube (Nat.cast_nonneg _))
  have hb_gcd : Real.sqrt G < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) := by
    by_contra hle; push Not at hle
    have : (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ) ≤ G := calc
      (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ)
          ≤ Real.sqrt G * (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ) := hgcd_le
      _ ≤ Real.sqrt G * Real.sqrt G := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg G)
      _ = G := Real.mul_self_sqrt hG_pos.le
    linarith
  exact mem_biUnion.mpr ⟨a, (@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_Icc.mpr ⟨ha_pos,
    (Nat.le_floor_iff (Real.rpow_nonneg hG_pos.le _)).mpr hn_le⟩, ha_sf⟩,
    mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb_pos, hb_le⟩, hb_sf, hb_gcd⟩, hab_eq⟩⟩

/-- Pollack's tail bound on `gcd n (sigma 1 n)`: for any `β > 0`, there exist `ρ > 0` and `X₀ : ℝ`
such that for all `X > X₀` and `G > Real.exp ((Real.log (Real.log X)) ^ β)`, the number of
integers `1 ≤ n ≤ ⌊X⌋₊` with `G < (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ)` is at most
`X / G ^ ρ`. -/
theorem exists_rho_card_filter_gcd_sigma_gt_le (β : ℝ) (hβ : 0 < β) :
    ∃ ρ > (0 : ℝ), ∃ X₀ : ℝ, ∀ (X G : ℝ), X₀ < X →
      Real.exp ((Real.log (Real.log X)) ^ β) < G →
      (((Icc 1 ⌊X⌋₊).filter fun n ↦ G < (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℝ) ≤
        X / G ^ ρ := by
  -- Step 1: choose the exponent `ρ` and effective threshold `X₀` in terms of `β`.
  let A : ℝ := 10 / β + 10
  let ρ : ℝ := min (1 / 20 : ℝ) (1 / (32 * A))
  have hρ_pos : 0 < ρ := lt_min (by norm_num)
    (by have : 10 < A := by dsimp [A]; linarith [_root_.div_pos (by norm_num : (0 : ℝ) < 10) hβ]
        positivity)
  let m : ℕ := Nat.ceil (1 / β)
  let C₁ : ℝ := (m ! : ℝ) / (1 / 80 : ℝ) ^ m
  let M₀ : ℝ := max (max 1280 ((32 * A ^ 2) ^ 2 + 256 * A))
    (max (160 * 444 * C₁) ((111 * (2 : ℝ) ^ (1 / β)) ^ 10))
  have hM₀_pos : 0 < M₀ :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  let X₀ : ℝ := Real.exp (Real.exp (max (Real.exp 1) ((2 * M₀) ^ (1 / β))))
  refine ⟨ρ, hρ_pos, X₀, fun X G hX_gt hG_gt ↦ ?_⟩
  have hX_pos : 0 < X := lt_trans (Real.exp_pos _) hX_gt
  have hG_pos : 0 < G := lt_trans (Real.exp_pos _) hG_gt
  by_cases hGX : X < G
  · have hemp : (Icc 1 ⌊X⌋₊).filter
        (fun n ↦ G < (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro n hn
      rcases mem_filter.mp hn with ⟨hnIcc, hnG⟩
      have hgcd_le : (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.gcd_le_left _ (mem_Icc.mp hnIcc).1
      linarith [(Nat.le_floor_iff hX_pos.le).mp (mem_Icc.mp hnIcc).2]
    rw [hemp, card_empty, Nat.cast_zero]; positivity
  push Not at hGX
  have hlogX_gt : Real.exp (max (Real.exp 1) ((2 * M₀) ^ (1 / β))) < Real.log X := by
    simpa [X₀, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX_gt
  have hX_ee : Real.exp (Real.exp 1) ≤ X :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_trans (by linarith [Real.exp_one_gt_d9] :
      (1 : ℝ) ≤ Real.exp 1) (le_max_left _ _)))).trans hX_gt.le
  have hL₂_gt : max (Real.exp 1) ((2 * M₀) ^ (1 / β)) < Real.log (Real.log X) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlogX_gt
  have hL₂_gt1 : 1 < Real.log (Real.log X) := lt_trans
    (by linarith [Real.add_one_le_exp (1 : ℝ)]) (lt_of_le_of_lt (le_max_left _ _) hL₂_gt)
  have hL₂_beta : 2 * M₀ < (Real.log (Real.log X)) ^ β := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _)
      (lt_of_le_of_lt (le_max_right _ _) hL₂_gt) hβ
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hβ.ne', Real.rpow_one] at h1
  have hlogG_gt : (Real.log (Real.log X)) ^ β < Real.log G := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hG_gt
  let H : ℝ := Real.sqrt G
  let T : ℝ := Real.log H
  have hH_pos : 0 < H := Real.sqrt_pos.mpr hG_pos
  have hlogG_eq : Real.log G = 2 * Real.log H := by
    rw [show H = G ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow G, Real.log_rpow hG_pos]; ring
  have hT_gt_M₀ : M₀ < T := by
    have : 2 * M₀ < 2 * T := by dsimp [T]; linarith
    linarith
  have hT1280 : 1280 < T := (le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hT_gt_M₀
  have hT_sqA : (32 * A ^ 2) ^ 2 + 256 * A < T :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hT_gt_M₀
  have hT_C₁ : 160 * 444 * C₁ < T :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hT_gt_M₀
  have hT_111 : (111 * (2 : ℝ) ^ (1 / β)) ^ 10 < T :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hT_gt_M₀
  have hG1 : 1 ≤ G := by
    have hH1 : 1 < H := by rw [← Real.exp_log hH_pos]; exact Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith [Real.sq_sqrt hG_pos.le]
  have hL₂_le_T : Real.log (Real.log X) ≤ (2 * T) ^ (1 / β) := by
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _)
      (by dsimp [T]; linarith : (Real.log (Real.log X)) ^ β ≤ 2 * T) (by positivity : 0 ≤ 1 / β)
    rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hβ.ne', Real.rpow_one] at h3
  -- Step 2: split by whether `powerfulPart n > G ^ (1 / 6)` and bound the large-powerful part `S₁`.
  let S : Finset ℕ := (Icc 1 ⌊X⌋₊).filter
    fun n ↦ G < (Nat.gcd n (ArithmeticFunction.sigma 1 n) : ℝ)
  let S₁ : Finset ℕ := S.filter (fun n ↦ G ^ (1 / 6 : ℝ) < (Nat.powerfulPart n : ℝ))
  let S₂ : Finset ℕ := S.filter (fun n ↦ ¬ G ^ (1 / 6 : ℝ) < (Nat.powerfulPart n : ℝ))
  have hS_split : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S)
      (fun n ↦ G ^ (1 / 6 : ℝ) < (Nat.powerfulPart n : ℝ))).ge
  have hS₁_le : (S₁.card : ℝ) ≤ (1 / 4 : ℝ) * X / G ^ ρ := by
    have hcard₁ : (S₁.card : ℝ) ≤ 14 * X * G ^ (-(1 / 12 : ℝ)) := by
      have hsub : S₁ ⊆ (Icc 1 ⌊X⌋₊).filter (fun n ↦ G ^ (1 / 6 : ℝ) < (Nat.powerfulPart n : ℝ)) :=
        fun _ hn ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
      have h1 := (Nat.cast_le.mpr (card_le_card hsub)).trans
        (Nat.card_filter_powerfulPart_gt_le hX_pos.le (Real.rpow_pos_of_pos hG_pos _))
      rwa [show Real.sqrt (G ^ (1 / 6 : ℝ)) = G ^ (1 / 12 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hG_pos.le]; congr 1; norm_num,
        div_eq_mul_inv, ← Real.rpow_neg hG_pos.le] at h1
    have hG130 : 56 ≤ G ^ (1 / 30 : ℝ) :=
      le_rpow_of_le_mul_log hG_pos (by rw [hlogG_eq, show Real.log H = T from rfl]; linarith)
    have hinv := rpow_neg_le_inv_const_mul_rpow_neg (e := 1 / 12) (ρ := ρ) hG1
      (by norm_num : (0 : ℝ) < 56) (by linarith [min_le_left (1 / 20 : ℝ) (1 / (32 * A))]) hG130
    exact (hcard₁.trans (mul_le_mul_of_nonneg_left hinv (by positivity))).trans_eq
      (by rw [Real.rpow_neg hG_pos.le]; ring)
  -- Step 3: bound the small-powerful part `S₂` by summing over 2-full `a ≤ G ^ (1 / 6)`.
  let Aset : Finset ℕ := @Finset.filter ℕ (Nat.IsRFull 2) (Classical.decPred _)
    (Icc 1 ⌊G ^ (1 / 6 : ℝ)⌋₊)
  let Bset : ℕ → Finset ℕ := fun a ↦ (Icc 1 ⌊X / (a : ℝ)⌋₊).filter
    (fun b ↦ Squarefree b ∧ H < (Nat.gcd b (ArithmeticFunction.sigma 1 b) : ℝ))
  have hS₂_cov : S₂ ⊆ Aset.biUnion (fun a ↦ (Bset a).image (a * ·)) := fun n hn ↦ by
    rcases mem_filter.mp hn with ⟨hnS, hn_not⟩
    rcases mem_filter.mp hnS with ⟨hnIcc, hnG⟩
    rcases mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
    push Not at hn_not
    exact mem_biUnion_squarefree_of_gcd_gt hX_pos hG_pos hn1 hnX hnG hn_not
  have hS₂_le : (S₂.card : ℝ) ≤ (3 / 4 : ℝ) * X / G ^ ρ := by
    have hnat : S₂.card ≤ ∑ a ∈ Aset, (Bset a).card :=
      (card_le_card hS₂_cov).trans <| card_biUnion_le.trans <|
        sum_le_sum fun _ _ ↦ Finset.card_image_le
    have hBset_le : ∀ a ∈ Aset, ((Bset a).card : ℝ) ≤ (3 / 16 : ℝ) * (X / (a : ℝ)) / G ^ ρ :=
      fun a ha ↦ card_filter_squarefree_gcd_sigma_gt_le hβ rfl hρ_pos (min_le_left _ _)
        (min_le_right _ _) rfl (div_nonneg hX_pos.le (Nat.cast_nonneg a))
        (_root_.div_le_self hX_pos.le
          (by exact_mod_cast (mem_Icc.mp ((@mem_filter _ _ (Classical.decPred _) _ _).mp ha).1).1))
        hX_ee hG1 hL₂_gt1.le hL₂_le_T hT1280 hT_sqA hT_C₁ hT_111
    calc (S₂.card : ℝ) ≤ ∑ a ∈ Aset, ((Bset a).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ a ∈ Aset, (3 / 16 : ℝ) * (X / (a : ℝ)) / G ^ ρ := sum_le_sum hBset_le
      _ = ((3 / 16 : ℝ) * X / G ^ ρ) * ∑ a ∈ Aset, (1 / (a : ℝ)) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ((3 / 16 : ℝ) * X / G ^ ρ) * 4 := by
          gcongr; exact Nat.sum_inv_isRFull_two_le ⌊G ^ (1 / 6 : ℝ)⌋₊
      _ = (3 / 4 : ℝ) * X / G ^ ρ := by ring
  calc (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hS_split
    _ ≤ (1 / 4 : ℝ) * X / G ^ ρ + (3 / 4 : ℝ) * X / G ^ ρ := _root_.add_le_add hS₁_le hS₂_le
    _ = X / G ^ ρ := by ring

/-! ### Concrete Witnesses -/

/-- Concrete witness: `Nat.gcd 6 (ArithmeticFunction.sigma 1 6) = 6`. -/
theorem gcd_sigma_one_six : Nat.gcd 6 (ArithmeticFunction.sigma 1 6) = 6 := by decide

/-- Concrete multiperfect witness: `Nat.gcd 120 (ArithmeticFunction.sigma 1 120) = 120`. -/
theorem gcd_sigma_one_120 : Nat.gcd 120 (ArithmeticFunction.sigma 1 120) = 120 := by
  have h120 : (120 : ℕ) = 8 * (3 * 5) := by norm_num
  have hsig8 : ArithmeticFunction.sigma 1 8 = 15 := by decide
  have hsig3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have hsig5 : ArithmeticFunction.sigma 1 5 = 6 := by decide
  have hsig120 : ArithmeticFunction.sigma 1 120 = 360 := by
    rw [h120, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), hsig8, hsig3, hsig5]
    norm_num
  rw [hsig120]; decide

/-- Concrete coprime witness: `Nat.gcd 7 (ArithmeticFunction.sigma 1 7) = 1`. -/
theorem gcd_sigma_one_seven : Nat.gcd 7 (ArithmeticFunction.sigma 1 7) = 1 := by decide

end PaperLib.Nat
