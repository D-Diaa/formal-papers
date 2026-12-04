module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Squarefree

/-!
# Primorial Arithmetic Evaluators and Incremental $\mathrm{artanh}$ Logarithms

This module provides pure natural-number kernel-evaluable primorial evaluators for the Möbius
function $\mu(n)$ and the von Mangoldt function $\Lambda(n)$ on $1 \le n \le 100{,}000 < 317^2$,
an incremental fixed-point $\mathrm{artanh}$ logarithm recurrence at scale $S = 10^{12}$ with
certified error bounds, and a sharp kernel-verified bound on the Euler–Mascheroni constant
$\gamma \in [0.577215, 0.577216]$. All results hold unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ArithmeticFunction.muFast`: fast primorial evaluator for $\mu(n)$ on
  $1 \le n \le 100{,}000$.
- `PaperLib.ArithmeticFunction.lamFast`: fast primorial prime-power detector such that
  $\Lambda(n) = \log(\mathrm{lamFast}(n))$ on $1 \le n \le 100{,}000$.
- `PaperLib.ArithmeticFunction.artanhLogStep`, `PaperLib.ArithmeticFunction.artanhLogErr`:
  incremental fixed-point logarithm step and certified error bound at scale $S = 10^{12}$.

## Main results

- `PaperLib.ArithmeticFunction.muFast_eq_moebius`,
  `PaperLib.ArithmeticFunction.vonMangoldt_eq_log_lamFast`: correctness of `muFast` and `lamFast`
  for every $1 \le n \le 100{,}000$.
- `PaperLib.ArithmeticFunction.artanhLogStep_bounds`: certified lower and upper bounds on
  $S \log((n + 1) / n)$ for every $n \ge 1$.
- `PaperLib.ArithmeticFunction.eulerMascheroniConstant_tight_bounds`:
  $577215 / 1000000 \le \gamma \le 577216 / 1000000$.

## References

- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
-/

public section

open Filter Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators Topology

namespace PaperLib.ArithmeticFunction

/-! ### 1. Primorial Evaluator for $\mu(n)$ and $\Lambda(n)$ up to $100{,}000$ -/

/-- Fixed-point scaling factor $S = 10^{12}$ for kernel-verified arithmetic certificates. -/
@[expose] def primorialScale : ℕ := 1000000000000

/-- Primorial $P_{313} = \prod_{p \le 313} p$ of the $65$ primes at most $313$. -/
@[expose] def primorial313 : ℕ :=
  6107692946593319609927894338899785515035614388823837148866549657 * 10 ^ 64 +
  4810764573680243467182799164806563626522181311132959748531230210

/-- Product of the $55$ primes in $[31, 313]$. -/
@[expose] def primorialMid55 : ℕ :=
  94404676225944017594909895579388785255210846972783548020970 * 10 ^ 59 +
  84373629685154898796255163832422516046193819638232079353127

/-- Balanced binary product tree of primes for fast divisor-parity evaluation. -/
inductive PrimorialTree where
  | leaf (p : ℕ)
  | node (pr : ℕ) (l r : PrimorialTree)

private def PrimorialTree.leaves : PrimorialTree → List ℕ
  | .leaf p => [p]
  | .node _ l r => l.leaves ++ r.leaves

private def PrimorialTree.prod : PrimorialTree → ℕ
  | .leaf p => p
  | .node pr _ _ => pr

private def PrimorialTree.valid : PrimorialTree → Bool
  | .leaf p => Nat.ble 2 p
  | .node pr l r => Nat.beq pr (Nat.mul l.prod r.prod) && l.valid && r.valid

/-- Left half of the balanced product tree of the $55$ primes in $[31, 313]$. -/
@[expose] def pTree55L : PrimorialTree :=
  .node 5467827567106685650478016109575529937770723427003969
    (.node 41279316683965222776973
      (.node 5037203051
        (.node 47027 (.leaf 31) (.node 1517 (.leaf 37) (.leaf 41)))
        (.node 107113 (.leaf 43) (.node 2491 (.leaf 47) (.leaf 53))))
      (.node 8194888366823
        (.node 241133 (.leaf 59) (.node 4087 (.leaf 61) (.leaf 67)))
        (.node 33984931 (.node 5183 (.leaf 71) (.leaf 73)) (.node 6557 (.leaf 79) (.leaf 83)))))
    (.node 132459255781010549238439102853
      (.node 118361117944981
        (.node 871933 (.leaf 89) (.node 9797 (.leaf 97) (.leaf 101)))
        (.node 135745657
          (.node 11021 (.leaf 103) (.leaf 107))
          (.node 12317 (.leaf 109) (.leaf 113))))
      (.node 1119111225720113
        (.node 2279269 (.leaf 127) (.node 17947 (.leaf 131) (.leaf 137)))
        (.node 490995677
          (.node 20711 (.leaf 139) (.leaf 149))
          (.node 23707 (.leaf 151) (.leaf 157)))))

/-- Right half of the balanced product tree of the $55$ primes in $[31, 313]$. -/
@[expose] def pTree55R : PrimorialTree :=
  .node 1726548159526151320201338122799906199818590073835839677711267457383
    (.node 125659793664342100213692701035121
      (.node 5624351580503521
        (.node 4709233 (.leaf 163) (.node 28891 (.leaf 167) (.leaf 173)))
        (.node 1194324337
          (.node 32399 (.leaf 179) (.leaf 181))
          (.node 36863 (.leaf 191) (.leaf 193))))
      (.node 22342094349139601
        (.node 8271833 (.leaf 197) (.node 41989 (.leaf 199) (.leaf 211)))
        (.node 2700984697
          (.node 50621 (.leaf 223) (.leaf 227))
          (.node 53357 (.leaf 229) (.leaf 233)))))
    (.node 13739861487740815256558416791137623
      (.node 71235931512604841
        (.node 14457349 (.leaf 239) (.node 60491 (.leaf 241) (.leaf 251)))
        (.node 4927316309
          (.node 67591 (.leaf 257) (.leaf 263))
          (.node 72899 (.leaf 269) (.leaf 271))))
      (.node 192878245514479103
        (.node 22027871 (.leaf 277) (.node 79523 (.leaf 281) (.leaf 283)))
        (.node 8756100193
          (.node 89951 (.leaf 293) (.leaf 307))
          (.node 97343 (.leaf 311) (.leaf 313)))))

/-- Balanced product tree of the $55$ primes in $[31, 313]$. -/
@[expose] def pTree55 : PrimorialTree := .node primorialMid55 pTree55L pTree55R

/-- The $10$ primes at most $29$. -/
@[expose] def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private def primes65 : List ℕ := smallPrimes ++ pTree55.leaves

/-- Precomputed fixed-point logarithm and error bound `(L, E)` at scale $10^{12}$ for each prime
$p \le 313$, and `(0, 0)` otherwise. -/
@[expose] def primeLogData : ℕ → ℕ × ℕ
  | 2 => (693147180553, 13)
  | 3 => (1098612288658, 26)
  | 5 => (1609437912417, 52)
  | 7 => (1945910149033, 78)
  | 11 => (2397895272766, 130)
  | 13 => (2564949357426, 156)
  | 17 => (2833213344013, 208)
  | 19 => (2944438979119, 234)
  | 23 => (3135494215873, 286)
  | 29 => (3367295829921, 364)
  | 31 => (3433987204416, 390)
  | 37 => (3610917912566, 468)
  | 41 => (3713572066619, 520)
  | 43 => (3761200115606, 546)
  | 47 => (3850147601619, 598)
  | 53 => (3970291913352, 763)
  | 59 => (4077537443563, 1015)
  | 61 => (4110873863796, 1099)
  | 67 => (4204692618935, 1351)
  | 71 => (4262679876548, 1519)
  | 73 => (4290459440641, 1603)
  | 79 => (4369447851923, 1855)
  | 83 => (4418840607235, 2023)
  | 89 => (4488636369148, 2275)
  | 97 => (4574710977896, 2611)
  | 101 => (4615120516224, 2779)
  | 103 => (4634728987608, 2863)
  | 107 => (4672828833831, 3031)
  | 109 => (4691347881595, 3115)
  | 113 => (4727387818071, 3166)
  | 127 => (4844187085796, 3208)
  | 131 => (4875197322534, 3220)
  | 137 => (4919980925153, 3238)
  | 139 => (4934473932453, 3244)
  | 149 => (5003946305255, 3274)
  | 151 => (5017279836122, 3280)
  | 157 => (5056245804649, 3298)
  | 163 => (5093750200101, 3316)
  | 167 => (5117993811708, 3328)
  | 173 => (5153291593782, 3346)
  | 179 => (5187385805119, 3364)
  | 181 => (5198497030541, 3370)
  | 191 => (5252273427309, 3400)
  | 193 => (5262690188165, 3406)
  | 197 => (5283203727995, 3418)
  | 199 => (5293304823980, 3424)
  | 211 => (5351858132720, 3460)
  | 223 => (5407171770692, 3496)
  | 227 => (5424950016709, 3508)
  | 229 => (5433722002779, 3514)
  | 233 => (5451038452784, 3526)
  | 239 => (5476463551144, 3544)
  | 241 => (5484796932701, 3550)
  | 251 => (5525452938333, 3580)
  | 257 => (5549076084091, 3598)
  | 263 => (5572154031369, 3616)
  | 269 => (5594711378786, 3634)
  | 271 => (5602118820062, 3640)
  | 277 => (5624017505364, 3658)
  | 281 => (5638354668505, 3670)
  | 283 => (5645446896812, 3676)
  | 293 => (5680172608175, 3706)
  | 307 => (5726847746730, 3748)
  | 311 => (5739792911318, 3760)
  | 313 => (5746203189678, 3766)
  | _ => (0, 0)

/-- Parity of the number of prime leaves of a `PrimorialTree` dividing `g`. -/
@[expose] def parityDivTree : PrimorialTree → ℕ → Bool
  | .leaf p, g => Nat.beq (Nat.mod g p) 0
  | .node pr l r, g =>
    match Nat.beq (Nat.gcd g pr) 1 with
    | true => false
    | false => xor (parityDivTree l g) (parityDivTree r g)

/-- Fast prime-factor parity evaluator peeling small primes before descending `pTree55`. -/
@[expose] def paritySmall : List ℕ → ℕ → Bool → Bool
  | [], g, odd =>
    match Nat.beq g 1 with
    | true => odd
    | false =>
      match Nat.ble g 313 with
      | true => !odd
      | false => xor odd (parityDivTree pTree55 g)
  | p :: ps, g, odd =>
    match Nat.beq g 1 with
    | true => odd
    | false =>
      match Nat.beq (Nat.mod g p) 0 with
      | true => paritySmall ps (Nat.div g p) (!odd)
      | false => paritySmall ps g odd

/-- Fuel-bounded check whether `n` is a power of `p` with exponent at most `k`. -/
@[expose] def isPrimePowDiv : ℕ → ℕ → ℕ → Bool
  | 0, n, _ => Nat.beq n 1
  | k + 1, n, p =>
    match Nat.beq n 1 with
    | true => true
    | false =>
      match Nat.beq (Nat.mod n p) 0 with
      | true => isPrimePowDiv k (Nat.div n p) p
      | false => false

/-- Encoded Möbius value (`0`, `1` for $+1$, `2` for $-1$) given `n` and `g = gcd(n, P_{313})`. -/
@[expose] def muFastCode (n g : ℕ) : ℕ :=
  match Nat.beq n 0 with
  | true => 0
  | false =>
    match Nat.beq n 1 with
    | true => 1
    | false =>
      match Nat.beq g 1 with
      | true => 2
      | false =>
        let q := Nat.div n g
        match Nat.beq (Nat.gcd q g) 1 with
        | false => 0
        | true =>
          match paritySmall smallPrimes g (Nat.ble 2 q) with
          | true => 2
          | false => 1

/-- Fast primorial evaluator for the Möbius function $\mu(n)$ on $1 \le n \le 100{,}000$. -/
@[expose] def muFast (n : ℕ) : ℤ :=
  match muFastCode n (Nat.gcd n primorial313) with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- Evaluation of `muFast` at `0`. -/
@[simp] theorem muFast_zero : muFast 0 = 0 := by rfl

/-- Evaluation of `muFast` at `1`. -/
@[simp] theorem muFast_one : muFast 1 = 1 := by rfl

/-- Fast primorial prime-power detector returning $p$ when $n = p^k$ ($k \ge 1$) and $1$
otherwise, on $1 \le n \le 100{,}000$. -/
@[expose] def lamFast (n : ℕ) : ℕ :=
  match Nat.ble n 1 with
  | true => 1
  | false =>
    let g := Nat.gcd n primorial313
    match Nat.beq g 1 with
    | true => n
    | false =>
      match Nat.ble g 313 with
      | false => 1
      | true =>
        match Bool.and (Nat.ble 1 (primeLogData g).1) (isPrimePowDiv 17 n g) with
        | true => g
        | false => 1

/-- Evaluation of `lamFast` at `0`. -/
@[simp] theorem lamFast_zero : lamFast 0 = 1 := by rfl

/-- Evaluation of `lamFast` at `1`. -/
@[simp] theorem lamFast_one : lamFast 1 = 1 := by rfl

private theorem nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.beq_eq.mp hb) h

private theorem nat_ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.ble_eq.mp hb) h

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private theorem pTree55_valid : pTree55.valid = true := by decide +kernel

private theorem primorial313_eq_prod : primorial313 = primes65.prod := by decide +kernel

private theorem primes65_nodup : primes65.Nodup := by decide +kernel

private theorem primes65_prime : ∀ p ∈ primes65, p.Prime := by decide +kernel

private theorem mem_primes65_of_prime_le : ∀ p ∈ Finset.range 317, p.Prime → p ∈ primes65 := by
  decide +kernel

private theorem pTree55_leaves_ge : ∀ p ∈ pTree55.leaves, 31 ≤ p := by decide +kernel

private theorem primeLogData_pos_iff :
    ∀ g ∈ Finset.range 314, (Nat.ble 1 (primeLogData g).1 = true) ↔ g ∈ primes65 := by
  decide +kernel

private theorem pTree_prod_eq_leaves_prod :
    ∀ t : PrimorialTree, t.valid = true → t.prod = t.leaves.prod
  | .leaf _, _ => by simp [PrimorialTree.prod, PrimorialTree.leaves]
  | .node pr l r, hv => by
    simp only [PrimorialTree.valid, Bool.and_eq_true, Nat.beq_eq, nat_mul_eq] at hv
    rcases hv with ⟨⟨hpr, hl⟩, hr⟩
    simp only [PrimorialTree.prod, PrimorialTree.leaves, List.prod_append]
    rw [hpr, pTree_prod_eq_leaves_prod l hl, pTree_prod_eq_leaves_prod r hr]

private theorem prime_dvd_list_prod_mem :
    ∀ {L : List ℕ}, (∀ q ∈ L, q.Prime) → ∀ {p : ℕ}, p.Prime → p ∣ L.prod → p ∈ L
  | [], _, _, hp, hdvd => by
    simp only [List.prod_nil] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | q :: qs, hpr, p, hp, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hpr q (by simp))).mp h1
      simp [heq]
    · exact List.mem_cons_of_mem q
        (prime_dvd_list_prod_mem (fun r hr ↦ hpr r (by simp [hr])) hp h2)

private theorem squarefree_list_prod_primes :
    ∀ {L : List ℕ}, L.Nodup → (∀ p ∈ L, p.Prime) → Squarefree L.prod
  | [], _, _ => by simp
  | p :: ps, hnd, hpr => by
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq ↦ hpr q (by simp [hq])
    have hsq : Squarefree ps.prod := squarefree_list_prod_primes hnd.2 hps
    have hcop : Nat.Coprime p ps.prod := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      exact hnd.1 (prime_dvd_list_prod_mem hps hp hdvd)
    rw [List.prod_cons]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩

private theorem squarefree_primorial313 : Squarefree primorial313 := by
  rw [primorial313_eq_prod]
  exact squarefree_list_prod_primes primes65_nodup primes65_prime

private theorem prime_of_gcd_primorial313_eq_one {m : ℕ} (hm1 : 1 < m) (hm : m ≤ 100000)
    (hg : Nat.gcd m primorial313 = 1) : m.Prime := by
  by_contra hnp
  have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hle : m.minFac ≤ 316 := by nlinarith
  have hmem : m.minFac ∈ primes65 :=
    mem_primes65_of_prime_le m.minFac (Finset.mem_range.mpr (by omega)) hmf
  have hdvdP : m.minFac ∣ primorial313 := by
    rw [primorial313_eq_prod]
    exact List.dvd_prod hmem
  have hdvdG : m.minFac ∣ Nat.gcd m primorial313 := Nat.dvd_gcd (Nat.minFac_dvd m) hdvdP
  rw [hg] at hdvdG
  exact hmf.not_dvd_one hdvdG

private theorem parityDivTree_congr :
    ∀ (u : PrimorialTree), u.valid = true → ∀ a b : ℕ, (∀ p ∈ u.leaves, p.Prime) →
      (∀ p ∈ u.leaves, p ∣ a ↔ p ∣ b) → parityDivTree u a = parityDivTree u b
  | .leaf q, _, a, b, _, hiff => by
    simp only [parityDivTree, nat_mod_eq]
    have hq : q ∣ a ↔ q ∣ b := hiff q (by simp [PrimorialTree.leaves])
    by_cases ha : a % q = 0
    · have hb : b % q = 0 := Nat.dvd_iff_mod_eq_zero.mp (hq.mp (Nat.dvd_iff_mod_eq_zero.mpr ha))
      rw [Nat.beq_eq.mpr ha, Nat.beq_eq.mpr hb]
    · have hb : b % q ≠ 0 := fun h ↦
        ha (Nat.dvd_iff_mod_eq_zero.mp (hq.mpr (Nat.dvd_iff_mod_eq_zero.mpr h)))
      rw [nat_beq_false ha, nat_beq_false hb]
  | .node pu lu ru, hu, a, b, hpu, hiff => by
    simp only [PrimorialTree.valid, Bool.and_eq_true, Nat.beq_eq, nat_mul_eq] at hu
    have hlu := hu.1.2
    have hru := hu.2
    have hpuL : ∀ p ∈ lu.leaves, p.Prime := fun p hp ↦ hpu p (by simp [PrimorialTree.leaves, hp])
    have hpuR : ∀ p ∈ ru.leaves, p.Prime := fun p hp ↦ hpu p (by simp [PrimorialTree.leaves, hp])
    have hprod : pu = (lu.leaves ++ ru.leaves).prod := by
      rw [hu.1.1, List.prod_append, pTree_prod_eq_leaves_prod lu hlu,
          pTree_prod_eq_leaves_prod ru hru]
    have hgcdEq : (Nat.gcd a pu = 1) ↔ (Nat.gcd b pu = 1) := by
      constructor <;> intro h1
      · refine Nat.coprime_of_dvd fun p hp hpb hpu' ↦ ?_
        rw [hprod] at hpu'
        have hmem := prime_dvd_list_prod_mem hpu hp hpu'
        have hpa : p ∣ a := (hiff p hmem).mpr hpb
        have hdg : p ∣ Nat.gcd a pu := Nat.dvd_gcd hpa (hprod ▸ hpu')
        rw [h1] at hdg; exact hp.not_dvd_one hdg
      · refine Nat.coprime_of_dvd fun p hp hpa hpu' ↦ ?_
        rw [hprod] at hpu'
        have hmem := prime_dvd_list_prod_mem hpu hp hpu'
        have hpb : p ∣ b := (hiff p hmem).mp hpa
        have hdg : p ∣ Nat.gcd b pu := Nat.dvd_gcd hpb (hprod ▸ hpu')
        rw [h1] at hdg; exact hp.not_dvd_one hdg
    simp only [parityDivTree]
    by_cases ha1 : Nat.gcd a pu = 1
    · have hb1 : Nat.gcd b pu = 1 := hgcdEq.mp ha1
      rw [Nat.beq_eq.mpr ha1, Nat.beq_eq.mpr hb1]
    · have hb1 : Nat.gcd b pu ≠ 1 := fun h ↦ ha1 (hgcdEq.mpr h)
      rw [nat_beq_false ha1, nat_beq_false hb1]
      dsimp only
      rw [parityDivTree_congr lu hlu a b hpuL
            (fun p hp ↦ hiff p (by simp [PrimorialTree.leaves, hp])),
          parityDivTree_congr ru hru a b hpuR
            (fun p hp ↦ hiff p (by simp [PrimorialTree.leaves, hp]))]

private theorem moebius_eq_of_parityDivTree :
    ∀ {t : PrimorialTree}, t.valid = true → t.leaves.Nodup → (∀ p ∈ t.leaves, p.Prime) →
      ∀ {g : ℕ}, g ∣ t.prod → μ g = if parityDivTree t g then -1 else 1
  | .leaf p, _, _, hpr, g, hg => by
    have hp : p.Prime := hpr p (by simp [PrimorialTree.leaves])
    simp only [PrimorialTree.prod] at hg
    rcases (Nat.dvd_prime hp).mp hg with rfl | rfl
    · have hmod : 1 % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt hp.one_lt]; omega
      simp [parityDivTree, nat_mod_eq, nat_beq_false hmod]
    · simp [parityDivTree, nat_mod_eq, ArithmeticFunction.moebius_apply_prime hp]
  | .node pr l r, hv, hnd, hpr, g, hg => by
    have hv' := hv
    simp only [PrimorialTree.valid, Bool.and_eq_true, Nat.beq_eq, nat_mul_eq] at hv'
    rcases hv' with ⟨⟨hprEq, hvl⟩, hvr⟩
    simp only [PrimorialTree.leaves, List.nodup_append] at hnd
    have hprL : ∀ p ∈ l.leaves, p.Prime := fun p hp ↦ hpr p (by simp [PrimorialTree.leaves, hp])
    have hprR : ∀ p ∈ r.leaves, p.Prime := fun p hp ↦ hpr p (by simp [PrimorialTree.leaves, hp])
    have hcopLR : Nat.Coprime l.prod r.prod := by
      rw [pTree_prod_eq_leaves_prod l hvl, pTree_prod_eq_leaves_prod r hvr]
      refine Nat.coprime_of_dvd fun p hp hdL hdR ↦ ?_
      exact hnd.2.2 p (prime_dvd_list_prod_mem hprL hp hdL) p (prime_dvd_list_prod_mem hprR hp hdR)
        rfl
    simp only [PrimorialTree.prod] at hg
    rw [hprEq] at hg
    have hg1 : Nat.gcd g pr = g := Nat.gcd_eq_left (hprEq ▸ hg)
    by_cases hgEq1 : g = 1
    · subst hgEq1
      simp [parityDivTree]
    · have hgNe : Nat.beq (Nat.gcd g pr) 1 = false := by
        rw [hg1]; exact nat_beq_false hgEq1
      have hmul : g = Nat.gcd g l.prod * Nat.gcd g r.prod := by
        rw [← Nat.Coprime.gcd_mul g hcopLR]
        exact (Nat.gcd_eq_left hg).symm
      have hcopG : Nat.Coprime (Nat.gcd g l.prod) (Nat.gcd g r.prod) :=
        (hcopLR.coprime_dvd_left (Nat.gcd_dvd_right g l.prod)).coprime_dvd_right
          (Nat.gcd_dvd_right g r.prod)
      have hparL : parityDivTree l g = parityDivTree l (Nat.gcd g l.prod) := by
        refine parityDivTree_congr l hvl g (Nat.gcd g l.prod) hprL fun p hp ↦ ?_
        have hpl : p ∣ l.prod := by
          rw [pTree_prod_eq_leaves_prod l hvl]; exact List.dvd_prod hp
        exact ⟨fun h ↦ Nat.dvd_gcd h hpl, fun h ↦ dvd_trans h (Nat.gcd_dvd_left g l.prod)⟩
      have hparR : parityDivTree r g = parityDivTree r (Nat.gcd g r.prod) := by
        refine parityDivTree_congr r hvr g (Nat.gcd g r.prod) hprR fun p hp ↦ ?_
        have hpr' : p ∣ r.prod := by
          rw [pTree_prod_eq_leaves_prod r hvr]; exact List.dvd_prod hp
        exact ⟨fun h ↦ Nat.dvd_gcd h hpr', fun h ↦ dvd_trans h (Nat.gcd_dvd_left g r.prod)⟩
      have hL := moebius_eq_of_parityDivTree hvl hnd.1 hprL (Nat.gcd_dvd_right g l.prod)
      have hR := moebius_eq_of_parityDivTree hvr hnd.2.1 hprR (Nat.gcd_dvd_right g r.prod)
      simp only [parityDivTree, hgNe, hparL, hparR]
      rw [hmul, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcopG, hL, hR]
      have hgl : Nat.gcd (Nat.gcd g l.prod * Nat.gcd g r.prod) l.prod = Nat.gcd g l.prod := by
        rw [← hmul]
      have hgr : Nat.gcd (Nat.gcd g l.prod * Nat.gcd g r.prod) r.prod = Nat.gcd g r.prod := by
        rw [← hmul]
      rw [hgl, hgr]
      cases parityDivTree l (Nat.gcd g l.prod) <;> cases parityDivTree r (Nat.gcd g r.prod) <;> rfl

private theorem paritySmall_sound :
    ∀ {ps : List ℕ}, (ps ++ pTree55.leaves).Nodup → (∀ p ∈ ps, p.Prime) →
      ∀ {g : ℕ} (odd : Bool), g ∣ (ps ++ pTree55.leaves).prod →
        (if paritySmall ps g odd then (-1 : ℤ) else 1) = (if odd then -1 else 1) * μ g
  | [], _, _, g, odd, hg => by
    simp only [List.nil_append] at hg
    have hgP : g ∣ pTree55.prod := by
      rwa [pTree_prod_eq_leaves_prod pTree55 pTree55_valid]
    have hpr55 : ∀ p ∈ pTree55.leaves, p.Prime := fun p hp ↦
      primes65_prime p (List.mem_append_right smallPrimes hp)
    have hnd55 : pTree55.leaves.Nodup :=
      (List.nodup_append.mp primes65_nodup).2.1
    by_cases hg1 : g = 1
    · subst hg1
      simp only [paritySmall, ArithmeticFunction.moebius_apply_one, mul_one]; rfl
    · have hg1F : Nat.beq g 1 = false := nat_beq_false hg1
      by_cases hle : g ≤ 313
      · have hleT : Nat.ble g 313 = true := Nat.ble_eq.mpr hle
        have hgPos : 0 < g := by
          by_contra h0
          have hg0 : g = 0 := by omega
          subst hg0
          have h0dvd : (0 : ℕ) ∣ pTree55.leaves.prod := hg
          rw [zero_dvd_iff] at h0dvd
          have hpos : 0 < pTree55.leaves.prod :=
            List.prod_pos fun p hp ↦ (hpr55 p hp).pos
          omega
        have hgPrime : g.Prime := by
          by_contra hnp
          have hmf : g.minFac.Prime := Nat.minFac_prime hg1
          have hsq : g.minFac ^ 2 ≤ g := Nat.minFac_sq_le_self hgPos hnp
          have hmfMem : g.minFac ∈ pTree55.leaves :=
            prime_dvd_list_prod_mem hpr55 hmf (dvd_trans (Nat.minFac_dvd g) hg)
          have hge31 : 31 ≤ g.minFac := pTree55_leaves_ge g.minFac hmfMem
          nlinarith
        simp only [paritySmall, hg1F, hleT, ArithmeticFunction.moebius_apply_prime hgPrime]
        cases odd <;> rfl
      · have hleF : Nat.ble g 313 = false := nat_ble_false hle
        have hmu := moebius_eq_of_parityDivTree pTree55_valid hnd55 hpr55 hgP
        simp only [paritySmall, hg1F, hleF, hmu]
        cases odd <;> cases parityDivTree pTree55 g <;> rfl
  | p :: ps, hnd, hpr, g, odd, hg => by
    simp only [List.cons_append, List.nodup_cons, List.prod_cons] at hnd hg
    have hp : p.Prime := hpr p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq ↦ hpr q (by simp [hq])
    have hprAll : ∀ q ∈ ps ++ pTree55.leaves, q.Prime := by
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hps q h1
      · exact primes65_prime q (List.mem_append_right smallPrimes h2)
    have hcopP : Nat.Coprime p (ps ++ pTree55.leaves).prod := by
      refine hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      exact hnd.1 (prime_dvd_list_prod_mem hprAll hp hd)
    by_cases hg1 : g = 1
    · subst hg1
      simp only [paritySmall, ArithmeticFunction.moebius_apply_one, mul_one]; rfl
    · have hg1F : Nat.beq g 1 = false := nat_beq_false hg1
      by_cases hpdvd : p ∣ g
      · have hmod0 : Nat.beq (Nat.mod g p) 0 = true :=
          Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hpdvd)
        have hgEq : g = p * (g / p) := (Nat.mul_div_cancel' hpdvd).symm
        have hdvdRest : g / p ∣ (ps ++ pTree55.leaves).prod := by
          have h1 : p * (g / p) ∣ p * (ps ++ pTree55.leaves).prod := hgEq ▸ hg
          exact (mul_dvd_mul_iff_left hp.ne_zero).mp h1
        have hcopG : Nat.Coprime p (g / p) := hcopP.coprime_dvd_right hdvdRest
        have hih := paritySmall_sound hnd.2 hps (!odd) hdvdRest
        simp only [paritySmall, hg1F, hmod0, nat_div_eq]
        rw [hih, hgEq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcopG,
            ArithmeticFunction.moebius_apply_prime hp, Nat.mul_div_cancel_left _ hp.pos]
        cases odd <;> simp
      · have hmodNe : Nat.beq (Nat.mod g p) 0 = false :=
          nat_beq_false (mt Nat.dvd_iff_mod_eq_zero.mpr hpdvd)
        have hdvdRest : g ∣ (ps ++ pTree55.leaves).prod :=
          (hp.coprime_iff_not_dvd.mpr hpdvd).symm.dvd_of_dvd_mul_left hg
        simp only [paritySmall, hg1F, hmodNe]
        exact paritySmall_sound hnd.2 hps odd hdvdRest

/-- Soundness of the encoded Möbius evaluator `muFastCode` for all $1 \le n \le 100{,}000$. -/
theorem muFastCode_sound {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 100000) :
    (match muFastCode n (Nat.gcd n primorial313) with
      | 1 => (1 : ℤ) | 2 => -1 | _ => 0) = μ n := by
  set g := Nat.gcd n primorial313
  have hn0 : Nat.beq n 0 = false := nat_beq_false (by omega)
  by_cases hnEq1 : n = 1
  · subst hnEq1
    simp [muFastCode]
  · have hn1F : Nat.beq n 1 = false := nat_beq_false hnEq1
    by_cases hg1 : g = 1
    · have hp : n.Prime := prime_of_gcd_primorial313_eq_one (by omega) hn hg1
      have hg1T : Nat.beq g 1 = true := Nat.beq_eq.mpr hg1
      simp [muFastCode, hn0, hn1F, hg1T, ArithmeticFunction.moebius_apply_prime hp]
    · have hg1F : Nat.beq g 1 = false := nat_beq_false hg1
      set q := n / g
      have hgDvdN : g ∣ n := Nat.gcd_dvd_left n primorial313
      have hmul : g * q = n := Nat.mul_div_cancel' hgDvdN
      by_cases hcop : Nat.gcd q g = 1
      · have hcopT : Nat.beq (Nat.gcd q g) 1 = true := Nat.beq_eq.mpr hcop
        have hqPos : 1 ≤ q :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hgDvdN) (Nat.gcd_pos_of_pos_left _ (by omega))
        have hqLe : q ≤ 100000 := le_trans (Nat.div_le_self n g) hn
        have hcopQP : Nat.gcd q primorial313 = 1 := by
          refine Nat.coprime_of_dvd fun p hp hpq hpP ↦ ?_
          have hpn : p ∣ n := hmul ▸ dvd_mul_of_dvd_right hpq g
          have hpg : p ∣ g := Nat.dvd_gcd hpn hpP
          have hpd : p ∣ Nat.gcd q g := Nat.dvd_gcd hpq hpg
          rw [hcop] at hpd; exact hp.not_dvd_one hpd
        have hmuQ : μ q = if Nat.ble 2 q then -1 else 1 := by
          by_cases hq2 : 2 ≤ q
          · have hqPrime : q.Prime := prime_of_gcd_primorial313_eq_one (by omega) hqLe hcopQP
            simp [Nat.ble_eq.mpr hq2, ArithmeticFunction.moebius_apply_prime hqPrime]
          · have hq1 : q = 1 := by omega
            rw [hq1]; simp
        have hsmPr : ∀ p ∈ smallPrimes, p.Prime := fun p hp ↦
          primes65_prime p (List.mem_append_left pTree55.leaves hp)
        have hgDvdProd : g ∣ (smallPrimes ++ pTree55.leaves).prod := by
          rw [← primes65, ← primorial313_eq_prod]
          exact Nat.gcd_dvd_right n primorial313
        have hps := paritySmall_sound primes65_nodup hsmPr (Nat.ble 2 q) hgDvdProd
        have hmuN : μ n = μ q * μ g := by
          rw [← hmul, mul_comm]
          exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        simp only [muFastCode, hn0, hn1F, hg1F, nat_div_eq]
        change (match (match Nat.beq (Nat.gcd q g) 1 with
          | false => 0
          | true => match paritySmall smallPrimes g (Nat.ble 2 q) with
            | true => 2 | false => 1) with | 1 => (1 : ℤ) | 2 => -1 | _ => 0) = μ n
        rw [hcopT, hmuN, hmuQ, ← hps]
        cases paritySmall smallPrimes g (Nat.ble 2 q) <;> rfl
      · have hcopF : Nat.beq (Nat.gcd q g) 1 = false := nat_beq_false hcop
        have hnotSq : ¬ Squarefree n := by
          rw [Nat.squarefree_iff_prime_squarefree]
          push Not
          set d := Nat.gcd q g
          have hd1 : d ≠ 1 := hcop
          refine ⟨d.minFac, Nat.minFac_prime hd1, ?_⟩
          have h1 : d.minFac ∣ g := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_right q g)
          have h2 : d.minFac ∣ q := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_left q g)
          rw [← hmul]
          exact mul_dvd_mul h1 h2
        simp only [muFastCode, hn0, hn1F, hg1F, nat_div_eq]
        change (match (match Nat.beq (Nat.gcd q g) 1 with
          | false => 0
          | true => match paritySmall smallPrimes g (Nat.ble 2 q) with
            | true => 2 | false => 1) with | 1 => (1 : ℤ) | 2 => -1 | _ => 0) = μ n
        rw [hcopF, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnotSq]
        rfl

/-- Correctness of the primorial Möbius evaluator `muFast` for all $1 \le n \le 100{,}000$. -/
theorem muFast_eq_moebius {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 100000) : muFast n = μ n :=
  muFastCode_sound hn1 hn

private theorem isPrimePowDiv_sound :
    ∀ {k n p : ℕ}, 2 ≤ p → isPrimePowDiv k n p = true → ∃ e, n = p ^ e
  | 0, n, _, _, h => by
    simp only [isPrimePowDiv, Nat.beq_eq] at h
    exact ⟨0, h⟩
  | k + 1, n, p, hp, h => by
    simp only [isPrimePowDiv] at h
    by_cases hn1 : n = 1
    · exact ⟨0, hn1⟩
    · have hn1F : Nat.beq n 1 = false := nat_beq_false hn1
      simp only [hn1F] at h
      by_cases hmod : n % p = 0
      · have hmodT : Nat.beq (Nat.mod n p) 0 = true := Nat.beq_eq.mpr hmod
        simp only [hmodT, nat_div_eq] at h
        obtain ⟨e, he⟩ := isPrimePowDiv_sound hp h
        refine ⟨e + 1, ?_⟩
        have hdvd : p ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
        calc n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * p ^ e := by rw [he]
          _ = p ^ (e + 1) := by ring
      · have hmodF : Nat.beq (Nat.mod n p) 0 = false := nat_beq_false hmod
        simp only [hmodF] at h
        exact absurd h Bool.false_ne_true

private theorem isPrimePowDiv_pow :
    ∀ {k e p : ℕ}, 2 ≤ p → e ≤ k → isPrimePowDiv k (p ^ e) p = true
  | 0, e, _, _, he => by
    have he0 : e = 0 := by omega
    subst he0; simp [isPrimePowDiv]
  | k + 1, 0, _, _, _ => by simp [isPrimePowDiv]
  | k + 1, e + 1, p, hp, he => by
    have hgt1 : 1 < p ^ (e + 1) := one_lt_pow₀ (by omega) (by omega)
    have hne1 : Nat.beq (p ^ (e + 1)) 1 = false := nat_beq_false (by omega)
    have hdvd : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
    have hmod0 : Nat.beq (Nat.mod (p ^ (e + 1)) p) 0 = true :=
      Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    have hdiv : Nat.div (p ^ (e + 1)) p = p ^ e := by
      rw [nat_div_eq, pow_succ, Nat.mul_div_cancel _ (by omega)]
    simp only [isPrimePowDiv, hne1, hmod0, hdiv]
    exact isPrimePowDiv_pow hp (by omega)

/-- Correctness of the primorial von Mangoldt evaluator `lamFast` for all $1 \le n \le 100{,}000$:
$\Lambda(n) = \log(\mathrm{lamFast}(n))$. -/
theorem vonMangoldt_eq_log_lamFast {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 100000) :
    Λ n = Real.log (lamFast n : ℝ) := by
  by_cases hnEq1 : n = 1
  · subst hnEq1; simp
  · have hnGt1 : Nat.ble n 1 = false := nat_ble_false (by omega)
    set g := Nat.gcd n primorial313
    by_cases hg1 : g = 1
    · have hp : n.Prime := prime_of_gcd_primorial313_eq_one (by omega) hn hg1
      have hg1T : Nat.beq g 1 = true := Nat.beq_eq.mpr hg1
      have hlam : lamFast n = n := by simp [lamFast, hnGt1, g, hg1T]
      rw [hlam]
      exact ArithmeticFunction.vonMangoldt_apply_prime hp
    · have hg1F : Nat.beq g 1 = false := nat_beq_false hg1
      by_cases hcond :
          g ≤ 313 ∧ Nat.ble 1 (primeLogData g).1 = true ∧ isPrimePowDiv 17 n g = true
      · rcases hcond with ⟨hle, hlp, hdp⟩
        have hmem : g ∈ primes65 :=
          (primeLogData_pos_iff g (Finset.mem_range.mpr (by omega))).mp hlp
        have hgPrime : g.Prime := primes65_prime g hmem
        obtain ⟨e, he⟩ := isPrimePowDiv_sound hgPrime.two_le hdp
        have heNe : e ≠ 0 := by
          intro h0; rw [h0, pow_zero] at he; omega
        have hleT : Nat.ble g 313 = true := Nat.ble_eq.mpr hle
        have hlam : lamFast n = g := by
          simp [lamFast, hnGt1, g, hg1F, hleT, hlp, hdp]
        rw [hlam, he, ArithmeticFunction.vonMangoldt_apply_pow heNe,
            ArithmeticFunction.vonMangoldt_apply_prime hgPrime]
      · have hlam1 : lamFast n = 1 := by
          dsimp only [lamFast]
          rw [hnGt1]
          change (match Nat.beq g 1 with
            | true => n
            | false =>
              match Nat.ble g 313 with
              | false => 1
              | true =>
                match Bool.and (Nat.ble 1 (primeLogData g).1) (isPrimePowDiv 17 n g) with
                | true => g
                | false => 1) = 1
          rw [hg1F]
          by_cases hle : g ≤ 313
          · have hleT : Nat.ble g 313 = true := Nat.ble_eq.mpr hle
            rw [hleT]
            have hfalse :
                Bool.and (Nat.ble 1 (primeLogData g).1) (isPrimePowDiv 17 n g) = false := by
              rw [Bool.and_eq_false_iff]
              by_cases hlp : Nat.ble 1 (primeLogData g).1 = true
              · right
                by_contra hdp
                exact hcond ⟨hle, hlp, Bool.eq_true_of_not_eq_false hdp⟩
              · left; exact Bool.eq_false_iff.mpr hlp
            rw [hfalse]
          · rw [nat_ble_false hle]
        rw [hlam1, Nat.cast_one, Real.log_one, ArithmeticFunction.vonMangoldt_eq_zero_iff]
        intro hpp
        rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨p, k, hp, _, hpk⟩
        have hpDvdP : p ∣ primorial313 := by
          by_contra hnd
          have hcop : Nat.Coprime p primorial313 := hp.coprime_iff_not_dvd.mpr hnd
          have hcopPow : Nat.Coprime (p ^ k) primorial313 := hcop.pow_left k
          rw [hpk] at hcopPow
          exact hg1 hcopPow
        have hpMem : p ∈ primes65 := by
          rw [primorial313_eq_prod] at hpDvdP
          exact prime_dvd_list_prod_mem primes65_prime hp hpDvdP
        have hpLe : p ≤ 313 := by
          have hle' : ∀ q ∈ primes65, q ≤ 313 := by decide +kernel
          exact hle' p hpMem
        have hgEqP : g = p := by
          have hgDvdPow : g ∣ p ^ k := hpk ▸ Nat.gcd_dvd_left n primorial313
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hgDvdPow
          have hj1 : j = 1 := by
            by_cases hj0 : j = 0
            · rw [hj0, pow_zero] at hj; exact absurd hj hg1
            · by_contra hne1
              have hj2 : 2 ≤ j := by omega
              have hpp2 : p * p ∣ g := by
                rw [hj, ← sq]; exact pow_dvd_pow p hj2
              have hsqG : Squarefree g :=
                squarefree_primorial313.squarefree_of_dvd (Nat.gcd_dvd_right n primorial313)
              exact (Nat.squarefree_iff_prime_squarefree.mp hsqG p hp) hpp2
          rw [hj, hj1, pow_one]
        have hkLe : k ≤ 17 := by
          by_contra hgt
          have h18 : 2 ^ 18 ≤ p ^ k :=
            le_trans (Nat.pow_le_pow_right (by omega) (by omega : 18 ≤ k))
              (Nat.pow_le_pow_left hp.two_le k)
          rw [hpk] at h18
          omega
        have hlpT : Nat.ble 1 (primeLogData g).1 = true :=
          (primeLogData_pos_iff g (Finset.mem_range.mpr (by omega))).mpr (hgEqP ▸ hpMem)
        have hdpT : isPrimePowDiv 17 n g = true := by
          rw [← hpk, hgEqP]; exact isPrimePowDiv_pow hp.two_le hkLe
        exact hcond ⟨hgEqP ▸ hpLe, hlpT, hdpT⟩

/-! ### 2. Incremental $\mathrm{artanh}$ Fixed-Point Logarithm and Tight $\gamma$ Bounds -/

/-- Partial-sum accumulator for the odd $\mathrm{artanh}$ series at scale $2 \cdot 10^{12}$. -/
@[expose] def artanhLogSum : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | k + 1, j, d2, dp, acc =>
    artanhLogSum k (Nat.add j 2) d2 (Nat.mul dp d2)
      (Nat.add acc (Nat.div 2000000000000 (Nat.mul j dp)))

/-- Incremental fixed-point lower approximation to $10^{12} \log((n + 1) / n)$ for $n \ge 1$. -/
@[expose] def artanhLogStep (n : ℕ) : ℕ :=
  let d := Nat.add (Nat.mul 2 n) 1
  match Nat.ble 1000 n with
  | true => Nat.div 2000000000000 d
  | false =>
    match Nat.ble 50 n with
    | true =>
      Nat.add (Nat.div 2000000000000 d)
        (Nat.div 2000000000000 (Nat.mul 3 (Nat.mul d (Nat.mul d d))))
    | false => artanhLogSum 12 1 (Nat.mul d d) d 0

/-- Certified upper bound on $10^{12} \log((n + 1) / n) - \mathrm{artanhLogStep}(n)$ for
$n \ge 1$. -/
@[expose] def artanhLogErr (n : ℕ) : ℕ :=
  match Nat.ble 5000 n with
  | true => 2
  | false =>
    match Nat.ble 2000 n with
    | true => 12
    | false =>
      match Nat.ble 1000 n with
      | true => 85
      | false =>
        match Nat.ble 110 n with
        | true => 3
        | false =>
          match Nat.ble 50 n with
          | true => 42
          | false => 13

private theorem artanh_taylor_bounds (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑ j ∈ Finset.range K, (2 : ℝ) * t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) -
      (∑ j ∈ Finset.range K, (2 : ℝ) * t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
      (2 : ℝ) * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
  let g : ℝ → ℝ := fun x ↦
    Real.log ((1 + x) / (1 - x)) -
      ∑ j ∈ Finset.range K, (2 : ℝ) * x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hg0 : g 0 = 0 := by
    simp only [g, add_zero, sub_zero, div_one, Real.log_one, zero_sub]
    have hsum : ∑ j ∈ Finset.range K, (2 : ℝ) * (0 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [zero_pow (by omega), mul_zero, zero_div]
    rw [hsum, neg_zero]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g ((2 : ℝ) * x ^ (2 * K) / (1 - x ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1px : 0 < 1 + x := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log ((1 + y) / (1 - y)))
        ((2 : ℝ) / (1 - x ^ 2)) x := by
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id x).const_add 1).log h1px.ne'
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := by
        have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        simpa [div_eq_mul_inv] using hsub.log h1mx.ne'
      have hdiff := hd1.sub hd2
      have heq : (fun y : ℝ ↦ Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x]
          (fun y : ℝ ↦ Real.log (1 + y) - Real.log (1 - y)) := by
        filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < x) hx1] with y hy
        exact Real.log_div (by linarith [hy.1]) (by linarith [hy.2])
      have hval : 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) := by
        field_simp [h1px.ne', h1mx.ne', h1mx2]; ring
      rw [hval] at hdiff
      exact hdiff.congr_of_eventuallyEq heq
    have hsum : HasDerivAt
        (fun y : ℝ ↦ ∑ j ∈ Finset.range K, (2 : ℝ) * y ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (∑ j ∈ Finset.range K, (2 : ℝ) * x ^ (2 * j)) x := by
      have hterm : ∀ j ∈ Finset.range K,
          HasDerivAt (fun y : ℝ ↦ (2 : ℝ) * y ^ (2 * j + 1) / (2 * j + 1 : ℝ))
            ((2 : ℝ) * x ^ (2 * j)) x := by
        intro j _
        have hp := ((hasDerivAt_pow (2 * j + 1) x).const_mul (2 : ℝ)).div_const (2 * j + 1 : ℝ)
        have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        convert hp using 1
        push_cast; field_simp [hne]
      exact HasDerivAt.fun_sum hterm
    have hsub := hlog.sub hsum
    have hgeo : (2 : ℝ) / (1 - x ^ 2) - ∑ j ∈ Finset.range K, (2 : ℝ) * x ^ (2 * j) =
        (2 : ℝ) * x ^ (2 * K) / (1 - x ^ 2) := by
      have hgeom : (∑ j ∈ Finset.range K, (x ^ 2) ^ j) * (1 - x ^ 2) = 1 - (x ^ 2) ^ K := by
        have h1 := geom_sum_mul (x ^ 2) K
        linarith
      have hrew : ∑ j ∈ Finset.range K, (2 : ℝ) * x ^ (2 * j) =
          2 * ∑ j ∈ Finset.range K, (x ^ 2) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_mul]
      rw [hrew, div_sub' h1mx2]
      have hpow : (x ^ 2) ^ K = x ^ (2 * K) := (pow_mul x 2 K).symm
      rw [← hpow]
      congr 1
      linarith
    rw [hgeo] at hsub
    exact hsub
  constructor
  · have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
      · intro x hx
        exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hx0 : 0 ≤ x := hx'.1
        rw [(hderiv x hx').deriv]
        have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2, ht1]
        positivity
    have := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    rw [hg0] at this
    linarith
  · let h : ℝ → ℝ := fun x ↦
      (2 : ℝ) * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) - g x
    have hh0 : h 0 = 0 := by
      simp only [h, hg0, sub_zero]
      rw [zero_pow (by omega), mul_zero, zero_div]
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hderivH : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt h ((2 : ℝ) * x ^ (2 * K) / (1 - t ^ 2) -
          (2 : ℝ) * x ^ (2 * K) / (1 - x ^ 2)) x := by
      intro x hx
      have hp := ((hasDerivAt_pow (2 * K + 1) x).const_mul (2 : ℝ)).div_const
        ((2 * K + 1 : ℝ) * (1 - t ^ 2))
      have hne : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
      have hp' : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) * y ^ (2 * K + 1) /
          ((2 * K + 1 : ℝ) * (1 - t ^ 2))) ((2 : ℝ) * x ^ (2 * K) / (1 - t ^ 2)) x := by
        convert hp using 1
        push_cast; field_simp [hne, h1mt2.ne']
      exact hp'.sub (hderiv x hx)
    have hmonoH : MonotoneOn h (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun x hx ↦ (hderivH x hx).continuousAt.continuousWithinAt
      · intro x hx
        exact (hderivH x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hx0 : 0 ≤ x := hx'.1
        rw [(hderivH x hx').deriv]
        have hle : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        have hnum : 0 ≤ (2 : ℝ) * x ^ (2 * K) := by positivity
        have hdiv := div_le_div_of_nonneg_left hnum h1mt2 hle
        linarith
    have := hmonoH (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    rw [hh0] at this
    dsimp only [h, g] at this
    linarith

/-- Real-valued floor-division enclosure for `Nat.div`. -/
theorem nat_div_bounds_real (a b : ℕ) (hb : 0 < b) :
    ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
    (a : ℝ) / (b : ℝ) ≤ ((Nat.div a b : ℕ) : ℝ) + 1 := by
  rw [nat_div_eq]
  have h1 : b * (a / b) ≤ a := Nat.mul_div_le a b
  have h2 : a < b * (a / b + 1) := by
    have := Nat.div_add_mod a b
    have hlt := Nat.mod_lt a hb
    nlinarith
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · rw [le_div_iff₀ hbR]
    have h1' : ((b * (a / b) : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h1
    push_cast at h1'; linarith
  · rw [div_le_iff₀ hbR]
    have h2' : (a : ℝ) < ((b * (a / b + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr h2
    push_cast at h2'; linarith

private theorem artanhLogSum_eq_sum (d : ℕ) :
    ∀ (k j acc : ℕ),
      artanhLogSum k (2 * j + 1) (d * d) (d ^ (2 * j + 1)) acc =
        acc + ∑ i ∈ Finset.range k,
          2000000000000 / ((2 * (j + i) + 1) * d ^ (2 * (j + i) + 1))
  | 0, _, acc => by simp [artanhLogSum]
  | k + 1, j, acc => by
    simp only [artanhLogSum, nat_add_eq, nat_mul_eq, nat_div_eq]
    have hpow : d ^ (2 * j + 1) * (d * d) = d ^ (2 * (j + 1) + 1) := by ring
    have hj : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by omega
    rw [hj, hpow, artanhLogSum_eq_sum d k (j + 1) _, Finset.sum_range_succ']
    simp only [add_zero, add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : j + (1 + i) = j + (i + 1) := by omega
    rw [this]

private theorem artanh_tail_eq (K : ℕ) (hK : 1 ≤ K) {d : ℝ} (hd : 3 ≤ d) :
    (primorialScale : ℝ) *
        ((2 : ℝ) * (1 / d) ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - (1 / d) ^ 2))) =
      (2000000000000 : ℝ) / ((2 * (K : ℝ) + 1) * d ^ (2 * K - 1) * (d ^ 2 - 1)) := by
  have hdPos : 0 < d := by linarith
  have hdNe : d ≠ 0 := hdPos.ne'
  have hd2 : d ^ 2 - 1 ≠ 0 := by nlinarith
  have hK1 : 2 * (K : ℝ) + 1 ≠ 0 := by positivity
  have hS : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]
  have hsub : 1 - (1 / d) ^ 2 = (d ^ 2 - 1) / d ^ 2 := by
    field_simp [hdNe]
  have hpow : d ^ (2 * K + 1) = d ^ (2 * K - 1) * d ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hdp : d ^ (2 * K - 1) ≠ 0 := pow_ne_zero _ hdNe
  rw [hS, hsub, one_div, inv_pow, hpow]
  field_simp [hdNe, hd2, hK1, hdp]
  ring

/-- Certified lower and upper bounds on $10^{12} \log((n + 1) / n)$ for every $n \ge 1$. -/
theorem artanhLogStep_bounds {n : ℕ} (hn : 1 ≤ n) :
    (artanhLogStep n : ℝ) ≤ (primorialScale : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    (primorialScale : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      (artanhLogStep n : ℝ) + (artanhLogErr n : ℝ) := by
  set d : ℕ := 2 * n + 1
  have hdPos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdPos
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
  set t : ℝ := 1 / (d : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one hdR]; linarith
  have hlogEq : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = Real.log ((1 + t) / (1 - t)) := by
    congr 1
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdNe : (d : ℝ) ≠ 0 := hdR.ne'
    have hsub : 1 - t = (2 * (n : ℝ)) / (d : ℝ) := by
      dsimp only [t, d]; push_cast; field_simp [hdNe]; ring
    have hadd : 1 + t = (2 * ((n : ℝ) + 1)) / (d : ℝ) := by
      dsimp only [t, d]; push_cast; field_simp [hdNe]; ring
    rw [hadd, hsub, Nat.cast_add, Nat.cast_one]
    field_simp [hnR, hdNe]
  rw [hlogEq]
  have hSval : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]
  have hSpos : (0 : ℝ) ≤ (primorialScale : ℝ) := by positivity
  have hsum_div : ∀ K : ℕ, 1 ≤ K →
      let sN : ℝ := ∑ j ∈ Finset.range K,
        ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ)
      sN ≤ (primorialScale : ℝ) * Real.log ((1 + t) / (1 - t)) ∧
      (primorialScale : ℝ) * Real.log ((1 + t) / (1 - t)) ≤
        sN + (K : ℝ) +
        (2000000000000 : ℝ) / ((2 * (K : ℝ) + 1) * (d : ℝ) ^ (2 * K - 1) * ((d : ℝ) ^ 2 - 1)) := by
    intro K hK
    have hT := artanh_taylor_bounds K ht0 ht1
    have hterm : ∀ j ∈ Finset.range K,
        ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ) ≤
          (primorialScale : ℝ) * ((2 : ℝ) * t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ∧
        (primorialScale : ℝ) * ((2 : ℝ) * t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
          ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ) + 1 := by
      intro j _
      have hbPos : 0 < (2 * j + 1) * d ^ (2 * j + 1) := Nat.mul_pos (by omega) (pow_pos hdPos _)
      have hdiv := nat_div_bounds_real 2000000000000 ((2 * j + 1) * d ^ (2 * j + 1)) hbPos
      have hEq : ((2000000000000 : ℕ) : ℝ) / (((2 * j + 1) * d ^ (2 * j + 1) : ℕ) : ℝ) =
          (primorialScale : ℝ) * ((2 : ℝ) * t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
        rw [hSval]; simp only [t, one_div, inv_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_one]
        have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (d : ℝ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hdR.ne'
        field_simp [h1, h2]; ring
      simpa only [nat_div_eq, hEq] using hdiv
    have hSD1 : (∑ j ∈ Finset.range K,
        ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ)) ≤
        (primorialScale : ℝ) *
          ∑ j ∈ Finset.range K, (2 : ℝ) * t ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ (hterm j hj).1
    have hSD2 : (primorialScale : ℝ) * ∑ j ∈ Finset.range K,
        (2 : ℝ) * t ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
        (∑ j ∈ Finset.range K,
          ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ)) + (K : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range K,
              (primorialScale : ℝ) * ((2 : ℝ) * t ^ (2 * j + 1) / (2 * j + 1 : ℝ))
          ≤ ∑ j ∈ Finset.range K,
              (((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ) + 1) :=
            Finset.sum_le_sum fun j hj ↦ (hterm j hj).2
        _ = (∑ j ∈ Finset.range K,
              ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ)) + (K : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have htail := artanh_tail_eq K hK hd3
    have hmul := mul_le_mul_of_nonneg_left hT.2 hSpos
    rw [mul_sub] at hmul
    rw [htail] at hmul
    exact ⟨le_trans hSD1 (mul_le_mul_of_nonneg_left hT.1 hSpos), by linarith⟩
  by_cases h1000 : 1000 ≤ n
  · have hB := hsum_div 1 (by omega)
    have hls : (artanhLogStep n : ℝ) =
        ∑ j ∈ Finset.range 1,
          ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ) := by
      simp [artanhLogStep, d, Nat.ble_eq.mpr h1000, nat_div_eq]
    rw [hls]
    refine ⟨hB.1, le_trans hB.2 ?_⟩
    have h1 : (2 * ((1 : ℕ) : ℝ) + 1) * (d : ℝ) ^ (2 * 1 - 1) * ((d : ℝ) ^ 2 - 1) =
        3 * (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by norm_num
    rw [h1, Nat.cast_one, add_assoc]
    rw [add_le_add_iff_left]
    by_cases h5000 : 5000 ≤ n
    · simp only [artanhLogErr, Nat.ble_eq.mpr h5000, Nat.cast_ofNat]
      have hdGe : (10001 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 10001 ≤ d)
      have hden : (0 : ℝ) < 3 * (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by nlinarith
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_le_add_iff_left, div_le_iff₀ hden]; nlinarith
    · by_cases h2000 : 2000 ≤ n
      · simp only [artanhLogErr, nat_ble_false h5000, Nat.ble_eq.mpr h2000, Nat.cast_ofNat]
        have hdGe : (4001 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4001 ≤ d)
        have hden : (0 : ℝ) < 3 * (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by nlinarith
        rw [show (12 : ℝ) = 1 + 11 by norm_num, add_le_add_iff_left, div_le_iff₀ hden]; nlinarith
      · simp only [artanhLogErr, nat_ble_false h5000, nat_ble_false h2000,
          Nat.ble_eq.mpr h1000, Nat.cast_ofNat]
        have hdGe : (2001 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2001 ≤ d)
        have hden : (0 : ℝ) < 3 * (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by nlinarith
        rw [show (85 : ℝ) = 1 + 84 by norm_num, add_le_add_iff_left, div_le_iff₀ hden]; nlinarith
  · by_cases h50 : 50 ≤ n
    · have hB := hsum_div 2 (by omega)
      have hls : (artanhLogStep n : ℝ) =
          ∑ j ∈ Finset.range 2,
            ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ) := by
        simp only [artanhLogStep, nat_ble_false h1000, Nat.ble_eq.mpr h50,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          nat_add_eq, nat_mul_eq, nat_div_eq, d]
        have hd3' : 3 * ((2 * n + 1) * ((2 * n + 1) * (2 * n + 1))) = 3 * (2 * n + 1) ^ 3 := by
          ring
        rw [hd3']; push_cast; norm_num
      rw [hls]
      refine ⟨hB.1, le_trans hB.2 ?_⟩
      have h2 : (2 * ((2 : ℕ) : ℝ) + 1) * (d : ℝ) ^ (2 * 2 - 1) * ((d : ℝ) ^ 2 - 1) =
          5 * (d : ℝ) ^ 3 * ((d : ℝ) ^ 2 - 1) := by norm_num
      rw [h2, show ((2 : ℕ) : ℝ) = 2 by norm_num, add_assoc]
      rw [add_le_add_iff_left]
      by_cases h110 : 110 ≤ n
      · simp only [artanhLogErr, nat_ble_false (by omega : ¬5000 ≤ n),
          nat_ble_false (by omega : ¬2000 ≤ n), nat_ble_false h1000,
          Nat.ble_eq.mpr h110, Nat.cast_ofNat]
        have hdGe : (221 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 221 ≤ d)
        have hc3 : (221 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hdGe 3
        have hc2 : (221 : ℝ) ^ 2 - 1 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
        have hden : (0 : ℝ) < 5 * (d : ℝ) ^ 3 * ((d : ℝ) ^ 2 - 1) := by nlinarith
        rw [show (3 : ℝ) = 2 + 1 by norm_num, add_le_add_iff_left, div_le_iff₀ hden]; nlinarith
      · simp only [artanhLogErr, nat_ble_false (by omega : ¬5000 ≤ n),
          nat_ble_false (by omega : ¬2000 ≤ n), nat_ble_false h1000,
          nat_ble_false h110, Nat.ble_eq.mpr h50, Nat.cast_ofNat]
        have hdGe : (101 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 101 ≤ d)
        have hc3 : (101 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hdGe 3
        have hc2 : (101 : ℝ) ^ 2 - 1 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
        have hden : (0 : ℝ) < 5 * (d : ℝ) ^ 3 * ((d : ℝ) ^ 2 - 1) := by nlinarith
        rw [show (42 : ℝ) = 2 + 40 by norm_num, add_le_add_iff_left, div_le_iff₀ hden]; nlinarith
    · have hB := hsum_div 12 (by omega)
      have hls : (artanhLogStep n : ℝ) =
          ∑ j ∈ Finset.range 12,
            ((2000000000000 / ((2 * j + 1) * d ^ (2 * j + 1)) : ℕ) : ℝ) := by
        simp only [artanhLogStep, nat_ble_false h1000, nat_ble_false h50, nat_add_eq, nat_mul_eq]
        have haux := artanhLogSum_eq_sum d 12 0 0
        simp only [mul_zero, zero_add, pow_one, d] at haux
        rw [haux, Nat.cast_sum]
      rw [hls]
      refine ⟨hB.1, le_trans hB.2 ?_⟩
      have h12 : (2 * ((12 : ℕ) : ℝ) + 1) * (d : ℝ) ^ (2 * 12 - 1) * ((d : ℝ) ^ 2 - 1) =
          25 * (d : ℝ) ^ 23 * ((d : ℝ) ^ 2 - 1) := by norm_num
      rw [h12, show ((12 : ℕ) : ℝ) = 12 by norm_num, add_assoc]
      rw [add_le_add_iff_left]
      simp only [artanhLogErr, nat_ble_false (by omega : ¬5000 ≤ n),
        nat_ble_false (by omega : ¬2000 ≤ n), nat_ble_false h1000,
        nat_ble_false (by omega : ¬110 ≤ n), nat_ble_false h50, Nat.cast_ofNat]
      have h23 : (3 : ℝ) ^ 23 ≤ (d : ℝ) ^ 23 := pow_le_pow_left₀ (by positivity) hd3 23
      have h2 : (8 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      have hden : (0 : ℝ) < 25 * (d : ℝ) ^ 23 * ((d : ℝ) ^ 2 - 1) :=
        mul_pos (mul_pos (by norm_num) (pow_pos hdR 23)) (by linarith)
      rw [show (13 : ℝ) = 12 + 1 by norm_num, add_le_add_iff_left, div_le_iff₀ hden, one_mul]
      calc (2000000000000 : ℝ) ≤ 25 * (3 : ℝ) ^ 23 * 8 := by norm_num
        _ ≤ 25 * (d : ℝ) ^ 23 * ((d : ℝ) ^ 2 - 1) := by gcongr

private def logIncLoop : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, L, E => (L, E)
  | k + 1, n, L, E => logIncLoop k (n + 1) (L + artanhLogStep n) (E + artanhLogErr n)

private theorem logIncLoop_sound :
    ∀ (k n L E : ℕ), 1 ≤ n →
      (L : ℝ) ≤ (primorialScale : ℝ) * Real.log (n : ℝ) →
      (primorialScale : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) + (E : ℝ) →
      let r := logIncLoop k n L E
      (r.1 : ℝ) ≤ (primorialScale : ℝ) * Real.log ((n + k : ℕ) : ℝ) ∧
      (primorialScale : ℝ) * Real.log ((n + k : ℕ) : ℝ) ≤ (r.1 : ℝ) + (r.2 : ℝ)
  | 0, n, L, E, _, hlo, hhi => by simpa [logIncLoop] using ⟨hlo, hhi⟩
  | k + 1, n, L, E, hn, hlo, hhi => by
    have hstep := artanhLogStep_bounds hn
    have hlogAdd : Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log (n : ℝ) + Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      ring
    have hlo' : ((L + artanhLogStep n : ℕ) : ℝ) ≤
        (primorialScale : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [hlogAdd, mul_add, Nat.cast_add L]; linarith [hstep.1]
    have hhi' : (primorialScale : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
        ((L + artanhLogStep n : ℕ) : ℝ) + ((E + artanhLogErr n : ℕ) : ℝ) := by
      rw [hlogAdd, mul_add, Nat.cast_add L, Nat.cast_add E]; linarith [hstep.2]
    have hih := logIncLoop_sound k (n + 1) (L + artanhLogStep n) (E + artanhLogErr n)
      (by omega) hlo' hhi'
    have hnk : n + 1 + k = n + (k + 1) := by omega
    simpa only [logIncLoop, hnk] using hih

private def checkPrimeLogTable : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, n, L, E =>
    let ok :=
      match Nat.ble 1 (primeLogData n).1 with
      | false => true
      | true => Nat.beq (primeLogData n).1 L && Nat.beq (primeLogData n).2 E
    match ok with
    | false => false
    | true => checkPrimeLogTable k (n + 1) (L + artanhLogStep n) (E + artanhLogErr n)

private theorem checkPrimeLogTable_ok : checkPrimeLogTable 313 1 0 0 = true := by decide +kernel

private theorem checkPrimeLogTable_sound :
    ∀ (k n L E : ℕ), 1 ≤ n →
      (L : ℝ) ≤ (primorialScale : ℝ) * Real.log (n : ℝ) →
      (primorialScale : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) + (E : ℝ) →
      checkPrimeLogTable k n L E = true →
      ∀ (m : ℕ), n ≤ m → m < n + k → Nat.ble 1 (primeLogData m).1 = true →
        ((primeLogData m).1 : ℝ) ≤ (primorialScale : ℝ) * Real.log (m : ℝ) ∧
        (primorialScale : ℝ) * Real.log (m : ℝ) ≤
          ((primeLogData m).1 : ℝ) + ((primeLogData m).2 : ℝ)
  | 0, _, _, _, _, _, _, _, _, h1, h2, _ => by omega
  | k + 1, n, L, E, hn, hlo, hhi, hchk, m, hm1, hm2, hpos => by
    simp only [checkPrimeLogTable] at hchk
    by_cases hmn : m = n
    · subst hmn
      simp only [hpos] at hchk
      cases hEq : (Nat.beq (primeLogData m).1 L && Nat.beq (primeLogData m).2 E) with
      | false => simp [hEq] at hchk
      | true =>
        simp only [Bool.and_eq_true, Nat.beq_eq] at hEq
        rw [hEq.1, hEq.2]
        exact ⟨hlo, hhi⟩
    · have hrec :
          checkPrimeLogTable k (n + 1) (L + artanhLogStep n) (E + artanhLogErr n) = true := by
        cases hok : (match Nat.ble 1 (primeLogData n).1 with
          | false => true
          | true => Nat.beq (primeLogData n).1 L && Nat.beq (primeLogData n).2 E) with
        | false => simp [hok] at hchk
        | true => simpa [hok] using hchk
      have hstep := artanhLogStep_bounds hn
      have hlogAdd : Real.log ((n + 1 : ℕ) : ℝ) =
          Real.log (n : ℝ) + Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Real.log_div (by positivity) (by positivity)]; ring
      have hlo' : ((L + artanhLogStep n : ℕ) : ℝ) ≤
          (primorialScale : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
        rw [hlogAdd, mul_add, Nat.cast_add L]; linarith [hstep.1]
      have hhi' : (primorialScale : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
          ((L + artanhLogStep n : ℕ) : ℝ) + ((E + artanhLogErr n : ℕ) : ℝ) := by
        rw [hlogAdd, mul_add, Nat.cast_add L, Nat.cast_add E]; linarith [hstep.2]
      exact checkPrimeLogTable_sound k (n + 1) (L + artanhLogStep n) (E + artanhLogErr n)
        (by omega) hlo' hhi' hrec m (by omega) (by omega) hpos

/-- Certified enclosure of $10^{12} \log p$ by `primeLogData p` for every prime $p \le 313$. -/
theorem primeLogData_bounds {p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 313)
    (hpos : Nat.ble 1 (primeLogData p).1 = true) :
    ((primeLogData p).1 : ℝ) ≤ (primorialScale : ℝ) * Real.log (p : ℝ) ∧
    (primorialScale : ℝ) * Real.log (p : ℝ) ≤ ((primeLogData p).1 : ℝ) + ((primeLogData p).2 : ℝ) :=
  checkPrimeLogTable_sound 313 1 0 0 (by omega) (by simp) (by simp)
    checkPrimeLogTable_ok p hp1 (by omega) hpos

private def harmonicFixLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, n, acc => harmonicFixLoop k (n + 1) (acc + primorialScale / n)

private theorem harmonicFixLoop_bounds :
    ∀ (k n acc : ℕ), 1 ≤ n →
      (acc : ℝ) ≤ (primorialScale : ℝ) * ∑ j ∈ Finset.Ico 1 n, (1 : ℝ) / (j : ℝ) →
      (primorialScale : ℝ) * ∑ j ∈ Finset.Ico 1 n, (1 : ℝ) / (j : ℝ) ≤
        (acc : ℝ) + ((n - 1 : ℕ) : ℝ) →
      let r := harmonicFixLoop k n acc
      (r : ℝ) ≤ (primorialScale : ℝ) * ∑ j ∈ Finset.Ico 1 (n + k), (1 : ℝ) / (j : ℝ) ∧
      (primorialScale : ℝ) * ∑ j ∈ Finset.Ico 1 (n + k), (1 : ℝ) / (j : ℝ) ≤
        (r : ℝ) + ((n + k - 1 : ℕ) : ℝ)
  | 0, _, _, _, hlo, hhi => ⟨hlo, hhi⟩
  | k + 1, n, acc, hn, hlo, hhi => by
    have hdiv := nat_div_bounds_real primorialScale n (by omega)
    rw [nat_div_eq] at hdiv
    have hsum : ∑ j ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (j : ℝ) =
        (∑ j ∈ Finset.Ico 1 n, (1 : ℝ) / (j : ℝ)) + 1 / (n : ℝ) :=
      Finset.sum_Ico_succ_top hn _
    have hlo' : ((acc + primorialScale / n : ℕ) : ℝ) ≤
        (primorialScale : ℝ) * ∑ j ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (j : ℝ) := by
      rw [hsum, mul_add, mul_one_div, Nat.cast_add]; linarith [hdiv.1]
    have hhi' : (primorialScale : ℝ) * ∑ j ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (j : ℝ) ≤
        ((acc + primorialScale / n : ℕ) : ℝ) + ((n + 1 - 1 : ℕ) : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = ((n + 1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 + 1 = n + 1 - 1)
      rw [hsum, mul_add, mul_one_div, Nat.cast_add]
      linarith [hdiv.2, hcast]
    have hih := harmonicFixLoop_bounds k (n + 1) (acc + primorialScale / n) (by omega) hlo' hhi'
    have hnk : n + 1 + k = n + (k + 1) := by omega
    simpa only [harmonicFixLoop, hnk] using hih

private theorem harmonic_eq_sum_Ico :
    ∀ m : ℕ, ((harmonic m : ℚ) : ℝ) = ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (j : ℝ)
  | 0 => by simp
  | m + 1 => by
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, harmonic_eq_sum_Ico m,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), one_div]

private lemma harmonicFixLoop_chunk1 : harmonicFixLoop 250 1 0 = 6100675249333 := by decide +kernel
private lemma harmonicFixLoop_chunk2 :
    harmonicFixLoop 250 251 6100675249333 = 6792823429787 := by decide +kernel
private lemma harmonicFixLoop_chunk3 :
    harmonicFixLoop 250 501 6792823429787 = 7197955389633 := by decide +kernel
private lemma harmonicFixLoop_chunk4 :
    harmonicFixLoop 250 751 7197955389633 = 7485470860122 := by decide +kernel
private lemma logIncLoop_chunk1 : logIncLoop 250 1 0 0 = (5525452938333, 3580) := by decide +kernel
private lemma logIncLoop_chunk2 :
    logIncLoop 250 251 5525452938333 3580 = (6216606100031, 4330) := by decide +kernel
private lemma logIncLoop_chunk3 :
    logIncLoop 250 501 6216606100031 4330 = (6621405650460, 5080) := by decide +kernel
private lemma logIncLoop_chunk4 :
    logIncLoop 249 751 6621405650460 5080 = (6907755277427, 5827) := by decide +kernel

/-- Tight kernel-verified enclosure $0.577215 \le \gamma \le 0.577216$ of the Euler–Mascheroni
constant via monotonic second-order Euler–Maclaurin bracketing at $N = 1000$. -/
theorem eulerMascheroniConstant_tight_bounds :
    (577215 / 1000000 : ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ (577216 / 1000000 : ℝ) := by
  let b : ℕ → ℝ := fun n ↦
    ((harmonic (n + 1) : ℚ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) - 1 / (2 * ((n + 1 : ℕ) : ℝ))
  let d : ℕ → ℝ := fun n ↦ b n + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)
  have hlog_step : ∀ m : ℕ, 1 ≤ m →
      (2 : ℝ) / (2 * (m : ℝ) + 1) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ∧
      Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        1 / (2 * (m : ℝ)) + 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
    intro m hm
    set t : ℝ := 1 / (2 * (m : ℝ) + 1)
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by rw [div_lt_one hden]; linarith
    have hEq : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) = Real.log ((1 + t) / (1 - t)) := by
      congr 1; dsimp only [t]; push_cast; field_simp [hmR.ne', hden.ne']; ring
    rw [hEq]
    constructor
    · have h1 := (artanh_taylor_bounds 1 ht0 ht1).1
      simp only [Finset.sum_range_one, pow_one, mul_zero, zero_add, Nat.cast_zero, div_one, t,
        mul_one_div] at h1
      exact h1
    · have h0 := (artanh_taylor_bounds 0 ht0 ht1).2
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, zero_add, Nat.cast_zero,
        pow_one, one_mul] at h0
      have h1 : 2 * t / (1 - t ^ 2) = 1 / (2 * (m : ℝ)) + 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
        dsimp only [t]; push_cast
        have h1m : (m : ℝ) + 1 ≠ 0 := by linarith
        have hsub : 1 - (1 / (2 * (m : ℝ) + 1)) ^ 2 =
            4 * (m : ℝ) * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 := by
          field_simp [hden.ne']; ring
        rw [hsub]
        field_simp [hmR.ne', h1m, hden.ne']
        ring
      linarith
  have hb_mono : Monotone b := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hstep := (hlog_step (n + 1) (by omega)).2
    have hharm : ((harmonic (n + 2) : ℚ) : ℝ) =
        ((harmonic (n + 1) : ℚ) : ℝ) + 1 / ((n + 2 : ℕ) : ℝ) := by
      rw [harmonic_succ]; push_cast; ring
    have hlog : Real.log ((n + 2 : ℕ) : ℝ) =
        Real.log ((n + 1 : ℕ) : ℝ) + Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [Real.log_div (by positivity) (by positivity)]; ring
    have hn2 : (n + 1 + 1 : ℕ) = n + 2 := rfl
    have hhalf2 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 / (2 * ((n + 2 : ℕ) : ℝ)) =
        1 / (2 * ((n + 2 : ℕ) : ℝ)) := by ring
    rw [hn2] at hstep
    dsimp only [b]
    rw [hn2, hharm, hlog]
    linarith
  have hd_anti : Antitone d := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hstep := (hlog_step (n + 1) (by omega)).1
    have hharm : ((harmonic (n + 2) : ℚ) : ℝ) =
        ((harmonic (n + 1) : ℚ) : ℝ) + 1 / ((n + 2 : ℕ) : ℝ) := by
      rw [harmonic_succ]; push_cast; ring
    have hlog : Real.log ((n + 2 : ℕ) : ℝ) =
        Real.log ((n + 1 : ℕ) : ℝ) + Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [Real.log_div (by positivity) (by positivity)]; ring
    have hn2 : (n + 1 + 1 : ℕ) = n + 2 := rfl
    have hhalf2 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 / (2 * ((n + 2 : ℕ) : ℝ)) =
        1 / (2 * ((n + 2 : ℕ) : ℝ)) := by ring
    rw [hn2] at hstep
    have halg : 1 / (2 * ((n + 1 : ℕ) : ℝ)) + 1 / (2 * ((n + 2 : ℕ) : ℝ)) -
        2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ≤
        1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) - 1 / (4 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
      set x : ℝ := ((n + 1 : ℕ) : ℝ)
      have hx : (1 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (by omega : 1 ≤ n + 1)
      rw [show ((n + 2 : ℕ) : ℝ) = x + 1 by dsimp only [x]; push_cast; ring, sub_le_iff_le_add]
      have hdiff : 1 / (4 * x ^ 2) - 1 / (4 * (x + 1) ^ 2) -
          (1 / (2 * x) + 1 / (2 * (x + 1)) - 2 / (2 * x + 1)) =
          (2 * x ^ 2 + 2 * x + 1) / (4 * x ^ 2 * (x + 1) ^ 2 * (2 * x + 1)) := by
        field_simp [(show (0 : ℝ) < x by linarith).ne', (show (0 : ℝ) < x + 1 by linarith).ne',
          (show (0 : ℝ) < 2 * x + 1 by linarith).ne']; ring
      have hpos : 0 ≤ (2 * x ^ 2 + 2 * x + 1) / (4 * x ^ 2 * (x + 1) ^ 2 * (2 * x + 1)) := by
        positivity
      linarith
    dsimp only [d, b]; rw [hn2, hharm, hlog]; linarith
  have htend_b : Tendsto b atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.eulerMascheroniSeq (n + 1)) atTop
        (𝓝 Real.eulerMascheroniConstant) :=
      Real.tendsto_eulerMascheroniSeq.comp (tendsto_add_atTop_nat 1)
    have hlogdiff : Tendsto (fun n : ℕ ↦ Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ Real.log_nonneg (by
        rw [one_le_div (by positivity)]; exact_mod_cast (by omega : n + 1 ≤ n + 2)))
        (fun n ↦ le_trans (hlog_step (n + 1) (by omega)).2 (by
          have hn2 : (n + 1 + 1 : ℕ) = n + 2 := rfl
          rw [hn2]
          have h2' : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n + 1 ≤ n + 2)
          have hle := one_div_le_one_div_of_le (by positivity : 0 < 2 * ((n + 1 : ℕ) : ℝ))
            (by linarith : 2 * ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ))
          have hhalf : (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) =
              1 / ((n : ℝ) + 1) := by
            push_cast
            field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
            ring
          linarith))
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    have heq : b = fun n : ℕ ↦ Real.eulerMascheroniSeq (n + 1) +
        Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) - 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
      ext n; simp only [b, Real.eulerMascheroniSeq]
      rw [Real.log_div (by positivity) (by positivity)]; push_cast; ring
    rw [heq]; simpa using (h1.add hlogdiff).sub hinv
  have htend_d : Tendsto d atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      simpa [Nat.cast_add, Nat.cast_one] using one_div_le_one_div_of_le (by positivity) h2
    simpa [d] using htend_b.add hinv2
  have hb_le : b 999 ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto htend_b (eventually_atTop.mpr ⟨999, fun m hm ↦ hb_mono hm⟩)
  have hd_ge : Real.eulerMascheroniConstant ≤ d 999 :=
    le_of_tendsto htend_d (eventually_atTop.mpr ⟨999, fun m hm ↦ hd_anti hm⟩)
  have hH1 := harmonicFixLoop_chunk1 ▸ harmonicFixLoop_bounds 250 1 0 (by omega) (by simp) (by simp)
  have hH2 := harmonicFixLoop_chunk2 ▸
    harmonicFixLoop_bounds 250 251 6100675249333 (by omega) hH1.1 hH1.2
  have hH3 := harmonicFixLoop_chunk3 ▸
    harmonicFixLoop_bounds 250 501 6792823429787 (by omega) hH2.1 hH2.2
  have hH4 := harmonicFixLoop_chunk4 ▸
    harmonicFixLoop_bounds 250 751 7197955389633 (by omega) hH3.1 hH3.2
  have hL1 := logIncLoop_chunk1 ▸ logIncLoop_sound 250 1 0 0 (by omega) (by simp) (by simp)
  have hL2 := logIncLoop_chunk2 ▸
    logIncLoop_sound 250 251 5525452938333 3580 (by omega) hL1.1 hL1.2
  have hL3 := logIncLoop_chunk3 ▸
    logIncLoop_sound 250 501 6216606100031 4330 (by omega) hL2.1 hL2.2
  have hL4 := logIncLoop_chunk4 ▸
    logIncLoop_sound 249 751 6621405650460 5080 (by omega) hL3.1 hL3.2
  have hharm_eq := harmonic_eq_sum_Ico 1000
  have hS : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]
  have hb999 : b 999 = (∑ j ∈ Finset.Ico (1 : ℕ) 1001, ((j : ℝ))⁻¹) - Real.log 1000 - 1 / 2000 := by
    dsimp only [b]; rw [show (999 + 1 : ℕ) = 1000 by rfl, hharm_eq]; simp only [one_div]; norm_num
  have hd999 : d 999 = b 999 + 1 / 4000000 := by dsimp only [d]; norm_num
  rw [hS] at hH4 hL4; norm_num at hH4 hL4; constructor <;> linarith

/-- Real cast of the fixed-point scale `primorialScale`. -/
theorem primorialScale_cast : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]

/-- Branch characterization of `lamFast` for $n > 1$ in terms of $g = \gcd(n, P_{313})$. -/
theorem lamFast_of_one_lt {n : ℕ} (hn : 1 < n) :
    let g := Nat.gcd n primorial313
    lamFast n = if g = 1 then n else
      if g ≤ 313 ∧ Bool.and (Nat.ble 1 (primeLogData g).1) (isPrimePowDiv 17 n g) = true
      then g else 1 := by
  have hble : Nat.ble n 1 = false := by
    cases hb : Nat.ble n 1 with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
  dsimp only; unfold lamFast; rw [hble]
  by_cases hg1 : Nat.gcd n primorial313 = 1
  · simp [hg1]
  · have hg1F : Nat.beq (Nat.gcd n primorial313) 1 = false := by
      cases hb : Nat.beq (Nat.gcd n primorial313) 1 with
      | false => rfl | true => exact absurd (Nat.beq_eq.mp hb) hg1
    simp only [hg1, hg1F, ↓reduceIte]
    by_cases hle : Nat.gcd n primorial313 ≤ 313
    · simp only [Nat.ble_eq.mpr hle, hle, true_and]
      cases Bool.and (Nat.ble 1 (primeLogData (Nat.gcd n primorial313)).1)
        (isPrimePowDiv 17 n (Nat.gcd n primorial313)) <;> simp
    · have hleF : Nat.ble (Nat.gcd n primorial313) 313 = false := by
        cases hb : Nat.ble (Nat.gcd n primorial313) 313 with
        | false => rfl | true => exact absurd (Nat.ble_eq.mp hb) hle
      simp [hle, hleF]

/-- Single-term formula for `artanhLogStep n` when $n \ge 1000$. -/
theorem artanhLogStep_of_ge_1000 {n : ℕ} (hn : 1000 ≤ n) :
    artanhLogStep n = Nat.div 2000000000000 (Nat.add (Nat.mul 2 n) 1) := by
  simp [artanhLogStep, Nat.ble_eq.mpr hn]

/-- Tail error bounds on `artanhLogErr m` for $m \ge 1000$, $m \ge 2000$, and $m \ge 5000$. -/
theorem artanhLogErr_le_of_ge {m : ℕ} :
    (1000 ≤ m → artanhLogErr m ≤ 85) ∧ (2000 ≤ m → artanhLogErr m ≤ 12) ∧
    (5000 ≤ m → artanhLogErr m ≤ 2) := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩ <;> unfold artanhLogErr
  · cases Nat.ble 5000 m <;> dsimp only
    · cases Nat.ble 2000 m <;> dsimp only
      · rw [Nat.ble_eq.mpr hm]
      · omega
    · omega
  · cases Nat.ble 5000 m <;> dsimp only
    · rw [Nat.ble_eq.mpr hm]
    · omega
  · rw [Nat.ble_eq.mpr hm]

end PaperLib.ArithmeticFunction
