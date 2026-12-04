module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RationalAfe
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sound Pure-`Nat` Rational-AFE Verifier for Hardy's $Z$-Function

This module implements a kernel-checked 80-entry lookup table and a pure-`Nat` fixed-point
sign verifier for Hardy's $Z$-function $Z(t)$ via the fourth-order rational approximate
functional equation (`RationalAfe`) for $100 \le t \le 2003$, together with a (Lean with standard
axioms) soundness theorem.

## Main Definitions
- `Nat.ExplicitPrimeAbundancy.afeTab`: precomputed table of `(4π² n⁴, log n, 1/√n)` at scale $10^9$.
- `Nat.ExplicitPrimeAbundancy.checkAfeChunk`: batch verifier for AFE sign-change points.
-/

@[expose] public section

open Real Complex

namespace Nat.ExplicitPrimeAbundancy

/-! ### Kernel-Verified 80-Entry Lookup Table -/

/-- Precomputed table of `(39478417604 * n^4, logFix (n * 10^9), ⌊10^9 / √n⌋)` for `1 ≤ n ≤ 80`. -/
def afeTab : List (ℕ × ℕ × ℕ) := [
  (39478417604, 0, 1000000000), (631654681664, 693147180, 707106781),
  (3197751825924, 1098612288, 577350269), (10106474906624, 1386294361, 500000000),
  (24674011002500, 1609437912, 447213595), (51164029214784, 1791759469, 408248290),
  (94787680667204, 1945910149, 377964473), (161703598505984, 2079441541, 353553390),
  (259017897899844, 2197224577, 333333333), (394784176040000, 2302585092, 316227766),
  (578003512140164, 2397895272, 301511344), (818624467436544, 2484906649, 288675134),
  (1127543085187844, 2564949357, 277350098), (1516602890675264, 2639057329, 267261241),
  (1998594891202500, 2708050201, 258198889), (2587257576095744, 2772588722, 250000000),
  (3297276916703684, 2833213344, 242535625), (4144286366397504, 2890371757, 235702260),
  (5144866860570884, 2944438979, 229415733), (6316546816640000, 2995732273, 223606797),
  (7677802134043524, 3044522437, 218217890), (9248056194242624, 3091042453, 213200716),
  (11047679860720964, 3135494215, 208514414), (13097991478984704, 3178053830, 204124145),
  (15421256876562500, 3218875824, 200000000), (18040689363005504, 3258096538, 196116135),
  (20980449729887364, 3295836866, 192450089), (24265646250804224, 3332204510, 188982236),
  (27922334681374724, 3367295829, 185695338), (31977518259240000, 3401197381, 182574185),
  (36459147704063684, 3433987204, 179605302), (41396121217531904, 3465735902, 176776695),
  (46818284483353284, 3496507561, 174077655), (52756430667258944, 3526360524, 171498585),
  (59242300417002500, 3555348061, 169030850), (66308581862360064, 3583518938, 166666666),
  (73988910615130244, 3610917912, 164398987), (82317869769134144, 3637586159, 162221421),
  (91330989900215364, 3663561646, 160128153), (101064749066240000, 3688879454, 158113883),
  (111556572807096644, 3713572066, 156173761), (122844834144696384, 3737669618, 154303349),
  (134968853582972804, 3761200115, 152498570), (147968899107881984, 3784189633, 150755672),
  (161886186187402500, 3806662489, 149071198), (176762877771535424, 3828641396, 147441956),
  (192642084292304324, 3850147601, 145864991), (209567863663755264, 3871201010, 144337567),
  (227585221281956804, 3891820298, 142857142), (246740110025000000, 3912023005, 141421356),
  (267079430252998404, 3931825632, 140028008), (288651029808088064, 3951243718, 138675049),
  (311503704014427524, 3970291913, 137360563), (335687195678197824, 3988984046, 136082763),
  (361252195087602500, 4007333185, 134839972), (388250340012867584, 4025351690, 133630620),
  (416734215706241604, 4043051267, 132453235), (446757354901995584, 4060443010, 131306432),
  (478374237816423044, 4077537443, 130188910), (511640292147840000, 4094344562, 129099444),
  (546611893076584964, 4110873864, 128036879), (583346363265018944, 4127134385, 127000127),
  (621901972857525444, 4143134726, 125988157), (662337939480510464, 4158883083, 125000000),
  (704714428242402500, 4174387269, 124034734), (749092551733652544, 4189654742, 123091490),
  (795534370026734084, 4204692619, 122169444), (844102890676143104, 4219507705, 121267812),
  (894862068718398084, 4234106504, 120385853), (947876806672040000, 4248495242, 119522860),
  (1003212954537632324, 4262679877, 118678165), (1060937309797761024, 4276666119, 117851130),
  (1121117617417034564, 4290459441, 117041147), (1183822569842083904, 4304065093, 116247638),
  (1249121807001562500, 4317488113, 115470053), (1317085916306146304, 4330733340, 114707866),
  (1387786432648533764, 4343805421, 113960576), (1461295838403445824, 4356708826, 113227703),
  (1537687563427625924, 4369447852, 112508790), (1617035985059840000, 4382026634, 111803398)
]

/-- Structural lookup into a table with default `(0, 0, 0)`. -/
def getEntry : ℕ → List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ
  | _, [] => (0, 0, 0)
  | 0, e :: _ => e
  | k + 1, _ :: rest => getEntry k rest

/-- Lookup at index `0` returns the head entry. -/
@[simp] theorem getEntry_zero (e : ℕ × ℕ × ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    getEntry 0 (e :: rest) = e := rfl

/-- Kernel checker validating every entry of `afeTab` starting at index `n`. -/
def checkAfeTabAux : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (c4, logn, invSqrt) :: rest =>
    match Nat.beq c4 (39478417604 * n ^ 4) with
    | false => false
    | true =>
      match Nat.beq logn (logFix (n * 1000000000)) with
      | false => false
      | true =>
        match Nat.ble (invSqrt * invSqrt * n) 1000000000000000000 with
        | false => false
        | true =>
          match Nat.blt 1000000000000000000 ((invSqrt + 1) * (invSqrt + 1) * n) with
          | false => false
          | true => checkAfeTabAux (n + 1) rest

/-- Kernel-verified validity of all 80 entries of `afeTab`. -/
theorem afeTab_ok : checkAfeTabAux 1 afeTab = true := rfl

/-- Length of `afeTab`. -/
theorem afeTab_length : afeTab.length = 80 := rfl

/-- Second half of `afeTab` covering `41 ≤ n ≤ 80` for shallow recursion depth. -/
def afeTabTail40 : List (ℕ × ℕ × ℕ) := [
  (111556572807096644, 3713572066, 156173761), (122844834144696384, 3737669618, 154303349),
  (134968853582972804, 3761200115, 152498570), (147968899107881984, 3784189633, 150755672),
  (161886186187402500, 3806662489, 149071198), (176762877771535424, 3828641396, 147441956),
  (192642084292304324, 3850147601, 145864991), (209567863663755264, 3871201010, 144337567),
  (227585221281956804, 3891820298, 142857142), (246740110025000000, 3912023005, 141421356),
  (267079430252998404, 3931825632, 140028008), (288651029808088064, 3951243718, 138675049),
  (311503704014427524, 3970291913, 137360563), (335687195678197824, 3988984046, 136082763),
  (361252195087602500, 4007333185, 134839972), (388250340012867584, 4025351690, 133630620),
  (416734215706241604, 4043051267, 132453235), (446757354901995584, 4060443010, 131306432),
  (478374237816423044, 4077537443, 130188910), (511640292147840000, 4094344562, 129099444),
  (546611893076584964, 4110873864, 128036879), (583346363265018944, 4127134385, 127000127),
  (621901972857525444, 4143134726, 125988157), (662337939480510464, 4158883083, 125000000),
  (704714428242402500, 4174387269, 124034734), (749092551733652544, 4189654742, 123091490),
  (795534370026734084, 4204692619, 122169444), (844102890676143104, 4219507705, 121267812),
  (894862068718398084, 4234106504, 120385853), (947876806672040000, 4248495242, 119522860),
  (1003212954537632324, 4262679877, 118678165), (1060937309797761024, 4276666119, 117851130),
  (1121117617417034564, 4290459441, 117041147), (1183822569842083904, 4304065093, 116247638),
  (1249121807001562500, 4317488113, 115470053), (1317085916306146304, 4330733340, 114707866),
  (1387786432648533764, 4343805421, 113960576), (1461295838403445824, 4356708826, 113227703),
  (1537687563427625924, 4369447852, 112508790), (1617035985059840000, 4382026634, 111803398)
]

/-- Kernel-verified validity of all 40 entries of `afeTabTail40`. -/
theorem afeTabTail40_ok : checkAfeTabAux 41 afeTabTail40 = true := rfl

/-- Length of `afeTabTail40`. -/
theorem afeTabTail40_length : afeTabTail40.length = 40 := rfl

/-! ### Pure-`Nat` AFE and Euler–Maclaurin Checkers -/

/-- Pure arithmetic core of `afeTerm` taking precomputed `(cos, sin)` opaquely. -/
def afeTermCore (m t2 c4 invSqrt : ℕ) (csSn : (Bool × ℕ) × (Bool × ℕ)) :
    (Bool × ℕ) × (Bool × ℕ) :=
  let S := 1000000000
  let p := (t2 * S) / (t2 + c4)
  let pp1 := (p * (S - p)) / S
  let qPos := Nat.ble (3 * S) (8 * p)
  let d8 := cond qPos (8 * p - 3 * S) (3 * S - 8 * p)
  let qMag := (pp1 * d8) / (m * 1000000)
  let t1Mag := (((p * csSn.1.2) / S) * invSqrt) / S
  let t2Pos := Bool.xor qPos csSn.2.1
  let t2Mag := (((qMag * csSn.2.2) / S) * invSqrt) / S
  ((csSn.1.1, t1Mag), (t2Pos, t2Mag))

/-- One fixed-point summand pair `(t1, t2)` of `ratAfe4` at `(m, t2, th)`. -/
def afeTerm (m t2 c4 logn invSqrt : ℕ) (th : Bool × ℕ) : (Bool × ℕ) × (Bool × ℕ) :=
  afeTermCore m t2 c4 invSqrt (cosSinSigned (fxSignedSub th ((m * logn) / 1000)))

/-- Non-tail-recursive accumulator for `N` terms of `ratAfe4` at `(m, th)`. -/
def afeSumAux (m t2 : ℕ) (th : Bool × ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | 0, _ => (0, 0)
  | _, [] => (0, 0)
  | N + 1, (c4, logn, invSqrt) :: rest =>
    let restSum := afeSumAux m t2 th N rest
    let tms := afeTerm m t2 c4 logn invSqrt th
    let pA := cond tms.1.1 (restSum.1 + tms.1.2) restSum.1
    let nA := cond tms.1.1 restSum.2 (restSum.2 + tms.1.2)
    (cond tms.2.1 (pA + tms.2.2) pA, cond tms.2.1 nA (nA + tms.2.2))

/-- Split accumulator for `N ≤ 80` terms capping recursion depth at 40. -/
def afeSumSplit (m t2 : ℕ) (th : Bool × ℕ) (N : ℕ) : ℕ × ℕ :=
  match Nat.ble N 40 with
  | true => afeSumAux m t2 th N afeTab
  | false =>
    let s1 := afeSumAux m t2 th 40 afeTab
    let s2 := afeSumAux m t2 th (N - 40) afeTabTail40
    (s1.1 + s2.1, s1.2 + s2.2)

/-- Pure-`Nat` error-budget sign comparison taking the accumulated sum `pn` opaquely. -/
def checkAfeCore (m N : ℕ) (wantPos : Bool) (sqt : ℕ) (pn : ℕ × ℕ)
    (invSqrtN : ℕ) : Bool :=
  let S := 1000000000
  let thErr := 10 + ((200000 * S) / (m * m) + (3 * m) / 1000)
  let err1 := 1 + 110000000000000000 / (m * sqt)
  let err2 := 1 + (m * m * (1 + invSqrtN)) / (60000000 * N * N * N)
  let err3 := 1 + (21 * N * thErr) / 10
  let err4 := 2 * N * (65 + (21 * m) / 10000)
  let errTot := err4 + (err3 + (err1 + err2))
  match wantPos with
  | true => Nat.blt (errTot + 2 * pn.2) (2 * pn.1)
  | false => Nat.blt (errTot + 2 * pn.1) (2 * pn.2)

/-- Pure-`Nat` sign certificate check for `hardyZ (m / 1000)` via `RationalAfe`. -/
def checkAfePoint (m N : ℕ) (wantPos : Bool) (sqt : ℕ) : Bool :=
  match Nat.ble 100000 m with
  | false => false
  | true =>
    match Nat.ble m 2003000 with
    | false => false
    | true =>
      match Nat.ble 1 N with
      | false => false
      | true =>
        match Nat.ble N 80 with
        | false => false
        | true =>
          match Nat.ble 1 sqt with
          | false => false
          | true =>
            match Nat.ble (sqt * sqt) (1000 * m) with
            | false => false
            | true =>
              checkAfeCore m N wantPos sqt
                (afeSumSplit m (m * m * 1000) (thetaFix m) N)
                (match Nat.ble N 40 with
                  | true => (getEntry (N - 1) afeTab).2.2
                  | false => (getEntry (N - 41) afeTabTail40).2.2)

/-- Batch checker for a list of AFE sign-change points `(m, N, wantPos, sqt)`. -/
def checkAfeChunk : List (ℕ × ℕ × Bool × ℕ) → Bool
  | [] => true
  | (m, N, wantPos, sqt) :: rest =>
    match checkAfePoint m N wantPos sqt with
    | true => checkAfeChunk rest
    | false => false

/-- Empty AFE chunk trivially passes. -/
@[simp] theorem checkAfeChunk_nil : checkAfeChunk [] = true := rfl


/-! ### Soundness Helpers for Lookup Table and Arithmetic -/

/-- Validity predicate for the `n`-th entry of `afeTab`. -/
def afeEntryValid (n : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  e.1 = 39478417604 * n ^ 4 ∧
  e.2.1 = logFix (n * 1000000000) ∧
  e.2.2 * e.2.2 * n ≤ 1000000000000000000 ∧
  1000000000000000000 < (e.2.2 + 1) * (e.2.2 + 1) * n

private lemma ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := by
  rwa [Nat.ble_eq] at h

private lemma blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

private lemma beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b := by
  rwa [Nat.beq_eq] at h

/-- Unpacking one step of `checkAfeTabAux`. -/
theorem checkAfeTabAux_cons {n : ℕ} {e : ℕ × ℕ × ℕ} {rest : List (ℕ × ℕ × ℕ)}
    (h : checkAfeTabAux n (e :: rest) = true) :
    afeEntryValid n e ∧ checkAfeTabAux (n + 1) rest = true := by
  rcases e with ⟨c4, logn, invSqrt⟩
  dsimp [checkAfeTabAux] at h
  rcases Bool.eq_false_or_eq_true (Nat.beq c4 (39478417604 * n ^ 4)) with h1 | h1
  · rw [h1] at h
    rcases Bool.eq_false_or_eq_true (Nat.beq logn (logFix (n * 1000000000))) with h2 | h2
    · rw [h2] at h
      rcases Bool.eq_false_or_eq_true
          (Nat.ble (invSqrt * invSqrt * n) 1000000000000000000) with h3 | h3
      · rw [h3] at h
        rcases Bool.eq_false_or_eq_true
            (Nat.blt 1000000000000000000 ((invSqrt + 1) * (invSqrt + 1) * n)) with h4 | h4
        · rw [h4] at h
          exact ⟨⟨beq_true h1, beq_true h2, ble_true h3, blt_true h4⟩, h⟩
        · rw [h4] at h; cases h
      · rw [h3] at h; cases h
    · rw [h2] at h; cases h
  · rw [h1] at h; cases h

/-- Soundness of `getEntry` on a verified lookup table. -/
theorem getEntry_valid : ∀ (k n : ℕ) (tab : List (ℕ × ℕ × ℕ)),
    checkAfeTabAux n tab = true → k < tab.length → afeEntryValid (n + k) (getEntry k tab) := by
  intro k
  induction k with
  | zero =>
    intro n tab htab hk
    cases tab with
    | nil => simp at hk
    | cons e rest => exact (checkAfeTabAux_cons htab).1
  | succ k ih =>
    intro n tab htab hk
    cases tab with
    | nil => simp at hk
    | cons e rest =>
      have hrest := (checkAfeTabAux_cons htab).2
      have hk' : k < rest.length := by simpa using hk
      have hres := ih (n + 1) rest hrest hk'
      rw [show n + 1 + k = n + (k + 1) by omega] at hres
      exact hres

/-- Real error bounds implied by a valid `afeTab` entry. -/
theorem afeEntryValid_props {n : ℕ} {c4 logn invSqrt : ℕ}
    (hn1 : 1 ≤ n) (hn80 : n ≤ 80) (hv : afeEntryValid n (c4, logn, invSqrt)) :
    invSqrt ≤ 1000000000 ∧
    |((invSqrt : ℕ) : ℝ) / 1000000000 - 1 / Real.sqrt n| ≤ 1 / 1000000000 ∧
    1 / Real.sqrt n ≤ ((invSqrt + 1 : ℕ) : ℝ) / 1000000000 ∧
    |((logn : ℕ) : ℝ) / 1000000000 - Real.log n| ≤ 2 / 1000000000 ∧
    logn ≤ 5000000000 ∧
    |((c4 : ℕ) : ℝ) / 1000000000 - 4 * Real.pi ^ 2 * (n : ℝ) ^ 4| ≤
      (n : ℝ) ^ 4 / 1000000000 := by
  dsimp only [afeEntryValid] at hv
  rcases hv with ⟨hc4, hlogn, hlo, hhi⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hinv_le : invSqrt ≤ 1000000000 := by
    by_contra hgt; push Not at hgt
    have h1 : 1000000001 ≤ invSqrt := by omega
    have h2 : 1000000001 * 1000000001 * 1 ≤ invSqrt * invSqrt * n := by nlinarith
    omega
  have hinv_lo : (invSqrt : ℝ) / 1000000000 ≤ 1 / Real.sqrt n := by
    rw [div_le_div_iff₀ (by norm_num) hsq_pos, one_mul]
    have hsq : ((invSqrt : ℝ) * Real.sqrt n) ^ 2 ≤ (1000000000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hlo_r : ((invSqrt * invSqrt * n : ℕ) : ℝ) ≤ (1000000000000000000 : ℝ) := by
        exact_mod_cast hlo
      push_cast at hlo_r; nlinarith
    nlinarith [mul_nonneg (Nat.cast_nonneg invSqrt) hsq_pos.le]
  have hinv_hi : 1 / Real.sqrt n ≤ ((invSqrt + 1 : ℕ) : ℝ) / 1000000000 := by
    rw [div_le_div_iff₀ hsq_pos (by norm_num), one_mul]
    have hsq : (1000000000 : ℝ) ^ 2 < (((invSqrt + 1 : ℕ) : ℝ) * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hhi_r : (1000000000000000000 : ℝ) < (((invSqrt + 1) * (invSqrt + 1) * n : ℕ) : ℝ) := by
        exact_mod_cast hhi
      push_cast at hhi_r ⊢; nlinarith
    nlinarith [mul_nonneg (Nat.cast_nonneg (invSqrt + 1)) hsq_pos.le]
  have hinv_err : |((invSqrt : ℕ) : ℝ) / 1000000000 - 1 / Real.sqrt n| ≤ 1 / 1000000000 := by
    rw [abs_le]; push_cast at hinv_hi; constructor <;> linarith
  have hlog_err : |((logn : ℕ) : ℝ) / 1000000000 - Real.log n| ≤ 2 / 1000000000 := by
    rw [hlogn]
    have h := logFix_sound (a := n * 1000000000) (by omega) (by omega)
    have heq : ((n * 1000000000 : ℕ) : ℝ) / 1000000000 = (n : ℝ) := by push_cast; ring
    rwa [heq] at h
  have hlog_le : logn ≤ 5000000000 := by
    have hlog_ub : Real.log n ≤ 49 / 10 := by
      have hexp : (n : ℝ) ≤ Real.exp (49 / 10) := by
        have h1 : (80 : ℝ) ≤ Real.exp (49 / 10) := by
          have := Real.sum_le_exp_of_nonneg (x := (49 / 10 : ℝ)) (by norm_num) 7
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at this
          norm_num at this; linarith
        have hn_r : (n : ℝ) ≤ 80 := by exact_mod_cast hn80
        linarith
      rw [← Real.log_exp (49 / 10)]
      exact Real.log_le_log hn_pos (by linarith)
    have hlr : (logn : ℝ) / 1000000000 ≤ 5 := by linarith [(abs_le.mp hlog_err).2]
    rw [div_le_iff₀ (by norm_num)] at hlr
    exact_mod_cast (by linarith : (logn : ℝ) ≤ 5000000000)
  have hc4_err : |((c4 : ℕ) : ℝ) / 1000000000 - 4 * Real.pi ^ 2 * (n : ℝ) ^ 4| ≤
      (n : ℝ) ^ 4 / 1000000000 := by
    rw [hc4, show ((39478417604 * n ^ 4 : ℕ) : ℝ) / 1000000000 - 4 * Real.pi ^ 2 * (n : ℝ) ^ 4 =
        -((4 * Real.pi ^ 2 - (39478417604 : ℝ) / 1000000000) * (n : ℝ) ^ 4) by push_cast; ring,
      abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)]
    calc |4 * Real.pi ^ 2 - 39478417604 / 1000000000| * (n : ℝ) ^ 4
        ≤ (1 / 1000000000) * (n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right
            (by rw [abs_le]; constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20])
            (by positivity)
      _ = (n : ℝ) ^ 4 / 1000000000 := by ring
  exact ⟨hinv_le, hinv_err, hinv_hi, hlog_err, hlog_le, hc4_err⟩

private lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Real.cos_sub_cos x y
  rw [h, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  calc 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
      ≤ 2 * 1 * |(x - y) / 2| :=
        _root_.mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          (abs_nonneg _) (by norm_num)
    _ = |x - y| := by rw [abs_div, abs_two]; ring

private lemma abs_sin_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Real.sin_sub_sin x y
  rw [h, abs_mul, abs_mul, abs_two]
  have h1 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
      ≤ 2 * |(x - y) / 2| * 1 :=
        _root_.mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          (abs_nonneg _) (by positivity)
    _ = |x - y| := by rw [abs_div, abs_two]; ring

/-- Error bound for signed fixed-point multiplication at scale `10^9`. -/
theorem signed_mul_err {s : Bool} {a b : ℕ} {A B C D Ea Eb : ℝ}
    (hA : |A| ≤ C) (hB : |(b : ℝ) / 1000000000| ≤ D)
    (heA : |fxVal (s, a) - A| ≤ Ea) (heB : |(b : ℝ) / 1000000000 - B| ≤ Eb) :
    |fxVal (s, (a * b) / 1000000000) - A * B| ≤
      D * Ea + C * Eb + 1 / 1000000000 := by
  have hdiv := abs_natDiv_scale_le (a := a * b) (b := 1000000000) (by omega)
    (by norm_num : (0 : ℝ) < 1000000000)
  have hdiv' : |(((a * b) / 1000000000 : ℕ) : ℝ) / 1000000000 -
      ((a : ℝ) / 1000000000) * ((b : ℝ) / 1000000000)| ≤ 1 / 1000000000 := by
    have : ((a * b : ℕ) : ℝ) / (1000000000 : ℕ) / 1000000000 =
        ((a : ℝ) / 1000000000) * ((b : ℝ) / 1000000000) := by push_cast; ring
    rwa [this] at hdiv
  have h1 : |fxVal (s, (a * b) / 1000000000) - fxVal (s, a) * ((b : ℝ) / 1000000000)| ≤
      1 / 1000000000 := by
    cases s
    · simp only [fxVal_false]
      rw [show -((((a * b) / 1000000000 : ℕ) : ℝ) / 1000000000) -
          -((a : ℝ) / 1000000000) * ((b : ℝ) / 1000000000) =
          -((((a * b) / 1000000000 : ℕ) : ℝ) / 1000000000 -
            ((a : ℝ) / 1000000000) * ((b : ℝ) / 1000000000)) by ring, abs_neg]
      exact hdiv'
    · simpa only [fxVal_true] using hdiv'
  have h2 : |fxVal (s, a) * ((b : ℝ) / 1000000000) - A * B| ≤ D * Ea + C * Eb := by
    have hsp : fxVal (s, a) * ((b : ℝ) / 1000000000) - A * B =
        ((b : ℝ) / 1000000000) * (fxVal (s, a) - A) + A * ((b : ℝ) / 1000000000 - B) := by ring
    rw [hsp]
    have h2a : |((b : ℝ) / 1000000000) * (fxVal (s, a) - A)| ≤ D * Ea := by
      rw [abs_mul]; exact _root_.mul_le_mul hB heA (abs_nonneg _) (le_trans (abs_nonneg _) hB)
    have h2b : |A * ((b : ℝ) / 1000000000 - B)| ≤ C * Eb := by
      rw [abs_mul]; exact _root_.mul_le_mul hA heB (abs_nonneg _) (le_trans (abs_nonneg _) hA)
    exact (abs_add_le _ _).trans (_root_.add_le_add h2a h2b)
  have hsp : fxVal (s, (a * b) / 1000000000) - A * B =
      (fxVal (s, (a * b) / 1000000000) - fxVal (s, a) * ((b : ℝ) / 1000000000)) +
      (fxVal (s, a) * ((b : ℝ) / 1000000000) - A * B) := by ring
  rw [hsp]; exact (abs_add_le _ _).trans (by linarith)

/-- Magnitude bound for `fxSignedSub` derived from `fxVal_fxSignedSub`. -/
theorem fxSignedSub_mag_le (x : Bool × ℕ) (y : ℕ) : (fxSignedSub x y).2 ≤ x.2 + y := by
  have habs : ∀ z : Bool × ℕ, |fxVal z| = (z.2 : ℝ) / 1000000000 := by
    rintro ⟨b, m⟩
    have hm : (0 : ℝ) ≤ (m : ℝ) / 1000000000 := by positivity
    cases b <;> simp [fxVal_true, fxVal_false, abs_of_nonneg hm]
  have h1 : ((fxSignedSub x y).2 : ℝ) / 1000000000 ≤
      (x.2 : ℝ) / 1000000000 + (y : ℝ) / 1000000000 := by
    rw [← habs, fxVal_fxSignedSub]
    calc |fxVal x - (y : ℝ) / 1000000000|
        ≤ |fxVal x| + |(y : ℝ) / 1000000000| := abs_sub _ _
      _ = (x.2 : ℝ) / 1000000000 + (y : ℝ) / 1000000000 := by
          rw [habs, abs_of_nonneg (by positivity)]
  have h2 : ((fxSignedSub x y).2 : ℝ) ≤ ((x.2 + y : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h2

/-! ### Soundness of the Rational AFE Verifier -/

private lemma fxVal_not_bool (b : Bool) (a : ℕ) : fxVal (!b, a) = -fxVal (b, a) := by
  cases b <;> simp [fxVal_true, fxVal_false]

private lemma fxVal_ble_diff (a b : ℕ) :
    fxVal (Nat.ble b a, cond (Nat.ble b a) (a - b) (b - a)) =
      ((a : ℝ) - (b : ℝ)) / 1000000000 := by
  cases h : Nat.ble b a
  · have hlt : a < b := by
      have h1 : ¬ (Nat.ble b a = true) := by rw [h]; decide
      rw [Nat.ble_eq] at h1; omega
    simp only [Bool.cond_false, fxVal_false, Nat.cast_sub hlt.le]; ring
  · have hle : b ≤ a := ble_true h
    simp only [Bool.cond_true, fxVal_true, Nat.cast_sub hle]

private lemma fxVal_scale_err (b : Bool) (y a : ℕ) (c e : ℝ)
    (h : |(y : ℝ) / 1000000000 - c * ((a : ℝ) / 1000000000)| ≤ e) :
    |fxVal (b, y) - c * fxVal (b, a)| ≤ e := by
  cases b <;> simp only [fxVal_true, fxVal_false]
  · rw [show -((y : ℝ) / 1000000000) - c * -((a : ℝ) / 1000000000) =
        -((y : ℝ) / 1000000000 - c * ((a : ℝ) / 1000000000)) by ring, abs_neg]
    exact h
  · exact h

private lemma signed_xor_neg_err (qPos : Bool) (cs2 : Bool × ℕ) (qMag : ℕ) (Q S2 C Ea Eb : ℝ)
    (hQ : |Q| ≤ C) (hb2 : |(cs2.2 : ℝ) / 1000000000| ≤ 1)
    (hq : |fxVal (qPos, qMag) - Q| ≤ Ea) (hs : |fxVal cs2 - S2| ≤ Eb) :
    |fxVal (Bool.xor qPos cs2.1, (qMag * cs2.2) / 1000000000) - (-Q * S2)| ≤
      1 * Ea + C * Eb + 1 / 1000000000 := by
  have hq_neg : |fxVal (!qPos, qMag) - (-Q)| ≤ Ea := by
    rw [fxVal_not_bool, show -fxVal (qPos, qMag) - -Q = -(fxVal (qPos, qMag) - Q) by ring,
      abs_neg]
    exact hq
  rcases cs2 with ⟨s2, b2⟩
  cases s2
  · rw [Bool.xor_false]
    have hmul := signed_mul_err (s := !qPos) (a := qMag) (b := b2) (A := -Q) (B := -S2)
      (C := C) (D := 1) (Ea := Ea) (Eb := Eb) (by rw [abs_neg]; exact hQ) hb2 hq_neg (by
        rw [fxVal_false] at hs
        rwa [show (b2 : ℝ) / 1000000000 - -S2 = -(-((b2 : ℝ) / 1000000000) - S2) by ring,
          abs_neg])
    have hfl : fxVal (qPos, (qMag * b2) / 1000000000) =
        -fxVal (!qPos, (qMag * b2) / 1000000000) := by
      rw [fxVal_not_bool, neg_neg]
    rw [hfl, show -fxVal (!qPos, (qMag * b2) / 1000000000) - -Q * S2 =
        -(fxVal (!qPos, (qMag * b2) / 1000000000) - -Q * -S2) by ring, abs_neg]
    exact hmul
  · rw [Bool.xor_true]
    have hmul := signed_mul_err (s := !qPos) (a := qMag) (b := b2) (A := -Q) (B := S2)
      (C := C) (D := 1) (Ea := Ea) (Eb := Eb) (by rw [abs_neg]; exact hQ) hb2 hq_neg (by
        rwa [fxVal_true] at hs)
    exact hmul

private lemma cond_sub_step (p q : ℕ) (b : Bool) (m : ℕ) :
    (((cond b (p + m) p : ℕ) : ℝ) - ((cond b q (q + m) : ℕ) : ℝ)) / 1000000000 =
      ((p : ℝ) - (q : ℝ)) / 1000000000 + fxVal (b, m) := by
  cases b <;> simp [fxVal_true, fxVal_false] <;> ring

private lemma afeQ_err {m p : ℕ} {P : ℝ} (hm_lo : 100000 ≤ m) (hp_le : p ≤ 1000000000)
    (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hp_err : |(p : ℝ) / 1000000000 - P| ≤ 2 / 1000000000) :
    let S := 1000000000
    let pp1 := (p * (S - p)) / S
    let qPos := Nat.ble (3 * S) (8 * p)
    let d8 := cond qPos (8 * p - 3 * S) (3 * S - 8 * p)
    let qMag := (pp1 * d8) / (m * 1000000)
    |fxVal (qPos, qMag) - P * (1 - P) * (8 * P - 3) / ((m : ℝ) / 1000)| ≤ 3 / 1000000000 := by
  intro S pp1 qPos d8 qMag
  set t : ℝ := (m : ℝ) / 1000
  have ht_lo : 100 ≤ t := by dsimp [t]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hm_lo
  have ht_pos : 0 < t := by linarith
  set p' : ℝ := (p : ℝ) / 1000000000
  have hp'0 : 0 ≤ p' := by positivity
  have hp'1 : p' ≤ 1 := by dsimp [p']; rw [div_le_one (by norm_num)]; exact_mod_cast hp_le
  have hd8_r : fxVal (qPos, d8) = 8 * p' - 3 := by
    have hble : ∀ T : ℕ, T = 3 * S →
        fxVal (Nat.ble T (8 * p), cond (Nat.ble T (8 * p)) (8 * p - T) (T - 8 * p)) =
          8 * p' - 3 := by
      intro T hT
      rw [fxVal_ble_diff, hT]
      dsimp only [S, p']; push_cast; ring
    exact hble (3 * S) rfl
  have hpp1_err : |(pp1 : ℝ) / 1000000000 - p' * (1 - p')| ≤ 1 / 1000000000 := by
    have h1 := abs_natDiv_scale_le (a := p * (S - p)) (b := S) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hrew : ((p * (S - p) : ℕ) : ℝ) / (S : ℝ) / 1000000000 = p' * (1 - p') := by
      rw [Nat.cast_mul, Nat.cast_sub hp_le]; dsimp only [S, p']; ring
    rwa [hrew] at h1
  have hqdiv : |fxVal (qPos, qMag) - ((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t| ≤
      1 / 1000000000 := by
    have h1 := abs_natDiv_scale_le (a := pp1 * d8) (b := m * 1000000) (by positivity)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hrew : ((pp1 * d8 : ℕ) : ℝ) / ((m * 1000000 : ℕ) : ℝ) / 1000000000 =
        (((pp1 : ℝ) / 1000000000) / t) * ((d8 : ℝ) / 1000000000) := by
      dsimp [t]; push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
    rw [hrew] at h1
    have h2 := fxVal_scale_err qPos qMag d8 (((pp1 : ℝ) / 1000000000) / t) (1 / 1000000000) h1
    rw [hd8_r, div_mul_eq_mul_div] at h2
    exact h2
  have hpp1_q : |((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t -
      p' * (1 - p') * (8 * p' - 3) / t| ≤ 1 / 1000000000 := by
    rw [show ((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t - p' * (1 - p') * (8 * p' - 3) / t =
        (((pp1 : ℝ) / 1000000000 - p' * (1 - p')) * (8 * p' - 3)) / t by ring,
      abs_div, abs_mul, abs_of_pos ht_pos]
    have h8 : |8 * p' - 3| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ ((1 / 1000000000) * 5) / 100 :=
          div_le_div₀ (by positivity)
            (_root_.mul_le_mul hpp1_err h8 (abs_nonneg _) (by positivity)) (by norm_num) ht_lo
      _ ≤ 1 / 1000000000 := by norm_num
  have hpoly_q : |p' * (1 - p') * (8 * p' - 3) / t - P * (1 - P) * (8 * P - 3) / t| ≤
      1 / 1000000000 := by
    rw [← sub_div, abs_div, abs_of_pos ht_pos,
      show p' * (1 - p') * (8 * p' - 3) - P * (1 - P) * (8 * P - 3) =
        (p' - P) * (-8 * (p' ^ 2 + p' * P + P ^ 2) + 11 * (p' + P) - 3) by ring, abs_mul]
    have hder : |-8 * (p' ^ 2 + p' * P + P ^ 2) + 11 * (p' + P) - 3| ≤ 50 := by
      have h1 : p' ^ 2 ≤ 1 := by nlinarith only [hp'0, hp'1]
      have h2 : P ^ 2 ≤ 1 := by nlinarith only [hP0, hP1]
      have h3 : p' * P ≤ 1 := by nlinarith only [hp'0, hp'1, hP0, hP1]
      have h4 : 0 ≤ p' ^ 2 := sq_nonneg p'
      have h5 : 0 ≤ P ^ 2 := sq_nonneg P
      have h6 : 0 ≤ p' * P := mul_nonneg hp'0 hP0
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ ((2 / 1000000000) * 50) / 100 :=
          div_le_div₀ (by positivity)
            (_root_.mul_le_mul hp_err hder (abs_nonneg _) (by positivity)) (by norm_num) ht_lo
      _ = 1 / 1000000000 := by norm_num
  have hsp : fxVal (qPos, qMag) - P * (1 - P) * (8 * P - 3) / t =
      (fxVal (qPos, qMag) - ((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t) +
      (((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t - p' * (1 - p') * (8 * p' - 3) / t) +
      (p' * (1 - p') * (8 * p' - 3) / t - P * (1 - P) * (8 * P - 3) / t) := by ring
  rw [hsp]
  calc |fxVal (qPos, qMag) - ((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t +
          (((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t - p' * (1 - p') * (8 * p' - 3) / t) +
          (p' * (1 - p') * (8 * p' - 3) / t - P * (1 - P) * (8 * P - 3) / t)|
      ≤ |fxVal (qPos, qMag) - ((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t +
          (((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t - p' * (1 - p') * (8 * p' - 3) / t)| +
        |p' * (1 - p') * (8 * p' - 3) / t - P * (1 - P) * (8 * P - 3) / t| := abs_add_le _ _
    _ ≤ (|fxVal (qPos, qMag) - ((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t| +
          |((pp1 : ℝ) / 1000000000) * (8 * p' - 3) / t - p' * (1 - p') * (8 * p' - 3) / t|) +
        |p' * (1 - p') * (8 * p' - 3) / t - P * (1 - P) * (8 * P - 3) / t| :=
        _root_.add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (1 / 1000000000 + 1 / 1000000000) + 1 / 1000000000 :=
        _root_.add_le_add (_root_.add_le_add hqdiv hpp1_q) hpoly_q
    _ = 3 / 1000000000 := by norm_num

private lemma afeTermCore_sound {m n c4 invSqrt : ℕ} {th : Bool × ℕ}
    {csSn : (Bool × ℕ) × (Bool × ℕ)}
    (hm_lo : 100000 ≤ m) (hn1 : 1 ≤ n)
    (hinv_le : invSqrt ≤ 1000000000)
    (hinv_err : |((invSqrt : ℕ) : ℝ) / 1000000000 - 1 / Real.sqrt n| ≤ 1 / 1000000000)
    (hc4_err : |((c4 : ℕ) : ℝ) / 1000000000 - 4 * Real.pi ^ 2 * (n : ℝ) ^ 4| ≤
      (n : ℝ) ^ 4 / 1000000000)
    (hcs_mag : csSn.1.2 ≤ 1000000000 ∧ csSn.2.2 ≤ 1000000000)
    (hcos_err : |fxVal csSn.1 - Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log n)| ≤
      (2 * ((m : ℝ) / 1000) + 46) / 1000000000)
    (hsin_err : |fxVal csSn.2 - Real.sin (fxVal th - ((m : ℝ) / 1000) * Real.log n)| ≤
      (2 * ((m : ℝ) / 1000) + 46) / 1000000000) :
    let tms := afeTermCore m (m * m * 1000) c4 invSqrt csSn
    |(fxVal tms.1 + fxVal tms.2) - ratAfeTerm4 ((m : ℝ) / 1000) (fxVal th) n| ≤
      (((21 * m) / 10000 + 65 : ℕ) : ℝ) / 1000000000 := by
  dsimp only [afeTermCore]
  set S : ℕ := 1000000000
  set t : ℝ := (m : ℝ) / 1000
  have ht_lo : 100 ≤ t := by dsimp [t]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hm_lo
  have ht_pos : 0 < t := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinv_r1 : |(invSqrt : ℝ) / 1000000000| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact_mod_cast hinv_le
  set t2 := m * m * 1000
  set p := (t2 * S) / (t2 + c4)
  have hp_le : p ≤ S := by
    dsimp [p]; rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]; nlinarith
  set P : ℝ := ratAfeP t n
  have hP0 : 0 ≤ P := by dsimp [P]; rw [ratAfeP_def]; positivity
  have hP1 : P ≤ 1 := by
    dsimp [P]; rw [ratAfeP_def, div_le_one (by positivity)]
    linarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 * (n : ℝ) ^ 4 by positivity]
  have hp_err : |(p : ℝ) / 1000000000 - P| ≤ 2 / 1000000000 := by
    have hdiv := abs_natDiv_scale_le (a := t2 * S) (b := t2 + c4) (by positivity)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |(p : ℝ) / 1000000000 - t ^ 2 / (t ^ 2 + (c4 : ℝ) / 1000000000)| ≤
        1 / 1000000000 := by
      have ht2_r : (t2 : ℝ) / 1000000000 = t ^ 2 := by dsimp [t2, t]; push_cast; ring
      have hrew : ((t2 * S : ℕ) : ℝ) / ((t2 + c4 : ℕ) : ℝ) / 1000000000 =
          t ^ 2 / (t ^ 2 + (c4 : ℝ) / 1000000000) := by
        rw [← ht2_r]; dsimp [S]; push_cast
        have hden : (t2 : ℝ) + (c4 : ℝ) ≠ 0 := by positivity
        field_simp [hden]
      rwa [hrew] at hdiv
    have hden_diff : |t ^ 2 / (t ^ 2 + (c4 : ℝ) / 1000000000) - P| ≤ 1 / 1000000000 := by
      dsimp [P]; rw [ratAfeP_def]
      have hd1 : 0 < t ^ 2 + (c4 : ℝ) / 1000000000 := by positivity
      have hd2 : 0 < t ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 4 := by positivity
      have hfac : t ^ 2 / (t ^ 2 + (c4 : ℝ) / 1000000000) -
            t ^ 2 / (t ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 4) =
          (t ^ 2 / (t ^ 2 + (c4 : ℝ) / 1000000000)) *
            ((4 * Real.pi ^ 2 * (n : ℝ) ^ 4 - (c4 : ℝ) / 1000000000) /
              (t ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 4)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [hfac, abs_mul, abs_div, abs_div, abs_of_nonneg (sq_nonneg t),
        abs_of_pos hd1, abs_of_pos hd2, abs_sub_comm]
      have h1 : t ^ 2 / (t ^ 2 + (c4 : ℝ) / 1000000000) ≤ 1 := by
        rw [div_le_one hd1]; linarith [show (0 : ℝ) ≤ (c4 : ℝ) / 1000000000 by positivity]
      have h4pi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have h2 : |((c4 : ℕ) : ℝ) / 1000000000 - 4 * Real.pi ^ 2 * (n : ℝ) ^ 4| /
          (t ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 4) ≤ 1 / 1000000000 := by
        calc _ ≤ ((n : ℝ) ^ 4 / 1000000000) / (t ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 4) :=
              div_le_div_of_nonneg_right hc4_err hd2.le
          _ ≤ ((n : ℝ) ^ 4 / 1000000000) / (n : ℝ) ^ 4 := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              nlinarith [sq_nonneg t, show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity]
          _ = 1 / 1000000000 := by field_simp
      calc _ ≤ 1 * (1 / 1000000000) := _root_.mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 / 1000000000 := one_mul _
    have hsp : (p : ℝ) / 1000000000 - P =
        ((p : ℝ) / 1000000000 - t ^ 2 / (t ^ 2 + (c4 : ℝ) / 1000000000)) +
        (t ^ 2 / (t ^ 2 + (c4 : ℝ) / 1000000000) - P) := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  set pp1 := (p * (S - p)) / S
  set qPos := Nat.ble (3 * S) (8 * p)
  set d8 := cond qPos (8 * p - 3 * S) (3 * S - 8 * p)
  set qMag := (pp1 * d8) / (m * 1000000)
  set Q : ℝ := P * (1 - P) * (8 * P - 3) / t
  have hQ_abs : |Q| ≤ 1 / 20 := by
    dsimp [Q]; rw [abs_div, abs_of_pos ht_pos, abs_mul, abs_mul, abs_of_nonneg hP0,
      abs_of_nonneg (by linarith : 0 ≤ 1 - P)]
    have h8 : |8 * P - 3| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hpr : P * (1 - P) * |8 * P - 3| ≤ 5 := by
      calc _ ≤ 1 * 1 * 5 :=
            _root_.mul_le_mul (_root_.mul_le_mul hP1 (by linarith) (by linarith) zero_le_one)
              h8 (abs_nonneg _) (by norm_num)
        _ = 5 := by ring
    calc _ ≤ 5 / 100 := div_le_div₀ (by norm_num) hpr (by norm_num) ht_lo
      _ = 1 / 20 := by norm_num
  have hq_err : |fxVal (qPos, qMag) - Q| ≤ 3 / 1000000000 :=
    afeQ_err hm_lo hp_le hP0 hP1 hp_err
  have hp_r1 : |(p : ℝ) / 1000000000| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact_mod_cast hp_le
  have ht1a : |fxVal (csSn.1.1, (p * csSn.1.2) / S) -
      Real.cos (fxVal th - t * Real.log n) * P| ≤ (2 * t + 49) / 1000000000 := by
    have h := signed_mul_err (s := csSn.1.1) (a := csSn.1.2) (b := p)
      (A := Real.cos (fxVal th - t * Real.log n)) (B := P) (C := 1) (D := 1)
      (Real.abs_cos_le_one _) hp_r1 hcos_err hp_err
    rw [Nat.mul_comm p csSn.1.2]
    exact h.trans (by linarith only [])
  have ht1 : |fxVal (csSn.1.1, (((p * csSn.1.2) / S) * invSqrt) / S) -
      (P * Real.cos (fxVal th - t * Real.log n)) / Real.sqrt n| ≤
      (2 * t + 51) / 1000000000 := by
    have hAC : |Real.cos (fxVal th - t * Real.log n) * P| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hP0]
      exact (_root_.mul_le_mul (Real.abs_cos_le_one _) hP1 hP0 zero_le_one).trans (by norm_num)
    have h := signed_mul_err (s := csSn.1.1) (a := (p * csSn.1.2) / S) (b := invSqrt)
      (A := Real.cos (fxVal th - t * Real.log n) * P) (B := 1 / Real.sqrt n) (C := 1) (D := 1)
      hAC hinv_r1 ht1a hinv_err
    have hrew : Real.cos (fxVal th - t * Real.log n) * P * (1 / Real.sqrt n) =
        P * Real.cos (fxVal th - t * Real.log n) / Real.sqrt n := by ring
    rw [hrew] at h
    exact h.trans (by linarith only [])
  have hsn_r1 : |(csSn.2.2 : ℝ) / 1000000000| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact_mod_cast hcs_mag.2
  have hsn_neg_err : |fxVal (Bool.xor qPos csSn.2.1, (qMag * csSn.2.2) / S) -
      (-Q * Real.sin (fxVal th - t * Real.log n))| ≤
      ((1 / 20 : ℝ) * (2 * t + 46) + 4) / 1000000000 := by
    have h := signed_xor_neg_err qPos csSn.2 qMag Q (Real.sin (fxVal th - t * Real.log n))
      (1 / 20) (3 / 1000000000) ((2 * t + 46) / 1000000000) hQ_abs hsn_r1 hq_err hsin_err
    exact h.trans (by linarith only [])
  have ht2 : |fxVal (Bool.xor qPos csSn.2.1, (((qMag * csSn.2.2) / S) * invSqrt) / S) -
      (-(Q * Real.sin (fxVal th - t * Real.log n)) / Real.sqrt n)| ≤
      ((1 / 20 : ℝ) * (2 * t + 46) + 6) / 1000000000 := by
    have hAC : |-Q * Real.sin (fxVal th - t * Real.log n)| ≤ 1 / 20 := by
      rw [abs_mul, abs_neg]
      exact (_root_.mul_le_mul hQ_abs (Real.abs_sin_le_one _) (abs_nonneg _)
        (by norm_num)).trans (by norm_num)
    have h := signed_mul_err (s := Bool.xor qPos csSn.2.1) (a := (qMag * csSn.2.2) / S)
      (b := invSqrt) (A := -Q * Real.sin (fxVal th - t * Real.log n))
      (B := 1 / Real.sqrt n) (C := 1 / 20) (D := 1) hAC hinv_r1 hsn_neg_err hinv_err
    have hrew : -Q * Real.sin (fxVal th - t * Real.log n) * (1 / Real.sqrt n) =
        -(Q * Real.sin (fxVal th - t * Real.log n)) / Real.sqrt n := by ring
    rw [hrew] at h
    exact h.trans (by linarith only [])
  rw [ratAfeTerm4_def]
  have hsp : (fxVal (csSn.1.1, (((p * csSn.1.2) / S) * invSqrt) / S) +
        fxVal (Bool.xor qPos csSn.2.1, (((qMag * csSn.2.2) / S) * invSqrt) / S)) -
      (P * Real.cos (fxVal th - t * Real.log n) - Q * Real.sin (fxVal th - t * Real.log n)) /
        Real.sqrt n =
      (fxVal (csSn.1.1, (((p * csSn.1.2) / S) * invSqrt) / S) -
        P * Real.cos (fxVal th - t * Real.log n) / Real.sqrt n) +
      (fxVal (Bool.xor qPos csSn.2.1, (((qMag * csSn.2.2) / S) * invSqrt) / S) -
        -(Q * Real.sin (fxVal th - t * Real.log n)) / Real.sqrt n) := by ring
  rw [hsp]
  have hdiv21 := real_div_sub_natDiv_lt_one (21 * m) 10000 (by omega)
  push_cast at hdiv21 ⊢
  have h21 : (2 * t + 51) + ((1 / 20 : ℝ) * (2 * t + 46) + 6) ≤
      (((21 * m) / 10000 : ℕ) : ℝ) + 65 := by dsimp [t]; linarith only [hdiv21]
  calc |(fxVal (csSn.1.1, (((p * csSn.1.2) / S) * invSqrt) / S) -
          P * Real.cos (fxVal th - t * Real.log n) / Real.sqrt n) +
        (fxVal (Bool.xor qPos csSn.2.1, (((qMag * csSn.2.2) / S) * invSqrt) / S) -
          -(Q * Real.sin (fxVal th - t * Real.log n)) / Real.sqrt n)|
      ≤ |fxVal (csSn.1.1, (((p * csSn.1.2) / S) * invSqrt) / S) -
          P * Real.cos (fxVal th - t * Real.log n) / Real.sqrt n| +
        |fxVal (Bool.xor qPos csSn.2.1, (((qMag * csSn.2.2) / S) * invSqrt) / S) -
          -(Q * Real.sin (fxVal th - t * Real.log n)) / Real.sqrt n| := abs_add_le _ _
    _ ≤ (2 * t + 51) / 1000000000 + ((1 / 20 : ℝ) * (2 * t + 46) + 6) / 1000000000 :=
        _root_.add_le_add ht1 ht2
    _ ≤ ((((21 * m) / 10000 : ℕ) : ℝ) + 65) / 1000000000 := by linarith only [h21]

private lemma afeTerm_sound {m n c4 logn invSqrt : ℕ} {th : Bool × ℕ}
    (hm_lo : 100000 ≤ m) (hm_hi : m ≤ 2003000)
    (hth_mag : th.2 ≤ 6000000000000) (hn1 : 1 ≤ n) (hn80 : n ≤ 80)
    (hv : afeEntryValid n (c4, logn, invSqrt)) :
    let tms := afeTerm m (m * m * 1000) c4 logn invSqrt th
    |(fxVal tms.1 + fxVal tms.2) - ratAfeTerm4 ((m : ℝ) / 1000) (fxVal th) n| ≤
      (((21 * m) / 10000 + 65 : ℕ) : ℝ) / 1000000000 := by
  have ⟨hinv_le, hinv_err, _, hlog_err, hlog_le, hc4_err⟩ := afeEntryValid_props hn1 hn80 hv
  have ht_pos : (0 : ℝ) < (m : ℝ) / 1000 := by
    have : (100000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    linarith
  have hang_mag : (fxSignedSub th ((m * logn) / 1000)).2 ≤ 20000000000000 := by
    have htlog_le : (m * logn) / 1000 ≤ 11000000000000 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
    have hsub_le := fxSignedSub_mag_le th ((m * logn) / 1000)
    omega
  have hang_err : |fxVal (fxSignedSub th ((m * logn) / 1000)) -
      (fxVal th - ((m : ℝ) / 1000) * Real.log n)| ≤ (2 * ((m : ℝ) / 1000) + 1) / 1000000000 := by
    rw [fxVal_fxSignedSub, show fxVal th - (((m * logn) / 1000 : ℕ) : ℝ) / 1000000000 -
        (fxVal th - ((m : ℝ) / 1000) * Real.log n) =
        -((((m * logn) / 1000 : ℕ) : ℝ) / 1000000000 - ((m : ℝ) / 1000) * Real.log n) by ring,
      abs_neg]
    have hdiv := abs_natDiv_scale_le (a := m * logn) (b := 1000) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |(((m * logn) / 1000 : ℕ) : ℝ) / 1000000000 -
        ((m : ℝ) / 1000) * ((logn : ℝ) / 1000000000)| ≤ 1 / 1000000000 := by
      have : ((m * logn : ℕ) : ℝ) / (1000 : ℕ) / 1000000000 =
          ((m : ℝ) / 1000) * ((logn : ℝ) / 1000000000) := by push_cast; ring
      rwa [this] at hdiv
    have hmul : |((m : ℝ) / 1000) * ((logn : ℝ) / 1000000000) -
        ((m : ℝ) / 1000) * Real.log n| ≤ 2 * ((m : ℝ) / 1000) / 1000000000 := by
      rw [← mul_sub, abs_mul, abs_of_pos ht_pos]
      calc _ ≤ ((m : ℝ) / 1000) * (2 / 1000000000) := mul_le_mul_of_nonneg_left hlog_err ht_pos.le
        _ = 2 * ((m : ℝ) / 1000) / 1000000000 := by ring
    exact (abs_sub_le _ (((m : ℝ) / 1000) * ((logn : ℝ) / 1000000000)) _).trans (by linarith)
  have hcs_sd := cosSinSigned_sound hang_mag
  have hcs_mag := cosSinSigned_mag_le (fxSignedSub th ((m * logn) / 1000))
  have hcos_err : |fxVal (cosSinSigned (fxSignedSub th ((m * logn) / 1000))).1 -
      Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log n)| ≤
      (2 * ((m : ℝ) / 1000) + 46) / 1000000000 := by
    have h1 := (abs_cos_sub_le (fxVal (fxSignedSub th ((m * logn) / 1000)))
      (fxVal th - ((m : ℝ) / 1000) * Real.log n)).trans hang_err
    exact (abs_sub_le _ (Real.cos (fxVal (fxSignedSub th ((m * logn) / 1000)))) _).trans
      (by linarith [hcs_sd.1])
  have hsin_err : |fxVal (cosSinSigned (fxSignedSub th ((m * logn) / 1000))).2 -
      Real.sin (fxVal th - ((m : ℝ) / 1000) * Real.log n)| ≤
      (2 * ((m : ℝ) / 1000) + 46) / 1000000000 := by
    have h1 := (abs_sin_sub_le (fxVal (fxSignedSub th ((m * logn) / 1000)))
      (fxVal th - ((m : ℝ) / 1000) * Real.log n)).trans hang_err
    exact (abs_sub_le _ (Real.sin (fxVal (fxSignedSub th ((m * logn) / 1000)))) _).trans
      (by linarith [hcs_sd.2])
  dsimp only [afeTerm]
  exact afeTermCore_sound hm_lo hn1 hinv_le hinv_err hc4_err hcs_mag hcos_err hsin_err

private lemma afeSumAux_step_bound {restSum : ℕ × ℕ} {tms : (Bool × ℕ) × (Bool × ℕ)}
    {sRest sTerm err : ℝ} {N : ℕ}
    (hrec : |((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 - sRest| ≤ (N : ℝ) * err)
    (hterm : |(fxVal tms.1 + fxVal tms.2) - sTerm| ≤ err) :
    let pA := cond tms.1.1 (restSum.1 + tms.1.2) restSum.1
    let nA := cond tms.1.1 restSum.2 (restSum.2 + tms.1.2)
    let pn := (cond tms.2.1 (pA + tms.2.2) pA, cond tms.2.1 nA (nA + tms.2.2))
    |((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 - (sTerm + sRest)| ≤ ((N + 1 : ℕ) : ℝ) * err := by
  dsimp only
  have hval : (((cond tms.2.1 (cond tms.1.1 (restSum.1 + tms.1.2) restSum.1 + tms.2.2)
        (cond tms.1.1 (restSum.1 + tms.1.2) restSum.1) : ℕ) : ℝ) -
      ((cond tms.2.1 (cond tms.1.1 restSum.2 (restSum.2 + tms.1.2))
        (cond tms.1.1 restSum.2 (restSum.2 + tms.1.2) + tms.2.2) : ℕ) : ℝ)) / 1000000000 =
      ((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 + (fxVal tms.1 + fxVal tms.2) := by
    rw [cond_sub_step, cond_sub_step]; ring
  rw [hval,
    show (((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 + (fxVal tms.1 + fxVal tms.2)) -
        (sTerm + sRest) =
      (((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 - sRest) +
      ((fxVal tms.1 + fxVal tms.2) - sTerm) by ring]
  calc |(((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 - sRest) +
        ((fxVal tms.1 + fxVal tms.2) - sTerm)|
      ≤ |((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 - sRest| +
        |(fxVal tms.1 + fxVal tms.2) - sTerm| := abs_add_le _ _
    _ ≤ (N : ℝ) * err + err := _root_.add_le_add hrec hterm
    _ = ((N + 1 : ℕ) : ℝ) * err := by push_cast; ring

private lemma afeSumAux_sound {m : ℕ} {th : Bool × ℕ}
    (hm_lo : 100000 ≤ m) (hm_hi : m ≤ 2003000) (hth_mag : th.2 ≤ 6000000000000) :
    ∀ (N n : ℕ) (tab : List (ℕ × ℕ × ℕ)),
      1 ≤ n → n + N ≤ 81 → N ≤ tab.length → checkAfeTabAux n tab = true →
      let pn := afeSumAux m (m * m * 1000) th N tab
      |((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 -
          ∑ k ∈ Finset.Ico n (n + N), ratAfeTerm4 ((m : ℝ) / 1000) (fxVal th) k| ≤
        (N : ℝ) * ((((21 * m) / 10000 + 65 : ℕ) : ℝ) / 1000000000) := by
  intro N
  induction N with
  | zero =>
    intro n tab _ _ _ _
    simp [afeSumAux]
  | succ N ih =>
    intro n tab hn1 hn81 hlen htab
    cases tab with
    | nil => simp at hlen
    | cons e rest =>
      rcases e with ⟨c4, logn, invSqrt⟩
      have ⟨hv, hrest⟩ := checkAfeTabAux_cons htab
      have hrec := ih (n + 1) rest (by omega) (by omega) (by simpa using hlen) hrest
      have hterm := afeTerm_sound hm_lo hm_hi hth_mag hn1 (by omega) hv
      have hsum_split : ∑ k ∈ Finset.Ico n (n + (N + 1)),
            ratAfeTerm4 ((m : ℝ) / 1000) (fxVal th) k =
          ratAfeTerm4 ((m : ℝ) / 1000) (fxVal th) n +
            ∑ k ∈ Finset.Ico (n + 1) (n + 1 + N), ratAfeTerm4 ((m : ℝ) / 1000) (fxVal th) k := by
        rw [show n + (N + 1) = n + 1 + N by omega,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : n < n + 1 + N)]
      dsimp only [afeSumAux]
      rw [hsum_split]
      exact afeSumAux_step_bound hrec hterm

private lemma hardyZ_sign_of_checkAfeCore {m N sqt invSqrtN : ℕ} {wantPos : Bool}
    {th : Bool × ℕ} {pn : ℕ × ℕ}
    (hm_lo : 100000 ≤ m) (hN1 : 1 ≤ N) (hsqt1 : 1 ≤ sqt) (hsqt_le : sqt * sqt ≤ 1000 * m)
    (hth_sd : |fxVal th - riemannSiegelTheta ((m : ℝ) / 1000)| ≤
      ((((200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 : ℕ) : ℝ) / 1000000000))
    (hsum : |((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 -
        ∑ k ∈ Finset.Icc 1 N, ratAfeTerm4 ((m : ℝ) / 1000) (fxVal th) k| ≤
      (N : ℝ) * ((((21 * m) / 10000 + 65 : ℕ) : ℝ) / 1000000000))
    (hinvN_hi : 1 / Real.sqrt N ≤ ((invSqrtN + 1 : ℕ) : ℝ) / 1000000000)
    (hok : checkAfeCore m N wantPos sqt pn invSqrtN = true) :
    if wantPos then 0 < hardyZ ((m : ℝ) / 1000) else hardyZ ((m : ℝ) / 1000) < 0 := by
  set t : ℝ := (m : ℝ) / 1000
  have ht_ge : 100 ≤ t := by dsimp [t]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hm_lo
  have ht_pos : 0 < t := by linarith
  have hrat := abs_hardyZ_sub_ratAfe_le hN1 ht_ge (fxVal th)
  set thErr := (200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10
  have he1 : 110 / t ^ (3 / 2 : ℝ) ≤
      ((110000000000000000 / (m * sqt) + 1 : ℕ) : ℝ) / 1000000000 := by
    have hsqt_r : (sqt : ℝ) / 1000 ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by positivity) ht_pos.le]
      have hle : ((sqt * sqt : ℕ) : ℝ) ≤ ((1000 * m : ℕ) : ℝ) := by exact_mod_cast hsqt_le
      dsimp [t]; push_cast at hle; nlinarith only [hle]
    have ht32 : t * ((sqt : ℝ) / 1000) ≤ t ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left hsqt_r ht_pos.le
    have hd1 := real_div_sub_natDiv_lt_one 110000000000000000 (m * sqt) (by positivity)
    calc 110 / t ^ (3 / 2 : ℝ) ≤ 110 / (t * ((sqt : ℝ) / 1000)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) ht32
      _ = ((110000000000000000 : ℝ) / ((m * sqt : ℕ) : ℝ)) / 1000000000 := by
          dsimp [t]; push_cast
          field_simp [show (m : ℝ) ≠ 0 by positivity, show (sqt : ℝ) ≠ 0 by positivity]; ring
      _ ≤ ((110000000000000000 / (m * sqt) + 1 : ℕ) : ℝ) / 1000000000 :=
          div_le_div_of_nonneg_right (by push_cast at hd1 ⊢; linarith) (by norm_num)
  have he2 : t ^ 2 / (60 * (N : ℝ) ^ (7 / 2 : ℝ)) ≤
      (((m * m * (invSqrtN + 1)) / (60000000 * N * N * N) + 1 : ℕ) : ℝ) / 1000000000 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hN72 : (N : ℝ) ^ (7 / 2 : ℝ) = (N : ℝ) ^ 3 * Real.sqrt N := by
      rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hNpos,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hN72]
    have hd2 := real_div_sub_natDiv_lt_one (m * m * (invSqrtN + 1))
      (60000000 * N * N * N) (by positivity)
    calc t ^ 2 / (60 * ((N : ℝ) ^ 3 * Real.sqrt N))
        = t ^ 2 / (60 * (N : ℝ) ^ 3) * (1 / Real.sqrt N) := by ring
      _ ≤ t ^ 2 / (60 * (N : ℝ) ^ 3) * (((invSqrtN + 1 : ℕ) : ℝ) / 1000000000) :=
          mul_le_mul_of_nonneg_left hinvN_hi (by positivity)
      _ = (((m * m * (invSqrtN + 1) : ℕ) : ℝ) /
            ((60000000 * N * N * N : ℕ) : ℝ)) / 1000000000 := by
          dsimp [t]; push_cast; field_simp [hNpos.ne']; ring
      _ ≤ (((m * m * (invSqrtN + 1)) / (60000000 * N * N * N) + 1 : ℕ) : ℝ) / 1000000000 :=
          div_le_div_of_nonneg_right (by push_cast at hd2 ⊢; linarith) (by norm_num)
  have he3 : (21 / 10 : ℝ) * (N : ℝ) * |fxVal th - riemannSiegelTheta t| ≤
      (((21 * N * thErr) / 10 + 1 : ℕ) : ℝ) / 1000000000 := by
    have hd3 := real_div_sub_natDiv_lt_one (21 * N * thErr) 10 (by omega)
    calc _ ≤ (21 / 10 : ℝ) * (N : ℝ) * ((thErr : ℝ) / 1000000000) :=
          mul_le_mul_of_nonneg_left hth_sd (by positivity)
      _ = (((21 * N * thErr : ℕ) : ℝ) / 10) / 1000000000 := by push_cast; ring
      _ ≤ (((21 * N * thErr) / 10 + 1 : ℕ) : ℝ) / 1000000000 :=
          div_le_div_of_nonneg_right (by push_cast at hd3 ⊢; linarith) (by norm_num)
  have hsum2 : |(2 * (pn.1 : ℝ) - 2 * (pn.2 : ℝ)) / 1000000000 - ratAfe4 N t (fxVal th)| ≤
      ((2 * N * ((21 * m) / 10000 + 65) : ℕ) : ℝ) / 1000000000 := by
    rw [ratAfe4_def,
      show (2 * (pn.1 : ℝ) - 2 * (pn.2 : ℝ)) / 1000000000 -
          2 * ∑ n ∈ Finset.Icc 1 N, ratAfeTerm4 t (fxVal th) n =
        2 * (((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 -
          ∑ n ∈ Finset.Icc 1 N, ratAfeTerm4 t (fxVal th) n) by ring,
      abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans ?_
    push_cast; linarith
  set thErr' := 10 + ((200000 * 1000000000) / (m * m) + (3 * m) / 1000)
  set errTot :=
    2 * N * (65 + (21 * m) / 10000) +
    ((1 + (21 * N * thErr') / 10) +
      ((1 + 110000000000000000 / (m * sqt)) +
        (1 + (m * m * (1 + invSqrtN)) / (60000000 * N * N * N))))
  have htot : |hardyZ t - (2 * (pn.1 : ℝ) - 2 * (pn.2 : ℝ)) / 1000000000| ≤
      (errTot : ℝ) / 1000000000 := by
    have hsp : hardyZ t - (2 * (pn.1 : ℝ) - 2 * (pn.2 : ℝ)) / 1000000000 =
        (hardyZ t - ratAfe4 N t (fxVal th)) -
        ((2 * (pn.1 : ℝ) - 2 * (pn.2 : ℝ)) / 1000000000 - ratAfe4 N t (fxVal th)) := by ring
    rw [hsp]
    refine (abs_sub _ _).trans ?_
    have hth_eq : thErr' = thErr := by dsimp only [thErr', thErr]; omega
    have heq_tot : errTot =
        (110000000000000000 / (m * sqt) + 1) +
        ((m * m * (invSqrtN + 1)) / (60000000 * N * N * N) + 1) +
        ((21 * N * thErr) / 10 + 1) +
        2 * N * ((21 * m) / 10000 + 65) := by
      dsimp only [errTot]
      rw [hth_eq, Nat.add_comm 1 invSqrtN, Nat.add_comm 65]
      ring
    have hrhs : (errTot : ℝ) / 1000000000 =
        ((110000000000000000 / (m * sqt) + 1 : ℕ) : ℝ) / 1000000000 +
        (((m * m * (invSqrtN + 1)) / (60000000 * N * N * N) + 1 : ℕ) : ℝ) / 1000000000 +
        (((21 * N * thErr) / 10 + 1 : ℕ) : ℝ) / 1000000000 +
        ((2 * N * ((21 * m) / 10000 + 65) : ℕ) : ℝ) / 1000000000 := by
      rw [heq_tot]; push_cast; ring
    linarith
  dsimp only [checkAfeCore] at hok
  cases wantPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : errTot + 2 * pn.1 < 2 * pn.2 := blt_true hok
    have hlt_r : (errTot : ℝ) + 2 * (pn.1 : ℝ) < 2 * (pn.2 : ℝ) := by exact_mod_cast hlt
    linarith [(abs_le.mp htot).2]
  · simp only [↓reduceIte]
    have hlt : errTot + 2 * pn.2 < 2 * pn.1 := blt_true hok
    have hlt_r : (errTot : ℝ) + 2 * (pn.2 : ℝ) < 2 * (pn.1 : ℝ) := by exact_mod_cast hlt
    linarith [(abs_le.mp htot).1]

/-- Soundness of `checkAfePoint` for the sign of `hardyZ (m / 1000)`. -/
theorem hardyZ_sign_of_checkAfePoint {m N : ℕ} {wantPos : Bool} {sqt : ℕ}
    (hok : checkAfePoint m N wantPos sqt = true) :
    if wantPos then 0 < hardyZ ((m : ℝ) / 1000) else hardyZ ((m : ℝ) / 1000) < 0 := by
  dsimp only [checkAfePoint] at hok
  rcases Bool.eq_false_or_eq_true (Nat.ble 100000 m) with h1 | h1
  · rw [h1] at hok
    rcases Bool.eq_false_or_eq_true (Nat.ble m 2003000) with h2 | h2
    · rw [h2] at hok
      rcases Bool.eq_false_or_eq_true (Nat.ble 1 N) with h3 | h3
      · rw [h3] at hok
        rcases Bool.eq_false_or_eq_true (Nat.ble N 80) with h4 | h4
        · rw [h4] at hok
          rcases Bool.eq_false_or_eq_true (Nat.ble 1 sqt) with h5 | h5
          · rw [h5] at hok
            rcases Bool.eq_false_or_eq_true (Nat.ble (sqt * sqt) (1000 * m)) with h6 | h6
            · rw [h6] at hok
              have hm_lo : 100000 ≤ m := ble_true h1
              have hm_hi : m ≤ 2003000 := ble_true h2
              have hN1 : 1 ≤ N := ble_true h3
              have hN80 : N ≤ 80 := ble_true h4
              have hsqt1 : 1 ≤ sqt := ble_true h5
              have hsqt_le : sqt * sqt ≤ 1000 * m := ble_true h6
              have hth_sd := thetaFix_sound (by omega : 13500 ≤ m) hm_hi
              have hth_mag := thetaFix_mag_le (by omega : 13500 ≤ m) hm_hi
              have hsum : |(((afeSumSplit m (m * m * 1000) (thetaFix m) N).1 : ℝ) -
                    ((afeSumSplit m (m * m * 1000) (thetaFix m) N).2 : ℝ)) / 1000000000 -
                    ∑ k ∈ Finset.Icc 1 N, ratAfeTerm4 ((m : ℝ) / 1000) (fxVal (thetaFix m)) k| ≤
                  (N : ℝ) * ((((21 * m) / 10000 + 65 : ℕ) : ℝ) / 1000000000) := by
                dsimp only [afeSumSplit]
                rcases Bool.eq_false_or_eq_true (Nat.ble N 40) with h40 | h40
                · rw [h40]
                  have h := afeSumAux_sound hm_lo hm_hi hth_mag N 1 afeTab (le_refl 1) (by omega)
                    (by rw [afeTab_length]; exact hN80) afeTab_ok
                  rwa [show Finset.Ico 1 (1 + N) = Finset.Icc 1 N by
                    ext k; simp [Finset.mem_Ico, Finset.mem_Icc]; omega] at h
                · rw [h40]
                  have hgt40 : 40 < N := by
                    by_contra hle; push Not at hle
                    have ht : Nat.ble N 40 = true := Nat.ble_eq.mpr hle
                    rw [ht] at h40; cases h40
                  have hs1 := afeSumAux_sound hm_lo hm_hi hth_mag 40 1 afeTab (le_refl 1)
                    (by omega) (by rw [afeTab_length]; omega) afeTab_ok
                  have hs2 := afeSumAux_sound hm_lo hm_hi hth_mag (N - 40) 41 afeTabTail40
                    (by omega) (by omega) (by rw [afeTabTail40_length]; omega) afeTabTail40_ok
                  have hsplit : ∑ k ∈ Finset.Icc 1 N,
                        ratAfeTerm4 ((m : ℝ) / 1000) (fxVal (thetaFix m)) k =
                      (∑ k ∈ Finset.Ico 1 (1 + 40),
                        ratAfeTerm4 ((m : ℝ) / 1000) (fxVal (thetaFix m)) k) +
                      ∑ k ∈ Finset.Ico 41 (41 + (N - 40)),
                        ratAfeTerm4 ((m : ℝ) / 1000) (fxVal (thetaFix m)) k := by
                    rw [show Finset.Icc 1 N = Finset.Ico 1 (41 + (N - 40)) by
                      ext k; simp [Finset.mem_Icc, Finset.mem_Ico]; omega,
                      show (1 + 40 : ℕ) = 41 by norm_num]
                    exact (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 41)
                      (by omega : 41 ≤ 41 + (N - 40))).symm
                  rw [hsplit]
                  set a1 := afeSumAux m (m * m * 1000) (thetaFix m) 40 afeTab
                  set a2 := afeSumAux m (m * m * 1000) (thetaFix m) (N - 40) afeTabTail40
                  have hrew : ((((a1.1 + a2.1 : ℕ) : ℝ) - ((a1.2 + a2.2 : ℕ) : ℝ)) / 1000000000) -
                      ((∑ k ∈ Finset.Ico 1 (1 + 40),
                          ratAfeTerm4 ((m : ℝ) / 1000) (fxVal (thetaFix m)) k) +
                        ∑ k ∈ Finset.Ico 41 (41 + (N - 40)),
                          ratAfeTerm4 ((m : ℝ) / 1000) (fxVal (thetaFix m)) k) =
                      ((((a1.1 : ℝ) - (a1.2 : ℝ)) / 1000000000) -
                        ∑ k ∈ Finset.Ico 1 (1 + 40),
                          ratAfeTerm4 ((m : ℝ) / 1000) (fxVal (thetaFix m)) k) +
                      ((((a2.1 : ℝ) - (a2.2 : ℝ)) / 1000000000) -
                        ∑ k ∈ Finset.Ico 41 (41 + (N - 40)),
                          ratAfeTerm4 ((m : ℝ) / 1000) (fxVal (thetaFix m)) k) := by
                    push_cast; ring
                  rw [hrew]
                  refine (abs_add_le _ _).trans ?_
                  have hN_cast : (40 : ℝ) + ((N - 40 : ℕ) : ℝ) = (N : ℝ) := by
                    exact_mod_cast (by omega : 40 + (N - 40) = N)
                  dsimp only at hs1 hs2
                  rw [show ((40 : ℕ) : ℝ) = 40 by norm_num] at hs1
                  rw [← hN_cast, add_mul]
                  exact _root_.add_le_add hs1 hs2
              have hinvN_hi : 1 / Real.sqrt N ≤
                  (((match Nat.ble N 40 with
                    | true => (getEntry (N - 1) afeTab).2.2
                    | false => (getEntry (N - 41) afeTabTail40).2.2) + 1 : ℕ) : ℝ) /
                    1000000000 := by
                rcases Bool.eq_false_or_eq_true (Nat.ble N 40) with h40 | h40
                · rw [h40]
                  have hN_ent := getEntry_valid (N - 1) 1 afeTab afeTab_ok
                    (by rw [afeTab_length]; omega)
                  rw [show 1 + (N - 1) = N by omega] at hN_ent
                  exact (afeEntryValid_props hN1 hN80 hN_ent).2.2.1
                · rw [h40]
                  have hgt40 : 40 < N := by
                    by_contra hle; push Not at hle
                    have ht : Nat.ble N 40 = true := Nat.ble_eq.mpr hle
                    rw [ht] at h40; cases h40
                  have hN_ent := getEntry_valid (N - 41) 41 afeTabTail40 afeTabTail40_ok
                    (by rw [afeTabTail40_length]; omega)
                  rw [show 41 + (N - 41) = N by omega] at hN_ent
                  exact (afeEntryValid_props hN1 hN80 hN_ent).2.2.1
              exact hardyZ_sign_of_checkAfeCore hm_lo hN1 hsqt1 hsqt_le hth_sd hsum hinvN_hi hok
            · rw [h6] at hok; cases hok
          · rw [h5] at hok; cases hok
        · rw [h4] at hok; cases hok
      · rw [h3] at hok; cases hok
    · rw [h2] at hok; cases hok
  · rw [h1] at hok; cases hok

/-- Soundness of `checkAfeChunk` for every point in a verified chunk. -/
theorem hardyZ_sign_of_checkAfeChunk : ∀ (pts : List (ℕ × ℕ × Bool × ℕ)),
    checkAfeChunk pts = true →
    ∀ pt ∈ pts,
      if pt.2.2.1 then 0 < hardyZ ((pt.1 : ℝ) / 1000) else hardyZ ((pt.1 : ℝ) / 1000) < 0 := by
  intro pts
  induction pts with
  | nil => intro _ pt hmem; cases hmem
  | cons pt rest ih =>
    intro hok q hq
    rcases pt with ⟨m, N, b, sqt⟩
    dsimp [checkAfeChunk] at hok
    rcases Bool.eq_false_or_eq_true (checkAfePoint m N b sqt) with h1 | h1
    · rw [h1] at hok
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hardyZ_sign_of_checkAfePoint h1
      · exact ih hok q hmem
    · rw [h1] at hok; cases hok


end Nat.ExplicitPrimeAbundancy
