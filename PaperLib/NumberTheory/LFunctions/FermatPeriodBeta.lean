module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-!
# Euler–Beta Period Integrals and Cyclotomic CM Types on Fermat Curve Quotients

Algebraic and analytic theory of Euler–Beta period integrals, Gamma reflection products, and
cyclotomic CM types attached to quotients of the Fermat curve $u^m + v^m = 1$ ($m \ge 3$),
following B. H. Gross (1978, with an appendix by D. E. Rohrlich, *Invent. Math.* **45**, 193–211,
Theorems 1–2) and P. Colmez (1993, *Ann. of Math.* (2) **138**, 625–683, Section II.2):
1. `FermatExponentTriple`, `IsProperFermatTriple`, `IsPrimitiveFermatTriple`, `thirdExponent`,
   `swapFermatTriple`, `rotateFermatTriple`, and `fermatQuotientDim` ($\varphi(m) / 2$).
2. `zmodUnitsFinset`, `unitResidue`, `fermatFrac`, `fermatCmType`, `conjUnitsFinset`, dihedral
   $S_3$ invariance, disjoint conjugation partition, and half-totient cardinality.
3. `fermatPowerKernel`, `fermatPowerIntegral`, sharp convergence iff $0 < a \wedge 0 < b$, power
   substitution $t = u^p$, `fermatPeriodIntegral`, `fermatBetaPeriod`, `complexFermatPeriod`,
   three-Gamma and reflection formulas, `conjugateFermatPeriod`, `fermatLogPeriod`, and
   `cmLogPeriodSum`, plus Chowla–Selberg formulas ($m = 3, 4, 6$), examples, and sharpness.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Set
open scoped Real Topology

namespace NumberTheory.LFunctions.FermatPeriodBeta

/-! ### 1. Fermat Exponent Triples, $S_3$ Homogeneous Symmetries, and Quotient Dimension -/

/-- Degree and differential exponent triple `(m, r, s)` indexing `ω_{r, s}` on `u^m + v^m = 1`. -/
structure FermatExponentTriple where
  /-- Degree `m` of the Fermat curve `u ^ m + v ^ m = 1`. -/
  deg : ℕ
  /-- First differential exponent `r` associated with `u`. -/
  expR : ℕ
  /-- Second differential exponent `s` associated with `v`. -/
  expS : ℕ

/-- Holomorphicity predicate (`3 ≤ m`, `0 < r`, `0 < s`, `r + s < m`) on `FermatExponentTriple`. -/
def IsProperFermatTriple (T : FermatExponentTriple) : Prop :=
  3 ≤ T.deg ∧ 0 < T.expR ∧ 0 < T.expS ∧ T.expR + T.expS < T.deg

/-- Definitional equivalence for `IsProperFermatTriple`. -/
theorem isProperFermatTriple_iff (T : FermatExponentTriple) :
    IsProperFermatTriple T ↔ 3 ≤ T.deg ∧ 0 < T.expR ∧ 0 < T.expS ∧ T.expR + T.expS < T.deg :=
  Iff.rfl

/-- Primitivity predicate on a proper Fermat triple requiring `gcd(gcd(r, s), m) = 1`. -/
def IsPrimitiveFermatTriple (T : FermatExponentTriple) : Prop :=
  IsProperFermatTriple T ∧ Nat.Coprime (Nat.gcd T.expR T.expS) T.deg

/-- Definitional equivalence for `IsPrimitiveFermatTriple`. -/
theorem isPrimitiveFermatTriple_iff (T : FermatExponentTriple) :
    IsPrimitiveFermatTriple T ↔
      IsProperFermatTriple T ∧ Nat.Coprime (Nat.gcd T.expR T.expS) T.deg := Iff.rfl

/-- Every primitive Fermat triple is a proper Fermat triple. -/
theorem isProperFermatTriple_of_primitive {T : FermatExponentTriple}
    (hT : IsPrimitiveFermatTriple T) : IsProperFermatTriple T := hT.1

/-- For proper `T`, `T.deg` divides none of `T.expR`, `T.expS`, or `T.expR + T.expS`. -/
theorem not_deg_dvd_exponents_of_proper {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    ¬ T.deg ∣ T.expR ∧ ¬ T.deg ∣ T.expS ∧ ¬ T.deg ∣ (T.expR + T.expS) := by
  rcases hT with ⟨_, hr, hs, hrs⟩
  exact ⟨Nat.not_dvd_of_pos_of_lt hr (by omega), Nat.not_dvd_of_pos_of_lt hs (by omega),
    Nat.not_dvd_of_pos_of_lt (by omega) hrs⟩

/-- Complementary homogeneous exponent `t = m - r - s` on `X ^ m + Y ^ m + Z ^ m = 0`. -/
def thirdExponent (T : FermatExponentTriple) : ℕ := T.deg - T.expR - T.expS

/-- Simp evaluation of `thirdExponent` on `⟨m, r, s⟩`. -/
@[scoped simp]
theorem thirdExponent_mk (m r s : ℕ) : thirdExponent ⟨m, r, s⟩ = m - r - s := rfl

/-- Homogeneous sum law `r + s + (m - r - s) = m` when `r + s ≤ m`. -/
theorem add_thirdExponent_eq_deg {T : FermatExponentTriple} (hle : T.expR + T.expS ≤ T.deg) :
    T.expR + T.expS + thirdExponent T = T.deg := by
  unfold thirdExponent
  omega

/-- Bounds `0 < thirdExponent T ∧ thirdExponent T < T.deg` for any proper Fermat triple. -/
theorem thirdExponent_pos_and_lt {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    0 < thirdExponent T ∧ thirdExponent T < T.deg := by
  rcases hT with ⟨_, hr, hs, hrs⟩
  unfold thirdExponent
  omega

/-- Coordinate-swap involution `(m, r, s) ↦ (m, s, r)` on `FermatExponentTriple`. -/
def swapFermatTriple (T : FermatExponentTriple) : FermatExponentTriple := ⟨T.deg, T.expS, T.expR⟩

/-- `swapFermatTriple` is an involution on `FermatExponentTriple`. -/
@[scoped simp]
theorem swapFermatTriple_involutive (T : FermatExponentTriple) :
    swapFermatTriple (swapFermatTriple T) = T := by
  cases T
  rfl

/-- `thirdExponent` is invariant under `swapFermatTriple`. -/
theorem thirdExponent_swap (T : FermatExponentTriple) :
    thirdExponent (swapFermatTriple T) = thirdExponent T := by
  cases T with
  | mk m r s =>
    simp only [swapFermatTriple, thirdExponent_mk]
    omega

/-- `IsProperFermatTriple` is invariant under `swapFermatTriple`. -/
theorem isProperFermatTriple_swap_iff (T : FermatExponentTriple) :
    IsProperFermatTriple (swapFermatTriple T) ↔ IsProperFermatTriple T := by
  unfold IsProperFermatTriple swapFermatTriple
  dsimp only
  exact ⟨fun ⟨hm, hs, hr, hsr⟩ ↦ ⟨hm, hr, hs, by omega⟩,
    fun ⟨hm, hr, hs, hrs⟩ ↦ ⟨hm, hs, hr, by omega⟩⟩

/-- `IsPrimitiveFermatTriple` is invariant under `swapFermatTriple`. -/
theorem isPrimitiveFermatTriple_swap_iff (T : FermatExponentTriple) :
    IsPrimitiveFermatTriple (swapFermatTriple T) ↔ IsPrimitiveFermatTriple T := by
  rw [isPrimitiveFermatTriple_iff, isPrimitiveFermatTriple_iff, isProperFermatTriple_swap_iff]
  unfold swapFermatTriple
  dsimp only
  rw [Nat.gcd_comm]

/-- Cyclic three-fold projective symmetry `(m, r, s) ↦ (m, s, m - r - s)`. -/
def rotateFermatTriple (T : FermatExponentTriple) : FermatExponentTriple :=
  ⟨T.deg, T.expS, thirdExponent T⟩

/-- For `r + s ≤ m`, the third exponent of `rotateFermatTriple T` recovers `T.expR`. -/
theorem thirdExponent_rotate {T : FermatExponentTriple} (hle : T.expR + T.expS ≤ T.deg) :
    thirdExponent (rotateFermatTriple T) = T.expR := by
  cases T with
  | mk m r s =>
    dsimp only at hle
    simp only [rotateFermatTriple, thirdExponent_mk]
    omega

/-- Order-three cyclic law `rotate^[3] T = T` on homogeneous Fermat triples (`r + s ≤ m`). -/
theorem rotateFermatTriple_three {T : FermatExponentTriple} (hle : T.expR + T.expS ≤ T.deg) :
    rotateFermatTriple (rotateFermatTriple (rotateFermatTriple T)) = T := by
  cases T with
  | mk m r s =>
    dsimp only at hle
    simp only [rotateFermatTriple, thirdExponent_mk]
    congr 1
    · omega
    · omega

/-- Dihedral $S_3$ relation `rotate (swap (rotate T)) = swap T` for `r + s ≤ m`. -/
theorem rotate_swap_rotate_eq_swap {T : FermatExponentTriple} (hle : T.expR + T.expS ≤ T.deg) :
    rotateFermatTriple (swapFermatTriple (rotateFermatTriple T)) = swapFermatTriple T := by
  cases T with
  | mk m r s =>
    dsimp only at hle
    simp only [rotateFermatTriple, swapFermatTriple, thirdExponent_mk]
    congr 1
    omega

/-- `rotateFermatTriple` preserves `IsProperFermatTriple`. -/
theorem isProperFermatTriple_rotate {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    IsProperFermatTriple (rotateFermatTriple T) := by
  rcases hT with ⟨hm, hr, hs, hrs⟩
  unfold IsProperFermatTriple rotateFermatTriple thirdExponent
  dsimp only
  exact ⟨hm, hs, by omega, by omega⟩

/-- Helper gcd invariance `gcd(gcd(s, m - r - s), m) = gcd(gcd(r, s), m)` when `r + s ≤ m`. -/
private theorem gcd_rotate_eq {m r s : ℕ} (hle : r + s ≤ m) :
    Nat.gcd (Nat.gcd s (m - r - s)) m = Nat.gcd (Nat.gcd r s) m := by
  apply Nat.dvd_antisymm
  · have hdvd_s := (Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_left s (m - r - s))
    have hdvd_t := (Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_right s (m - r - s))
    have hdvd_m : Nat.gcd (Nat.gcd s (m - r - s)) m ∣ m := Nat.gcd_dvd_right _ m
    refine Nat.dvd_gcd (Nat.dvd_gcd ?_ hdvd_s) hdvd_m
    have heq : r = m - (s + (m - r - s)) := by omega
    conv_rhs => rw [heq]
    exact Nat.dvd_sub hdvd_m (Nat.dvd_add hdvd_s hdvd_t)
  · have hdvd_r := (Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_left r s)
    have hdvd_s := (Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_right r s)
    have hdvd_m : Nat.gcd (Nat.gcd r s) m ∣ m := Nat.gcd_dvd_right _ m
    refine Nat.dvd_gcd (Nat.dvd_gcd hdvd_s ?_) hdvd_m
    have heq : m - r - s = m - (r + s) := by omega
    conv_rhs => rw [heq]
    exact Nat.dvd_sub hdvd_m (Nat.dvd_add hdvd_r hdvd_s)

/-- `rotateFermatTriple` preserves `IsPrimitiveFermatTriple`. -/
theorem isPrimitiveFermatTriple_rotate {T : FermatExponentTriple}
    (hT : IsPrimitiveFermatTriple T) : IsPrimitiveFermatTriple (rotateFermatTriple T) := by
  refine ⟨isProperFermatTriple_rotate hT.1, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  unfold rotateFermatTriple thirdExponent
  dsimp only
  rw [gcd_rotate_eq (Nat.le_of_lt hT.1.2.2.2)]
  exact hT.2.gcd_eq_one

/-- Abelian variety dimension `φ(m) / 2` of a primitive Fermat quotient `A_{r, s, m}` (`m ≥ 3`). -/
def fermatQuotientDim (m : ℕ) : ℕ := Nat.totient m / 2

/-- For `m ≥ 3`, `2 * fermatQuotientDim m = Nat.totient m`. -/
theorem two_mul_fermatQuotientDim {m : ℕ} (hm : 3 ≤ m) :
    2 * fermatQuotientDim m = Nat.totient m := by
  unfold fermatQuotientDim
  obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < m)
  omega

/-- For `m ≥ 3`, the primitive Fermat quotient dimension `φ(m) / 2` is strictly positive. -/
theorem fermatQuotientDim_pos {m : ℕ} (hm : 3 ≤ m) : 0 < fermatQuotientDim m := by
  have htot : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
  have h2 := two_mul_fermatQuotientDim hm
  omega

/-! ### 2. Cyclotomic CM Types $\Phi_{r, s} \subseteq (\mathbb{Z}/m\mathbb{Z})^\times$ -/

/-- Canonical finite set of all units in `(ZMod m)ˣ` for `m ≥ 1` (and `∅` at `m = 0`). -/
def zmodUnitsFinset : (m : ℕ) → Finset (ZMod m)ˣ
  | 0 => ∅
  | _ + 1 => Finset.univ

/-- Every unit `k : (ZMod m)ˣ` belongs to `zmodUnitsFinset m` whenever `1 ≤ m`. -/
theorem mem_zmodUnitsFinset {m : ℕ} (hm : 1 ≤ m) (k : (ZMod m)ˣ) : k ∈ zmodUnitsFinset m := by
  cases m with
  | zero => omega
  | succ n => exact Finset.mem_univ k

/-- For `m ≥ 1`, `(zmodUnitsFinset m).card = Nat.totient m`. -/
theorem card_zmodUnitsFinset {m : ℕ} (hm : 1 ≤ m) : (zmodUnitsFinset m).card = Nat.totient m := by
  cases m with
  | zero => omega
  | succ n => exact ZMod.card_units_eq_totient (n + 1)

/-- Canonical integer lift `⟨k⟩_m ∈ {1, ..., m - 1}` (for `m ≥ 2`) of a unit `k : (ZMod m)ˣ`. -/
def unitResidue {m : ℕ} (k : (ZMod m)ˣ) : ℕ := ZMod.val (k : ZMod m)

/-- For `m ≥ 2`, the identity unit `1 : (ZMod m)ˣ` lifts to `1`. -/
theorem unitResidue_one {m : ℕ} (hm : 2 ≤ m) : unitResidue (1 : (ZMod m)ˣ) = 1 := by
  cases m with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m' =>
      unfold unitResidue
      rw [Units.val_one]
      exact @ZMod.val_one (m' + 2) ⟨by omega⟩

/-- For `m ≥ 2`, `0 < unitResidue k ∧ unitResidue k < m`. -/
theorem unitResidue_pos_and_lt {m : ℕ} (hm : 2 ≤ m) (k : (ZMod m)ˣ) :
    0 < unitResidue k ∧ unitResidue k < m := by
  cases m with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m' =>
      unfold unitResidue
      refine ⟨?_, ZMod.val_lt (k : ZMod (m' + 2))⟩
      have hnt : Nontrivial (ZMod (m' + 2)) := ZMod.nontrivial_iff.mpr (by omega)
      exact Nat.pos_of_ne_zero fun hval ↦ Units.ne_zero k ((ZMod.val_eq_zero _).mp hval)

/-- Negation formula `unitResidue (-k) = m - unitResidue k` for `m ≥ 2`. -/
theorem unitResidue_neg {m : ℕ} (hm : 2 ≤ m) (k : (ZMod m)ˣ) :
    unitResidue (-k) = m - unitResidue k := by
  cases m with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m' =>
      unfold unitResidue
      rw [Units.val_neg, ZMod.neg_val]
      have hnt : Nontrivial (ZMod (m' + 2)) := ZMod.nontrivial_iff.mpr (by omega)
      simp [Units.ne_zero k]

/-- For `m ≥ 3`, complex conjugation `-1 ∈ (ZMod m)ˣ` acts freely on `(ZMod m)ˣ`: `-k ≠ k`. -/
theorem neg_unit_ne_self {m : ℕ} (hm : 3 ≤ m) (k : (ZMod m)ˣ) : -k ≠ k := by
  intro heq
  have hval : ((-k : (ZMod m)ˣ) : ZMod m) = (k : ZMod m) := congrArg Units.val heq
  rw [Units.val_neg] at hval
  have hsum : (k : ZMod m) + (k : ZMod m) = 0 :=
    (congrArg (fun x : ZMod m ↦ x + (k : ZMod m)) hval.symm).trans (neg_add_cancel _)
  have htwo : ((2 : ℕ) : ZMod m) * (k : ZMod m) = 0 := by
    rw [Nat.cast_ofNat, two_mul]
    exact hsum
  have htwo_zero : ((2 : ℕ) : ZMod m) = 0 := by
    calc
      ((2 : ℕ) : ZMod m) = ((2 : ℕ) : ZMod m) * ((k : ZMod m) * ↑k⁻¹) := by simp
      _ = (((2 : ℕ) : ZMod m) * (k : ZMod m)) * ↑k⁻¹ := by ring
      _ = 0 := by rw [htwo, zero_mul]
  have hle : m ≤ 2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 m).mp htwo_zero)
  omega

/-- Normalized cyclotomic fractional part `⟨k a / m⟩ = ((⟨k⟩_m * a) mod m) / m ∈ ℚ ∩ [0, 1)`. -/
def fermatFrac {m : ℕ} (k : (ZMod m)ˣ) (a : ℕ) : ℚ := (((unitResidue k * a) % m : ℕ) : ℚ) / (m : ℚ)

/-- Modular residue identification `(unitResidue k * a) % m = ZMod.val (k * a)` for `1 ≤ m`. -/
theorem mul_mod_eq_zmod_val {m : ℕ} (hm : 1 ≤ m) (k : (ZMod m)ˣ) (a : ℕ) :
    (unitResidue k * a) % m = ZMod.val ((k : ZMod m) * (a : ZMod m)) := by
  cases m with
  | zero => omega
  | succ n =>
    unfold unitResidue
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]

/-- When `1 ≤ m` and `¬ m ∣ a`, `(unitResidue k * a) % m` is strictly positive. -/
theorem mul_mod_pos_of_not_dvd {m : ℕ} (hm : 1 ≤ m) (k : (ZMod m)ˣ) {a : ℕ} (ha : ¬ m ∣ a) :
    0 < (unitResidue k * a) % m := by
  cases m with
  | zero => omega
  | succ n =>
    rw [mul_mod_eq_zmod_val hm]
    have ha_ne : ((a : ℕ) : ZMod (n + 1)) ≠ 0 :=
      fun h0 ↦ ha ((ZMod.natCast_eq_zero_iff a (n + 1)).mp h0)
    have hprod_ne : (k : ZMod (n + 1)) * (a : ZMod (n + 1)) ≠ 0 := by
      intro hp
      apply ha_ne
      calc
        ((a : ℕ) : ZMod (n + 1)) = (↑k⁻¹ * (k : ZMod (n + 1))) * (a : ZMod (n + 1)) := by simp
        _ = ↑k⁻¹ * ((k : ZMod (n + 1)) * (a : ZMod (n + 1))) := by ring
        _ = 0 := by rw [hp, mul_zero]
    exact Nat.pos_of_ne_zero fun hv ↦ hprod_ne ((ZMod.val_eq_zero _).mp hv)

/-- Strict bounds `0 < fermatFrac k a ∧ fermatFrac k a < 1` whenever `1 ≤ m` and `¬ m ∣ a`. -/
theorem fermatFrac_pos_and_lt_one {m : ℕ} (hm : 1 ≤ m) (k : (ZMod m)ˣ) {a : ℕ} (ha : ¬ m ∣ a) :
    0 < fermatFrac k a ∧ fermatFrac k a < 1 := by
  unfold fermatFrac
  refine ⟨div_pos (Nat.cast_pos.mpr (mul_mod_pos_of_not_dvd hm k ha)) (Nat.cast_pos.mpr hm), ?_⟩
  rw [div_lt_one (Nat.cast_pos.mpr hm)]
  exact Nat.cast_lt.mpr (Nat.mod_lt _ hm)

/-- Negation reflection identity `⟨k a / m⟩ + ⟨(-k) a / m⟩ = 1` whenever `1 ≤ m` and `¬ m ∣ a`. -/
theorem fermatFrac_add_neg {m : ℕ} (hm : 1 ≤ m) (k : (ZMod m)ˣ) {a : ℕ} (ha : ¬ m ∣ a) :
    fermatFrac k a + fermatFrac (-k) a = 1 := by
  cases m with
  | zero => omega
  | succ n =>
    have hpos := mul_mod_pos_of_not_dvd hm k ha
    rw [mul_mod_eq_zmod_val hm k a] at hpos
    have hprod_ne : (k : ZMod (n + 1)) * (a : ZMod (n + 1)) ≠ 0 := fun hp ↦ by simp [hp] at hpos
    unfold fermatFrac
    rw [mul_mod_eq_zmod_val hm k a, mul_mod_eq_zmod_val hm (-k) a]
    have hneg_val : ZMod.val (((-k : (ZMod (n + 1))ˣ) : ZMod (n + 1)) * (a : ZMod (n + 1))) =
        (n + 1) - ZMod.val ((k : ZMod (n + 1)) * (a : ZMod (n + 1))) := by
      rw [Units.val_neg, neg_mul, ZMod.neg_val]
      simp [hprod_ne]
    rw [hneg_val, ← add_div, ← Nat.cast_add, Nat.add_sub_of_le (Nat.le_of_lt (ZMod.val_lt _))]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))

/-- When `1 ≤ m` and `¬ m ∣ (r + s)`, `⟨k r / m⟩ + ⟨k s / m⟩ ≠ 1`. -/
theorem fermatFrac_add_ne_one {m r s : ℕ} (hm : 1 ≤ m) (k : (ZMod m)ˣ) (hrs : ¬ m ∣ (r + s)) :
    fermatFrac k r + fermatFrac k s ≠ 1 := by
  intro heq
  unfold fermatFrac at heq
  rw [← add_div, div_eq_one_iff_eq (Nat.cast_pos.mpr hm).ne'] at heq
  have hnat : (unitResidue k * r) % m + (unitResidue k * s) % m = m := by exact_mod_cast heq
  have hmod : (unitResidue k * (r + s)) % m = 0 := by
    rw [Nat.mul_add, Nat.add_mod, hnat, Nat.mod_self]
  have hpos := mul_mod_pos_of_not_dvd hm k hrs
  omega

/-- Rohrlich–Gross–Colmez CM type `Φ_{r, s} = {k ∈ (ℤ/mℤ)ˣ | ⟨k r / m⟩ + ⟨k s / m⟩ < 1}`. -/
def fermatCmType (m r s : ℕ) : Finset (ZMod m)ˣ :=
  (zmodUnitsFinset m).filter fun k : (ZMod m)ˣ ↦ fermatFrac k r + fermatFrac k s < 1

/-- At `m = 0`, `fermatCmType 0 r s` is empty. -/
@[scoped simp]
theorem fermatCmType_zero (r s : ℕ) : fermatCmType 0 r s = ∅ := rfl

/-- Membership characterization for `fermatCmType` when `1 ≤ m`. -/
theorem mem_fermatCmType_iff {m r s : ℕ} (hm : 1 ≤ m) {k : (ZMod m)ˣ} :
    k ∈ fermatCmType m r s ↔ fermatFrac k r + fermatFrac k s < 1 := by
  unfold fermatCmType
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_zmodUnitsFinset hm k, h⟩⟩

/-- Integer remainder criterion for membership in `fermatCmType` when `1 ≤ m`. -/
theorem mem_fermatCmType_iff_mod_lt {m r s : ℕ} (hm : 1 ≤ m) {k : (ZMod m)ˣ} :
    k ∈ fermatCmType m r s ↔ (unitResidue k * r) % m + (unitResidue k * s) % m < m := by
  rw [mem_fermatCmType_iff hm]
  unfold fermatFrac
  rw [← add_div, div_lt_one (Nat.cast_pos.mpr hm), ← Nat.cast_add, Nat.cast_lt]

/-- Swap symmetry `Φ_{r, s} = Φ_{s, r}` of `fermatCmType`. -/
theorem fermatCmType_symm (m r s : ℕ) : fermatCmType m r s = fermatCmType m s r := by
  unfold fermatCmType
  ext k
  simp only [Finset.mem_filter, add_comm]

/-- For every proper Fermat triple `T`, `1 ∈ Φ_{r, s}`. -/
theorem one_mem_fermatCmType {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    (1 : (ZMod T.deg)ˣ) ∈ fermatCmType T.deg T.expR T.expS := by
  rcases hT with ⟨hm, hr, hs, hrs⟩
  rw [mem_fermatCmType_iff_mod_lt (by omega), unitResidue_one (by omega), one_mul, one_mul,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact hrs

/-- Complex-conjugation partition law: `-k ∈ Φ_{r, s} ↔ k ∉ Φ_{r, s}` for proper `T`. -/
theorem neg_mem_fermatCmType_iff_not_mem {T : FermatExponentTriple}
    (hT : IsProperFermatTriple T) (k : (ZMod T.deg)ˣ) :
    -k ∈ fermatCmType T.deg T.expR T.expS ↔ k ∉ fermatCmType T.deg T.expR T.expS := by
  have hm1 : 1 ≤ T.deg := Nat.le_trans (by omega : 1 ≤ 3) hT.1
  obtain ⟨hr_nd, hs_nd, hrs_nd⟩ := not_deg_dvd_exponents_of_proper hT
  have hrefl_r := fermatFrac_add_neg hm1 k hr_nd
  have hrefl_s := fermatFrac_add_neg hm1 k hs_nd
  have hne1 := fermatFrac_add_ne_one hm1 k hrs_nd
  rw [mem_fermatCmType_iff hm1, mem_fermatCmType_iff hm1, not_lt]
  refine ⟨fun hneg ↦ by linarith, fun hge ↦ ?_⟩
  have hgt : 1 < fermatFrac k T.expR + fermatFrac k T.expS := lt_of_le_of_ne hge hne1.symm
  linarith

/-- Complex-conjugate subset `-S ⊆ (ℤ/mℤ)ˣ` defined via `Finset.map` along `k ↦ -k`. -/
def conjUnitsFinset {m : ℕ} (S : Finset (ZMod m)ˣ) : Finset (ZMod m)ˣ :=
  S.map ⟨Neg.neg, neg_injective⟩

/-- Membership characterization for `conjUnitsFinset`: `k ∈ -S ↔ -k ∈ S`. -/
@[scoped simp]
theorem mem_conjUnitsFinset_iff {m : ℕ} {S : Finset (ZMod m)ˣ} {k : (ZMod m)ˣ} :
    k ∈ conjUnitsFinset S ↔ -k ∈ S := by
  unfold conjUnitsFinset
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨j, hj, hjk⟩ ↦ by simpa [← hjk] using hj, fun hk ↦ ⟨-k, hk, neg_neg k⟩⟩

/-- Cardinality preservation `(-S).card = S.card`. -/
@[scoped simp]
theorem card_conjUnitsFinset {m : ℕ} (S : Finset (ZMod m)ˣ) : (conjUnitsFinset S).card = S.card :=
  Finset.card_map _

/-- Disjointness of `Φ_{r, s}` and `-Φ_{r, s}` in `(ℤ/mℤ)ˣ`. -/
theorem disjoint_fermatCmType_conj {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    Disjoint (fermatCmType T.deg T.expR T.expS)
      (conjUnitsFinset (fermatCmType T.deg T.expR T.expS)) := by
  rw [Finset.disjoint_left]
  intro k hk hneg
  rw [mem_conjUnitsFinset_iff, neg_mem_fermatCmType_iff_not_mem hT] at hneg
  exact hneg hk

/-- Exact CM-type decomposition `(ℤ/mℤ)ˣ = Φ_{r, s} ⊔ (-Φ_{r, s})` for any proper triple `T`. -/
theorem union_fermatCmType_conj_eq_all {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    fermatCmType T.deg T.expR T.expS ∪
      conjUnitsFinset (fermatCmType T.deg T.expR T.expS) = zmodUnitsFinset T.deg := by
  have hm1 : 1 ≤ T.deg := Nat.le_trans (by omega : 1 ≤ 3) hT.1
  ext k
  simp only [Finset.mem_union, mem_conjUnitsFinset_iff, mem_zmodUnitsFinset hm1, iff_true]
  rw [neg_mem_fermatCmType_iff_not_mem hT]
  exact em _

/-- **Rohrlich–Gross–Colmez Half-Totient Cardinality Theorem**: for every proper Fermat triple `T`,
`(fermatCmType T.deg T.expR T.expS).card * 2 = Nat.totient T.deg`. -/
theorem card_fermatCmType_mul_two {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    (fermatCmType T.deg T.expR T.expS).card * 2 = Nat.totient T.deg := by
  have hm1 : 1 ≤ T.deg := Nat.le_trans (by omega : 1 ≤ 3) hT.1
  have hcard : (fermatCmType T.deg T.expR T.expS ∪
      conjUnitsFinset (fermatCmType T.deg T.expR T.expS)).card = Nat.totient T.deg := by
    rw [union_fermatCmType_conj_eq_all hT, card_zmodUnitsFinset hm1]
  rw [Finset.card_union_of_disjoint (disjoint_fermatCmType_conj hT), card_conjUnitsFinset] at hcard
  omega

/-- Exact equality `(fermatCmType T.deg T.expR T.expS).card = fermatQuotientDim T.deg`. -/
theorem card_fermatCmType_eq_quotientDim {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    (fermatCmType T.deg T.expR T.expS).card = fermatQuotientDim T.deg := by
  have h1 := card_fermatCmType_mul_two hT
  have h2 := two_mul_fermatQuotientDim hT.1
  omega

/-- Homogeneous three-term fractional-part dichotomy: for proper `T` with `t = thirdExponent T`,
`⟨k r / m⟩ + ⟨k s / m⟩ + ⟨k t / m⟩` equals `1` if `k ∈ Φ_{r, s}` and `2` otherwise. -/
theorem fermatFrac_sum_three_eq {T : FermatExponentTriple} (hT : IsProperFermatTriple T)
    (k : (ZMod T.deg)ˣ) :
    fermatFrac k T.expR + fermatFrac k T.expS + fermatFrac k (thirdExponent T) =
      if k ∈ fermatCmType T.deg T.expR T.expS then 1 else 2 := by
  rcases hT with ⟨hm, hr, hs, hrs⟩
  have hm1 : 1 ≤ T.deg := by omega
  have ht_bounds := thirdExponent_pos_and_lt ⟨hm, hr, hs, hrs⟩
  have hsum_deg := add_thirdExponent_eq_deg (Nat.le_of_lt hrs)
  let a : ℕ := (unitResidue k * T.expR) % T.deg
  let b : ℕ := (unitResidue k * T.expS) % T.deg
  let c : ℕ := (unitResidue k * thirdExponent T) % T.deg
  have ha_pos : 0 < a := mul_mod_pos_of_not_dvd hm1 k (Nat.not_dvd_of_pos_of_lt hr (by omega))
  have hb_pos : 0 < b := mul_mod_pos_of_not_dvd hm1 k (Nat.not_dvd_of_pos_of_lt hs (by omega))
  have hc_pos : 0 < c :=
    mul_mod_pos_of_not_dvd hm1 k (Nat.not_dvd_of_pos_of_lt ht_bounds.1 ht_bounds.2)
  have ha_lt : a < T.deg := Nat.mod_lt _ hm1
  have hb_lt : b < T.deg := Nat.mod_lt _ hm1
  have hc_lt : c < T.deg := Nat.mod_lt _ hm1
  have habc_mod : (a + b + c) % T.deg = 0 := by
    dsimp only [a, b, c]
    have hmul : unitResidue k * T.expR + unitResidue k * T.expS +
        unitResidue k * thirdExponent T = unitResidue k * T.deg := by
      calc
        unitResidue k * T.expR + unitResidue k * T.expS + unitResidue k * thirdExponent T
            = unitResidue k * (T.expR + T.expS + thirdExponent T) := by ring
        _ = unitResidue k * T.deg := by rw [hsum_deg]
    rw [Nat.add_mod_mod, add_assoc, Nat.mod_add_mod, add_left_comm, Nat.mod_add_mod]
    rw [show unitResidue k * T.expS + (unitResidue k * T.expR + unitResidue k * thirdExponent T) =
      unitResidue k * T.expR + unitResidue k * T.expS + unitResidue k * thirdExponent T by ring]
    rw [hmul, Nat.mul_mod_left]
  have hab_ne : a + b ≠ T.deg := by
    intro heq
    have hab_mod : (unitResidue k * (T.expR + T.expS)) % T.deg = 0 := by
      rw [Nat.mul_add, Nat.add_mod, show (unitResidue k * T.expR) % T.deg +
        (unitResidue k * T.expS) % T.deg = T.deg from heq, Nat.mod_self]
    have hab_pos := mul_mod_pos_of_not_dvd hm1 k (Nat.not_dvd_of_pos_of_lt (by omega) hrs)
    omega
  have hm_ne_q : (T.deg : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hmem
  · rw [mem_fermatCmType_iff_mod_lt hm1] at hmem
    have hab_lt : a + b < T.deg := hmem
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero habc_mod
    have hq_pos : 0 < q := by nlinarith
    have hq_lt2 : q < 2 := by nlinarith
    rw [show q = 1 by omega, mul_one] at hq
    unfold fermatFrac
    change (a : ℚ) / (T.deg : ℚ) + (b : ℚ) / (T.deg : ℚ) + (c : ℚ) / (T.deg : ℚ) = 1
    rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, hq]
    exact div_self hm_ne_q
  · rw [mem_fermatCmType_iff_mod_lt hm1, not_lt] at hmem
    have hab_gt : T.deg < a + b := lt_of_le_of_ne hmem hab_ne.symm
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero habc_mod
    have hq_gt1 : 1 < q := by nlinarith
    have hq_lt3 : q < 3 := by nlinarith
    rw [show q = 2 by omega] at hq
    unfold fermatFrac
    change (a : ℚ) / (T.deg : ℚ) + (b : ℚ) / (T.deg : ℚ) + (c : ℚ) / (T.deg : ℚ) = 2
    rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, hq, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_ne_q]

/-- Projective cyclic $S_3$ invariance of `fermatCmType` under `(r, s) ↦ (s, m - r - s)`. -/
theorem fermatCmType_rotate {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    fermatCmType T.deg T.expS (thirdExponent T) = fermatCmType T.deg T.expR T.expS := by
  have hm1 : 1 ≤ T.deg := Nat.le_trans (by omega : 1 ≤ 3) hT.1
  have ht_bounds := thirdExponent_pos_and_lt hT
  have ht_ndvd := Nat.not_dvd_of_pos_of_lt ht_bounds.1 ht_bounds.2
  obtain ⟨hr_nd, _, _⟩ := not_deg_dvd_exponents_of_proper hT
  ext k
  have h3 := fermatFrac_sum_three_eq hT k
  obtain ⟨hr_pos, hr_lt⟩ := fermatFrac_pos_and_lt_one hm1 k hr_nd
  obtain ⟨ht_pos, _⟩ := fermatFrac_pos_and_lt_one hm1 k ht_ndvd
  rw [mem_fermatCmType_iff hm1]
  split_ifs at h3 with hk
  · simp only [hk, iff_true]
    linarith
  · simp only [hk, iff_false, not_lt]
    linarith

/-! ### 3. Real and Complex Euler–Beta and Gamma Fermat Period Integrals -/

/-- General real Fermat–Euler integrand `u ↦ u ^ (a - 1) * (1 - u ^ p) ^ (b - 1)` on `[0, 1]`. -/
noncomputable def fermatPowerKernel (p a b u : ℝ) : ℝ := u ^ (a - 1) * (1 - u ^ p) ^ (b - 1)

/-- General real Fermat–Euler interval integral `∫ u in (0 : ℝ)..1, fermatPowerKernel p a b u`. -/
noncomputable def fermatPowerIntegral (p a b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, fermatPowerKernel p a b u

/-- Helper: `u ↦ u ^ p` maps `Ioo 0 1` bijectively onto `Ioo 0 1` for `0 < p`. -/
private theorem image_rpow_Ioo_unit {p : ℝ} (hp : 0 < p) :
    (fun u : ℝ ↦ u ^ p) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext y
  simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨u, ⟨hu0, hu1⟩, hup⟩ ↦ hup ▸ ⟨Real.rpow_pos_of_pos hu0 p,
    Real.rpow_lt_one hu0.le hu1 hp⟩, fun ⟨hy0, hy1⟩ ↦ ⟨y ^ p⁻¹,
    ⟨Real.rpow_pos_of_pos hy0 p⁻¹, Real.rpow_lt_one hy0.le hy1 (inv_pos.mpr hp)⟩, ?_⟩⟩
  rw [← Real.rpow_mul hy0.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Helper: injectivity of `u ↦ u ^ p` on `Ioo 0 1` for `0 < p`. -/
private theorem injOn_rpow_Ioo_unit {p : ℝ} (hp : 0 < p) :
    InjOn (fun u : ℝ ↦ u ^ p) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  dsimp only at hxy
  calc
    x = (x ^ p) ^ p⁻¹ := by rw [← Real.rpow_mul hx.1.le, mul_inv_cancel₀ hp.ne', Real.rpow_one]
    _ = (y ^ p) ^ p⁻¹ := by rw [hxy]
    _ = y := by rw [← Real.rpow_mul hy.1.le, mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Helper: left-half convergence of the standard real Euler–Beta integrand for `0 < a`. -/
private theorem intervalIntegrable_eulerBeta_left {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 (1 / 2) := by
  refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
  refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
  exact sub_ne_zero_of_ne (by linarith [ht.2] : t < 1).ne'

/-- Standard real Euler–Beta interval integrability on `0..1` for `0 < a` and `0 < b`. -/
theorem intervalIntegrable_eulerBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 := by
  have hleft := intervalIntegrable_eulerBeta_left ha b
  have hright := (intervalIntegrable_eulerBeta_left hb a).comp_sub_left 1
  simp only [sub_zero, sub_sub_cancel] at hright
  have hcomm : (fun t : ℝ ↦ (1 - t) ^ (b - 1) * t ^ (a - 1)) =
      fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) := funext fun t ↦ mul_comm _ _
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hcomm] at hright
  exact hleft.trans hright.symm

/-- Converse left-endpoint exponent positivity from real Euler–Beta interval integrability. -/
private theorem pos_of_intervalIntegrable_eulerBeta {a b : ℝ}
    (h : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1) :
    0 < a := by
  have hhalf : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 (1 / 2) :=
    h.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by norm_num))
  have hg : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-(b - 1))) (uIcc 0 (1 / 2)) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    exact sub_ne_zero_of_ne (by linarith [ht.2] : t < 1).ne'
  have hpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1)) volume 0 (1 / 2) :=
    (hhalf.mul_continuousOn hg).congr_uIoo fun t ht ↦ by
      rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      dsimp only
      rw [mul_assoc, ← Real.rpow_add (by linarith [ht.2] : 0 < 1 - t), add_neg_cancel,
        Real.rpow_zero, mul_one]
  have ha := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hpow)
  linarith

/-- Sharp convergence characterization for the standard real Euler–Beta integral on `0..1`. -/
theorem intervalIntegrable_eulerBeta_iff {a b : ℝ} :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 ↔
      0 < a ∧ 0 < b := by
  constructor
  · intro h
    refine ⟨pos_of_intervalIntegrable_eulerBeta h, ?_⟩
    have hrefl := (h.comp_sub_left 1).symm
    simp only [sub_self, sub_zero, sub_sub_cancel] at hrefl
    exact pos_of_intervalIntegrable_eulerBeta (hrefl.congr fun x _ ↦ mul_comm _ _)
  · exact fun ⟨ha, hb⟩ ↦ intervalIntegrable_eulerBeta ha hb

/-- Evaluation of the real Euler–Beta interval integral on `[0, 1]` as `ProbabilityTheory.beta`. -/
theorem integral_eulerBeta_eq_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1)) = ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hconv : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1))
      (Ioc (0 : ℝ) 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hb)
  have hre := integral_re hconv
  change (∫ t in Ioc (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1)) =
    (∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re
  rw [← RCLike.re_to_complex, ← hre]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  norm_cast
  rw [← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2),
    RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.ofReal_re]

/-- Jacobian pullback identity on `Ioo 0 1` under the power substitution `t = u ^ p`. -/
private theorem abs_deriv_rpow_smul_fermat {p : ℝ} (hp : 0 < p) (a b : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    |p * u ^ (p - 1)| • ((u ^ p) ^ (a / p - 1) * (1 - u ^ p) ^ (b - 1)) =
      p * fermatPowerKernel p a b u := by
  have hu0 : 0 < u := hu.1
  have hnn : 0 ≤ p * u ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg hu0.le _)
  unfold fermatPowerKernel
  rw [smul_eq_mul, abs_of_nonneg hnn, ← Real.rpow_mul hu0.le, show p * (a / p - 1) = a - p by
    field_simp [hp.ne']]
  calc
    p * u ^ (p - 1) * (u ^ (a - p) * (1 - u ^ p) ^ (b - 1))
        = p * ((u ^ (p - 1) * u ^ (a - p)) * (1 - u ^ p) ^ (b - 1)) := by ring
    _ = p * (u ^ ((p - 1) + (a - p)) * (1 - u ^ p) ^ (b - 1)) := by rw [← Real.rpow_add hu0]
    _ = p * (u ^ (a - 1) * (1 - u ^ p) ^ (b - 1)) := by
        rw [show (p - 1) + (a - p) = a - 1 by ring]

/-- Sharp necessary and sufficient convergence characterization for `fermatPowerKernel p a b`. -/
theorem intervalIntegrable_fermatPowerKernel_iff {p a b : ℝ} (hp : 0 < p) :
    IntervalIntegrable (fermatPowerKernel p a b) volume 0 1 ↔ 0 < a ∧ 0 < b := by
  have hjac := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt)
    (injOn_rpow_Ioo_unit hp) (fun t : ℝ ↦ t ^ (a / p - 1) * (1 - t) ^ (b - 1))
  rw [image_rpow_Ioo_unit hp] at hjac
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  constructor
  · intro hint
    have hpker : IntegrableOn (fun u : ℝ ↦ p * fermatPowerKernel p a b u) (Ioo 0 1) :=
      hint.const_mul p
    have habs : IntegrableOn
        (fun u : ℝ ↦ |p * u ^ (p - 1)| • ((u ^ p) ^ (a / p - 1) * (1 - u ^ p) ^ (b - 1)))
        (Ioo 0 1) :=
      hpker.congr_fun (fun u hu ↦ (abs_deriv_rpow_smul_fermat hp a b hu).symm) measurableSet_Ioo
    have hbeta := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hjac.mpr habs)
    obtain ⟨hap, hb⟩ := intervalIntegrable_eulerBeta_iff.mp hbeta
    exact ⟨(div_pos_iff_of_pos_right hp).mp hap, hb⟩
  · rintro ⟨ha, hb⟩
    have hbeta := intervalIntegrable_eulerBeta (div_pos ha hp) hb
    have habs := hjac.mp ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hbeta)
    have hscaled : IntegrableOn (fun u : ℝ ↦ p * fermatPowerKernel p a b u) (Ioo 0 1) :=
      habs.congr_fun (fun u hu ↦ abs_deriv_rpow_smul_fermat hp a b hu) measurableSet_Ioo
    have hinv : IntegrableOn (fun u : ℝ ↦ p⁻¹ * (p * fermatPowerKernel p a b u)) (Ioo 0 1) :=
      hscaled.const_mul p⁻¹
    refine hinv.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

/-- **Exact Power Substitution Formula (`t = u ^ p`)**: for `0 < p`, `0 < a`, and `0 < b`,
`fermatPowerIntegral p a b = (1 / p) * ProbabilityTheory.beta (a / p) b`. -/
theorem fermatPowerIntegral_eq_beta {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    fermatPowerIntegral p a b = (1 / p) * ProbabilityTheory.beta (a / p) b := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt)
    (injOn_rpow_Ioo_unit hp) (fun t : ℝ ↦ t ^ (a / p - 1) * (1 - t) ^ (b - 1))
  rw [image_rpow_Ioo_unit hp, setIntegral_congr_fun measurableSet_Ioo
    (fun u hu ↦ abs_deriv_rpow_smul_fermat hp a b hu), MeasureTheory.integral_const_mul] at hsub
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_eulerBeta_eq_beta (div_pos ha hp) hb] at hsub
  unfold fermatPowerIntegral
  rw [hsub]
  field_simp [hp.ne']

/-- Natural-power Fermat integral reduction to `(1 / m) * B(a / m, b)` for `1 ≤ m`, `0 < a, b`. -/
theorem integral_natPow_fermat_eq_beta {m : ℕ} {a b : ℝ} (hm : 1 ≤ m) (ha : 0 < a) (hb : 0 < b) :
    (∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u ^ m) ^ (b - 1)) =
      (1 / (m : ℝ)) * ProbabilityTheory.beta (a / (m : ℝ)) b := by
  rw [← fermatPowerIntegral_eq_beta (Nat.cast_pos.mpr hm) ha hb]
  unfold fermatPowerIntegral fermatPowerKernel
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [Real.rpow_natCast]

/-- Real Fermat curve period integral `∫_0^1 u ^ (r - 1) * (1 - u ^ m) ^ (s / m - 1) du`. -/
noncomputable def fermatPeriodIntegral (m r s : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ ((r : ℝ) - 1) * (1 - u ^ m) ^ ((s : ℝ) / (m : ℝ) - 1)

/-- Normalized Euler–Beta Fermat period `(1 / m) * B(r / m, s / m)` (Gross 1978; Colmez 1993). -/
noncomputable def fermatBetaPeriod (m r s : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ProbabilityTheory.beta ((r : ℝ) / (m : ℝ)) ((s : ℝ) / (m : ℝ))

/-- Complex Euler–Beta Fermat period `(1 / m) * Complex.betaIntegral (r / m) (s / m)`. -/
noncomputable def complexFermatPeriod (m r s : ℕ) : ℂ :=
  (1 / (m : ℂ)) * Complex.betaIntegral ((r : ℂ) / (m : ℂ)) ((s : ℂ) / (m : ℂ))

/-- **Real Fermat Period Substitution Identity**: `fermatPeriodIntegral = fermatBetaPeriod`. -/
theorem fermatPeriodIntegral_eq_betaPeriod {m r s : ℕ} (hm : 1 ≤ m) (hr : 0 < r) (hs : 0 < s) :
    fermatPeriodIntegral m r s = fermatBetaPeriod m r s :=
  integral_natPow_fermat_eq_beta hm (Nat.cast_pos.mpr hr)
    (div_pos (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hm))

/-- **Gross–Rohrlich–Colmez Real Beta–Gamma Period Formula**. -/
theorem fermatBetaPeriod_eq_gamma (m r s : ℕ) :
    fermatBetaPeriod m r s =
      Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma ((s : ℝ) / (m : ℝ)) /
        ((m : ℝ) * Real.Gamma (((r + s : ℕ) : ℝ) / (m : ℝ))) := by
  unfold fermatBetaPeriod ProbabilityTheory.beta
  rw [Nat.cast_add, add_div]
  ring

/-- Direct Gamma evaluation of `fermatPeriodIntegral m r s` for `1 ≤ m`, `0 < r`, and `0 < s`. -/
theorem fermatPeriodIntegral_eq_gamma {m r s : ℕ} (hm : 1 ≤ m) (hr : 0 < r) (hs : 0 < s) :
    fermatPeriodIntegral m r s =
      Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma ((s : ℝ) / (m : ℝ)) /
        ((m : ℝ) * Real.Gamma (((r + s : ℕ) : ℝ) / (m : ℝ))) := by
  rw [fermatPeriodIntegral_eq_betaPeriod hm hr hs]
  exact fermatBetaPeriod_eq_gamma m r s

/-- **Complex Gross–Rohrlich–Colmez Beta–Gamma Period Formula** for `1 ≤ m`, `0 < r`, `0 < s`. -/
theorem complexFermatPeriod_eq_gamma {m r s : ℕ} (hm : 1 ≤ m) (hr : 0 < r) (hs : 0 < s) :
    complexFermatPeriod m r s =
      Complex.Gamma ((r : ℂ) / (m : ℂ)) * Complex.Gamma ((s : ℂ) / (m : ℂ)) /
        ((m : ℂ) * Complex.Gamma (((r + s : ℕ) : ℂ) / (m : ℂ))) := by
  unfold complexFermatPeriod
  have hrm_re : 0 < ((r : ℂ) / (m : ℂ)).re := by
    have heq : ((r : ℂ) / (m : ℂ)) = (((r : ℝ) / (m : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [heq, Complex.ofReal_re]
    exact div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hm)
  have hsm_re : 0 < ((s : ℂ) / (m : ℂ)).re := by
    have heq : ((s : ℂ) / (m : ℂ)) = (((s : ℝ) / (m : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [heq, Complex.ofReal_re]
    exact div_pos (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hm)
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hrm_re hsm_re, Nat.cast_add, add_div]
  ring

/-- Compatibility `complexFermatPeriod m r s = (fermatBetaPeriod m r s : ℂ)` for `1 ≤ m, r, s`. -/
theorem complexFermatPeriod_eq_ofReal {m r s : ℕ} (hm : 1 ≤ m) (hr : 0 < r) (hs : 0 < s) :
    complexFermatPeriod m r s = (fermatBetaPeriod m r s : ℂ) := by
  rw [complexFermatPeriod_eq_gamma hm hr hs, fermatBetaPeriod_eq_gamma]
  push_cast
  have h1 : ((r : ℂ) / (m : ℂ)) = (((r : ℝ) / (m : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  have h2 : ((s : ℂ) / (m : ℂ)) = (((s : ℝ) / (m : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  have h3 : (((r : ℂ) + (s : ℂ)) / (m : ℂ)) = ((((r : ℝ) + (s : ℝ)) / (m : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h1, h2, h3, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]

/-- Strict positivity of `fermatBetaPeriod m r s` and `fermatPeriodIntegral m r s`. -/
theorem fermatBetaPeriod_pos {m r s : ℕ} (hm : 1 ≤ m) (hr : 0 < r) (hs : 0 < s) :
    0 < fermatBetaPeriod m r s ∧ 0 < fermatPeriodIntegral m r s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb : 0 < fermatBetaPeriod m r s :=
    mul_pos (one_div_pos.mpr hm_pos)
      (ProbabilityTheory.beta_pos (div_pos (Nat.cast_pos.mpr hr) hm_pos)
        (div_pos (Nat.cast_pos.mpr hs) hm_pos))
  exact ⟨hb, (fermatPeriodIntegral_eq_betaPeriod hm hr hs).symm ▸ hb⟩

/-- Swap symmetry `P(m, r, s) = P(m, s, r)` for real and complex Fermat periods. -/
theorem fermatBetaPeriod_symm (m r s : ℕ) :
    fermatBetaPeriod m r s = fermatBetaPeriod m s r ∧
      complexFermatPeriod m r s = complexFermatPeriod m s r := by
  refine ⟨?_, ?_⟩
  · rw [fermatBetaPeriod_eq_gamma, fermatBetaPeriod_eq_gamma, mul_comm (Real.Gamma _), add_comm]
  · unfold complexFermatPeriod
    rw [Complex.betaIntegral_symm]

/-- Helper: nonvanishing of `sin (π * a / m)` for `0 < a` and `a < m`. -/
private theorem sin_pi_nat_div_ne_zero {m a : ℕ} (ha : 0 < a) (hlt : a < m) :
    Real.sin (Real.pi * (a : ℝ) / (m : ℝ)) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mul_div_assoc]
  refine (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (div_pos (Nat.cast_pos.mpr ha) hm_pos)) ?_).ne'
  have hdiv : (a : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hlt)
  nlinarith [Real.pi_pos]

/-- **Gross's Symmetric Three-Gamma Period Formula**: for `0 < r`, `0 < s`, and `r + s < m`,
writing `t = m - r - s`, `P(m, r, s) = (sin(π t / m) / (m π)) * Γ(r / m) Γ(s / m) Γ(t / m)`. -/
theorem fermatBetaPeriod_eq_three_gamma {m r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s < m) :
    fermatBetaPeriod m r s =
      (Real.sin (Real.pi * ((m - r - s : ℕ) : ℝ) / (m : ℝ)) / ((m : ℝ) * Real.pi)) *
        (Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma ((s : ℝ) / (m : ℝ)) *
          Real.Gamma (((m - r - s : ℕ) : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set t : ℕ := m - r - s
  have hsub : 1 - (t : ℝ) / (m : ℝ) = ((r + s : ℕ) : ℝ) / (m : ℝ) := by
    have hsum : ((r + s : ℕ) : ℝ) + (t : ℝ) = (m : ℝ) := by
      exact_mod_cast (by omega : r + s + t = m)
    field_simp [hm_pos.ne']
    linarith
  have hrefl := Real.Gamma_mul_Gamma_one_sub ((t : ℝ) / (m : ℝ))
  rw [hsub, ← mul_div_assoc] at hrefl
  have hsin_ne := sin_pi_nat_div_ne_zero (by omega : 0 < t) (by omega : t < m)
  have hgrs_ne : Real.Gamma (((r + s : ℕ) : ℝ) / (m : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) hm_pos)).ne'
  rw [fermatBetaPeriod_eq_gamma, div_eq_iff (mul_ne_zero hm_pos.ne' hgrs_ne)]
  symm
  calc
    (Real.sin (Real.pi * (t : ℝ) / (m : ℝ)) / ((m : ℝ) * Real.pi)) *
        (Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma ((s : ℝ) / (m : ℝ)) *
          Real.Gamma ((t : ℝ) / (m : ℝ))) * ((m : ℝ) * Real.Gamma (((r + s : ℕ) : ℝ) / (m : ℝ)))
        = (Real.sin (Real.pi * (t : ℝ) / (m : ℝ)) / Real.pi) *
            (Real.Gamma ((t : ℝ) / (m : ℝ)) * Real.Gamma (((r + s : ℕ) : ℝ) / (m : ℝ))) *
            ((m : ℝ) / (m : ℝ)) *
            (Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma ((s : ℝ) / (m : ℝ))) := by ring
    _ = (Real.sin (Real.pi * (t : ℝ) / (m : ℝ)) / Real.pi) *
          (Real.pi / Real.sin (Real.pi * (t : ℝ) / (m : ℝ))) * ((m : ℝ) / (m : ℝ)) *
          (Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma ((s : ℝ) / (m : ℝ))) := by rw [hrefl]
    _ = Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma ((s : ℝ) / (m : ℝ)) := by
        field_simp [hm_pos.ne', Real.pi_ne_zero, hsin_ne]

/-- **Projective Cyclic Rotation Sine Relation**: for a proper Fermat triple `T`,
`P(m, r, s) * sin(π r / m) = P(m, s, m - r - s) * sin(π (m - r - s) / m)`. -/
theorem fermatBetaPeriod_rotate_sin_rel {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    fermatBetaPeriod T.deg T.expR T.expS * Real.sin (Real.pi * (T.expR : ℝ) / (T.deg : ℝ)) =
      fermatBetaPeriod T.deg T.expS (thirdExponent T) *
        Real.sin (Real.pi * (thirdExponent T : ℝ) / (T.deg : ℝ)) := by
  have hrot := isProperFermatTriple_rotate hT
  have h1 := fermatBetaPeriod_eq_three_gamma hT.2.1 hT.2.2.1 hT.2.2.2
  have h2 := fermatBetaPeriod_eq_three_gamma hrot.2.1 hrot.2.2.1 hrot.2.2.2
  dsimp only [rotateFermatTriple] at h2
  rw [show T.deg - T.expS - thirdExponent T = T.expR from
    thirdExponent_rotate (Nat.le_of_lt hT.2.2.2)] at h2
  change fermatBetaPeriod T.deg T.expR T.expS =
    (Real.sin (Real.pi * (thirdExponent T : ℝ) / (T.deg : ℝ)) / ((T.deg : ℝ) * Real.pi)) *
      (Real.Gamma ((T.expR : ℝ) / (T.deg : ℝ)) * Real.Gamma ((T.expS : ℝ) / (T.deg : ℝ)) *
        Real.Gamma ((thirdExponent T : ℝ) / (T.deg : ℝ))) at h1
  rw [h1, h2]
  ring

/-- **Complementary Euler Reflection Period Product** (Gross 1978, Theorem 1): for `0 < r, s` and
`r + s < m`, `P(m, r, s) * P(m, m - r, m - s) = π sin(π(r+s)/m) / (m (m-r-s) sin(πr/m) sin(πs/m))`.
-/
theorem fermatBetaPeriod_mul_compl {m r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s < m) :
    fermatBetaPeriod m r s * fermatBetaPeriod m (m - r) (m - s) =
      (Real.pi * Real.sin (Real.pi * ((r + s : ℕ) : ℝ) / (m : ℝ))) /
        ((m : ℝ) * ((m - r - s : ℕ) : ℝ) *
          Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) * Real.sin (Real.pi * (s : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1r : ((m - r : ℕ) : ℝ) / (m : ℝ) = 1 - (r : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub (by omega : r ≤ m)]
    field_simp [hm_pos.ne']
  have h1s : ((m - s : ℕ) : ℝ) / (m : ℝ) = 1 - (s : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub (by omega : s ≤ m)]
    field_simp [hm_pos.ne']
  have hsum_compl : (((m - r + (m - s) : ℕ) : ℝ) / (m : ℝ)) =
      (1 - ((r + s : ℕ) : ℝ) / (m : ℝ)) + 1 := by
    rw [show m - r + (m - s) = 2 * m - (r + s) by omega,
      Nat.cast_sub (by omega : r + s ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_pos.ne']
    ring
  have hsub_pos : 0 < 1 - ((r + s : ℕ) : ℝ) / (m : ℝ) := by
    have hlt1 : ((r + s : ℕ) : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hrs)
    linarith
  have hstep : Real.Gamma (((m - r + (m - s) : ℕ) : ℝ) / (m : ℝ)) =
      (((m - r - s : ℕ) : ℝ) / (m : ℝ)) * Real.Gamma (1 - ((r + s : ℕ) : ℝ) / (m : ℝ)) := by
    rw [hsum_compl, Real.Gamma_add_one hsub_pos.ne']
    congr 1
    rw [show m - r - s = m - (r + s) by omega, Nat.cast_sub hrs.le]
    field_simp [hm_pos.ne']
  have hrefl_r := Real.Gamma_mul_Gamma_one_sub ((r : ℝ) / (m : ℝ))
  have hrefl_s := Real.Gamma_mul_Gamma_one_sub ((s : ℝ) / (m : ℝ))
  have hrefl_rs := Real.Gamma_mul_Gamma_one_sub (((r + s : ℕ) : ℝ) / (m : ℝ))
  rw [← mul_div_assoc] at hrefl_r hrefl_s hrefl_rs
  have hsin_r := sin_pi_nat_div_ne_zero hr (by omega : r < m)
  have hsin_s := sin_pi_nat_div_ne_zero hs (by omega : s < m)
  have hsin_rs := sin_pi_nat_div_ne_zero (by omega : 0 < r + s) hrs
  have ht_ne : ((m - r - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fermatBetaPeriod_eq_gamma, fermatBetaPeriod_eq_gamma, h1r, h1s, hstep]
  calc
    (Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma ((s : ℝ) / (m : ℝ)) /
        ((m : ℝ) * Real.Gamma (((r + s : ℕ) : ℝ) / (m : ℝ)))) *
      (Real.Gamma (1 - (r : ℝ) / (m : ℝ)) * Real.Gamma (1 - (s : ℝ) / (m : ℝ)) /
        ((m : ℝ) * ((((m - r - s : ℕ) : ℝ) / (m : ℝ)) *
          Real.Gamma (1 - ((r + s : ℕ) : ℝ) / (m : ℝ)))))
        = ((Real.Gamma ((r : ℝ) / (m : ℝ)) * Real.Gamma (1 - (r : ℝ) / (m : ℝ))) *
            (Real.Gamma ((s : ℝ) / (m : ℝ)) * Real.Gamma (1 - (s : ℝ) / (m : ℝ)))) /
          ((m : ℝ) * ((m : ℝ) * (((m - r - s : ℕ) : ℝ) / (m : ℝ))) *
            (Real.Gamma (((r + s : ℕ) : ℝ) / (m : ℝ)) *
              Real.Gamma (1 - ((r + s : ℕ) : ℝ) / (m : ℝ)))) := by ring
    _ = ((Real.pi / Real.sin (Real.pi * (r : ℝ) / (m : ℝ))) *
          (Real.pi / Real.sin (Real.pi * (s : ℝ) / (m : ℝ)))) /
        ((m : ℝ) * ((m : ℝ) * (((m - r - s : ℕ) : ℝ) / (m : ℝ))) *
          (Real.pi / Real.sin (Real.pi * ((r + s : ℕ) : ℝ) / (m : ℝ)))) := by
        rw [hrefl_r, hrefl_s, hrefl_rs]
    _ = (Real.pi * Real.sin (Real.pi * ((r + s : ℕ) : ℝ) / (m : ℝ))) /
        ((m : ℝ) * ((m - r - s : ℕ) : ℝ) *
          Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) * Real.sin (Real.pi * (s : ℝ) / (m : ℝ))) := by
        field_simp [hm_pos.ne', ht_ne, Real.pi_ne_zero, hsin_r, hsin_s, hsin_rs]

/-- Conjugate Fermat Beta period `P(m, (⟨k⟩_m * r) mod m, (⟨k⟩_m * s) mod m)` for `k ∈ (ℤ/mℤ)ˣ`. -/
noncomputable def conjugateFermatPeriod (m r s : ℕ) (k : (ZMod m)ˣ) : ℝ :=
  fermatBetaPeriod m ((unitResidue k * r) % m) ((unitResidue k * s) % m)

/-- At `k = 1`, `conjugateFermatPeriod` recovers `fermatBetaPeriod` for any proper Fermat triple. -/
theorem conjugateFermatPeriod_one {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    conjugateFermatPeriod T.deg T.expR T.expS 1 = fermatBetaPeriod T.deg T.expR T.expS := by
  rcases hT with ⟨hm, hr, hs, hrs⟩
  unfold conjugateFermatPeriod
  rw [unitResidue_one (by omega), one_mul, one_mul,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Strict positivity of `conjugateFermatPeriod` for any proper Fermat triple `T` and `k`. -/
theorem conjugateFermatPeriod_pos {T : FermatExponentTriple} (hT : IsProperFermatTriple T)
    (k : (ZMod T.deg)ˣ) : 0 < conjugateFermatPeriod T.deg T.expR T.expS k := by
  have hm1 : 1 ≤ T.deg := Nat.le_trans (by omega : 1 ≤ 3) hT.1
  obtain ⟨hr_nd, hs_nd, _⟩ := not_deg_dvd_exponents_of_proper hT
  exact (fermatBetaPeriod_pos hm1 (mul_mod_pos_of_not_dvd hm1 k hr_nd)
    (mul_mod_pos_of_not_dvd hm1 k hs_nd)).1

/-- Logarithmic Fermat Beta period `log P(m, r, s)` (Colmez 1993, Section II.2). -/
noncomputable def fermatLogPeriod (m r s : ℕ) : ℝ := Real.log (fermatBetaPeriod m r s)

/-- Sum of logarithmic conjugate Fermat periods over the CM type `Φ_{r, s} ⊆ (ℤ/mℤ)ˣ`. -/
noncomputable def cmLogPeriodSum (m r s : ℕ) : ℝ :=
  ∑ k ∈ fermatCmType m r s, fermatLogPeriod m ((unitResidue k * r) % m) ((unitResidue k * s) % m)

/-- Swap symmetry `cmLogPeriodSum m r s = cmLogPeriodSum m s r`. -/
theorem cmLogPeriodSum_symm (m r s : ℕ) : cmLogPeriodSum m r s = cmLogPeriodSum m s r := by
  unfold cmLogPeriodSum fermatLogPeriod
  rw [fermatCmType_symm m r s]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(fermatBetaPeriod_symm _ _ _).1]

/-- **Exponential–Product Identity for the CM Logarithmic Period Sum** across `k ∈ Φ_{r, s}`. -/
theorem exp_cmLogPeriodSum_eq_prod {T : FermatExponentTriple} (hT : IsProperFermatTriple T) :
    Real.exp (cmLogPeriodSum T.deg T.expR T.expS) =
      ∏ k ∈ fermatCmType T.deg T.expR T.expS, conjugateFermatPeriod T.deg T.expR T.expS k := by
  unfold cmLogPeriodSum fermatLogPeriod
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpos := conjugateFermatPeriod_pos hT k
  unfold conjugateFermatPeriod at hpos ⊢
  exact Real.exp_log hpos

/-- Full cyclotomic Galois logarithmic period sum across `(ℤ/mℤ)ˣ` decomposes into conjugate pairs
`(k, -k)` indexed by `Φ_{r, s}`. -/
theorem sum_all_units_logPeriod_eq_cmType_pairs {T : FermatExponentTriple}
    (hT : IsProperFermatTriple T) :
    (∑ k ∈ zmodUnitsFinset T.deg,
        fermatLogPeriod T.deg ((unitResidue k * T.expR) % T.deg)
          ((unitResidue k * T.expS) % T.deg)) =
      ∑ k ∈ fermatCmType T.deg T.expR T.expS,
        (fermatLogPeriod T.deg ((unitResidue k * T.expR) % T.deg)
            ((unitResidue k * T.expS) % T.deg) +
          fermatLogPeriod T.deg ((unitResidue (-k) * T.expR) % T.deg)
            ((unitResidue (-k) * T.expS) % T.deg)) := by
  rw [← union_fermatCmType_conj_eq_all hT, Finset.sum_union (disjoint_fermatCmType_conj hT),
    Finset.sum_add_distrib]
  congr 1
  unfold conjUnitsFinset
  rw [Finset.sum_map]
  rfl

/-! ### 4. Commensurability, Chowla–Selberg Specializations, Explicit Examples, and Sharpness -/

/-- **Imprimitive Level-Scaling Commensurability**: `P(d m, d r, d s) = (1 / d) * P(m, r, s)`. -/
theorem fermatBetaPeriod_mul_scale {d : ℕ} (hd : 0 < d) (m r s : ℕ) :
    fermatBetaPeriod (d * m) (d * r) (d * s) = (1 / (d : ℝ)) * fermatBetaPeriod m r s := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold fermatBetaPeriod
  push_cast
  rw [mul_div_mul_left (r : ℝ) (m : ℝ) hd_ne, mul_div_mul_left (s : ℝ) (m : ℝ) hd_ne]
  ring

/-- **Cohomology Shift Commensurability**: `P(m, r + m, s) = (r / (r + s)) * P(m, r, s)`. -/
theorem fermatBetaPeriod_add_deg_left {m r s : ℕ} (hm : 1 ≤ m) (hr : 0 < r) (hs : 0 < s) :
    fermatBetaPeriod m (r + m) s = ((r : ℝ) / ((r + s : ℕ) : ℝ)) * fermatBetaPeriod m r s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrm_pos : (0 : ℝ) < (r : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hr) hm_pos
  have hrsm_pos : (0 : ℝ) < ((r + s : ℕ) : ℝ) / (m : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
  have hden_ne : Real.Gamma (((r + s : ℕ) : ℝ) / (m : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos hrsm_pos).ne'
  have h1 : ((r + m : ℕ) : ℝ) / (m : ℝ) = (r : ℝ) / (m : ℝ) + 1 := by
    push_cast
    field_simp [hm_pos.ne']
  have h2 : ((r + m + s : ℕ) : ℝ) / (m : ℝ) = ((r + s : ℕ) : ℝ) / (m : ℝ) + 1 := by
    push_cast
    field_simp [hm_pos.ne']
    ring
  rw [fermatBetaPeriod_eq_gamma, fermatBetaPeriod_eq_gamma, h1, h2,
    Real.Gamma_add_one hrm_pos.ne', Real.Gamma_add_one hrsm_pos.ne']
  have hrs_ne : ((r + s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_pos.ne', hden_ne, hrs_ne]

/-- **Chowla–Selberg Formula for `(3, 1, 1)`**: `P(3, 1, 1) = √3 Γ(1 / 3) ^ 3 / (6 * π)`. -/
theorem fermatBetaPeriod_cubic_one_one :
    fermatBetaPeriod 3 1 1 = (Real.sqrt 3 / (6 * Real.pi)) * Real.Gamma (1 / 3 : ℝ) ^ 3 := by
  have h3 := fermatBetaPeriod_eq_three_gamma (m := 3) (r := 1) (s := 1)
    (by omega) (by omega) (by omega)
  norm_num at h3
  rw [h3]
  ring

/-- **Chowla–Selberg Lemniscate Formula for `(4, 1, 2)`**: `P(4, 1, 2) = √2 Γ(1/4)^2 / (8√π)`. -/
theorem fermatBetaPeriod_quartic_one_two :
    fermatBetaPeriod 4 1 2 =
      (Real.sqrt 2 / (8 * Real.sqrt Real.pi)) * Real.Gamma (1 / 4 : ℝ) ^ 2 := by
  have h3 := fermatBetaPeriod_eq_three_gamma (m := 4) (r := 1) (s := 2)
    (by omega) (by omega) (by omega)
  norm_num at h3
  rw [h3, Real.Gamma_one_half_eq]
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    Real.sqrt 2 / 2 / (4 * Real.pi) *
        (Real.Gamma (1 / 4 : ℝ) * Real.sqrt Real.pi * Real.Gamma (1 / 4 : ℝ))
        = Real.sqrt 2 / (8 * (Real.sqrt Real.pi ^ 2)) *
            (Real.Gamma (1 / 4 : ℝ) ^ 2 * Real.sqrt Real.pi) := by
            rw [hsq_pi]
            ring
    _ = (Real.sqrt 2 / (8 * Real.sqrt Real.pi)) * Real.Gamma (1 / 4 : ℝ) ^ 2 := by
        field_simp [hsq_ne]

/-- **Chowla–Selberg Formula for `(4, 1, 1)`**: `P(4, 1, 1) = Γ(1 / 4) ^ 2 / (4 * √π)`. -/
theorem fermatBetaPeriod_quartic_one_one :
    fermatBetaPeriod 4 1 1 = Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.sqrt Real.pi) := by
  have hg := fermatBetaPeriod_eq_gamma 4 1 1
  norm_num at hg
  rw [hg, Real.Gamma_one_half_eq]
  ring

/-- **Algebraic Isogeny Period Ratio on the Fermat Quartic**: `P(4, 1, 1) = √2 * P(4, 1, 2)`. -/
theorem fermatBetaPeriod_quartic_ratio :
    fermatBetaPeriod 4 1 1 = Real.sqrt 2 * fermatBetaPeriod 4 1 2 := by
  rw [fermatBetaPeriod_quartic_one_one, fermatBetaPeriod_quartic_one_two]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc
    Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.sqrt Real.pi)
        = (2 / (8 * Real.sqrt Real.pi)) * Real.Gamma (1 / 4 : ℝ) ^ 2 := by ring
    _ = ((Real.sqrt 2 * Real.sqrt 2) / (8 * Real.sqrt Real.pi)) *
          Real.Gamma (1 / 4 : ℝ) ^ 2 := by rw [hsq2]
    _ = Real.sqrt 2 * ((Real.sqrt 2 / (8 * Real.sqrt Real.pi)) *
          Real.Gamma (1 / 4 : ℝ) ^ 2) := by ring

/-- **Cross-Level Cubic Commensurability (`m = 6` vs `m = 3`)**: `2 * P(6, 1, 2)^3 = P(3, 1, 1)^3`.
-/
theorem fermatBetaPeriod_sextic_one_two_cube :
    2 * fermatBetaPeriod 6 1 2 ^ 3 = fermatBetaPeriod 3 1 1 ^ 3 := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
  norm_num at hdup
  have hp6 : fermatBetaPeriod 6 1 2 =
      Real.Gamma (1 / 6 : ℝ) * Real.Gamma (1 / 3 : ℝ) / (6 * Real.sqrt Real.pi) := by
    have hg := fermatBetaPeriod_eq_gamma 6 1 2
    norm_num at hg
    rw [hg, Real.Gamma_one_half_eq]
  have hp3 : fermatBetaPeriod 3 1 1 =
      Real.Gamma (1 / 3 : ℝ) ^ 2 / (3 * Real.Gamma (2 / 3 : ℝ)) := by
    have hg := fermatBetaPeriod_eq_gamma 3 1 1
    norm_num at hg
    rw [hg]
    ring
  have hg23_ne : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow2 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = 4 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hp6_eq : fermatBetaPeriod 6 1 2 = ((2 : ℝ) ^ (2 / 3 : ℝ) / 2) * fermatBetaPeriod 3 1 1 := by
    rw [hp6, hp3]
    calc
      Real.Gamma (1 / 6 : ℝ) * Real.Gamma (1 / 3 : ℝ) / (6 * Real.sqrt Real.pi)
          = (Real.Gamma (1 / 6 : ℝ) * Real.Gamma (2 / 3 : ℝ)) * Real.Gamma (1 / 3 : ℝ) /
              (6 * Real.sqrt Real.pi * Real.Gamma (2 / 3 : ℝ)) := by field_simp [hg23_ne, hsqpi_ne]
      _ = (Real.Gamma (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt Real.pi) *
            Real.Gamma (1 / 3 : ℝ) / (6 * Real.sqrt Real.pi * Real.Gamma (2 / 3 : ℝ)) := by
            rw [hdup]
      _ = ((2 : ℝ) ^ (2 / 3 : ℝ) / 2) *
            (Real.Gamma (1 / 3 : ℝ) ^ 2 / (3 * Real.Gamma (2 / 3 : ℝ))) := by
            field_simp [hg23_ne, hsqpi_ne]
            ring
  rw [hp6_eq]
  calc
    2 * (((2 : ℝ) ^ (2 / 3 : ℝ) / 2) * fermatBetaPeriod 3 1 1) ^ 3
        = (2 * (((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) / 8)) * fermatBetaPeriod 3 1 1 ^ 3 := by ring
    _ = (2 * (4 / 8)) * fermatBetaPeriod 3 1 1 ^ 3 := by rw [hpow2]
    _ = fermatBetaPeriod 3 1 1 ^ 3 := by ring

/-! #### Closed Multi-Modulus Ground Realizations (`m = 3, 4, 5, 7, 8`) -/

/-- Closed ground producer `(3, 1, 1)` on the Fermat cubic (`ℚ(√-3)`-CM elliptic curve). -/
def tripleCubic11 : FermatExponentTriple := ⟨3, 1, 1⟩

/-- Field verification for `tripleCubic11`. -/
theorem tripleCubic11_fields :
    tripleCubic11.deg = 3 ∧ tripleCubic11.expR = 1 ∧ tripleCubic11.expS = 1 := ⟨rfl, rfl, rfl⟩

/-- `tripleCubic11` is a primitive Fermat exponent triple. -/
theorem isPrimitive_tripleCubic11 : IsPrimitiveFermatTriple tripleCubic11 := by
  rw [isPrimitiveFermatTriple_iff, isProperFermatTriple_iff]
  decide

/-- Dimension, third exponent, and CM-type cardinality of `tripleCubic11`. -/
theorem tripleCubic11_invariants :
    thirdExponent tripleCubic11 = 1 ∧ fermatQuotientDim tripleCubic11.deg = 1 ∧
      (fermatCmType 3 1 1).card = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  exact (card_fermatCmType_eq_quotientDim (T := ⟨3, 1, 1⟩)
    isPrimitive_tripleCubic11.1).trans (by decide : fermatQuotientDim 3 = 1)

/-- Closed ground producer `(4, 1, 1)` on the Fermat quartic (`ℚ(i)`-CM elliptic factor). -/
def tripleQuartic11 : FermatExponentTriple := ⟨4, 1, 1⟩

/-- Field verification for `tripleQuartic11`. -/
theorem tripleQuartic11_fields :
    tripleQuartic11.deg = 4 ∧ tripleQuartic11.expR = 1 ∧ tripleQuartic11.expS = 1 := ⟨rfl, rfl, rfl⟩

/-- `tripleQuartic11` is a primitive Fermat exponent triple. -/
theorem isPrimitive_tripleQuartic11 : IsPrimitiveFermatTriple tripleQuartic11 := by
  rw [isPrimitiveFermatTriple_iff, isProperFermatTriple_iff]
  decide

/-- Closed ground producer `(4, 1, 2)` on the Fermat quartic (`y ^ 2 = 1 - x ^ 4` quotient). -/
def tripleQuartic12 : FermatExponentTriple := ⟨4, 1, 2⟩

/-- Field verification for `tripleQuartic12`. -/
theorem tripleQuartic12_fields :
    tripleQuartic12.deg = 4 ∧ tripleQuartic12.expR = 1 ∧ tripleQuartic12.expS = 2 := ⟨rfl, rfl, rfl⟩

/-- `tripleQuartic12` is a primitive Fermat exponent triple. -/
theorem isPrimitive_tripleQuartic12 : IsPrimitiveFermatTriple tripleQuartic12 := by
  rw [isPrimitiveFermatTriple_iff, isProperFermatTriple_iff]
  decide

/-- Dimension and CM-type cardinalities of `(4, 1, 1)` and `(4, 1, 2)`. -/
theorem tripleQuartic_invariants :
    fermatQuotientDim 4 = 1 ∧ (fermatCmType 4 1 1).card = 1 ∧ (fermatCmType 4 1 2).card = 1 := by
  have hdim : fermatQuotientDim 4 = 1 := by decide
  exact ⟨hdim,
    (card_fermatCmType_eq_quotientDim (T := ⟨4, 1, 1⟩) isPrimitive_tripleQuartic11.1).trans hdim,
    (card_fermatCmType_eq_quotientDim (T := ⟨4, 1, 2⟩) isPrimitive_tripleQuartic12.1).trans hdim⟩

/-- Closed ground producer `(5, 1, 1)` on the Fermat quintic (genus-2 `ℚ(ζ_5)`-CM surface). -/
def tripleQuintic11 : FermatExponentTriple := ⟨5, 1, 1⟩

/-- Field verification for `tripleQuintic11`. -/
theorem tripleQuintic11_fields :
    tripleQuintic11.deg = 5 ∧ tripleQuintic11.expR = 1 ∧ tripleQuintic11.expS = 1 := ⟨rfl, rfl, rfl⟩

/-- `tripleQuintic11` is a primitive Fermat exponent triple. -/
theorem isPrimitive_tripleQuintic11 : IsPrimitiveFermatTriple tripleQuintic11 := by
  rw [isPrimitiveFermatTriple_iff, isProperFermatTriple_iff]
  decide

/-- Closed ground producer `(5, 1, 2)` on the Fermat quintic (second genus-2 `ℚ(ζ_5)`-CM type). -/
def tripleQuintic12 : FermatExponentTriple := ⟨5, 1, 2⟩

/-- Field verification for `tripleQuintic12`. -/
theorem tripleQuintic12_fields :
    tripleQuintic12.deg = 5 ∧ tripleQuintic12.expR = 1 ∧ tripleQuintic12.expS = 2 := ⟨rfl, rfl, rfl⟩

/-- `tripleQuintic12` is a primitive Fermat exponent triple. -/
theorem isPrimitive_tripleQuintic12 : IsPrimitiveFermatTriple tripleQuintic12 := by
  rw [isPrimitiveFermatTriple_iff, isProperFermatTriple_iff]
  decide

/-- Ground $S_3$ orbit verification for `swapFermatTriple`, `rotateFermatTriple`, and properness. -/
theorem symmetry_orbit_quartic_quintic :
    swapFermatTriple tripleQuartic12 = ⟨4, 2, 1⟩ ∧ rotateFermatTriple tripleQuintic12 = ⟨5, 2, 2⟩ ∧
      IsProperFermatTriple (swapFermatTriple tripleQuartic12) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [isProperFermatTriple_iff]
  decide

/-- At prime degree `m = 5`, `(5, 1, 1)` and `(5, 1, 2)` have half-totient cardinality `2` and
define distinct genus-2 CM types `Φ_{1, 1} ≠ Φ_{1, 2}` in `(ℤ/5ℤ)ˣ`. -/
theorem quintic_cmTypes_card_and_ne :
    (fermatCmType 5 1 1).card = 2 ∧ (fermatCmType 5 1 2).card = 2 ∧
      fermatCmType 5 1 1 ≠ fermatCmType 5 1 2 := by
  have hdim : fermatQuotientDim 5 = 2 := by decide
  refine ⟨(card_fermatCmType_eq_quotientDim (T := ⟨5, 1, 1⟩)
      isPrimitive_tripleQuintic11.1).trans hdim,
    (card_fermatCmType_eq_quotientDim (T := ⟨5, 1, 2⟩)
      isPrimitive_tripleQuintic12.1).trans hdim, ?_⟩
  intro heq
  let u2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hu2_res : unitResidue u2 = 2 := by
    unfold unitResidue u2
    rw [ZMod.coe_unitOfCoprime]
    decide
  have hmem11 : u2 ∈ fermatCmType 5 1 1 := by
    rw [mem_fermatCmType_iff_mod_lt (by omega), hu2_res]
    decide
  have hmem12 : u2 ∈ fermatCmType 5 1 2 := heq ▸ hmem11
  rw [mem_fermatCmType_iff_mod_lt (by omega), hu2_res] at hmem12
  omega

/-- Closed ground producer `(7, 1, 2)` on the Fermat septic (`Φ_{1, 2} = {1, 2, 4} ⊆ (ℤ/7ℤ)ˣ`). -/
def tripleSeptic12 : FermatExponentTriple := ⟨7, 1, 2⟩

/-- Field verification for `tripleSeptic12`. -/
theorem tripleSeptic12_fields :
    tripleSeptic12.deg = 7 ∧ tripleSeptic12.expR = 1 ∧ tripleSeptic12.expS = 2 := ⟨rfl, rfl, rfl⟩

/-- `tripleSeptic12` is a primitive Fermat exponent triple. -/
theorem isPrimitive_tripleSeptic12 : IsPrimitiveFermatTriple tripleSeptic12 := by
  rw [isPrimitiveFermatTriple_iff, isProperFermatTriple_iff]
  decide

/-- On `(7, 1, 2)`, `Φ_{1, 2}` has card `3` and forms the index-2 subgroup `{1, 2, 4} ⊆ (ℤ/7ℤ)ˣ`. -/
theorem septic12_cmType_subgroup :
    (fermatCmType 7 1 2).card = 3 ∧
      ∀ a ∈ fermatCmType 7 1 2, ∀ b ∈ fermatCmType 7 1 2, a * b ∈ fermatCmType 7 1 2 := by
  have hdim : fermatQuotientDim 7 = 3 := by decide
  refine ⟨(card_fermatCmType_eq_quotientDim (T := ⟨7, 1, 2⟩)
    isPrimitive_tripleSeptic12.1).trans hdim, ?_⟩
  intro a ha b hb
  rw [mem_fermatCmType_iff_mod_lt (by omega)] at ha hb ⊢
  obtain ⟨ha_pos, ha_lt⟩ := unitResidue_pos_and_lt (by omega : 2 ≤ 7) a
  obtain ⟨hb_pos, hb_lt⟩ := unitResidue_pos_and_lt (by omega : 2 ≤ 7) b
  have hmul_res : unitResidue (a * b) = (unitResidue a * unitResidue b) % 7 := by
    unfold unitResidue
    rw [Units.val_mul, ZMod.val_mul]
  rw [hmul_res]
  interval_cases hra : unitResidue a
  all_goals
    interval_cases hrb : unitResidue b
    all_goals omega

/-- Ground genus-2 octic (`m = 8`) CM quotient invariants for `(8, 1, 2)`. -/
theorem octic12_primitivity_and_dim :
    IsPrimitiveFermatTriple ⟨8, 1, 2⟩ ∧ fermatQuotientDim 8 = 2 ∧
      (fermatCmType 8 1 2).card = 2 := by
  have hprim : IsPrimitiveFermatTriple ⟨8, 1, 2⟩ := by
    rw [isPrimitiveFermatTriple_iff, isProperFermatTriple_iff]
    decide
  have hdim : fermatQuotientDim 8 = 2 := by decide
  exact ⟨hprim, hdim, (card_fermatCmType_eq_quotientDim (T := ⟨8, 1, 2⟩) hprim.1).trans hdim⟩

/-- Ground evaluation for `fermatPowerKernel` and `fermatPowerIntegral` at `(1, 1, 1)`. -/
theorem fermatPowerIntegral_one_one_one :
    fermatPowerKernel 1 1 1 (1 / 2 : ℝ) = 1 ∧ fermatPowerIntegral 1 1 1 = 1 := by
  constructor
  · unfold fermatPowerKernel
    norm_num
  · rw [fermatPowerIntegral_eq_beta zero_lt_one zero_lt_one zero_lt_one]
    unfold ProbabilityTheory.beta
    norm_num

/-- Ground evaluation for `fermatLogPeriod` and `cmLogPeriodSum` on `(3, 1, 1)`. -/
theorem cmLogPeriodSum_cubic_eq_single : cmLogPeriodSum 3 1 1 = fermatLogPeriod 3 1 1 := by
  have hcard : (fermatCmType 3 1 1).card = 1 := tripleCubic11_invariants.2.2
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have h1mem : (1 : (ZMod 3)ˣ) ∈ fermatCmType 3 1 1 :=
    one_mem_fermatCmType (T := ⟨3, 1, 1⟩) isPrimitive_tripleCubic11.1
  rw [hu, Finset.mem_singleton] at h1mem
  unfold cmLogPeriodSum
  rw [show fermatCmType 3 1 1 = {(1 : (ZMod 3)ˣ)} by rw [hu, h1mem], Finset.sum_singleton,
    unitResidue_one (by omega)]

/-! #### Genuine Boundary and Hypothesis-Sharpness Counterexamples -/

/-- Closed boundary Fermat triple `(3, 1, 2)` at the exact threshold `r + s = m`. -/
def tripleBoundaryCubic12 : FermatExponentTriple := ⟨3, 1, 2⟩

/-- Field verification for `tripleBoundaryCubic12`. -/
theorem tripleBoundaryCubic12_fields :
    tripleBoundaryCubic12.deg = 3 ∧ tripleBoundaryCubic12.expR = 1 ∧
      tripleBoundaryCubic12.expS = 2 := ⟨rfl, rfl, rfl⟩

/-- **Sharpness 1 (`r + s = m` Boundary Obstruction)**: whenever `2 ≤ m`, `0 < r`, and `r < m`,
at `s = m - r` (`r + s = m`), `fermatCmType m r (m - r) = ∅`, violating the half-totient law. -/
theorem boundary_add_eq_deg_cmType_empty {m r : ℕ} (hm : 2 ≤ m) (hr : 0 < r) (hr_lt : r < m) :
    ¬ IsProperFermatTriple ⟨m, r, m - r⟩ ∧ fermatCmType m r (m - r) = ∅ ∧
      (fermatCmType m r (m - r)).card * 2 ≠ Nat.totient m := by
  have hEmpty : fermatCmType m r (m - r) = ∅ := by
    ext k
    simp only [Finset.notMem_empty, iff_false]
    rw [mem_fermatCmType_iff (by omega), not_lt]
    have hrefl := fermatFrac_add_neg (by omega) k (Nat.not_dvd_of_pos_of_lt hr hr_lt)
    have hsame : fermatFrac (-k) r = fermatFrac k (m - r) := by
      cases m with
      | zero => omega
      | succ n =>
        unfold fermatFrac
        rw [mul_mod_eq_zmod_val (by omega) (-k) r, mul_mod_eq_zmod_val (by omega) k (n + 1 - r)]
        congr 2
        rw [Units.val_neg, Nat.cast_sub hr_lt.le, Nat.cast_add, Nat.cast_one]
        have hzero : ((n : ZMod (n + 1)) + 1) = 0 := by exact_mod_cast ZMod.natCast_self (n + 1)
        rw [hzero, zero_sub, mul_neg, neg_mul]
    rw [← hsame, hrefl]
  refine ⟨?_, hEmpty, ?_⟩
  · rw [isProperFermatTriple_iff]
    intro hprop
    have hsum : r + (m - r) < m := hprop.2.2.2
    omega
  · rw [hEmpty, Finset.card_empty, zero_mul]
    exact (Nat.totient_pos.mpr (by omega)).ne

/-- Ground sharpness verification on `tripleBoundaryCubic12 = (3, 1, 2)`. -/
theorem tripleBoundaryCubic12_sharpness :
    ¬ IsProperFermatTriple tripleBoundaryCubic12 ∧ thirdExponent tripleBoundaryCubic12 = 0 ∧
      fermatCmType 3 1 2 = ∅ := by
  have hb := boundary_add_eq_deg_cmType_empty (m := 3) (r := 1) (by omega) (by omega) (by omega)
  exact ⟨hb.1, by decide, hb.2.1⟩

/-- Closed imprimitive Fermat triple `(6, 2, 2)` with `gcd(2, 2, 6) = 2 > 1`. -/
def tripleImprimitiveSextic22 : FermatExponentTriple := ⟨6, 2, 2⟩

/-- Field verification for `tripleImprimitiveSextic22`. -/
theorem tripleImprimitiveSextic22_fields :
    tripleImprimitiveSextic22.deg = 6 ∧ tripleImprimitiveSextic22.expR = 2 ∧
      tripleImprimitiveSextic22.expS = 2 := ⟨rfl, rfl, rfl⟩

/-- **Sharpness 2 (Imprimitivity `(m, r, s) = (6, 2, 2)` where `gcd(2, 2, 6) = 2 > 1`)**. -/
theorem imprimitive_sextic22_sharpness :
    IsProperFermatTriple tripleImprimitiveSextic22 ∧
      ¬ IsPrimitiveFermatTriple tripleImprimitiveSextic22 ∧
      (∃ z : ZMod 6, z ≠ 0 ∧ z * (2 : ZMod 6) = 0) := by
  refine ⟨?_, ?_, ⟨3, by decide, by decide⟩⟩
  · rw [isProperFermatTriple_iff]
    decide
  · rw [isPrimitiveFermatTriple_iff, isProperFermatTriple_iff]
    decide

/-- Companion period factorization `P(6, 2, 2) = (1 / 2) * P(3, 1, 1)` and boundary exponent `0`. -/
theorem imprimitive_sextic22_period_eq :
    fermatBetaPeriod tripleImprimitiveSextic22.deg tripleImprimitiveSextic22.expR
        tripleImprimitiveSextic22.expS = (1 / 2 : ℝ) * fermatBetaPeriod 3 1 1 ∧
      thirdExponent tripleBoundaryCubic12 = 0 ∧
      IsProperFermatTriple tripleImprimitiveSextic22 := by
  refine ⟨?_, by decide, imprimitive_sextic22_sharpness.1⟩
  simpa [tripleImprimitiveSextic22] using fermatBetaPeriod_mul_scale (d := 2) (by omega) 3 1 1

/-- **Sharpness 3 (Degenerate Modulus `m = 2` Breaking CM Complex Conjugation)**. -/
theorem degenerate_mod_two_sharpness :
    Odd (Nat.totient 2) ∧ fermatQuotientDim 2 = 0 ∧ (∀ k : (ZMod 2)ˣ, -k = k) ∧
      ∀ S : Finset (ZMod 2)ˣ, S.Nonempty → ¬ Disjoint S (conjUnitsFinset S) := by
  have hneg : ∀ k : (ZMod 2)ˣ, -k = k := by decide
  refine ⟨by decide, by decide, hneg, ?_⟩
  intro S ⟨k, hk⟩ hdisj
  have hk_conj : k ∈ conjUnitsFinset S := by
    rw [mem_conjUnitsFinset_iff, hneg k]
    exact hk
  exact Finset.disjoint_left.mp hdisj hk hk_conj

/-- **Sharpness 4 (`r = 0` Pole Obstruction & Integral Divergence at `u = 0`)**. -/
theorem zero_expR_pole_and_divergence {m s : ℕ} (hm : 1 ≤ m) (b : ℝ) :
    ¬ DifferentiableAt ℂ Complex.Gamma (((0 : ℕ) : ℂ) / (m : ℂ)) ∧ fermatBetaPeriod m 0 s = 0 ∧
      ¬ IntervalIntegrable
        (fun u : ℝ ↦ u ^ (((0 : ℕ) : ℝ) - 1) * (1 - u ^ m) ^ (b - 1)) volume 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using Complex.not_differentiableAt_Gamma_zero
  · rw [fermatBetaPeriod_eq_gamma]
    simp [Real.Gamma_zero]
  · intro hint
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hker : IntervalIntegrable (fermatPowerKernel (m : ℝ) 0 b) volume 0 1 := by
      refine hint.congr fun u _ ↦ ?_
      unfold fermatPowerKernel
      rw [Nat.cast_zero, Real.rpow_natCast]
    have hpos := (intervalIntegrable_fermatPowerKernel_iff hm_pos).mp hker
    linarith [hpos.1]

/-- **Sharpness 5 (Upper-Endpoint Divergence at `s = 0` / `b = 0`)**. -/
theorem zero_expS_divergence {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    ¬ IntervalIntegrable
      (fun u : ℝ ↦ u ^ (a - 1) * (1 - u ^ m) ^ (((0 : ℕ) : ℝ) / (m : ℝ) - 1)) volume 0 1 := by
  intro hint
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hker : IntervalIntegrable (fermatPowerKernel (m : ℝ) a 0) volume 0 1 := by
    refine hint.congr fun u _ ↦ ?_
    unfold fermatPowerKernel
    rw [Nat.cast_zero, zero_div, Real.rpow_natCast]
  have hpos := (intervalIntegrable_fermatPowerKernel_iff hm_pos).mp hker
  linarith [hpos.2]

end NumberTheory.LFunctions.FermatPeriodBeta
