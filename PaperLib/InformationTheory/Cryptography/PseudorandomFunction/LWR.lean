module

public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
public import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.GGM.Security
public import CslibFrontier.Crypto.Game.CloseTo.IntBox
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.ValMinAbs
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Learning With Rounding (LWR) and Key-Homomorphic PRFs

Formalizes Learning With Rounding (Banerjee–Peikert–Rosen, EUROCRYPT 2012) and almost
key-homomorphic PRFs (Boneh–Lewi–Montgomery–Raghunathan, CRYPTO 2013) on `CslibFrontier`.

## Main definitions

- `IsRoundingBorder`, `lwrIsBorderBool`: `B`-rounding border in `ZMod q` and its polytime test.
- `lwrAdvantage`, `DecisionModuleLWRWith`, `DecisionModuleLWR`: Module-LWR games and hardness.
- `lwrRomPRFAdvantage`, `lwrPRG`: ROM PRF advantage and binary-secret LWR PRG for GGM.

## Main results

- `card_isRoundingBorder_le`, `dist_modulusSwitch_uniform_le`, `dist_modulusSwitch_uniform_eq_zero`:
  at most `2 * B * p` border points (`0 < p ≤ q`), rounding uniformity `≤ p / q` (`0` if `p ∣ q`).
- `lwr_advantage_le_moduleLWE`, `decisionModuleLWRWith_of_decisionModuleLWEWith`,
  `decisionModuleLWR_of_decisionModuleLWE`: BPR '12 Theorem 3.2 secret-agnostic LWE → LWR reduction
  via the publicly testable `Border_{2B}` event.
- `lwr_almostKeyHomomorphic`, `lwrRomPRF_advantage_le`, `lwrGGM_pseudorandomFunction`: BLMR '13
  almost key-homomorphism (`{-1, 0, 1}` error), `Q`-query ROM PRF reduction, and GGM PRF.
- `witness_lwr_q16_p4_B1`: non-vacuity witness at `q = 16, p = 4, B = 1`.

## References

- A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and Lattices*, EUROCRYPT 2012,
  doi:10.1007/978-3-642-29011-4_42, OpenAlex:W190530026.
- D. Boneh, K. Lewi, H. Montgomery, A. Raghunathan, *Key Homomorphic PRFs and Their Applications*,
  CRYPTO 2013, doi:10.1007/978-3-642-40041-4_23, OpenAlex:W2154059840.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PseudorandomFunction

open Cslib Cslib.Crypto Cslib.Probability Probability Turing.MultiTapeTM
open scoped Matrix NNReal ENNReal Cslib.Probability.PMF

/-! ### 1. Rounding Border and Uniformity of Nearest-Integer Modulus Switching -/

section RoundingBorder

/-- Integer-only nearest-integer scaling `round ((p / q) * a)` for `0 < q`. -/
@[expose] def lwrRoundInt (q p : ℕ) (a : ℤ) : ℤ :=
  (2 * (p : ℤ) * a + q) / (2 * (q : ℤ))

/-- Left integer endpoint of the fiber `{a : ℤ | lwrRoundInt q p a = k}`. -/
@[expose] def lwrFiberLeft (q p : ℕ) (k : ℤ) : ℤ :=
  ((2 * k - 1) * (q : ℤ) + 2 * (p : ℤ) - 1) / (2 * (p : ℤ))

private theorem modulusSwitch_intCast_eq_lwrRoundInt {q : ℕ} (hq : 0 < q) (p : ℕ) (a : ℤ) :
    ZMod.modulusSwitch p (a : ZMod q) = (lwrRoundInt q p a : ZMod p) := by
  rw [ZMod.modulusSwitch_intCast hq.ne', ZMod.round_scale_eq_div hq p a]; rfl

private theorem lwrRoundInt_add_mul_q {q : ℕ} (hq : 0 < q) (p : ℕ) (a k : ℤ) :
    lwrRoundInt q p (a + q * k) = lwrRoundInt q p a + p * k := by
  unfold lwrRoundInt
  rw [show 2 * (p : ℤ) * (a + q * k) + q = (2 * (p : ℤ) * a + q) + (2 * (q : ℤ)) * (p * k)
    by ring, Int.add_mul_ediv_left _ _ (by omega)]

private theorem lwrRoundInt_mono {q p : ℕ} (hq : 0 < q) {a b : ℤ} (hab : a ≤ b) :
    lwrRoundInt q p a ≤ lwrRoundInt q p b :=
  Int.ediv_le_ediv (by omega) (by nlinarith)

private theorem lwrRoundInt_succ_le {q p : ℕ} (hq : 0 < q) (hpq : p ≤ q) (a : ℤ) :
    lwrRoundInt q p (a + 1) ≤ lwrRoundInt q p a + 1 := by
  have h := Int.ediv_le_ediv (c := 2 * (q : ℤ)) (by omega)
    (show 2 * (p : ℤ) * (a + 1) + q ≤ (2 * (p : ℤ) * a + q) + 2 * (q : ℤ) * 1 by nlinarith)
  rwa [Int.add_mul_ediv_left _ _ (by omega)] at h

private theorem lwrRoundInt_zero {q : ℕ} (hq : 0 < q) (p : ℕ) : lwrRoundInt q p 0 = 0 := by
  simpa [lwrRoundInt] using Int.ediv_eq_zero_of_lt (a := (q : ℤ)) (b := 2 * q) (by omega) (by omega)

private theorem lwrRoundInt_step_eq_one {q p : ℕ} (hq : 0 < q) (hpq : p ≤ q) (a : ℤ)
    (hne : lwrRoundInt q p (a + 1) ≠ lwrRoundInt q p a) :
    lwrRoundInt q p (a + 1) = lwrRoundInt q p a + 1 := by
  have := lwrRoundInt_mono (p := p) hq (a := a) (b := a + 1) (by omega)
  have := lwrRoundInt_succ_le hq hpq a; omega

private theorem lwrRoundInt_exists_jump_nat {q p : ℕ} (a : ℤ) {k : ℕ}
    (h : lwrRoundInt q p (a + k) ≠ lwrRoundInt q p a) :
    ∃ j < k, lwrRoundInt q p (a + j) = lwrRoundInt q p a ∧
      lwrRoundInt q p (a + j + 1) ≠ lwrRoundInt q p (a + j) := by
  have hex : ∃ n : ℕ, lwrRoundInt q p (a + n) ≠ lwrRoundInt q p a := ⟨k, h⟩
  set n := Nat.find hex
  have hn : lwrRoundInt q p (a + n) ≠ lwrRoundInt q p a := Nat.find_spec hex
  have hnk : n ≤ k := Nat.find_min' hex h
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun hz => hn (by simp [hz])
  have hprev : lwrRoundInt q p (a + (n - 1 : ℕ)) = lwrRoundInt q p a :=
    not_not.mp (Nat.find_min hex (by omega))
  exact ⟨n - 1, by omega, hprev, by rwa [hprev, show a + ((n - 1 : ℕ) : ℤ) + 1 = a + n by omega]⟩

/-- A residue `x : ZMod q` lies on the `B`-rounding border for modulus switching `q → p` if some
integer perturbation `e` with `|e| ≤ B` changes `ZMod.modulusSwitch p`. -/
@[expose] def IsRoundingBorder (q p B : ℕ) (x : ZMod q) : Prop :=
  ∃ e : ℤ, |e| ≤ B ∧ ZMod.modulusSwitch p (x + (e : ZMod q)) ≠ ZMod.modulusSwitch p x

/-- Executable constant-time Boolean test for `IsRoundingBorder q p B` for `0 < p ≤ q`. -/
@[expose] def lwrIsBorderBool (q p B : ℕ) (x : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (decide (lwrRoundInt q p ((x : ℤ) + B) ≠ lwrRoundInt q p x) ||
      decide (lwrRoundInt q p ((x : ℤ) - B) ≠ lwrRoundInt q p x))

private theorem zmod_add_one_ne_self {p : ℕ} (hp2 : 2 ≤ p) (k : ℤ) :
    ((k + 1 : ℤ) : ZMod p) ≠ (k : ZMod p) := fun hmod => by
  have h1 : ((1 : ℤ) : ZMod p) = 0 := by simpa [Int.cast_add] using congrArg (· - (k : ZMod p)) hmod
  have := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mp h1))
  omega

/-- For `0 < p ≤ q`, `lwrIsBorderBool q p B x.val` decides `IsRoundingBorder q p B x`. -/
theorem lwrIsBorderBool_eq_true_iff {q p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) (x : ZMod q) :
    lwrIsBorderBool q p B x.val = true ↔ IsRoundingBorder q p B x := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq; have : NeZero q := ⟨hq.ne'⟩
  have hx : ((x.val : ℤ) : ZMod q) = x := by simp
  simp only [lwrIsBorderBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp2, hpos | hneg⟩
    · obtain ⟨j, hj, heq, hstep⟩ := lwrRoundInt_exists_jump_nat (q := q) (p := p) x.val hpos
      refine ⟨((j + 1 : ℕ) : ℤ), by rw [Nat.abs_cast]; omega, ?_⟩
      rw [← hx, ← Int.cast_add, modulusSwitch_intCast_eq_lwrRoundInt hq,
        modulusSwitch_intCast_eq_lwrRoundInt hq,
        show (x.val : ℤ) + ((j + 1 : ℕ) : ℤ) = (x.val : ℤ) + j + 1 by push_cast; ring,
        lwrRoundInt_step_eq_one hq hpq _ hstep, heq]
      exact zmod_add_one_ne_self hp2 _
    · have hex : ∃ n : ℕ, lwrRoundInt q p ((x.val : ℤ) - n) ≠ lwrRoundInt q p x.val := ⟨B, hneg⟩
      set n := Nat.find hex
      have hn : lwrRoundInt q p ((x.val : ℤ) - n) ≠ lwrRoundInt q p x.val := Nat.find_spec hex
      have hnb : n ≤ B := Nat.find_min' hex hneg
      have hn0 : 0 < n := Nat.pos_of_ne_zero fun hz => hn (by simp [hz])
      have hprev : lwrRoundInt q p ((x.val : ℤ) - (n - 1 : ℕ)) = lwrRoundInt q p x.val :=
        not_not.mp (Nat.find_min hex (by omega))
      have hsub : (x.val : ℤ) - n + 1 = (x.val : ℤ) - (n - 1 : ℕ) := by omega
      have hstep := lwrRoundInt_step_eq_one hq hpq ((x.val : ℤ) - n) (by rwa [hsub, hprev, ne_comm])
      rw [hsub, hprev] at hstep; refine ⟨-(n : ℤ), by simp [hnb], ?_⟩
      rw [← hx, ← Int.cast_add, show (x.val : ℤ) + -(n : ℤ) = (x.val : ℤ) - n by ring,
        modulusSwitch_intCast_eq_lwrRoundInt hq, modulusSwitch_intCast_eq_lwrRoundInt hq, hstep]
      exact (zmod_add_one_ne_self hp2 _).symm
  · rintro ⟨e, he, hne⟩
    refine ⟨by by_contra hlt; have hp1 : p = 1 := by omega
               subst hp1; exact hne (Subsingleton.elim _ _), ?_⟩
    have hne_int : lwrRoundInt q p ((x.val : ℤ) + e) ≠ lwrRoundInt q p x.val := fun heq => hne <| by
      rw [← hx, ← Int.cast_add, modulusSwitch_intCast_eq_lwrRoundInt hq,
        modulusSwitch_intCast_eq_lwrRoundInt hq, heq]
    rcases le_or_gt 0 e with h0 | h0
    · left; have := lwrRoundInt_mono (p := p) hq (a := x.val) (b := (x.val : ℤ) + e) (by omega)
      have := lwrRoundInt_mono (p := p) hq (a := (x.val : ℤ) + e) (b := (x.val : ℤ) + B)
        (by rw [abs_le] at he; omega); omega
    · right; have := lwrRoundInt_mono (p := p) hq (a := (x.val : ℤ) - B) (b := (x.val : ℤ) + e)
        (by rw [abs_le] at he; omega)
      have := lwrRoundInt_mono (p := p) hq (a := (x.val : ℤ) + e) (b := x.val) (by omega); omega

/-- **BPR '12 `Border_{2B}` shift lemma**: if `x` lies on the `B`-rounding border and `|e| ≤ B`,
then `x + e` lies on the `2B`-rounding border (testable on `x + e` alone). -/
theorem isRoundingBorder_two_mul_of_add {q p B : ℕ} {x e : ZMod q}
    (hx : IsRoundingBorder q p B x) (he : |e.valMinAbs| ≤ B) :
    IsRoundingBorder q p (2 * B) (x + e) := by
  obtain ⟨δ, hδ, hne⟩ := hx
  by_cases hxe : ZMod.modulusSwitch p (x + e) = ZMod.modulusSwitch p x
  · refine ⟨δ - e.valMinAbs, by have := abs_sub δ e.valMinAbs; push_cast; linarith, ?_⟩
    rwa [show x + e + ((δ - e.valMinAbs : ℤ) : ZMod q) = x + (δ : ZMod q) by push_cast; ring, hxe]
  · refine ⟨-e.valMinAbs, by rw [abs_neg]; push_cast; linarith [abs_nonneg e.valMinAbs], ?_⟩
    rw [show x + e + ((-e.valMinAbs : ℤ) : ZMod q) = x by push_cast; ring]; exact Ne.symm hxe

/-- If a `B`-bounded error `e` changes `ZMod.modulusSwitch p`, then `x + e` is on `Border_{2B}`. -/
theorem isRoundingBorder_two_mul_of_modulusSwitch_ne {q p B : ℕ} {x e : ZMod q}
    (he : |e.valMinAbs| ≤ B) (hne : ZMod.modulusSwitch p (x + e) ≠ ZMod.modulusSwitch p x) :
    IsRoundingBorder q p (2 * B) (x + e) :=
  isRoundingBorder_two_mul_of_add ⟨e.valMinAbs, he, by rwa [ZMod.coe_valMinAbs]⟩ he

private theorem card_lwrJumpSet {q p : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    letI : NeZero q := ⟨(lt_of_lt_of_le hp hpq).ne'⟩
    ((Finset.univ : Finset (ZMod q)).filter
      (fun y : ZMod q => lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val)).card = p := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq; let : NeZero q := ⟨hq.ne'⟩
  have htele (n : ℕ) : ∑ k ∈ Finset.range n, (lwrRoundInt q p ((k : ℤ) + 1) - lwrRoundInt q p k) =
      lwrRoundInt q p n - lwrRoundInt q p 0 := by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum : ∑ y : ZMod q, (lwrRoundInt q p (y.val + 1) - lwrRoundInt q p y.val) = (p : ℤ) := by
    have hfin : ∑ y : ZMod q, (lwrRoundInt q p (y.val + 1) - lwrRoundInt q p y.val) =
        ∑ k ∈ Finset.range q, (lwrRoundInt q p (k + 1) - lwrRoundInt q p k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        lwrRoundInt q p ((k : ℤ) + 1) - lwrRoundInt q p k) q]
      refine (Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ fun i => ?_).symm
      have hi : ((ZMod.finEquiv q) i).val = i.val := by cases q with | zero => omega | succ _ => rfl
      simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hi]
    have hqval : lwrRoundInt q p q = p := by
      simpa [lwrRoundInt_zero hq p] using lwrRoundInt_add_mul_q hq p 0 1
    rw [hfin, htele q, hqval, lwrRoundInt_zero hq p, sub_zero]
  have hboole : ∑ y : ZMod q, (lwrRoundInt q p (y.val + 1) - lwrRoundInt q p y.val) =
      (((Finset.univ : Finset (ZMod q)).filter
        (fun y : ZMod q => lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val
    · rw [ite_eq_left h, lwrRoundInt_step_eq_one hq hpq y.val h]; simp
    · push Not at h; rw [ite_eq_right (not_not.mpr h), h]; simp
  omega

private theorem mem_jump_image_of_isRoundingBorder {q p B : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    {x : ZMod q} (hx : IsRoundingBorder q p B x) :
    letI : NeZero q := ⟨(lt_of_lt_of_le hp hpq).ne'⟩
    ∃ y : ZMod q, lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val ∧
      ∃ δ ∈ Finset.Ioc (-(B : ℤ)) (B : ℤ), y + (δ : ZMod q) = x := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq; let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨e, he, hne⟩ := hx
  have hne_int : lwrRoundInt q p ((x.val : ℤ) + e) ≠ lwrRoundInt q p x.val := fun heq => hne <| by
    have hx' : ((x.val : ℤ) : ZMod q) = x := by simp
    rw [← hx', ← Int.cast_add, modulusSwitch_intCast_eq_lwrRoundInt hq,
      modulusSwitch_intCast_eq_lwrRoundInt hq, heq]
  have jump_mod (t : ℤ) (ht : lwrRoundInt q p (t + 1) ≠ lwrRoundInt q p t) :
      lwrRoundInt q p (((t : ZMod q).val : ℤ) + 1) ≠ lwrRoundInt q p (t : ZMod q).val := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
      (by simp : (((t : ZMod q).val : ℤ) : ZMod q) = (t : ZMod q))
    intro heq; apply ht
    rw [show t = ((t : ZMod q).val : ℤ) + q * k by linarith,
      show ((t : ZMod q).val : ℤ) + q * k + 1 = (((t : ZMod q).val : ℤ) + 1) + q * k by ring,
      lwrRoundInt_add_mul_q hq, lwrRoundInt_add_mul_q hq, heq]
  rcases le_or_gt 0 e with h0 | h0
  · obtain ⟨j, hj, _, hjump⟩ := lwrRoundInt_exists_jump_nat (q := q) (p := p) x.val (k := e.toNat)
      (by rwa [Int.toNat_of_nonneg h0])
    have : j < B := by rw [abs_le] at he; omega
    exact ⟨(((x.val : ℤ) + j : ℤ) : ZMod q), jump_mod _ hjump, -(j : ℤ),
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by push_cast; simp⟩
  · let k : ℕ := (-e).toNat; have hk : (k : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    obtain ⟨j, hj, _, hjump⟩ := lwrRoundInt_exists_jump_nat (q := q) (p := p) ((x.val : ℤ) + e)
      (k := k) (by rw [show (x.val : ℤ) + e + k = x.val by omega]; exact Ne.symm hne_int)
    have : k ≤ B := by rw [abs_le] at he; omega
    refine ⟨(((x.val : ℤ) + e + j : ℤ) : ZMod q), jump_mod _ hjump, (k - j : ℤ),
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← Int.cast_add, show (x.val : ℤ) + e + j + (k - j) = x.val by omega]; simp

/-- **Border cardinality bound**: for `0 < p ≤ q` and error bound `B`, at most `2 * B * p`
residues in `ZMod q` lie on the `B`-rounding border for `ZMod.modulusSwitch p`. -/
theorem card_isRoundingBorder_le {q p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    letI : NeZero q := ⟨(lt_of_lt_of_le hp hpq).ne'⟩
    letI := Classical.decPred (IsRoundingBorder q p B)
    (Finset.univ.filter (IsRoundingBorder q p B)).card ≤ 2 * B * p := by
  let : NeZero q := ⟨(lt_of_lt_of_le hp hpq).ne'⟩; classical
  let J := (Finset.univ : Finset (ZMod q)).filter fun y =>
    lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val
  let S : Finset ℤ := Finset.Ioc (-(B : ℤ)) (B : ℤ)
  have hsub : Finset.univ.filter (IsRoundingBorder q p B) ⊆
      (J ×ˢ S).image (fun u : ZMod q × ℤ => u.1 + (u.2 : ZMod q)) := fun x hx => by
    obtain ⟨y, hy, δ, hδ, hxy⟩ :=
      mem_jump_image_of_isRoundingBorder hp hpq (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨(y, δ), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩, hδ⟩, hxy⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <| by
    rw [Finset.card_product, card_lwrJumpSet hp hpq, show S.card = 2 * B by
      simp only [S, Int.card_Ioc]; omega, Nat.mul_comm]

/-! #### Fiber Sizes and Uniformity under Modulus Switching -/

private theorem lwrFiberLeft_mul_bounds {q p : ℕ} (hp : 0 < p) (k : ℤ) :
    (2 * k - 1) * (q : ℤ) ≤ 2 * (p : ℤ) * lwrFiberLeft q p k ∧
      2 * (p : ℤ) * lwrFiberLeft q p k < (2 * k - 1) * (q : ℤ) + 2 * (p : ℤ) := by
  unfold lwrFiberLeft; set num := (2 * k - 1) * (q : ℤ) + 2 * (p : ℤ) - 1
  have := Int.emod_nonneg num (by omega : 2 * (p : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos num (by omega : (0 : ℤ) < 2 * (p : ℤ))
  have := Int.mul_ediv_add_emod num (2 * (p : ℤ)); constructor <;> linarith

private theorem lwrFiberLeft_le_iff {q p : ℕ} (hp : 0 < p) (k a : ℤ) :
    lwrFiberLeft q p k ≤ a ↔ (2 * k - 1) * (q : ℤ) ≤ 2 * (p : ℤ) * a := by
  have := lwrFiberLeft_mul_bounds (q := q) hp k; constructor <;> intro h <;> nlinarith

private theorem lwrRoundInt_eq_iff {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (a k : ℤ) :
    lwrRoundInt q p a = k ↔ lwrFiberLeft q p k ≤ a ∧ a < lwrFiberLeft q p (k + 1) := by
  have := Int.emod_nonneg (2 * (p : ℤ) * a + q) (by omega : 2 * (q : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (2 * (p : ℤ) * a + q) (by omega : (0 : ℤ) < 2 * (q : ℤ))
  have hdiv := Int.mul_ediv_add_emod (2 * (p : ℤ) * a + q) (2 * (q : ℤ))
  have h1 := lwrFiberLeft_le_iff (q := q) hp k a
  have h2 := lwrFiberLeft_le_iff (q := q) hp (k + 1) a
  unfold lwrRoundInt; constructor
  · intro heq; rw [heq] at hdiv
    exact ⟨h1.mpr (by nlinarith), not_le.mp fun h => by have := h2.mp h; nlinarith⟩
  · rintro ⟨hlo, hhi⟩; have := h1.mp hlo
    have : ¬ (2 * (k + 1) - 1) * (q : ℤ) ≤ 2 * (p : ℤ) * a := fun h => not_lt.mpr (h2.mpr h) hhi
    nlinarith

private theorem lwrFiberLeft_add_p {q p : ℕ} (hp : 0 < p) (k : ℤ) :
    lwrFiberLeft q p (k + p) = lwrFiberLeft q p k + q := by
  unfold lwrFiberLeft
  rw [show (2 * (k + p) - 1) * (q : ℤ) + 2 * (p : ℤ) - 1 =
      ((2 * k - 1) * (q : ℤ) + 2 * (p : ℤ) - 1) + (2 * (p : ℤ)) * q by ring,
    Int.add_mul_ediv_left _ _ (by omega)]

private theorem lwrFiberLeft_mono {q p : ℕ} (hp : 0 < p) {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    lwrFiberLeft q p k₁ ≤ lwrFiberLeft q p k₂ :=
  Int.ediv_le_ediv (by omega) (by nlinarith)

private theorem lwrFiber_mul_bounds {q p : ℕ} (hp : 0 < p) (k : ℤ) :
    (q : ℤ) - p < (p : ℤ) * (lwrFiberLeft q p (k + 1) - lwrFiberLeft q p k) ∧
      (p : ℤ) * (lwrFiberLeft q p (k + 1) - lwrFiberLeft q p k) < (q : ℤ) + p := by
  have := lwrFiberLeft_mul_bounds (q := q) hp k
  have := lwrFiberLeft_mul_bounds (q := q) hp (k + 1)
  constructor <;> nlinarith

private theorem card_modulusSwitch_fiber {q p : ℕ} [NeZero q] [NeZero p] (y : ZMod p) :
    ((Finset.univ : Finset (ZMod q)).filter (fun x => ZMod.modulusSwitch p x = y)).card =
      (lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val).toNat := by
  have hq : 0 < q := NeZero.pos q; have hp : 0 < p := NeZero.pos p
  let L0 : ℤ := lwrFiberLeft q p 0
  have hper : lwrFiberLeft q p p = L0 + q := by simpa [L0] using lwrFiberLeft_add_p (q := q) hp 0
  rw [← Int.card_Ico (lwrFiberLeft q p y.val) (lwrFiberLeft q p (y.val + 1))]
  refine (Finset.card_bij
    (s := Finset.Ico (lwrFiberLeft q p y.val) (lwrFiberLeft q p (y.val + 1)))
    (t := (Finset.univ : Finset (ZMod q)).filter (fun x => ZMod.modulusSwitch p x = y))
    (fun a _ => (a : ZMod q)) ?_ ?_ ?_).symm
  · intro a ha; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [modulusSwitch_intCast_eq_lwrRoundInt hq,
      (lwrRoundInt_eq_iff hq hp a y.val).mpr (Finset.mem_Ico.mp ha), Int.cast_natCast,
      ZMod.natCast_zmod_val]
  · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_Ico] at ha₁ ha₂
    have hlo := lwrFiberLeft_mono (q := q) hp (k₁ := 0) (k₂ := y.val) (by omega)
    have hhi := (lwrFiberLeft_mono (q := q) hp (k₁ := y.val + 1) (k₂ := p)
      (by have := y.val_lt; omega)).trans hper.le
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a₁ a₂ q).mp heq
    have hk0 : k = 0 := by nlinarith
    subst hk0; linarith
  · intro x hx; let a : ℤ := L0 + (x.val - L0) % (q : ℤ)
    have hr0 := Int.emod_nonneg (x.val - L0) (by omega : (q : ℤ) ≠ 0)
    have hrq := Int.emod_lt_of_pos (x.val - L0) (by omega : (0 : ℤ) < q)
    have ha_cast : (a : ZMod q) = x := by
      simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub x.val a q).mpr
        ⟨-((x.val - L0) / (q : ℤ)), by
          have := Int.mul_ediv_add_emod (x.val - L0) (q : ℤ); linarith⟩).symm
    have h1 := (lwrRoundInt_eq_iff hq hp a (lwrRoundInt q p a)).mp rfl
    have hge : 0 ≤ lwrRoundInt q p a := by
      by_contra h; have := lwrFiberLeft_mono (q := q) hp (k₁ := lwrRoundInt q p a + 1) (k₂ := 0)
        (by omega); omega
    have hlt : lwrRoundInt q p a < p := by
      by_contra h; have := lwrFiberLeft_mono (q := q) hp (k₁ := p) (k₂ := lwrRoundInt q p a)
        (by omega); omega
    have hval : lwrRoundInt q p a = y.val := by
      have hnat : ((lwrRoundInt q p a).toNat : ZMod p) = y := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hge, ← modulusSwitch_intCast_eq_lwrRoundInt hq,
          ha_cast, (Finset.mem_filter.mp hx).2]
      have := congrArg ZMod.val hnat
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this; omega
    exact ⟨a, Finset.mem_Ico.mpr ((lwrRoundInt_eq_iff hq hp a y.val).mp hval), ha_cast⟩

private theorem toReal_map_modulusSwitch_apply {q p : ℕ} [NeZero q] [NeZero p] (y : ZMod p) :
    (((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p)) y).toReal =
      ((lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val : ℤ) : ℝ) / q := by
  have hmono := sub_nonneg.mpr (lwrFiberLeft_mono (q := q) (NeZero.pos p)
    (k₁ := y.val) (k₂ := y.val + 1) (by omega))
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
      split <;> simp [PMF.uniformOfFintype_apply, NeZero.ne q],
    show ((lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val : ℤ) : ℝ) / q =
      (((Finset.univ : Finset (ZMod q)).filter
        (fun x => ZMod.modulusSwitch p x = y)).card : ℝ) / q by
      rw [card_modulusSwitch_fiber y]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hmono).symm,
    Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ZMod.modulusSwitch p x = y
  · simp [h, PMF.uniformOfFintype_apply, div_eq_mul_inv]
  · simp [h, Ne.symm h]

/-- When `p ∣ q`, nearest-integer modulus switching maps uniform `ZMod q` to uniform `ZMod p`. -/
theorem dist_modulusSwitch_uniform_eq_zero {q p : ℕ} [NeZero q] [NeZero p] (hdvd : p ∣ q) :
    dist ((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p))
      (PMF.uniformOfFintype (ZMod p)) = 0 := by
  obtain ⟨t, ht⟩ := hdvd; rw [dist_eq_zero]; ext y
  have hfiber : lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val = t := by
    have ⟨hlo, hhi⟩ := lwrFiber_mul_bounds (q := q) (NeZero.pos p) y.val
    rw [show (q : ℤ) = (p : ℤ) * t by exact_mod_cast ht] at hlo hhi; nlinarith
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [toReal_map_modulusSwitch_apply, hfiber, PMF.uniformOfFintype_apply, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have ht0 : (t : ℝ) ≠ 0 := by
    exact_mod_cast (show t ≠ 0 by rintro rfl; exact NeZero.ne q (by simpa using ht))
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [show (q : ℝ) = (p : ℝ) * t by exact_mod_cast ht]; push_cast; field_simp

/-- **Modulus-switching uniformity bound**: pushforward of uniform `ZMod q` under
`ZMod.modulusSwitch p` has statistical distance at most `p / q` from uniform `ZMod p`. -/
theorem dist_modulusSwitch_uniform_le {q p : ℕ} [NeZero q] [NeZero p] :
    dist ((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p))
      (PMF.uniformOfFintype (ZMod p)) ≤ (p : ℝ) / q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hterm (y : ZMod p) :
      |(((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p)) y).toReal -
        (PMF.uniformOfFintype (ZMod p) y).toReal| ≤ 1 / (q : ℝ) := by
    rw [toReal_map_modulusSwitch_apply, PMF.uniformOfFintype_apply, ZMod.card,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, abs_le]
    set c : ℤ := lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val
    have ⟨hlo, hhi⟩ := lwrFiber_mul_bounds (q := q) (NeZero.pos p) y.val
    have hloR : (q : ℝ) - p < (p : ℝ) * c := by exact_mod_cast hlo
    have hhiR : (p : ℝ) * c < (q : ℝ) + p := by exact_mod_cast hhi
    have hmul : ((c : ℝ) / q - (p : ℝ)⁻¹) * ((p : ℝ) * q) = (p : ℝ) * c - q := by field_simp
    have hbd : (1 / (q : ℝ)) * ((p : ℝ) * q) = (p : ℝ) := by field_simp
    refine ⟨le_of_mul_le_mul_right ?_ (mul_pos hp hq), le_of_mul_le_mul_right ?_ (mul_pos hp hq)⟩
    · rw [neg_mul, hbd, hmul]; linarith
    · rw [hbd, hmul]; linarith
  rw [Cslib.Probability.PMF.dist_eq]
  have hle : (∑ y : ZMod p, |(((PMF.uniformOfFintype (ZMod q)).map
      (ZMod.modulusSwitch p)) y).toReal - (PMF.uniformOfFintype (ZMod p) y).toReal|) / 2 ≤
      ((p : ℝ) / q) / 2 :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hterm y) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one_div])
  linarith [show (0 : ℝ) ≤ (p : ℝ) / q by positivity]

/-- Unified uniformity bound: `0` when `p ∣ q`, and `p / q` otherwise. -/
theorem dist_modulusSwitch_uniform_ite_le {q p : ℕ} [NeZero q] [NeZero p] :
    dist ((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p))
      (PMF.uniformOfFintype (ZMod p)) ≤ if p ∣ q then 0 else (p : ℝ) / q := by
  split_ifs with h
  · exact (dist_modulusSwitch_uniform_eq_zero h).le
  · exact dist_modulusSwitch_uniform_le

end RoundingBorder

/-! ### 2. BPR '12 Theorem 3.2: Secret-Agnostic Module-LWE to Module-LWR Reduction -/

section BPR12Reduction

/-- Coordinatewise nearest-integer modulus switching on a module polynomial vector. -/
@[expose] def lwrRoundPolyVec (p : ℕ) {m n q : ℕ}
    (v : Fin m → Fin n → ZMod q) : Fin m → Fin n → ZMod p :=
  fun i j => ZMod.modulusSwitch p (v i j)

/-- On a Module-LWE ciphertext `ct`, the switched second component agrees with `lwrRoundPolyVec`
viewed as a rank-1 polynomial vector. -/
theorem moduleLWEModulusSwitch_snd_eq_lwrRoundPolyVec {k n q : ℕ} (p : ℕ)
    (ct : ModuleLWECiphertext k n q) :
    (moduleLWEModulusSwitch p ct).2 = lwrRoundPolyVec p (fun _ : Fin 1 => ct.2) 0 :=
  rfl

/-- Deterministic Module-LWR sample `⌊(p / q) · (A · s)⌉` over `ℤ_p[X] / (X^n + 1)`. -/
@[expose] def lwrSample (p : ℕ) {m d n q : ℕ}
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (s : Fin d → Fin n → ZMod q) : Fin m → Fin n → ZMod p :=
  lwrRoundPolyVec p (moduleSISMap A s)

section FixedInstance

variable {m d n q : ℕ} [NeZero q]

/-- Real Module-LWR game for secret law `secretLaw`. -/
@[expose] noncomputable def lwrRealGame (p : ℕ) (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game :=
  secretLaw.bind fun s => ProbComp.eval do
    let A ← ProbComp.uniform (Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    D A (lwrSample p A s)

/-- Random Module-LWR game: uniform matrix `A` over `ZMod q` and uniform `b` over `ZMod p`. -/
@[expose] noncomputable def lwrRandomGame (p : ℕ) [NeZero p]
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game :=
  ProbComp.eval do
    let A ← ProbComp.uniform (Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    D A (← ProbComp.uniform (Fin m → Fin n → ZMod p))

/-- Distinguishing advantage between the real and random Module-LWR games. -/
@[expose] noncomputable def lwrAdvantage (p : ℕ) [NeZero p]
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    ℝ≥0 :=
  Game.advantage (lwrRealGame p secretLaw D) (lwrRandomGame p D)

/-- Module-LWE distinguisher rounding the target vector from `ZMod q` to `ZMod p` before `D`. -/
@[expose] def lwrRoundedDistinguisher (p : ℕ)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool :=
  fun A b => D A (lwrRoundPolyVec p b)

/-- Border event on a Module-LWE target vector: some coordinate lies on the `B`-rounding border. -/
@[expose] def lwrHasBorder (q p B : ℕ) (b : Fin m → Fin n → ZMod q) : Prop :=
  ∃ i j, IsRoundingBorder q p B (b i j)

/-- Publicly testable `Border_{2B}` distinguisher for Module-LWE via `lwrIsBorderBool`. -/
@[expose] def lwrBorderDistinguisher (p B : ℕ) :
    Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool :=
  fun _ b => pure ((List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val).any
    (lwrIsBorderBool q p (2 * B)))

omit [NeZero q] in
private theorem lwrBorderDistinguisher_eq_true_iff {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (b : Fin m → Fin n → ZMod q) :
    (List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val).any
        (lwrIsBorderBool q p (2 * B)) = true ↔ lwrHasBorder q p (2 * B) b := by
  simp only [List.any_eq_true, List.mem_ofFn, exists_exists_eq_and, lwrHasBorder]
  constructor
  · rintro ⟨c, hc⟩; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective c
    rw [flattenPolyVec_apply] at hc
    exact ⟨i, j, (lwrIsBorderBool_eq_true_iff hp hpq (b i j)).mp hc⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨finProdFinEquiv (i, j), by
      rw [flattenPolyVec_apply]; exact (lwrIsBorderBool_eq_true_iff hp hpq (b i j)).mpr hij⟩

private theorem dist_map_lwrRoundPolyVec_le (p : ℕ) [NeZero p] :
    dist ((PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map (lwrRoundPolyVec p))
      (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)) ≤
      ((m * n : ℕ) : ℝ) * (if p ∣ q then 0 else (p : ℝ) / q) := by
  let eQ : (Fin m → Fin n → ZMod q) ≃ (Fin (m * n) → ZMod q) :=
    ⟨flattenPolyVec, unflattenPolyVec, unflattenPolyVec_flattenPolyVec,
      flattenPolyVec_unflattenPolyVec⟩
  let eP : (Fin (m * n) → ZMod p) ≃ (Fin m → Fin n → ZMod p) :=
    ⟨unflattenPolyVec, flattenPolyVec, flattenPolyVec_unflattenPolyVec,
      unflattenPolyVec_flattenPolyVec⟩
  rw [show lwrRoundPolyVec p =
      eP ∘ (fun (v : Fin (m * n) → ZMod q) c => ZMod.modulusSwitch p (v c)) ∘ eQ from by
        funext v i j; simp [eP, eQ, lwrRoundPolyVec, unflattenPolyVec, flattenPolyVec_apply],
    ← PMF.map_comp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv eQ,
    ← PMF.uniformOfFintype_map_equiv eP]
  refine (PMF.dist_map_le _ _ eP).trans ?_
  rw [← PMF.pi_uniformOfFintype, ← PMF.pi_map (fun _ => PMF.uniformOfFintype (ZMod q))
      (fun _ => ZMod.modulusSwitch p), ← PMF.iid_eq_pi,
    show PMF.uniformOfFintype (Fin (m * n) → ZMod p) = PMF.iid (PMF.uniformOfFintype (ZMod p))
      (m * n) by rw [PMF.iid_eq_pi, PMF.pi_uniformOfFintype]]
  exact (PMF.dist_iid_le _ _ (m * n)).trans
    (mul_le_mul_of_nonneg_left dist_modulusSwitch_uniform_ite_le (Nat.cast_nonneg _))

private theorem advantage_roundedRandom_lwrRandom_le (p : ℕ) [NeZero p]
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game.advantage (ModuleLWE.randomGame (lwrRoundedDistinguisher p D)) (lwrRandomGame p D) ≤
      ((m * n : ℕ) : ℝ≥0) * (if p ∣ q then 0 else (p : ℝ≥0) / q) := by
  rw [show ModuleLWE.randomGame (lwrRoundedDistinguisher p D) =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin n → ZMod q))).bind fun A =>
        ((PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map (lwrRoundPolyVec p)).bind fun v =>
          ProbComp.eval (D A v) by
      simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, lwrRoundedDistinguisher,
        PMF.bind_map, Function.comp_def],
    show lwrRandomGame p D =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin n → ZMod q))).bind fun A =>
        (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).bind fun v => ProbComp.eval (D A v) by
      simp only [lwrRandomGame, ProbComp.eval_bind, ProbComp.eval_uniform]]
  refine Game.advantage_bind_le_nnreal _ _ _ fun A =>
    Game.advantage_bind_le_of_closeTo (closeTo_of_dist_le ?_) fun v => ProbComp.eval (D A v)
  have hdist := dist_map_lwrRoundPolyVec_le (m := m) (n := n) (q := q) p
  split_ifs at hdist ⊢ <;> simpa using hdist

private theorem succProbability_border_single_le {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        PMF.pure (lwrIsBorderBool q p (2 * B) x.val)) true ≤ ((4 * B * p : ℕ) : ℝ≥0∞) / q := by
  let := Classical.decPred (IsRoundingBorder q p (2 * B))
  rw [PMF.bind_apply, tsum_fintype,
    show ∑ x : ZMod q, PMF.uniformOfFintype (ZMod q) x *
        PMF.pure (lwrIsBorderBool q p (2 * B) x.val) true =
      (((Finset.univ : Finset (ZMod q)).filter
        (IsRoundingBorder q p (2 * B))).card : ℝ≥0∞) / q by
      rw [Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [PMF.uniformOfFintype_apply, ZMod.card, PMF.pure_apply]
      by_cases h : IsRoundingBorder q p (2 * B) x
      · simp [h, (lwrIsBorderBool_eq_true_iff hp hpq x).mpr h]
      · simp [h, show lwrIsBorderBool q p (2 * B) x.val ≠ true from
          fun ht => h ((lwrIsBorderBool_eq_true_iff hp hpq x).mp ht)]]
  gcongr
  exact_mod_cast (card_isRoundingBorder_le (q := q) (p := p) (B := 2 * B) hp hpq).trans_eq (by ring)

private theorem succProbability_randomGame_lwrBorder_le {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    Game.succProbability
        (ModuleLWE.randomGame (m := m) (d := d) (n := n) (q := q) (lwrBorderDistinguisher p B)) ≤
      ((m * n : ℕ) : ℝ≥0) * ((4 * B * p : ℕ) : ℝ≥0) / q := by
  let U := PMF.uniformOfFintype (Fin (m * n) → ZMod q)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    show ModuleLWE.randomGame (m := m) (d := d) (n := n) (q := q) (lwrBorderDistinguisher p B) =
      U.bind fun u => PMF.pure ((List.ofFn fun c => (u c).val).any (lwrIsBorderBool q p (2 * B))) by
      rw [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
      simp only [lwrBorderDistinguisher, ProbComp.eval_pure, PMF.bind_const, U]
      rw [← PMF.uniformOfFintype_map_equiv ⟨flattenPolyVec, unflattenPolyVec,
        unflattenPolyVec_flattenPolyVec, flattenPolyVec_unflattenPolyVec⟩, PMF.bind_map]; rfl]
  have hunion : (U.bind fun u => PMF.pure ((List.ofFn fun c => (u c).val).any
        (lwrIsBorderBool q p (2 * B)))) true ≤ ∑ c : Fin (m * n),
      (U.bind fun u => PMF.pure (lwrIsBorderBool q p (2 * B) (u c).val)) true := by
    simp_rw [PMF.bind_apply, tsum_fintype]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases h : (List.ofFn fun c => (u c).val).any (lwrIsBorderBool q p (2 * B)) = true
    · obtain ⟨c, hc⟩ : ∃ c : Fin (m * n), lwrIsBorderBool q p (2 * B) (u c).val = true := by
        simpa [List.any_eq_true, List.mem_ofFn] using h
      rw [PMF.pure_apply, ite_eq_left h.symm]
      exact le_trans (by simp [PMF.pure_apply, hc])
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ c))
    · rw [PMF.pure_apply, ite_eq_right (fun heq => h heq.symm)]; exact zero_le
  refine hunion.trans ((Finset.sum_le_sum (g := fun _ => ((4 * B * p : ℕ) : ℝ≥0∞) / q)
      fun c _ => ?_).trans ?_)
  · have : U.bind (fun u => PMF.pure (lwrIsBorderBool q p (2 * B) (u c).val)) =
        (U.map (fun u => u c)).bind (fun x => PMF.pure (lwrIsBorderBool q p (2 * B) x.val)) := by
      rw [PMF.bind_map]; rfl
    rw [this, show U = PMF.pi fun _ : Fin (m * n) => PMF.uniformOfFintype (ZMod q) from
      PMF.pi_uniformOfFintype.symm, PMF.pi_map_eval]
    exact succProbability_border_single_le hp hpq
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      ENNReal.coe_div (by exact_mod_cast NeZero.ne q)]; simp

private theorem bind_apply_le_add_of_support {α : Type*} (μ : PMF α)
    (f g err : α → Game) (h : ∀ x ∈ μ.support, f x true ≤ g x true + err x true) :
    (μ.bind f) true ≤ (μ.bind g) true + (μ.bind err) true := by
  simp only [PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h x hx) zero_le
  · simp [(PMF.apply_eq_zero_iff μ x).mpr hx]

private theorem advantage_lwrRealGame_roundedLWE_le {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (secretLaw : PMF (Fin d → Fin n → ZMod q)) (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound B e)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game.advantage (lwrRealGame p secretLaw D)
        (ModuleLWE.realGame secretLaw errorLaw (lwrRoundedDistinguisher p D)) ≤
      Game.succProbability
        (ModuleLWE.realGame secretLaw errorLaw (lwrBorderDistinguisher p B)) := by
  let T := (Fin d → Fin n → ZMod q) × (Fin m → Fin n → ZMod q) ×
    Matrix (Fin m) (Fin d) (Fin n → ZMod q)
  let μ : PMF T := secretLaw.bind fun s => errorLaw.bind fun e =>
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin n → ZMod q))).map fun A => (s, e, A)
  let g0 (x : T) : Game := ProbComp.eval (D x.2.2 (lwrSample p x.2.2 x.1))
  let g1 (x : T) : Game :=
    ProbComp.eval (D x.2.2 (lwrRoundPolyVec p (ModuleLWE.sample x.2.2 x.1 x.2.1)))
  let gerr (x : T) : Game :=
    ProbComp.eval (lwrBorderDistinguisher p B x.2.2 (ModuleLWE.sample x.2.2 x.1 x.2.1))
  have hreal (F : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) →
      ProbComp Bool) : ModuleLWE.realGame secretLaw errorLaw F =
      μ.bind fun x => ProbComp.eval (F x.2.2 (ModuleLWE.sample x.2.2 x.1 x.2.1)) := by
    simp only [μ, ModuleLWE.realGame, ModuleLWE.eval_realExperiment, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [show lwrRealGame p secretLaw D = μ.bind g0 by
      simp only [μ, g0, lwrRealGame, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind,
        PMF.bind_map, Function.comp_def, PMF.bind_const],
    hreal (lwrRoundedDistinguisher p D), hreal (lwrBorderDistinguisher p B)]
  have hpt : ∀ x ∈ μ.support,
      g0 x true ≤ g1 x true + gerr x true ∧ g1 x true ≤ g0 x true + gerr x true := by
    rintro ⟨s, e, A⟩ hx
    have he : ModuleSIS.inInfNormBound B e := by
      simp only [μ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
      obtain ⟨_, _, _, he_supp, _, _, heq⟩ := hx; cases heq; exact hB e he_supp
    by_cases hbd : lwrHasBorder q p (2 * B) (ModuleLWE.sample A s e)
    · rw [show gerr (s, e, A) true = 1 by
        simp only [gerr, lwrBorderDistinguisher, ProbComp.eval_pure, PMF.pure_apply,
          (lwrBorderDistinguisher_eq_true_iff hp hpq (ModuleLWE.sample A s e)).mpr hbd, ite_true]]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
    · have hsame : lwrRoundPolyVec p (ModuleLWE.sample A s e) = lwrSample p A s := by
        funext i j; by_contra hne
        exact hbd ⟨i, j, isRoundingBorder_two_mul_of_modulusSwitch_ne (he i j) hne⟩
      rw [show g1 (s, e, A) = g0 (s, e, A) by simp [g0, g1, hsame]]
      exact ⟨le_self_add, le_self_add⟩
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top (μ.bind gerr) true)
    (bind_apply_le_add_of_support μ g0 g1 gerr fun x hx => (hpt x hx).1)
    (bind_apply_le_add_of_support μ g1 g0 gerr fun x hx => (hpt x hx).2)
  exact NNReal.coe_le_coe.mp
    (by simpa only [Game.coe_succProbability, g1, gerr, lwrRoundedDistinguisher] using hadv)

/-- **BPR '12 Theorem 3.2 (secret-agnostic Module-LWE → Module-LWR reduction)**: for any secret law
`secretLaw`, `B`-bounded `errorLaw`, `0 < p ≤ q`, and distinguisher `D`, the Module-LWR advantage
is bounded by two Module-LWE advantages plus border and uniformity errors. -/
theorem lwr_advantage_le_moduleLWE {p B : ℕ} [NeZero p] (hpq : p ≤ q)
    (secretLaw : PMF (Fin d → Fin n → ZMod q)) (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound B e)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    lwrAdvantage p secretLaw D ≤
      ModuleLWE.advantage secretLaw errorLaw (lwrRoundedDistinguisher p D) +
      ModuleLWE.advantage secretLaw errorLaw (lwrBorderDistinguisher p B) +
      ((m * n : ℕ) : ℝ≥0) * ((4 * B * p : ℕ) : ℝ≥0) / q +
      ((m * n : ℕ) : ℝ≥0) * (if p ∣ q then 0 else (p : ℝ≥0) / q) := by
  have hp : 0 < p := NeZero.pos p
  let gLWE := ModuleLWE.realGame secretLaw errorLaw (lwrRoundedDistinguisher p D)
  let gRnd := ModuleLWE.randomGame (lwrRoundedDistinguisher p D)
  let gBdReal := ModuleLWE.realGame secretLaw errorLaw (lwrBorderDistinguisher p B)
  let gBdRnd := ModuleLWE.randomGame (m := m) (d := d) (n := n) (q := q)
    (lwrBorderDistinguisher p B)
  have htri : lwrAdvantage p secretLaw D ≤ Game.advantage (lwrRealGame p secretLaw D) gLWE +
      ModuleLWE.advantage secretLaw errorLaw (lwrRoundedDistinguisher p D) +
      Game.advantage gRnd (lwrRandomGame p D) := by
    have h1 := Game.advantage_triangle (lwrRealGame p secretLaw D) gLWE (lwrRandomGame p D)
    have h2 := Game.advantage_triangle gLWE gRnd (lwrRandomGame p D)
    simpa [lwrAdvantage, ModuleLWE.advantage, gLWE, gRnd, add_assoc] using
      h1.trans (add_le_add le_rfl h2)
  have hbd : Game.succProbability gBdReal ≤
      ModuleLWE.advantage secretLaw errorLaw (lwrBorderDistinguisher p B) +
        Game.succProbability gBdRnd := by
    rw [← NNReal.coe_le_coe]
    simpa [ModuleLWE.advantage, gBdReal, gBdRnd] using
      (abs_sub_le_iff.mp (Game.coe_advantage gBdReal gBdRnd).symm.le).1
  have hhop1 := (advantage_lwrRealGame_roundedLWE_le hp hpq secretLaw errorLaw hB D).trans
    (hbd.trans (add_le_add le_rfl
      (succProbability_randomGame_lwrBorder_le (m := m) (d := d) (n := n) (q := q) hp hpq)))
  exact (htri.trans (add_le_add (add_le_add hhop1 le_rfl)
    (advantage_roundedRandom_lwrRandom_le p D))).trans_eq (by ring)

/-- Cast an `m * n`-coordinate `sampleIntBoxVec` noise draw into `Fin m → Fin n → ZMod q`. -/
@[expose] noncomputable def lwrIntBoxErrorLaw (B width m n q : ℕ) :
    PMF (Fin m → Fin n → ZMod q) :=
  (ProbComp.eval (sampleIntBoxVec B (m * n) width)).map
    (fun z => unflattenPolyVec fun c => (z c : ZMod q))

/-- Every draw from `lwrIntBoxErrorLaw B width m n q` satisfies `ModuleSIS.inInfNormBound B`. -/
theorem inInfNormBound_of_mem_support_lwrIntBoxErrorLaw {B width : ℕ}
    {e : Fin m → Fin n → ZMod q} (he : e ∈ (lwrIntBoxErrorLaw B width m n q).support) :
    ModuleSIS.inInfNormBound B e := by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  intro i j
  simpa [unflattenPolyVec] using (ZMod.abs_valMinAbs_intCast_le (q := q)
    (z (finProdFinEquiv (i, j)))).trans
    (mem_intBox.mp (mem_intBox_of_mem_support_sampleIntBoxVec hz) (finProdFinEquiv (i, j)))

/-- `lwrIntBoxErrorLaw` is close to the exact uniform box error law on `[-B, B]^(m * n)`. -/
theorem closeTo_lwrIntBoxErrorLaw_uniformBox (B width m n q : ℕ) :
    CloseTo
      ((PMF.uniformOfFinset (intBox (Fin (m * n)) B) (intBox_nonempty B)).map
        (fun z => unflattenPolyVec fun c => (z c : ZMod q)))
      (lwrIntBoxErrorLaw B width m n q)
      (((m * n : ℕ) : ℝ≥0∞) * ((2 * B + 1 : ℝ≥0∞) / 2 ^ width)) :=
  (closeTo_uniform_intBox_sampleIntBoxVec B (m * n) width).map _

end FixedInstance

/-! #### Asymptotic Decision Module-LWR Assumption and Reduction -/

section Asymptotic

variable (m d n q p : ℕ → ℕ)

/-- Input of a decision Module-LWR distinguisher: `(κ, A, b)`. -/
structure LWRInput where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- The public module matrix over `ZMod (q secParam)`. -/
  matrix : Matrix (Fin (m secParam)) (Fin (d secParam)) (Fin (n secParam) → ZMod (q secParam))
  /-- The target vector over `ZMod (p secParam)`. -/
  target : Fin (m secParam) → Fin (n secParam) → ZMod (p secParam)

/-- The encoded words read by a decision Module-LWR distinguisher machine. -/
@[expose] def LWRInput.words {m d n q p : ℕ → ℕ} (x : LWRInput m d n q p) : ℕ × List Bool :=
  (x.secParam, encPair encBits (encList encNat)
    (ModuleSIS.encodeMatrix x.matrix,
      List.ofFn fun c : Fin (m x.secParam * n x.secParam) => (flattenPolyVec x.target c).val))

/-- A decision Module-LWR input is determined by its words. -/
theorem LWRInput.words_injective {m d n q p : ℕ → ℕ} [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] :
    Function.Injective (LWRInput.words (m := m) (d := d) (n := n) (q := q) (p := p)) := by
  rintro ⟨κ, A, b⟩ ⟨κ', A', b'⟩ h
  simp only [LWRInput.words, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, List.ofFn_inj] at h
  rw [ModuleSIS.encodeMatrix_injective h.1,
    flattenPolyVec_injective (funext fun c => ZMod.val_injective _ (congrFun h.2 c))]

/-- Encoding of a decision Module-LWR input: framed unary `κ` and encoded sample `(A, b)`. -/
@[expose] def lwrEncInput [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] :
    LWRInput m d n q p ↪ List Bool :=
  (⟨LWRInput.words, LWRInput.words_injective⟩ : LWRInput m d n q p ↪ _).trans
    (encPair encUnary encBits)

/-- A decision Module-LWR distinguisher. -/
abbrev LWRDistinguisher : Type :=
  (κ : ℕ) → Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ)) →
    (Fin (m κ) → Fin (n κ) → ZMod (p κ)) → ProbComp Bool

/-- A decision Module-LWR distinguisher is uniform strict PPT on `lwrEncInput`. -/
@[expose] def LWRDistinguisher.IsPPT {m d n q p : ℕ → ℕ} [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (D : LWRDistinguisher m d n q p) : Prop :=
  IsPPTOn (lwrEncInput m d n q p) encBool fun x => D x.secParam x.matrix x.target

/-- Decision Module-LWR assumption for secret law `secret`. -/
@[expose] def DecisionModuleLWRWith [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))) : Prop :=
  Game.Indistinguishable
    (fun (D : LWRDistinguisher m d n q p) κ => lwrRealGame (p κ) (secret κ) (D κ))
    (fun D κ => lwrRandomGame (p κ) (D κ)) LWRDistinguisher.IsPPT

/-- Decision Module-LWR assumption with uniform secret over `R_q^d`. -/
@[expose] def DecisionModuleLWR [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] : Prop :=
  DecisionModuleLWRWith m d n q p fun κ =>
    PMF.uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ))

private def lwrRoundSampleWord (q p : ℕ) (sample : List Bool) : List Bool :=
  let pair := ModuleLWE.sampleDecoder.decode sample
  encPair encBits (encList encNat)
    (pair.1, pair.2.map fun x : ℕ => ZMod.modulusSwitchResidue q p (x : ℤ))

private def lwrBorderSampleWord (q p B : ℕ) (sample : List Bool) : Bool :=
  (ModuleLWE.sampleDecoder.decode sample).2.any (lwrIsBorderBool q p (2 * B))

private theorem lwrRoundSampleWord_encodeSample {m d n q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q)) (b : Fin m → Fin n → ZMod q) :
    lwrRoundSampleWord q p (ModuleLWE.encodeSample (A, b)) =
      encPair encBits (encList encNat)
        (ModuleSIS.encodeMatrix A,
          List.ofFn fun c : Fin (m * n) => (flattenPolyVec (lwrRoundPolyVec p b) c).val) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [lwrRoundSampleWord, ModuleLWE.encodeSample, Decoder.decode_enc]
  congr 1; simp only [Prod.mk.injEq, true_and, List.map_ofFn]; congr 1; funext c
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [flattenPolyVec_apply, lwrRoundPolyVec, ZMod.modulusSwitchResidue_eq_val hq hp]

private theorem computableInPolyTime_lwrRoundInt :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × ℤ => lwrRoundInt a.1.1 a.1.2 a.2)
      (encPair (encPair encNat encNat) encIntBin) encIntBin := by
  refine ComputableInPolyTime.intBin_roundScale.of_enc_eq fun a => congrArg encIntBin ?_
  rcases Nat.eq_zero_or_pos a.1.1 with hq | hq
  · simp [lwrRoundInt, hq]
  · exact (ZMod.round_scale_eq_div hq a.1.2 a.2).symm

private theorem computableInPolyTime_lwrIsBorderBool {α : Type} {enc : α ↪ List Bool}
    {q p B x : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encNat) (hB : ComputableInPolyTime B enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => lwrIsBorderBool (q a) (p a) (B a) (x a)) enc encBool := by
  have hxZ : ComputableInPolyTime (fun a => (x a : ℤ)) enc encIntBin := by
    simpa only [Function.comp_def] using ComputableInPolyTime.intBin_natCast.comp hx
  have hBZ : ComputableInPolyTime (fun a => (B a : ℤ)) enc encIntBin := by
    simpa only [Function.comp_def] using ComputableInPolyTime.intBin_natCast.comp hB
  have hr (f : α → ℤ) (hf : ComputableInPolyTime f enc encIntBin) :
      ComputableInPolyTime (fun a => lwrRoundInt (q a) (p a) (f a)) enc encIntBin := by
    simpa only [Function.comp_def] using
      computableInPolyTime_lwrRoundInt.comp ((hq.prod hp).prod hf)
  simpa only [lwrIsBorderBool, Function.comp_def] using ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.binary_le' (ComputableInPolyTime.const (encIn := enc) 2) hp).prod
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.decide_ne (hr _ (ComputableInPolyTime.intBin_add' hxZ hBZ))
          (hr _ hxZ))
        (ComputableInPolyTime.decide_ne (hr _ (ComputableInPolyTime.intBin_sub' hxZ hBZ))
          (hr _ hxZ))))

private theorem isPPT_lwrRoundedDistinguisher {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    {D : LWRDistinguisher m d n q p} (hD : D.IsPPT) :
    ModuleLWE.Distinguisher.IsPPT (fun κ => lwrRoundedDistinguisher (p κ) (D κ)) := by
  have hfst := ComputableInPolyTime.fst encUnary encBits
  have hpair := ModuleLWE.sampleDecoder.computableInPolyTime.comp
    (ComputableInPolyTime.snd encUnary encBits)
  have hstep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × ℕ => ZMod.modulusSwitchResidue (q z.1.1) (p z.1.1) (z.2 : ℤ))
      (encPair (encPair encUnary encBits) encNat) encNat := by
    have hf := hfst.comp (ComputableInPolyTime.fst (encPair encUnary encBits) encNat)
    have hx' := ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.snd (encPair encUnary encBits) encNat)
    simpa only [Function.comp_def] using
      ComputableInPolyTime.modulusSwitchResidue.comp (((hq.comp hf).prod (hp.comp hf)).prod hx')
  have hsample : ComputableInPolyTime
      (fun w : ℕ × List Bool => lwrRoundSampleWord (q w.1) (p w.1) w.2)
      (encPair encUnary encBits) encBits := by
    simpa only [lwrRoundSampleWord, Function.comp_def] using
      (hpair.fst'.prod (ComputableInPolyTime.mapWithInput hpair.snd' hstep)).encoding_comp
  have hbase : ComputableInPolyTime
      (fun x : ModuleLWE.Input m d n q =>
        (x.secParam, lwrRoundSampleWord (q x.secParam) (p x.secParam)
          (ModuleLWE.encodeSample (x.matrix, x.target))))
      (ModuleLWE.encInput m d n q) (encPair encUnary encBits) := by
    simpa only [Function.comp_def, ModuleLWE.Input.words] using (hfst.prod hsample).comp
      (ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words) fun _ => rfl)
  refine hD.preprocess (hbase.of_enc_eq (encD := lwrEncInput m d n q p)
    (g := fun x : ModuleLWE.Input m d n q =>
      (⟨x.secParam, x.matrix, lwrRoundPolyVec (p x.secParam) x.target⟩ : LWRInput m d n q p))
    fun x => ?_)
  simp only [lwrEncInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
  congr 1; simp only [LWRInput.words, Prod.mk.injEq, true_and]
  exact (lwrRoundSampleWord_encodeSample (NeZero.pos (q x.secParam))
    (NeZero.pos (p x.secParam)) x.matrix x.target).symm

private theorem isPPT_lwrBorderDistinguisher {m d n q p B : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat) :
    ModuleLWE.Distinguisher.IsPPT (m := m) (d := d) (n := n) (q := q)
      (fun κ => lwrBorderDistinguisher (p κ) (B κ)) := by
  have hf := (ComputableInPolyTime.fst encUnary encBits).comp
    (ComputableInPolyTime.fst (encPair encUnary encBits) encNat)
  have hword : ComputableInPolyTime
      (fun w : ℕ × List Bool => lwrBorderSampleWord (q w.1) (p w.1) (B w.1) w.2)
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.anyWithInput
      ((ModuleLWE.sampleDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.snd encUnary encBits)).snd')
      (computableInPolyTime_lwrIsBorderBool (hq.comp hf) (hp.comp hf)
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) (hB.comp hf))
        (ComputableInPolyTime.snd (encPair encUnary encBits) encNat))
  refine (hword.comp (ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words)
    (encIn := ModuleLWE.encInput m d n q) fun _ => rfl)).isPPTOn.congr fun x => ?_
  simp only [lwrBorderDistinguisher, lwrBorderSampleWord, ModuleLWE.encodeSample,
    ModuleLWE.Input.words, Function.comp_apply, Decoder.decode_enc]

/-- **Asymptotic BPR '12 Theorem 3.2 (secret-agnostic)**: `DecisionModuleLWEWith` with `B`-bounded
errors implies `DecisionModuleLWRWith` for the same secret law whenever `m * n * B * p / q` and
`(if p ∣ q then 0 else m * n * p / q)` are negligible and `q, p, B` are binary polytime. -/
theorem decisionModuleLWRWith_of_decisionModuleLWEWith {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWEWith m d n q secret error) (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (error κ).support, ModuleSIS.inInfNormBound (B κ) e)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWRWith m d n q p secret := by
  intro D hD
  have h1 := hlwe _ (isPPT_lwrRoundedDistinguisher hq hp hD)
  have h2 := hlwe _ (isPPT_lwrBorderDistinguisher (m := m) (d := d) (n := n) hq hp hB)
  have h4 : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((4 * B κ * p κ : ℕ) : ℝ≥0) / q κ :=
    (hborder.polynomiallyBounded_mul (by fun_prop : PolynomiallyBounded fun _ => 4)).congr
      fun κ => by push_cast; ring
  exact negligible_of_le (((h1.add h2).add h4).add hunif) fun κ =>
    lwr_advantage_le_moduleLWE (hpq κ) (secret κ) (error κ) (hbound κ) (D κ)

/-- **Asymptotic BPR '12 Theorem 3.2 (uniform secret)**: `DecisionModuleLWE` with `B`-bounded
polynomial noise implies `DecisionModuleLWR`. -/
theorem decisionModuleLWR_of_decisionModuleLWE {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWE m d n q noise) (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWR m d n q p :=
  decisionModuleLWRWith_of_decisionModuleLWEWith hlwe hpq
    (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j)
    hq hp hB hborder hunif

end Asymptotic

end BPR12Reduction

/-! ### 3. BLMR '13 Almost Key-Homomorphism, ROM PRF, and GGM PRF -/

section BLMR13

/-! #### 3A. Almost Key-Homomorphism -/

private theorem lwrRound_add_sub_mem (u v : ℚ) :
    round u + round v - round (u + v) ∈ ({(-1 : ℤ), 0, 1} : Set ℤ) := by
  have hu := abs_le.mp (abs_sub_round u); have hv := abs_le.mp (abs_sub_round v)
  have huv := abs_le.mp (abs_sub_round (u + v))
  set k : ℤ := round u + round v - round (u + v)
  have hkQ : (k : ℚ) = ((u + v) - round (u + v)) - (u - round u) - (v - round v) := by
    simp only [k]; push_cast; ring
  have h1 : (-2 : ℤ) < k := by exact_mod_cast (by linarith : (-2 : ℚ) < k)
  have h2 : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℚ) < 2)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Coordinatewise almost-additivity of `ZMod.modulusSwitch`: error lies in `{-1, 0, 1}`. -/
theorem lwr_modulusSwitch_almostAdd {q p : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    (ZMod.modulusSwitch p x + ZMod.modulusSwitch p y - ZMod.modulusSwitch p (x + y) : ZMod p) ∈
      ({(-1 : ZMod p), 0, 1} : Set (ZMod p)) := by
  rw [← ZMod.coe_valMinAbs x, ← ZMod.coe_valMinAbs y, ← Int.cast_add,
    ZMod.modulusSwitch_intCast hq, ZMod.modulusSwitch_intCast hq, ZMod.modulusSwitch_intCast hq]
  set a : ℤ := x.valMinAbs; set b : ℤ := y.valMinAbs
  rw [show (p : ℚ) / q * ((a + b : ℤ) : ℚ) = (p : ℚ) / q * a + (p : ℚ) / q * b by push_cast; ring,
    ← Int.cast_add, ← Int.cast_sub]
  have hmem := lwrRound_add_sub_mem ((p : ℚ) / q * a) ((p : ℚ) / q * b)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h <;> simp [h]

/-- **BLMR '13 Almost Key-Homomorphism**: for all `s₁, s₂, a : Fin d → ZMod q` (`q ≠ 0`),
`⌊(p/q) · ⟨a, s₁⟩⌉ + ⌊(p/q) · ⟨a, s₂⟩⌉ - ⌊(p/q) · ⟨a, s₁ + s₂⟩⌉ ∈ {-1, 0, 1} ⊆ ZMod p`. -/
theorem lwr_almostKeyHomomorphic {d q p : ℕ} (hq : q ≠ 0) (s₁ s₂ a : Fin d → ZMod q) :
    (ZMod.modulusSwitch p (a ⬝ᵥ s₁) + ZMod.modulusSwitch p (a ⬝ᵥ s₂) -
      ZMod.modulusSwitch p (a ⬝ᵥ (s₁ + s₂)) : ZMod p) ∈
      ({(-1 : ZMod p), 0, 1} : Set (ZMod p)) := by
  rw [dotProduct_add]; exact lwr_modulusSwitch_almostAdd hq (a ⬝ᵥ s₁) (a ⬝ᵥ s₂)

/-! #### 3B. BLMR '13 Random-Oracle PRF Security from Q-Sample LWR -/

/-- Query type for the two-oracle ROM PRF game (`Sum.inl` queries `H`, `Sum.inr` queries `O`). -/
abbrev LWRRomQuery (X : Type) : Type := X ⊕ X

/-- Response specification for the two-oracle LWR ROM PRF experiment. -/
abbrev LWRRomSpec (X : Type) (d q p : ℕ) : LWRRomQuery X → Type :=
  Sum.elim (fun _ => Fin d → ZMod q) (fun _ => ZMod p)

/-- Real ROM PRF game for `F_s(x) = ZMod.modulusSwitch p (H x ⬝ᵥ s)`. -/
@[expose] noncomputable def lwrRomPRFRealGame {X : Type} [Fintype X] [DecidableEq X]
    {d q p : ℕ} [NeZero q] (secretLaw : PMF (Fin d → ZMod q))
    (A : ProbOracleComp (LWRRomSpec X d q p) Bool) : Game :=
  secretLaw.bind fun s => (PMF.uniformOfFintype (X → Fin d → ZMod q)).bind fun H =>
    ProbComp.eval (A.run fun
      | Sum.inl x => pure (H x)
      | Sum.inr x => pure (ZMod.modulusSwitch p (H x ⬝ᵥ s)))

/-- Ideal ROM PRF game: independent uniform `H` and uniform random function `F`. -/
@[expose] noncomputable def lwrRomPRFIdealGame {X : Type} [Fintype X] [DecidableEq X]
    {d q p : ℕ} [NeZero q] [NeZero p] (A : ProbOracleComp (LWRRomSpec X d q p) Bool) : Game :=
  (PMF.uniformOfFintype (X → Fin d → ZMod q)).bind fun H =>
    (PMF.uniformOfFintype (X → ZMod p)).bind fun F =>
      ProbComp.eval (A.run fun | Sum.inl x => pure (H x) | Sum.inr x => pure (F x))

/-- Adaptive ROM PRF distinguishing advantage of `A` against `F_s(x) = ⌊(p/q) · ⟨H x, s⟩⌉`. -/
@[expose] noncomputable def lwrRomPRFAdvantage {X : Type} [Fintype X] [DecidableEq X]
    {d q p : ℕ} [NeZero q] [NeZero p] (secretLaw : PMF (Fin d → ZMod q))
    (A : ProbOracleComp (LWRRomSpec X d q p) Bool) : ℝ≥0 :=
  Game.advantage (lwrRomPRFRealGame secretLaw A) (lwrRomPRFIdealGame A)

/-- Lift a two-oracle ROM PRF adversary to a single paired-oracle program on `(H x, O x)`. -/
@[expose] def lwrRomLift {X : Type} {d q p : ℕ}
    (A : ProbOracleComp (LWRRomSpec X d q p) Bool) :
    ProbOracleComp (fun _ : X => (Fin d → ZMod q) × ZMod p) Bool :=
  ProbOracleComp.simulate (fun
    | Sum.inl x => Prod.fst <$> ProbOracleComp.query x
    | Sum.inr x => Prod.snd <$> ProbOracleComp.query x) A

/-- Lazy slot-allocator oracle assigning fresh queries to sequential slots in `Fin Q`. -/
@[expose] def lwrAllocOracle {X V : Type} [DecidableEq X] {Q : ℕ}
    (defaultV : V) (samples : Fin Q → V) (x : X) :
    StateT (ℕ × (X → Option (Fin Q))) ProbComp V := fun st =>
  match st.2 x with
  | some i => pure (samples i, st)
  | none => if h : st.1 < Q then
      pure (samples ⟨st.1, h⟩, (st.1 + 1, Function.update st.2 x (some ⟨st.1, h⟩)))
    else pure (defaultV, st)

/-- `Q`-sample Module-LWR (`n = 1`) distinguisher simulating a `Q`-query ROM PRF adversary. -/
@[expose] def lwrRomDistinguisher {X : Type} [DecidableEq X] {Q d q p : ℕ}
    (A : ProbOracleComp (LWRRomSpec X d q p) Bool)
    (mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q)) (b : Fin Q → Fin 1 → ZMod p) :
    ProbComp Bool :=
  let samples : Fin Q → (Fin d → ZMod q) × ZMod p := fun i => (fun j => mat i j 0, b i 0)
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
      (lwrAllocOracle (0, 0) samples)) (lwrRomLift A)).run (0, fun _ => none)

private theorem lwrRomLift_isQueryBounded {X : Type} {d q p Q : ℕ}
    {A : ProbOracleComp (LWRRomSpec X d q p) Bool} (hQ : A.IsQueryBounded Q) :
    (lwrRomLift A).IsQueryBounded Q := by
  rw [lwrRomLift, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine hQ.interpret ?_; rintro (n | (x | x))
  · exact ProbOracleComp.IsQueryBounded.sample _
  · simpa using ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : X => (Fin d → ZMod q) × ZMod p) x
  · simpa using ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : X => (Fin d → ZMod q) × ZMod p) x

private noncomputable def lwrCompleteFrom {Q : ℕ} {V : Type} [Finite V]
    (dist : PMF V) (k : ℕ) (pre : Fin Q → V) : PMF (Fin Q → V) :=
  PMF.pi fun i : Fin Q => if i.val < k then PMF.pure (pre i) else dist

private theorem lwrCompleteFrom_update {Q : ℕ} {V : Type}
    (dist : PMF V) {k : ℕ} (hkt : k < Q) (pre : Fin Q → V) (v : V) :
    Function.update (fun i : Fin Q => if i.val < k then PMF.pure (pre i) else dist)
      ⟨k, hkt⟩ (PMF.pure v) =
    fun i : Fin Q =>
      if i.val < k + 1 then PMF.pure (Function.update pre ⟨k, hkt⟩ v i) else dist := by
  funext i; by_cases hij : i = ⟨k, hkt⟩
  · subst hij; simp
  · have : i.val ≠ k := fun h => hij (Fin.ext h)
    simp [Function.update_of_ne hij, show (i.val < k + 1) ↔ (i.val < k) by omega]

private theorem lwrAlloc_cache_update {X V : Type} [DecidableEq X] {Q k : ℕ}
    (hkt : k < Q) {idx : X → Option (Fin Q)} (hdom : ∀ y i, idx y = some i → i.val < k)
    (pre : Fin Q → V) (x : X) (v : V) :
    (fun y => (Function.update idx x (some ⟨k, hkt⟩) y).map (Function.update pre ⟨k, hkt⟩ v)) =
      Function.update (fun y => (idx y).map pre) x (some v) := by
  funext y; by_cases hyx : y = x
  · subst hyx; simp
  · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
    cases hiy : idx y with
    | none => rfl
    | some i =>
      have hij : i ≠ ⟨k, hkt⟩ := fun h => by
        have := hdom y i hiy; rw [h] at this; exact lt_irrefl k this
      simp [Function.update_of_ne hij]

private theorem lwrAlloc_bind_some {X V α : Type} [DecidableEq X] [Finite V] {Q k : ℕ}
    (defaultV : V) (dist : PMF V) (idx : X → Option (Fin Q)) (pre : Fin Q → V)
    {x : X} {i : Fin Q} (hix : idx x = some i) (hik : i.val < k)
    (F : (Fin Q → V) → V × (ℕ × (X → Option (Fin Q))) → PMF α) :
    (lwrCompleteFrom dist k pre).bind (fun samples =>
      (ProbComp.eval (lwrAllocOracle defaultV samples x (k, idx))).bind (F samples)) =
      (lwrCompleteFrom dist k pre).bind (fun samples => F samples (pre i, k, idx)) := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun samples => ?_
  by_cases hs : samples ∈ (lwrCompleteFrom dist k pre).support
  · have hsi : samples i = pre i := by
      simpa [lwrCompleteFrom, hik] using (PMF.mem_support_pi_iff _ _).mp hs i
    simp [lwrAllocOracle, hix, hsi]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hs]

private theorem lwrAlloc_eq_lazy {X V α : Type} [DecidableEq X] [Finite V] {Q : ℕ}
    (defaultV : V) (dist : PMF V) {prog : ProbOracleComp (fun _ : X => V) α} {rem : ℕ}
    (hrem : prog.IsQueryBounded rem) :
    ∀ (k : ℕ) (idx : X → Option (Fin Q)) (pre : Fin Q → V),
      k + rem ≤ Q → (∀ x i, idx x = some i → i.val < k) →
      (lwrCompleteFrom dist k pre).bind (fun samples =>
          (ProbOracleComp.runWith (fun x st => ProbComp.eval (lwrAllocOracle defaultV samples x st))
            prog (k, idx)).map Prod.fst) =
        (ProbOracleComp.runWith (RandomOracle.answer fun _ => dist) prog
          (fun x => (idx x).map pre)).map Prod.fst := by
  let runA (samples : Fin Q → V) (p : ProbOracleComp (fun _ : X => V) α) st : PMF α :=
    (ProbOracleComp.runWith (fun x s => ProbComp.eval (lwrAllocOracle defaultV samples x s))
      p st).map Prod.fst
  induction hrem with
  | pure a _ => intro k idx pre _ _; simp [ProbOracleComp.runWith_pure, PMF.bind_const]
  | liftBind q cont n _ ih =>
    intro k idx pre hk hdom; cases q with
    | inl m =>
      simp only [(ProbOracleComp.sample_unifFin m).symm, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun r => ih r k idx pre (by simp at hk; omega) hdom)
    | inr x =>
      have hq : (OracleComp.query (Sum.inr x) : ProbOracleComp (fun _ : X => V) V) =
          ProbOracleComp.query x := rfl
      simp only [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      cases hix : idx x with
      | some i =>
        rw [lwrAlloc_bind_some defaultV dist idx pre hix (hdom x i hix)
            (fun samples res => runA samples (cont res.1) res.2),
          ih (pre i) k idx pre (by simp at hk; omega) hdom]
        simp [RandomOracle.answer, hix]
      | none =>
        have hkt : k < Q := by simp at hk; omega
        let j : Fin Q := ⟨k, hkt⟩
        rw [show (lwrCompleteFrom dist k pre).bind (fun s =>
              (ProbComp.eval (lwrAllocOracle defaultV s x (k, idx))).bind fun res =>
                runA s (cont res.1) res.2) =
              (lwrCompleteFrom dist k pre).bind (fun s =>
                runA s (cont (s j)) (k + 1, Function.update idx x (some j))) from
            congrArg (PMF.bind _) (funext fun s => by simp [runA, lwrAllocOracle, hix, hkt, j]),
          lwrCompleteFrom, ← PMF.bind_pi_update (F := fun v s =>
            runA s (cont v) (k + 1, Function.update idx x (some j))) _ j]
        simp only [j, lt_self_iff_false, ite_false, RandomOracle.answer, hix, Option.map_none,
          PMF.bind_map, Function.comp_def]
        refine congrArg (PMF.bind dist) (funext fun v => ?_)
        rw [lwrCompleteFrom_update dist hkt pre v, ← lwrAlloc_cache_update hkt hdom pre x v]
        refine ih v (k + 1) _ (Function.update pre ⟨k, hkt⟩ v)
          (by simp at hk; omega) fun y i hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp only [Function.update_self, Option.some.injEq] at hy; subst hy; simp
        · rw [Function.update_of_ne hyx] at hy; exact Nat.lt_succ_of_lt (hdom y i hy)

private theorem moduleSISMap_one_dotProduct {m d q : ℕ}
    (mat : Matrix (Fin m) (Fin d) (Fin 1 → ZMod q)) (s : Fin d → ZMod q) (i : Fin m) :
    moduleSISMap mat (fun j _ => s j) i 0 = (fun j => mat i j 0) ⬝ᵥ s := by
  simp [moduleSISMap, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]

private theorem lwrRom_alloc_eq_eager {X : Type} [Fintype X] [DecidableEq X] {Q d q p : ℕ}
    [NeZero q] [NeZero p] (A : ProbOracleComp (LWRRomSpec X d q p) Bool) (hQ : A.IsQueryBounded Q)
    (dist : PMF ((Fin d → ZMod q) × ZMod p)) :
    (PMF.pi fun _ : Fin Q => dist).bind (fun samples =>
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (lwrAllocOracle (0, 0) samples)) (lwrRomLift A)).run (0, fun _ => none))) =
    (PMF.pi fun _ : X => dist).bind (fun table =>
      ProbComp.eval (A.run fun
        | Sum.inl x => pure (table x).1
        | Sum.inr x => pure (table x).2)) := by
  have h1 := lwrAlloc_eq_lazy (X := X) (Q := Q) ((0 : Fin d → ZMod q), (0 : ZMod p)) dist
    (lwrRomLift_isQueryBounded hQ) 0 (fun _ => none) (fun _ => (0, 0))
    (by omega) (fun _ _ h => by simp at h)
  simp only [lwrCompleteFrom, Nat.not_lt_zero, ite_false, Option.map_none] at h1
  simp only [ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
  rw [h1, ← RandomOracle.interpret_prob_eq_lazy (fun _ : X => dist) (lwrRomLift A)]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  have hpure : (fun x => PMF.pure (table x)) = (fun x => ProbComp.eval (pure (table x))) := rfl
  rw [hpure, ← ProbOracleComp.eval_run, lwrRomLift, ProbOracleComp.run_simulate]
  congr 2; funext r; cases r <;> simp

private theorem lwrRomPRFRealGame_eq {X : Type} [Fintype X] [DecidableEq X] {Q d q p : ℕ}
    [NeZero q] [NeZero p] (secretLaw : PMF (Fin d → ZMod q))
    (A : ProbOracleComp (LWRRomSpec X d q p) Bool) (hQ : A.IsQueryBounded Q) :
    lwrRomPRFRealGame secretLaw A =
      lwrRealGame (m := Q) (d := d) (n := 1) (q := q) p
        (secretLaw.map fun s j _ => s j) (lwrRomDistinguisher A) := by
  simp only [lwrRomPRFRealGame, lwrRealGame, lwrRomDistinguisher, PMF.bind_map,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind secretLaw) (funext fun s => ?_)
  let f (a : Fin d → ZMod q) : (Fin d → ZMod q) × ZMod p := (a, ZMod.modulusSwitch p (a ⬝ᵥ s))
  have hb := lwrRom_alloc_eq_eager A hQ ((PMF.uniformOfFintype (Fin d → ZMod q)).map f)
  rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.pi_map, PMF.pi_uniformOfFintype,
    PMF.bind_map, PMF.bind_map] at hb
  simp only [Function.comp_def] at hb ⊢; rw [← hb]
  let eM : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) ≃ (Fin Q → Fin d → ZMod q) :=
    ⟨fun M i j => M i j 0, fun M i j _ => M i j,
      fun M => by ext i j k; fin_cases k; rfl, fun _ => rfl⟩
  rw [← PMF.uniformOfFintype_map_equiv eM, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun M => ?_)
  simp only [Function.comp_apply, show (fun i : Fin Q => f (eM M i)) =
      (fun i => (fun j => M i j 0, lwrSample p M (fun j _ => s j) i 0)) from funext fun i =>
    Prod.ext rfl (by simp [f, eM, lwrSample, lwrRoundPolyVec, moduleSISMap_one_dotProduct]; rfl)]

private theorem lwrRomPRFIdealGame_eq {X : Type} [Fintype X] [DecidableEq X] {Q d q p : ℕ}
    [NeZero q] [NeZero p] (A : ProbOracleComp (LWRRomSpec X d q p) Bool)
    (hQ : A.IsQueryBounded Q) :
    lwrRomPRFIdealGame A =
      lwrRandomGame (m := Q) (d := d) (n := 1) (q := q) p (lwrRomDistinguisher A) := by
  have hb := lwrRom_alloc_eq_eager A hQ (PMF.uniformOfFintype ((Fin d → ZMod q) × ZMod p))
  rw [PMF.pi_uniformOfFintype, PMF.pi_uniformOfFintype] at hb
  let eX : ((X → Fin d → ZMod q) × (X → ZMod p)) ≃ (X → (Fin d → ZMod q) × ZMod p) :=
    ⟨fun p x => (p.1 x, p.2 x), fun t => (fun x => (t x).1, fun x => (t x).2),
      fun _ => rfl, fun _ => rfl⟩
  let eQ : (Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) × (Fin Q → Fin 1 → ZMod p)) ≃
      (Fin Q → (Fin d → ZMod q) × ZMod p) :=
    ⟨fun p i => (fun j => p.1 i j 0, p.2 i 0),
      fun t => (fun i j _ => (t i).1 j, fun i _ => (t i).2),
      fun _ => Prod.ext (by ext i j k; fin_cases k; rfl) (by ext i k; fin_cases k; rfl),
      fun _ => rfl⟩
  rw [← PMF.uniformOfFintype_map_equiv eX, PMF.bind_map, ← PMF.uniformOfFintype_prod,
    ← PMF.uniformOfFintype_map_equiv eQ, PMF.bind_map, ← PMF.uniformOfFintype_prod] at hb
  simpa only [lwrRomPRFIdealGame, lwrRandomGame, lwrRomDistinguisher, eX, eQ, Equiv.coe_fn_mk,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind, PMF.bind_map,
    PMF.monad_bind_eq_bind, Function.comp_def] using hb.symm

/-- **BLMR '13 ROM PRF security from Q-sample LWR**: any `Q`-query adaptive adversary against
`F_s(x) = ZMod.modulusSwitch p (H x ⬝ᵥ s)` has advantage bounded by (equal to) `Q`-sample LWR. -/
theorem lwrRomPRF_advantage_le {X : Type} [Fintype X] [DecidableEq X] {Q d q p : ℕ}
    [NeZero q] [NeZero p] (secretLaw : PMF (Fin d → ZMod q))
    (A : ProbOracleComp (LWRRomSpec X d q p) Bool) (hQ : A.IsQueryBounded Q) :
    lwrRomPRFAdvantage secretLaw A ≤
      lwrAdvantage (m := Q) (d := d) (n := 1) (q := q) p
        (secretLaw.map fun s j _ => s j) (lwrRomDistinguisher A) := by
  rw [lwrRomPRFAdvantage, lwrAdvantage, lwrRomPRFRealGame_eq secretLaw A hQ,
    lwrRomPRFIdealGame_eq A hQ]

/-! #### 3C. Standard-Model Adaptive PRF via GGM on the LWR PRG -/

/-- Interpret a bit string `seed : List Bool` as a binary LWR secret vector in `(ZMod q)^κ`. -/
@[expose] def lwrBinarySecret (q : ℕ) (seed : List Bool) : Fin seed.length → ZMod q :=
  fun j => if seed[j] then 1 else 0

/-- Algebraic LWR PRG output `s ↦ (i ↦ ZMod.modulusSwitch (2 ^ wp κ) (A κ i ⬝ᵥ s))`. -/
@[expose] def lwrPRGVec (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) :
    Fin (m seed.length) → ZMod (2 ^ wp seed.length) := fun i =>
  ZMod.modulusSwitch (2 ^ wp seed.length) (A seed.length i ⬝ᵥ lwrBinarySecret (q seed.length) seed)

/-- Bit-pack a vector in `(ZMod (2 ^ wp))^m` into `m * wp` bits via `BitString.lowBits`. -/
@[expose] def lwrPackModPow2Vec {m : ℕ} (wp : ℕ) (v : Fin m → ZMod (2 ^ wp)) : List Bool :=
  (List.ofFn fun i => BitString.lowBits wp (v i).val).flatten

/-- Bit-level LWR PRG obtained by packing `lwrPRGVec m q wp A seed` into `2 * seed.length` bits. -/
@[expose] def lwrPRG (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) : List Bool :=
  lwrPackModPow2Vec (wp seed.length) (lwrPRGVec m q wp A seed)

/-- Output distribution of the algebraic LWR PRG on a uniform binary seed in `{0, 1}^κ`. -/
@[expose] noncomputable def lwrPRGOutputDist (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ) :
    PMF (Fin (m κ) → ZMod (2 ^ wp κ)) :=
  (PMF.uniformOfFintype (Fin κ → Bool)).map fun s i =>
    ZMod.modulusSwitch (2 ^ wp κ) (A κ i ⬝ᵥ fun j => if s j then 1 else 0)

/-- The bit-packed LWR PRG doubles the seed length when `m κ * wp κ = 2 * κ`. -/
theorem length_lwrPRG {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ) (seed : List Bool) :
    (lwrPRG m q wp A seed).length = 2 * seed.length := by
  simp only [lwrPRG, lwrPackModPow2Vec, List.length_flatten, List.map_ofFn, Function.comp_def,
    BitString.length_lowBits, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hmwp]

private theorem map_lowBits_uniform (wp : ℕ) :
    (PMF.uniformOfFintype (ZMod (2 ^ wp))).map (fun x => BitString.lowBits wp x.val) =
      BitString.uniformList wp := by
  let f : ZMod (2 ^ wp) → (Fin wp → Bool) := fun x j => x.val.testBit j.val
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y h => ZMod.val_injective (2 ^ wp) <| Nat.eq_of_testBit_eq fun k => by
        by_cases hk : k < wp
        · exact congrFun h ⟨k, hk⟩
        · have hle : 2 ^ wp ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
          rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le hle),
            Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le hle)],
      by simp [ZMod.card]⟩
  rw [show (fun x : ZMod (2 ^ wp) => BitString.lowBits wp x.val) =
      List.ofFn ∘ Equiv.ofBijective f hbij from funext fun x => BitString.lowBits_eq_ofFn wp x.val,
    ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]; rfl

/-- Packing a uniform vector in `(ZMod (2 ^ wp))^m` gives `BitString.uniformList (m * wp)`. -/
theorem map_lwrPackModPow2Vec_uniform (m wp : ℕ) :
    (PMF.uniformOfFintype (Fin m → ZMod (2 ^ wp))).map (lwrPackModPow2Vec wp) =
      BitString.uniformList (m * wp) := by
  induction m with
  | zero => simp [lwrPackModPow2Vec, PMF.map, Function.comp_def]
  | succ m ih =>
    rw [show (m + 1) * wp = wp + m * wp by ring, BitString.uniformList_add,
      ← PMF.pi_uniformOfFintype, PMF.pi_fin_succ, PMF.map_bind, ← map_lowBits_uniform wp,
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun hd => ?_)
    simp only [PMF.map_comp, PMF.pi_uniformOfFintype, ← ih, Function.comp_def]
    exact congrArg (PMF.map · _) (funext fun tl => by simp [lwrPackModPow2Vec, List.ofFn_succ])

/-- The generator ensemble of `lwrPRG` is the bit-packed pushforward of `lwrPRGOutputDist`. -/
theorem generatorEnsemble_lwrPRG (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ) :
    generatorEnsemble (lwrPRG m q wp A) κ =
      (lwrPRGOutputDist m q wp A κ).map (lwrPackModPow2Vec (wp κ)) := by
  simp only [generatorEnsemble, BitString.uniformList, lwrPRGOutputDist, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun s => ?_)
  have hstep : ∀ (seed : List Bool) (h : seed.length = κ),
      lwrPRG m q wp A seed = lwrPackModPow2Vec (wp κ) fun i =>
        ZMod.modulusSwitch (2 ^ wp κ)
          (A κ i ⬝ᵥ fun j : Fin κ => if seed[j.val]'(by omega) then 1 else 0) := by
    intro seed h; subst h; rfl
  rw [Function.comp_apply, Function.comp_apply, hstep (List.ofFn s) List.length_ofFn]
  congr 1; funext i; congr 1; exact Finset.sum_congr rfl fun j _ => by simp

private def lwrPRGWord (q wp : ℕ → ℕ) (rows : ℕ → List (List ℕ)) (seed : List Bool) : List Bool :=
  (rows seed.length).flatMap fun row =>
    BitString.lowBits (wp seed.length)
      (ZMod.modulusSwitchResidue (q seed.length) (2 ^ wp seed.length)
        (Int.ofNat ((row.zip seed).map fun p => if p.2 then p.1 else 0).sum))

private theorem lwrPRG_eq_lwrPRGWord {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) :
    lwrPRG m q wp A seed = lwrPRGWord q wp
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val) seed := by
  rw [lwrPRG, lwrPackModPow2Vec, lwrPRGWord, List.flatten_eq_flatMap, List.ofFn_eq_map,
    List.flatMap_map, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  dsimp only [Function.comp_apply, id_eq, lwrPRGVec]
  rw [ZMod.modulusSwitchResidue_eq_val (NeZero.pos (q seed.length)) (by positivity)]
  congr 3
  rw [show ((List.ofFn fun j : Fin seed.length => (A seed.length i j).val).zip seed).map
        (fun p => if p.2 then p.1 else 0) =
      List.ofFn fun j : Fin seed.length => if seed[j] then (A seed.length i j).val else 0 by
      apply List.ext_getElem (by simp); intro k hk _
      simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hk
      simp [List.getElem_zip],
    List.sum_ofFn, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_sum]
  exact Finset.sum_congr rfl fun (j : Fin seed.length) _ => by
    cases h : seed[j] <;> simp [lwrBinarySecret, h]

private theorem computableInPolyTime_lwrPRGWord {q wp : ℕ → ℕ} {rows : ℕ → List (List ℕ)}
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hrows : ComputableInPolyTime rows encUnary (encList (encList encNat))) :
    ComputableInPolyTime (lwrPRGWord q wp rows) encBits encBits := by
  let E := encPair encBits (encList encNat)
  have hlen := ComputableInPolyTime.length_bits
  have hs := ComputableInPolyTime.fst encBits (encList encNat)
  have hrows' : ComputableInPolyTime (fun seed : List Bool => rows seed.length)
      encBits (encList (encList encNat)) := by simpa only [Function.comp_def] using hrows.comp hlen
  have hmask : ComputableInPolyTime (fun p : ℕ × Bool => if p.2 then p.1 else 0)
      (encPair encNat encBool) encNat :=
    (ComputableInPolyTime.snd encNat encBool).ite (ComputableInPolyTime.fst encNat encBool)
      (ComputableInPolyTime.const 0)
  have hzip : ComputableInPolyTime (fun z : List Bool × List ℕ => z.2.zip z.1)
      E (encList (encPair encNat encBool)) := by
    simpa only [Function.comp_def] using (ComputableInPolyTime.zip encNat encBool).comp
      ((ComputableInPolyTime.snd encBits (encList encNat)).prod
        (ComputableInPolyTime.bitsToList.comp hs))
  have hsumZ : ComputableInPolyTime
      (fun z : List Bool × List ℕ =>
        Int.ofNat ((z.2.zip z.1).map fun p => if p.2 then p.1 else 0).sum) E encIntBin := by
    simpa only [Function.comp_def, Int.ofNat_eq_natCast] using
      ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.binary_sum.comp ((ComputableInPolyTime.map hmask).comp hzip))
  have hl : ComputableInPolyTime (fun z : List Bool × List ℕ => z.1.length) E encUnary := by
    simpa only [Function.comp_def] using hlen.comp hs
  have hq' : ComputableInPolyTime (fun z : List Bool × List ℕ => q z.1.length) E encNat := by
    simpa only [Function.comp_def] using hq.comp hl
  have hwp' : ComputableInPolyTime (fun z : List Bool × List ℕ => wp z.1.length) E encUnary := by
    simpa only [Function.comp_def] using hwp.comp hl
  have hp' : ComputableInPolyTime (fun z : List Bool × List ℕ => 2 ^ wp z.1.length) E encNat := by
    simpa only [Function.comp_def] using ComputableInPolyTime.binary_two_pow.comp hwp'
  have hres : ComputableInPolyTime
      (fun z : List Bool × List ℕ => ZMod.modulusSwitchResidue (q z.1.length) (2 ^ wp z.1.length)
        (Int.ofNat ((z.2.zip z.1).map fun p => if p.2 then p.1 else 0).sum)) E encNat := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.modulusSwitchResidue.comp ((hq'.prod hp').prod hsumZ)
  exact ComputableInPolyTime.flatMapToBitsWithInput hrows' (ComputableInPolyTime.bitsLow hwp' hres)

/-- Evaluating `lwrPRG m q wp A` is deterministic polynomial time. -/
theorem computableInPolyTime_lwrPRG {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary (encList (encList encNat))) :
    ComputableInPolyTime (lwrPRG m q wp A) encBits encBits :=
  (computableInPolyTime_lwrPRGWord hq hwp hA).of_enc_eq fun seed =>
    congrArg encBits (lwrPRG_eq_lwrPRGWord A seed)

/-- **Standard-model GGM PRF from LWR PRG**: plugging `lwrPRG m q wp A` into
`GGM.pseudorandomFunction_of_indistinguishable` yields a uniform adaptive `PseudorandomFunction`. -/
theorem lwrGGM_pseudorandomFunction {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (hmwp : ∀ κ, m κ * wp κ = 2 * κ)
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary (encList (encList encNat)))
    (hprg : ComputationallyIndistinguishable
      (fun κ => (lwrPRGOutputDist m q wp A κ).map fun v =>
        encList encNat (List.ofFn fun i => (v i).val))
      (fun κ => (PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
        encList encNat (List.ofFn fun i => (v i).val))) :
    PseudorandomFunction (GGM.eval (lwrPRG m q wp A)) := by
  let pack (κ : ℕ) (w : List Bool) : List Bool :=
    ((Decoder.list Decoder.nat).decode w).flatMap (BitString.lowBits (wp κ))
  have hpack : ComputableInPolyTime (fun p : ℕ × List Bool => pack p.1 p.2)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput
      ((Decoder.list Decoder.nat).computableInPolyTime.comp
        (ComputableInPolyTime.snd encUnary encBits))
      (ComputableInPolyTime.bitsLow
        (hwp.comp ((ComputableInPolyTime.fst encUnary encBits).comp
          (ComputableInPolyTime.fst (encPair encUnary encBits) encNat)))
        (ComputableInPolyTime.snd (encPair encUnary encBits) encNat))
  have hmap (κ : ℕ) (μ : PMF (Fin (m κ) → ZMod (2 ^ wp κ))) :
      (μ.map fun v => encList encNat (List.ofFn fun i => (v i).val)).map (pack κ) =
        μ.map (lwrPackModPow2Vec (wp κ)) := by
    rw [PMF.map_comp]; refine congrArg (PMF.map · μ) (funext fun v => ?_)
    simp only [Function.comp_apply, pack, Decoder.decode_enc, lwrPackModPow2Vec,
      List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map]; rfl
  have hind := hprg.map (f := pack) hpack
  simp only [hmap, ← generatorEnsemble_lwrPRG, map_lwrPackModPow2Vec_uniform, hmwp] at hind
  exact GGM.pseudorandomFunction_of_indistinguishable
    (computableInPolyTime_lwrPRG A hq hwp hA) (length_lwrPRG A hmwp) hind

end BLMR13

/-! ### 4. Concrete Non-Vacuity Witness (`q = 16, p = 4, B = 1`) -/

section ConcreteWitness

/-- **Concrete non-vacuity witness** at `q = 16, p = 4, B = 1`: `4 ∣ 16`, exact uniformity
(`dist = 0`), border cardinality `8 ≤ 2 * 1 * 4`, and concrete almost key-homomorphic pairs
attaining nonzero errors `-1` and `+1` in `{-1, 0, 1} ⊆ ZMod 4`. -/
theorem witness_lwr_q16_p4_B1 :
    letI := Classical.decPred (IsRoundingBorder 16 4 1)
    4 ∣ 16 ∧
    dist ((PMF.uniformOfFintype (ZMod 16)).map (ZMod.modulusSwitch 4))
      (PMF.uniformOfFintype (ZMod 4)) = 0 ∧
    (Finset.univ.filter (IsRoundingBorder 16 4 1)).card = 8 ∧
    (Finset.univ.filter (IsRoundingBorder 16 4 1)).card ≤ 2 * 1 * 4 ∧
    (let a : Fin 2 → ZMod 16 := ![1, 1]
     let s₁ : Fin 2 → ZMod 16 := ![1, 0]; let s₂ : Fin 2 → ZMod 16 := ![0, 1]
     let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
       ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
     err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = -1 ∧ err ≠ 0) ∧
    (let a : Fin 2 → ZMod 16 := ![1, 1]
     let s₁ : Fin 2 → ZMod 16 := ![2, 0]; let s₂ : Fin 2 → ZMod 16 := ![0, 15]
     let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
       ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
     err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = 1 ∧ err ≠ 0) := by
  classical
  have hdvd : 4 ∣ 16 := by decide
  have hcard : (Finset.univ.filter (IsRoundingBorder 16 4 1)).card = 8 := by
    rw [show (Finset.univ : Finset (ZMod 16)).filter (IsRoundingBorder 16 4 1) =
        (Finset.univ : Finset (ZMod 16)).filter fun x => lwrIsBorderBool 16 4 1 x.val = true from by
      ext x; simp [lwrIsBorderBool_eq_true_iff (by omega : 0 < 4) (by omega : 4 ≤ 16)]]; decide
  have hsw (k : ℤ) : ZMod.modulusSwitch 4 (k : ZMod 16) = (lwrRoundInt 16 4 k : ZMod 4) :=
    modulusSwitch_intCast_eq_lwrRoundInt (by omega) 4 k
  let a : Fin 2 → ZMod 16 := ![1, 1]
  have hpair (s₁ s₂ : Fin 2 → ZMod 16) (k₁ k₂ k₃ : ℤ) (e : ZMod 4)
      (h1 : a ⬝ᵥ s₁ = k₁) (h2 : a ⬝ᵥ s₂ = k₂) (h3 : a ⬝ᵥ (s₁ + s₂) = k₃)
      (he : (lwrRoundInt 16 4 k₁ : ZMod 4) + (lwrRoundInt 16 4 k₂ : ZMod 4) -
        (lwrRoundInt 16 4 k₃ : ZMod 4) = e) (hne : e ≠ 0) :
      let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
        ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
      err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = e ∧ err ≠ 0 := by
    have herr : ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
        ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂)) = e := by rw [h1, h2, h3, hsw, hsw, hsw, he]
    exact ⟨lwr_almostKeyHomomorphic (by decide) s₁ s₂ a, herr, by rwa [herr]⟩
  exact ⟨hdvd, dist_modulusSwitch_uniform_eq_zero hdvd, hcard, by omega,
    hpair ![1, 0] ![0, 1] 1 1 2 (-1) (by decide) (by decide) (by decide) (by decide) (by decide),
    hpair ![2, 0] ![0, 15] 2 15 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end ConcreteWitness

end PaperLib.InformationTheory.Cryptography.PseudorandomFunction
