/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Polynomial.CoeffList
public import PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Feldman VSS: computable strict-PPT view simulator and asymptotic DL reduction

This module upgrades the fixed-group ideal-uniform secret-recovery reduction of
`PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman` to a word-level, uniform strict
probabilistic polynomial-time (`IsPPTOn`) reduction to the asymptotic discrete-logarithm
assumption `PrimeOrderGroupFamily.DiscreteLog setup`, in the spirit of Feldman's (FOCS 1987)
argument that a Feldman dealing reveals nothing about the secret beyond `s • g`.

## Simulation strategy

For a coalition with nodes `xs` (`|xs| ≤ t`, all nonzero modulo the group order `q`) let
`L(X) = ∏_{x ∈ xs} (X - x)` and `L̂ = L(0)⁻¹ · L`, so `L̂(0) = 1`, `L̂(x) = 0` on `xs`, and
`deg L̂ ≤ t`. For a uniform blinding polynomial `K` with `K(0) = 0`, the polynomial
`f = s · L̂ + K` is a uniformly random degree-`≤ t` sharing polynomial of `s` (a translation of the
tail coefficients), its coefficient commitments are `C_0 = s • g` and
`C_j = ℓ̂_j • (s • g) + k_j • g`,
and the coalition's shares are `f(x) = K(x)`. Hence the whole view is computable from `s • g` and
`K` alone. A strict PPT machine samples `K` with `n + t + q.size` fair bits per coefficient
(`ProbComp.sampleModNat`), which costs total-variation distance at most `2⁻ⁿ`.

## Main definitions

- `mulLinearNat`, `vanishingCoeffsNat`, `normVanishingCoeffsNat`, `hornerModNat`: coefficient-list
  arithmetic modulo `q` (multiplication by `X - x`, vanishing polynomial, normalized vanishing
  polynomial, Horner evaluation).
- `WordView`, `encWordView`, `encAdvInput`, `encSimInput`: word-level views and encodings.
- `realWordView`, `realWordViewDist`: the real word-level Feldman view of a coalition.
- `simWordViewOf`, `simViewWord`: the deterministic simulator and the strict-PPT simulator.
- `secretRecoveryGame`, `recoveryToDLWord`: the asymptotic secret-recovery game and the
  discrete-logarithm adversary built from a secret-recovery adversary.

## Main results

- `ofCoeffList_vanishingCoeffsNat`, `hornerModNat_cast`, `normVanishingCoeffsNat_getD_cast`:
  semantics of the coefficient-list arithmetic.
- `computableInPolyTime_vanishingCoeffsNat`, `computableInPolyTime_hornerModNat`,
  `computableInPolyTime_normVanishingCoeffsNat`, `computableInPolyTime_simWordViewOf`:
  polynomial-time certificates.
- `realWordView_shift_eq_simWordViewOf`, `realWordViewDist_eq_map_simWordViewOf`: exact
  simulation under ideal uniform residues.
- `isPPTOn_simViewWord`, `closeTo_realWordViewDist_simViewWord`: the simulator is uniformly
  strict PPT and `2⁻ⁿ`-close to the real view, given only `(n, d, s • g)`.
- `isPPTOn_recoveryToDLWord`, `succProbability_secretRecoveryGame_le`,
  `negligible_secretRecoveryGame_of_discreteLog`: under `PrimeOrderGroupFamily.DiscreteLog setup`,
  every uniform strict-PPT adversary recovers the secret with negligible probability.

## Scope and modeling boundaries

- Threshold and coalition are polynomial-time functions of the public group parameters; the
  coalition nodes must be nonzero modulo `q` (otherwise a share is the secret itself) and number
  at most the threshold. Distinctness of nodes is not needed for the reduction.
- Secrecy is stated as secret recovery (one-wayness) for a uniformly random secret, which is the
  security notion Feldman's discrete-logarithm argument delivers; Feldman VSS is not semantically
  secure, since `s • g` is public.

## References

- P. Feldman, *A Practical Scheme for Non-interactive Verifiable Secret Sharing*,
  28th Annual Symposium on Foundations of Computer Science (SFCS 1987), IEEE, pp. 427–438,
  doi:10.1109/sfcs.1987.4.
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Section 10.5
  (the discrete-logarithm assumption) and Section 22.1 (Lagrange interpolation).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Coefficient-list arithmetic modulo `q` -/

/-- Multiply the coefficient list `p` (constant coefficient first) by `X - x`, reducing every
coefficient modulo `q`. -/
@[expose] def mulLinearNat (q x : ℕ) (p : List ℕ) : List ℕ :=
  ((0 :: p).zip (p ++ [0])).map fun uv => (uv.1 + (q - x % q) * uv.2) % q

/-- Coefficients (constant coefficient first, reduced modulo `q`) of the vanishing polynomial
`∏_{x ∈ xs} (X - x)` of the node list `xs`. -/
@[expose] def vanishingCoeffsNat (q : ℕ) (xs : List ℕ) : List ℕ :=
  xs.foldl (fun p x => mulLinearNat q x p) [1 % q]

/-- Horner evaluation modulo `q` of the coefficient list `l` (constant coefficient first) at
`x`. -/
@[expose] def hornerModNat (q x : ℕ) (l : List ℕ) : ℕ :=
  l.reverse.foldl (fun acc c => (c + x * acc) % q) 0

section Semantics

variable {q : ℕ}

private theorem ofCoeffList_map_zip_aux (b : ℕ) (a : ℕ) (p : List ℕ) :
    Polynomial.ofCoeffList
        ((((a :: p).zip (p ++ [0])).map fun uv => (uv.1 + b * uv.2) % q).map
          (Nat.cast : ℕ → ZMod q)) =
      Polynomial.C (a : ZMod q) +
        (Polynomial.X + Polynomial.C (b : ZMod q)) *
          Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
  induction p generalizing a with
  | nil =>
    simp [Polynomial.ofCoeffList_cons]
  | cons c p ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.map_cons, Polynomial.ofCoeffList_cons]
    rw [ih c]
    push_cast [ZMod.natCast_mod]
    simp only [map_add, map_mul]
    ring

/-- `mulLinearNat q x p` represents `(X - x) * p` modulo `q`. -/
theorem ofCoeffList_mulLinearNat [NeZero q] (x : ℕ) (p : List ℕ) :
    Polynomial.ofCoeffList ((mulLinearNat q x p).map (Nat.cast : ℕ → ZMod q)) =
      (Polynomial.X - Polynomial.C (x : ZMod q)) *
        Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
  rw [mulLinearNat, ofCoeffList_map_zip_aux]
  have hb : (((q - x % q : ℕ)) : ZMod q) = -(x : ZMod q) := by
    rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos q)).le, ZMod.natCast_self, ZMod.natCast_mod,
      zero_sub]
  rw [hb, map_neg, ← sub_eq_add_neg]
  simp

/-- `vanishingCoeffsNat q xs` represents the vanishing polynomial `∏_{x ∈ xs} (X - x)`
modulo `q`. -/
theorem ofCoeffList_vanishingCoeffsNat [NeZero q] (xs : List ℕ) :
    Polynomial.ofCoeffList ((vanishingCoeffsNat q xs).map (Nat.cast : ℕ → ZMod q)) =
      (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod := by
  have key : ∀ (ys : List ℕ) (p : List ℕ),
      Polynomial.ofCoeffList
          ((ys.foldl (fun p x => mulLinearNat q x p) p).map (Nat.cast : ℕ → ZMod q)) =
        (ys.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod *
          Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
    intro ys
    induction ys with
    | nil => intro p; simp
    | cons y ys ih =>
      intro p
      rw [List.foldl_cons, ih, ofCoeffList_mulLinearNat, List.map_cons, List.prod_cons]
      ring
  rw [vanishingCoeffsNat, key]
  simp [Polynomial.ofCoeffList_cons, ZMod.natCast_mod]

theorem length_mulLinearNat (q x : ℕ) (p : List ℕ) :
    (mulLinearNat q x p).length = p.length + 1 := by
  simp [mulLinearNat]

theorem length_vanishingCoeffsNat (q : ℕ) (xs : List ℕ) :
    (vanishingCoeffsNat q xs).length = xs.length + 1 := by
  have key : ∀ (ys p : List ℕ),
      (ys.foldl (fun p x => mulLinearNat q x p) p).length = p.length + ys.length := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => intro p; rw [List.foldl_cons, ih, length_mulLinearNat]; simp; omega
  rw [vanishingCoeffsNat, key]
  simp [Nat.add_comm]

theorem lt_of_mem_mulLinearNat {q x a : ℕ} (hq : 0 < q) {p : List ℕ}
    (ha : a ∈ mulLinearNat q x p) : a < q := by
  simp only [mulLinearNat, List.mem_map] at ha
  obtain ⟨uv, -, rfl⟩ := ha
  exact Nat.mod_lt _ hq

/-- `hornerModNat q x l` is the evaluation at `x` of the polynomial with coefficient list `l`,
modulo `q`. -/
theorem hornerModNat_cast (x : ℕ) (l : List ℕ) :
    (hornerModNat q x l : ZMod q) =
      (Polynomial.ofCoeffList (l.map (Nat.cast : ℕ → ZMod q))).eval (x : ZMod q) := by
  rw [Polynomial.eval_ofCoeffList, hornerModNat, List.foldl_reverse]
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldr_cons, List.map_cons, Polynomial.evalCoeffList_cons, ← ih,
      ZMod.natCast_mod]
    push_cast
    ring

end Semantics

/-! ### Polynomial-time certificates for the coefficient-list arithmetic -/

section Computability

/-- One multiplication by a linear factor is polynomial-time. -/
theorem computableInPolyTime_mulLinearNat :
    ComputableInPolyTime (fun a : (ℕ × List ℕ) × ℕ => mulLinearNat a.1.1 a.2 a.1.2)
      (encPair (encPair encNat (encList encNat)) encNat) (encList encNat) := by
  unfold mulLinearNat
  refine ComputableInPolyTime.mapWith (encP := encPair encNat encNat)
    (encA := encPair encNat encNat)
    (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.2.1 + (p.1.1 - p.1.2 % p.1.1) * p.2.2) % p.1.1)
    (par := fun a : (ℕ × List ℕ) × ℕ => (a.1.1, a.2))
    (list := fun a : (ℕ × List ℕ) × ℕ => (0 :: a.1.2).zip (a.1.2 ++ [0])) ?_ ?_ ?_
  · let E := encPair (encPair encNat encNat) (encPair encNat encNat)
    have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) E encNat := by fun_prop
    have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) E encNat := by fun_prop
    have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) E encNat := by fun_prop
    have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) E encNat := by fun_prop
    exact (hu.binary_add' ((hq.binary_sub' (hx.binary_mod' hq)).binary_mul' hv)).binary_mod' hq
  · fun_prop
  · fun_prop

private theorem length_encList_le_of_forall_lt {q : ℕ} (l : List ℕ) (hl : ∀ c ∈ l, c < q) :
    (encList encNat l).length ≤ l.length * (2 * (encNat q).length + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := Nat.size_le_size (hl c (by simp)).le
    have ih' := ih fun c' hc' => hl c' (by simp [hc'])
    simp only [encNat_apply, Nat.size_eq_bits_len, List.map_cons, List.sum_cons,
      List.length_cons] at hc ih' ⊢
    nlinarith

/-- The coefficients of the vanishing polynomial of a computed node list modulo a computed
positive modulus are computable in polynomial time. -/
theorem computableInPolyTime_vanishingCoeffsNat {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {xs : α → List ℕ} (hpos : ∀ a, 0 < q a)
    (hq : ComputableInPolyTime q input encNat)
    (hxs : ComputableInPolyTime xs input (encList encNat)) :
    ComputableInPolyTime (fun a => vanishingCoeffsNat (q a) (xs a)) input (encList encNat) := by
  unfold vanishingCoeffsNat
  have h1 : ComputableInPolyTime (fun a => 1 % q a) input encNat :=
    (ComputableInPolyTime.const 1).binary_mod' hq
  have hinit : ComputableInPolyTime (fun a => [1 % q a]) input (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (h1.prod (ComputableInPolyTime.const []))
  refine (ComputableInPolyTime.foldlWith_spec (step := fun q p x => mulLinearNat q x p)
    hq hxs hinit computableInPolyTime_mulLinearNat
    (fun a consumed state => state.length = consumed.length + 1 ∧ ∀ c ∈ state, c < q a)
    ?_ ?_
    (size := fun a => ((encList encNat (xs a)).length + 1) * (2 * (encNat (q a)).length + 1))
    ?_ ?_).1
  · intro a
    exact ⟨rfl, by simpa using Nat.mod_lt 1 (hpos a)⟩
  · intro a consumed state value _ ⟨hlen, _⟩
    refine ⟨?_, fun c hc => lt_of_mem_mulLinearNat (hpos a) hc⟩
    simp [length_mulLinearNat, hlen]
  · exact (hxs.polyBounded_length.add (.const 1)).mul
      (((PolyBounded.const 2).mul hq.polyBounded_length).add (.const 1))
  · intro a consumed state hpre ⟨hlen, hlt⟩
    refine (length_encList_le_of_forall_lt state hlt).trans (Nat.mul_le_mul_right _ ?_)
    have h₁ := hpre.length_le
    have h₂ := length_le_length_encList encNat (xs a)
    omega

/-- Horner evaluation modulo a computed positive modulus is computable in polynomial time. -/
theorem computableInPolyTime_hornerModNat {α : Type} {input : α ↪ List Bool}
    {q x : α → ℕ} {l : α → List ℕ} (hpos : ∀ a, 0 < q a)
    (hq : ComputableInPolyTime q input encNat) (hx : ComputableInPolyTime x input encNat)
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun a => hornerModNat (q a) (x a) (l a)) input encNat := by
  unfold hornerModNat
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encNat)
    (encL := encList encNat) (encB := encNat) (encP := encPair encNat encNat)
    (par := fun a => (q a, x a)) (list := fun a => (l a).reverse) (init := fun _ => 0)
    (step := fun p acc c => (c + p.2 * acc) % p.1) (hq.prod hx)
    ((ComputableInPolyTime.listReverse encNat).comp hl) (.const 0) ?_
    (growth := fun a => (encNat (q a)).length) hq.polyBounded_length ?_
  · let E := encPair (encPair (encPair encNat encNat) encNat) encNat
    have hq' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) E encNat := by
      fun_prop
    have hx' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) E encNat := by
      fun_prop
    have hacc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) E encNat := by
      fun_prop
    have hc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) E encNat := by
      fun_prop
    exact (hc.binary_add' (hx'.binary_mul' hacc)).binary_mod' hq'
  · intro a state c _
    have hlt := Nat.mod_lt (c + x a * state) (hpos a)
    have h := (Nat.size_le_size hlt.le).trans (Nat.le_add_left (q a).size state.size)
    simpa only [encNat_apply, Nat.size_eq_bits_len] using h

end Computability

/-! ### Word-level Feldman views and the view simulator -/

section WordViews

/-- A word-level Feldman view: the encoded commitment vector `[C_0, …, C_t]` together with the
coalition's `(node, share)` pairs. -/
abbrev WordView := List (List Bool) × List (ℕ × ℕ)

/-- Canonical binary encoding of a `WordView`. -/
abbrev encWordView : WordView ↪ List Bool :=
  encPair (encList encBits) (encList (encPair encNat encNat))

/-- Encoding of a secret-recovery adversary's input `(n, d, view)`. -/
abbrev encAdvInput (F : PrimeOrderGroupFamily) : ℕ × F.Desc × WordView ↪ List Bool :=
  encPair encUnary (encPair F.encDesc encWordView)

/-- Encoding of the simulator's input `(n, d, S)` with `S` the encoded group element `s • g`. -/
abbrev encSimInput (F : PrimeOrderGroupFamily) : ℕ × F.Desc × List Bool ↪ List Bool :=
  encPair encUnary (encPair F.encDesc encBits)

/-- Coefficients `ℓ̂_0, …, ℓ̂_t` (reduced modulo `q`) of the normalized vanishing polynomial
`L̂(X) = L(0)⁻¹ · ∏_{x ∈ xs} (X - x)`, zero-padded or truncated to length `t + 1`. The inverse of
`L(0)` is computed by `PrimeOrderGroupFamily.extractNat`. -/
@[expose] def normVanishingCoeffsNat (q t : ℕ) (xs : List ℕ) : List ℕ :=
  ((vanishingCoeffsNat q xs ++ List.replicate t 0).take (t + 1)).map fun a =>
    PrimeOrderGroupFamily.extractNat q ((vanishingCoeffsNat q xs).headD 0) a 0 0

variable (F : PrimeOrderGroupFamily)

/-- The real word-level Feldman view of the coalition with nodes `xs` for secret `s` and tail
coefficients `r`: commitments `C_j = c_j • g` to the coefficients `c = (s, r_0, …, r_{t-1})` and
shares `f(x) = ∑_j c_j x^j` (as canonical residues). -/
@[expose] def realWordView (d : F.Desc) (t : ℕ) (xs : List ℕ) (s : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) : WordView :=
  (List.ofFn fun j : Fin (t + 1) =>
      F.encode d ((Fin.cons s r : Fin (t + 1) → ZMod (F.order d)) j • F.generator d),
    xs.map fun x => (x, (∑ j : Fin (t + 1),
      (Fin.cons s r : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ)).val))

/-- The real word-level Feldman view distribution under uniform tail coefficients. -/
noncomputable def realWordViewDist (d : F.Desc) (t : ℕ) (xs : List ℕ)
    (s : ZMod (F.order d)) : PMF WordView :=
  (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map (realWordView F d t xs s)

/-- Deterministic part of the simulator: from the encoded secret commitment `Sw` and blinding
residues `ks = (k_1, …, k_t)`, output `C_0 = Sw`, `C_j = ℓ̂_j • Sw + k_j • g`, and the shares
`K(x)` of `K(X) = ∑_j k_j X^j`. -/
@[expose] def simWordViewOf (d : F.Desc) (t : ℕ) (xs : List ℕ) (Sw : List Bool) (ks : List ℕ) :
    WordView :=
  (Sw :: ((normVanishingCoeffsNat (F.order d) t xs).tail.zip ks).map (fun p =>
      F.add (d, F.smul (d, p.1, Sw), F.smul (d, p.2, F.encode d (F.generator d)))),
    xs.map fun x => (x, hornerModNat (F.order d) x (0 :: ks)))

/-- The computable uniform strict-PPT Feldman view simulator: on `(n, d, Sw)` sample `t` residues
with `n + t + q.size` fair bits each and run `simWordViewOf`. -/
noncomputable def simViewWord (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ) (n : ℕ)
    (d : F.Desc) (Sw : List Bool) : ProbComp WordView :=
  simWordViewOf F d (threshold d) (coalition d) Sw <$>
    OracleComp.replicate (threshold d)
      (ProbComp.sampleModNat (n + threshold d + (F.order d).size) (F.order d))

/-- Word-level asymptotic Feldman secret-recovery game: draw `d ← setup n` and a uniform secret
`s`, give the adversary `(n, d)` and the real view of the coalition `coalition d` under threshold
`threshold d`, and accept iff its output, read as a binary number modulo `q`, is `s`. -/
noncomputable def secretRecoveryGame (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ)
    (coalition : F.Desc → List ℕ) (A : ℕ → F.Desc × WordView → ProbComp (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let s ← PMF.uniformOfFintype (ZMod (F.order d))
  let view ← realWordViewDist F d (threshold d) (coalition d) s
  let out ← ProbComp.eval (A n (d, view))
  return decide ((ofBits out : ZMod (F.order d)) = s)

/-- Discrete-logarithm adversary from a Feldman secret-recovery adversary: simulate the view from
the challenge `S = α • g` and forward `A`'s answer unchanged. -/
noncomputable def recoveryToDLWord (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (A : ℕ → F.Desc × WordView → ProbComp (List Bool)) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) := do
  let view ← simViewWord F threshold coalition n input.1 input.2
  A n (input.1, view)

end WordViews

/-! ### Exactness of the simulator under ideal uniform residues -/

section ViewSemantics

private theorem getD_cast_eq {q : ℕ} (l : List ℕ) (j : ℕ) :
    ((l.getD j 0 : ℕ) : ZMod q) = (l.map (Nat.cast : ℕ → ZMod q)).getD j 0 := by
  have h := List.getD_map (l := l) (n := j) (d := 0) (Nat.cast : ℕ → ZMod q)
  rw [Nat.cast_zero] at h
  exact h.symm

/-- The coefficients computed by `vanishingCoeffsNat` are those of `∏_{x ∈ xs} (X - x)`. -/
theorem vanishingCoeffsNat_getD_cast {q : ℕ} [NeZero q] (xs : List ℕ) (j : ℕ) :
    (((vanishingCoeffsNat q xs).getD j 0 : ℕ) : ZMod q) =
      (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.coeff j := by
  rw [getD_cast_eq, ← ofCoeffList_vanishingCoeffsNat, Polynomial.coeff_ofCoeffList]

private theorem natDegree_vanishing_le {q : ℕ} [NeZero q] (xs : List ℕ) :
    (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.natDegree ≤
      xs.length := by
  rw [← ofCoeffList_vanishingCoeffsNat]
  have h := Polynomial.natDegree_ofCoeffList_le
    ((vanishingCoeffsNat q xs).map (Nat.cast : ℕ → ZMod q))
  rw [List.length_map, length_vanishingCoeffsNat] at h
  omega

private theorem eval_vanishing_of_mem {q : ℕ} {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.eval (x : ZMod q) =
      0 := by
  rw [Polynomial.eval_list_prod]
  refine List.prod_eq_zero ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  exact ⟨x, hx, sub_self _⟩

private theorem eval_zero_vanishing_ne_zero {q : ℕ} [Fact q.Prime] {xs : List ℕ}
    (hxs : ∀ x ∈ xs, (x : ZMod q) ≠ 0) :
    (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.eval 0 ≠ 0 := by
  rw [Polynomial.eval_list_prod]
  refine List.prod_ne_zero ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, not_exists, not_and]
  intro x hx h
  exact hxs x hx (by simpa using h.symm)

theorem length_normVanishingCoeffsNat (q t : ℕ) (xs : List ℕ) :
    (normVanishingCoeffsNat q t xs).length = t + 1 := by
  simp only [normVanishingCoeffsNat, List.length_map, List.length_take, List.length_append,
    length_vanishingCoeffsNat, List.length_replicate]
  omega

private theorem getD_map_take_append_replicate (f : ℕ → ℕ) (hf : f 0 = 0) (ℓ : List ℕ)
    {t j : ℕ} (hj : j < t + 1) :
    (((ℓ ++ List.replicate t 0).take (t + 1)).map f).getD j 0 = f (ℓ.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hj,
    ↓reduceIte]
  by_cases hjl : j < ℓ.length
  · simp [List.getElem?_append_left hjl, List.getElem?_eq_getElem hjl]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := ℓ) (by omega)]
    by_cases h' : j - ℓ.length < t
    · simp [h', hf]
    · simp [h', hf]

/-- Modulo a prime `q`, for nonzero nodes, the normalized coefficient `ℓ̂_j` is
`L(0)⁻¹ · L.coeff j` with `L = ∏_{x ∈ xs} (X - x)`. -/
theorem normVanishingCoeffsNat_getD_cast {q : ℕ} [Fact q.Prime] {t : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, (x : ZMod q) ≠ 0) {j : ℕ} (hj : j < t + 1) :
    (((normVanishingCoeffsNat q t xs).getD j 0 : ℕ) : ZMod q) =
      ((xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.eval 0)⁻¹ *
        (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.coeff j := by
  have hq : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set ℓ := vanishingCoeffsNat q xs with hℓ
  have hhead : ((ℓ.headD 0 : ℕ) : ZMod q) =
      (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.eval 0 := by
    have : ℓ.headD 0 = ℓ.getD 0 0 := by cases ℓ <;> rfl
    rw [this, hℓ, vanishingCoeffsNat_getD_cast, Polynomial.coeff_zero_eq_eval_zero]
  have hc : ((ℓ.headD 0 : ℕ) : ZMod q) ≠ ((0 : ℕ) : ZMod q) := by
    rw [hhead, Nat.cast_zero]
    exact eval_zero_vanishing_ne_zero hxs
  have hf0 : PrimeOrderGroupFamily.extractNat q (ℓ.headD 0) 0 0 0 = 0 := by
    simp [PrimeOrderGroupFamily.extractNat]
  rw [normVanishingCoeffsNat, ← hℓ,
    getD_map_take_append_replicate (fun a => PrimeOrderGroupFamily.extractNat q (ℓ.headD 0) a 0 0)
      hf0 ℓ hj,
    PrimeOrderGroupFamily.extractNat_cast hc, hhead, Nat.cast_zero, sub_zero, sub_zero, hℓ,
    vanishingCoeffsNat_getD_cast]

/-- Horner evaluation of an explicit coefficient vector. -/
private theorem evalCoeffList_ofFn {R : Type*} [CommSemiring R] (z : R) :
    ∀ {m : ℕ} (f : Fin m → R),
      Polynomial.evalCoeffList z (List.ofFn f) = ∑ i, f i * z ^ (i : ℕ)
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, Polynomial.evalCoeffList_cons, evalCoeffList_ofFn, Fin.sum_univ_succ,
      Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private theorem foldl_horner_lt {q x : ℕ} (hq : 0 < q) :
    ∀ (l : List ℕ) (acc : ℕ), acc < q → l.foldl (fun acc c => (c + x * acc) % q) acc < q
  | [], _, h => h
  | _ :: l, _, _ => foldl_horner_lt hq l _ (Nat.mod_lt _ hq)

theorem hornerModNat_lt {q : ℕ} (hq : 0 < q) (x : ℕ) (l : List ℕ) : hornerModNat q x l < q :=
  foldl_horner_lt hq _ 0 hq

variable (F : PrimeOrderGroupFamily)

/-- **Pointwise simulation identity.** Shifting the tail coefficients by `s • ℓ̂_tail`, the real
view for secret `s` coincides with the simulator's output computed only from `s • g`. -/
theorem realWordView_shift_eq_simWordViewOf (d : F.Desc) {t : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ t) (hxs : ∀ x ∈ xs, (x : ZMod (F.order d)) ≠ 0)
    (s : ZMod (F.order d)) (k : Fin t → ZMod (F.order d)) :
    realWordView F d t xs s (fun i => s *
        (((normVanishingCoeffsNat (F.order d) t xs).getD ((i : ℕ) + 1) 0 : ℕ) :
          ZMod (F.order d)) + k i) =
      simWordViewOf F d t xs (F.encode d (s • F.generator d)) (List.ofFn fun i => (k i).val) := by
  set L := (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod (F.order d))).prod with hL
  set N := normVanishingCoeffsNat (F.order d) t xs with hN
  have hℓ : ∀ {j : ℕ}, j < t + 1 →
      ((N.getD j 0 : ℕ) : ZMod (F.order d)) = (L.eval 0)⁻¹ * L.coeff j :=
    fun hj => normVanishingCoeffsNat_getD_cast hxs hj
  have hc : L.eval 0 ≠ 0 := eval_zero_vanishing_ne_zero hxs
  have hℓ0 : ((N.getD 0 0 : ℕ) : ZMod (F.order d)) = 1 := by
    rw [hℓ (by omega), Polynomial.coeff_zero_eq_eval_zero, inv_mul_cancel₀ hc]
  have hcoef : ∀ j : Fin (t + 1),
      (Fin.cons s (fun i => s * ((N.getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d)) + k i) :
          Fin (t + 1) → ZMod (F.order d)) j =
        s * ((N.getD (j : ℕ) 0 : ℕ) : ZMod (F.order d)) +
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero, Fin.val_zero, hℓ0, mul_one, add_zero]
    · simp only [Fin.cons_succ, Fin.val_succ]
  have hsum : ∀ x ∈ xs,
      ∑ j : Fin (t + 1),
        ((N.getD (j : ℕ) 0 : ℕ) : ZMod (F.order d)) * (x : ZMod (F.order d)) ^ (j : ℕ) = 0 := by
    intro x hx
    have hdeg : L.natDegree < t + 1 :=
      lt_of_le_of_lt (natDegree_vanishing_le (q := F.order d) xs) (by omega)
    have heval : ∑ j : Fin (t + 1), L.coeff j * (x : ZMod (F.order d)) ^ (j : ℕ) =
        L.eval (x : ZMod (F.order d)) := by
      rw [Polynomial.eval_eq_sum_range' hdeg (x : ZMod (F.order d)),
        ← Fin.sum_univ_eq_sum_range (fun j => L.coeff j * (x : ZMod (F.order d)) ^ j)]
    calc ∑ j : Fin (t + 1),
          ((N.getD (j : ℕ) 0 : ℕ) : ZMod (F.order d)) * (x : ZMod (F.order d)) ^ (j : ℕ)
        = (L.eval 0)⁻¹ * ∑ j : Fin (t + 1), L.coeff j * (x : ZMod (F.order d)) ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hℓ j.isLt, mul_assoc]
      _ = (L.eval 0)⁻¹ * L.eval (x : ZMod (F.order d)) := by rw [heval]
      _ = 0 := by rw [hL, eval_vanishing_of_mem hx, mul_zero]
  have hNlen : N.length = t + 1 := length_normVanishingCoeffsNat (F.order d) t xs
  refine Prod.ext ?_ ?_
  · simp only [realWordView, simWordViewOf]
    rw [List.ofFn_succ, Fin.cons_zero]
    congr 1
    apply List.ext_getElem
    · simp [length_normVanishingCoeffsNat]
    · intro i h₁ h₂
      have hi : i < t := by simpa using h₁
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zip, List.getElem_tail,
        Fin.cons_succ, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val]
      congr 1
      rw [List.getD_eq_getElem (l := N) (d := 0) (n := i + 1) (by omega), smul_smul,
        ← add_smul, mul_comm]
  · simp only [realWordView, simWordViewOf]
    refine List.map_congr_left fun x hx => Prod.ext rfl ?_
    have hK : ((hornerModNat (F.order d) x (0 :: List.ofFn fun i => (k i).val) : ℕ) :
          ZMod (F.order d)) =
        ∑ j : Fin (t + 1),
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) := by
      rw [hornerModNat_cast, Polynomial.eval_ofCoeffList]
      have hmap : (0 :: List.ofFn fun i => (k i).val).map (Nat.cast : ℕ → ZMod (F.order d)) =
          List.ofFn (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) := by
        rw [List.ofFn_succ]
        simp [List.map_ofFn, Function.comp_def]
      rw [hmap, evalCoeffList_ofFn]
    have hreal : ∑ j : Fin (t + 1),
        (Fin.cons s (fun i => s * ((N.getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d)) + k i) :
          Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) =
        ∑ j : Fin (t + 1),
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) := by
      simp_rw [hcoef, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hsum x hx,
        mul_zero, zero_add]
    simp only
    rw [hreal, ← hK, ZMod.val_natCast_of_lt (hornerModNat_lt (F.prime_order d).pos _ _)]

/-- **Exact simulation under ideal uniform residues.** For a coalition of at most `t` nonzero
nodes, the real view distribution for secret `s` is the image of uniform `k` under the
deterministic simulator fed only `s • g`. -/
theorem realWordViewDist_eq_map_simWordViewOf (d : F.Desc) {t : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ t) (hxs : ∀ x ∈ xs, (x : ZMod (F.order d)) ≠ 0)
    (s : ZMod (F.order d)) :
    realWordViewDist F d t xs s =
      (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map fun k =>
        simWordViewOf F d t xs (F.encode d (s • F.generator d))
          (List.ofFn fun i => (k i).val) := by
  let τ : (Fin t → ZMod (F.order d)) ≃ (Fin t → ZMod (F.order d)) :=
    Equiv.addLeft fun i => s *
      (((normVanishingCoeffsNat (F.order d) t xs).getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d))
  calc realWordViewDist F d t xs s
      = ((PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map τ).map
          (realWordView F d t xs s) := by
        rw [realWordViewDist, PMF.uniformOfFintype_map_equiv τ]
    _ = _ := by
        rw [PMF.map_comp]
        congr 1
        funext k
        exact realWordView_shift_eq_simWordViewOf F d hlen hxs s k

/-- **Faithfulness of the word-level view.** For Shamir parameters over `ZMod q` and any listing
`l` of coalition members, the real word-level view is exactly the encoding of the typed Feldman
view: the commitments `commit params g s r` and the Shamir shares of the listed parties. -/
theorem realWordView_eq_commit_share (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) (l : List Party)
    (s : ZMod (F.order d)) (r : Shamir.Randomness params) :
    realWordView F d params.threshold (l.map fun i => (params.point i).val) s r =
      (List.ofFn fun j => F.encode d (commit params (F.generator d) s r j),
        l.map fun i => ((params.point i).val, (Shamir.share params r s i).val)) := by
  refine Prod.ext rfl ?_
  simp only [realWordView, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, ZMod.natCast_zmod_val, sharingPoly_eval_eq_sum_fullCoeffs]
  congr 2
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The coalition nodes `(params.point i).val` of an unauthorized coalition `I` satisfy the
validity hypothesis of the asymptotic reduction. -/
theorem coalition_valid_of_params (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) {I : Finset Party}
    (hI : I.card ≤ params.threshold) :
    (I.toList.map fun i => (params.point i).val).length ≤ params.threshold ∧
      ∀ x ∈ I.toList.map (fun i => (params.point i).val), (x : ZMod (F.order d)) ≠ 0 := by
  refine ⟨by simpa using hI, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  simpa only [ZMod.natCast_zmod_val] using params.point_nonzero i

end ViewSemantics

/-! ### Uniform strict-PPT certificates -/

section Efficiency

variable (F : PrimeOrderGroupFamily)

/-- The normalized vanishing coefficients over computed group parameters are computable in
polynomial time. -/
theorem computableInPolyTime_normVanishingCoeffsNat {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {t : α → ℕ} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d input F.encDesc) (ht : ComputableInPolyTime t input encUnary)
    (hxs : ComputableInPolyTime xs input (encList encNat)) :
    ComputableInPolyTime (fun a => normVanishingCoeffsNat (F.order (d a)) (t a) (xs a))
      input (encList encNat) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) input encNat :=
    F.computableInPolyTime_order.comp hd
  have hℓ := computableInPolyTime_vanishingCoeffsNat (fun a => (F.prime_order (d a)).pos) hq hxs
  have hc : ComputableInPolyTime
      (fun a => (vanishingCoeffsNat (F.order (d a)) (xs a)).headD 0) input encNat :=
    ComputableInPolyTime.listHeadDWithInput hℓ (.const 0)
  have hrep : ComputableInPolyTime (fun a => List.replicate (t a) 0) input (encList encNat) :=
    ComputableInPolyTime.replicate ht (.const 0)
  have happ : ComputableInPolyTime
      (fun a => vanishingCoeffsNat (F.order (d a)) (xs a) ++ List.replicate (t a) 0)
      input (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (hℓ.prod hrep)
  have ht1 : ComputableInPolyTime (fun a => t a + 1) input encUnary :=
    ComputableInPolyTime.unary_add' ht (.const 1)
  have htake := ComputableInPolyTime.listTakeWithInput happ ht1
  unfold normVanishingCoeffsNat
  refine ComputableInPolyTime.mapWith (encP := encPair F.encDesc encNat) (encA := encNat)
    (f := fun p : (F.Desc × ℕ) × ℕ =>
      PrimeOrderGroupFamily.extractNat (F.order p.1.1) p.1.2 p.2 0 0)
    (par := fun a => (d a, (vanishingCoeffsNat (F.order (d a)) (xs a)).headD 0)) ?_
    (hd.prod hc) htake
  have hd' : ComputableInPolyTime (fun p : (F.Desc × ℕ) × ℕ => p.1.1)
      (encPair (encPair F.encDesc encNat) encNat) F.encDesc := by fun_prop
  have hc' : ComputableInPolyTime (fun p : (F.Desc × ℕ) × ℕ => p.1.2)
      (encPair (encPair F.encDesc encNat) encNat) encNat := by fun_prop
  have hz : ComputableInPolyTime (fun p : (F.Desc × ℕ) × ℕ => p.2)
      (encPair (encPair F.encDesc encNat) encNat) encNat := by fun_prop
  exact PrimeOrderGroupFamily.computableInPolyTime_extractNat hd' hc' hz (.const 0) (.const 0)

/-- The deterministic simulator `simWordViewOf` is computable in polynomial time. -/
theorem computableInPolyTime_simWordViewOf {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {t : α → ℕ} {xs : α → List ℕ} {Sw : α → List Bool} {ks : α → List ℕ}
    (hd : ComputableInPolyTime d input F.encDesc) (ht : ComputableInPolyTime t input encUnary)
    (hxs : ComputableInPolyTime xs input (encList encNat))
    (hSw : ComputableInPolyTime Sw input encBits)
    (hks : ComputableInPolyTime ks input (encList encNat)) :
    ComputableInPolyTime (fun a => simWordViewOf F (d a) (t a) (xs a) (Sw a) (ks a))
      input encWordView := by
  have hN := computableInPolyTime_normVanishingCoeffsNat F hd ht hxs
  have hzip : ComputableInPolyTime
      (fun a => (normVanishingCoeffsNat (F.order (d a)) (t a) (xs a)).tail.zip (ks a))
      input (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp
      (((ComputableInPolyTime.listTail encNat).comp hN).prod hks)
  have hg : ComputableInPolyTime (fun a => F.encode (d a) (F.generator (d a))) input encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  let EC := encPair (encPair F.encDesc (encPair encBits encBits)) (encPair encNat encNat)
  have hcom : ComputableInPolyTime
      (fun p : (F.Desc × List Bool × List Bool) × ℕ × ℕ =>
        F.add (p.1.1, F.smul (p.1.1, p.2.1, p.1.2.1), F.smul (p.1.1, p.2.2, p.1.2.2)))
      EC encBits := by
    have h1 : ComputableInPolyTime (fun p : (F.Desc × List Bool × List Bool) × ℕ × ℕ => p.1.1)
        EC F.encDesc := by fun_prop
    have h2 : ComputableInPolyTime (fun p : (F.Desc × List Bool × List Bool) × ℕ × ℕ => p.2.1)
        EC encNat := by fun_prop
    have h3 : ComputableInPolyTime (fun p : (F.Desc × List Bool × List Bool) × ℕ × ℕ => p.1.2.1)
        EC encBits := by fun_prop
    have h4 : ComputableInPolyTime (fun p : (F.Desc × List Bool × List Bool) × ℕ × ℕ => p.2.2)
        EC encNat := by fun_prop
    have h5 : ComputableInPolyTime (fun p : (F.Desc × List Bool × List Bool) × ℕ × ℕ => p.1.2.2)
        EC encBits := by fun_prop
    exact PrimeOrderGroupFamily.computableInPolyTime_add_comp h1
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp h1 h2 h3)
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp h1 h4 h5)
  have hcoms := ComputableInPolyTime.mapWith (encP := encPair F.encDesc (encPair encBits encBits))
    (encA := encPair encNat encNat) hcom (hd.prod (hSw.prod hg)) hzip
  have hcommits : ComputableInPolyTime
      (fun a => Sw a :: ((normVanishingCoeffsNat (F.order (d a)) (t a) (xs a)).tail.zip
        (ks a)).map (fun p => F.add (d a, F.smul (d a, p.1, Sw a),
          F.smul (d a, p.2, F.encode (d a) (F.generator (d a))))))
      input (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp (hSw.prod hcoms)
  let ES := encPair (encPair F.encDesc (encList encNat)) encNat
  have hsh : ComputableInPolyTime
      (fun p : (F.Desc × List ℕ) × ℕ => (p.2, hornerModNat (F.order p.1.1) p.2 (0 :: p.1.2)))
      ES (encPair encNat encNat) := by
    have h1 : ComputableInPolyTime (fun p : (F.Desc × List ℕ) × ℕ => p.1.1) ES F.encDesc := by
      fun_prop
    have h2 : ComputableInPolyTime (fun p : (F.Desc × List ℕ) × ℕ => p.2) ES encNat := by
      fun_prop
    have h3 : ComputableInPolyTime (fun p : (F.Desc × List ℕ) × ℕ => 0 :: p.1.2) ES
        (encList encNat) := by fun_prop
    exact h2.prod (computableInPolyTime_hornerModNat (fun p => (F.prime_order p.1.1).pos)
      (F.computableInPolyTime_order.comp h1) h2 h3)
  have hshares := ComputableInPolyTime.mapWith (encP := encPair F.encDesc (encList encNat))
    (encA := encNat) hsh (hd.prod hks) hxs
  exact hcommits.prod hshares

/-- **Uniform strict-PPT Feldman view simulator.** For polynomial-time threshold and coalition
maps, `simViewWord` is uniformly strict PPT on inputs `(n, d, S)`. -/
theorem isPPTOn_simViewWord {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat)) :
    IsPPTOn (encSimInput F) encWordView
      (fun inp => simViewWord F threshold coalition inp.1 inp.2.1 inp.2.2) := by
  have hd : ComputableInPolyTime (fun inp : ℕ × F.Desc × List Bool => inp.2.1)
      (encSimInput F) F.encDesc := by fun_prop
  have hn : ComputableInPolyTime (fun inp : ℕ × F.Desc × List Bool => inp.1)
      (encSimInput F) encUnary := by fun_prop
  have hq : ComputableInPolyTime (fun inp : ℕ × F.Desc × List Bool => F.order inp.2.1)
      (encSimInput F) encNat := F.computableInPolyTime_order.comp hd
  have ht := hthreshold.comp hd
  have hsize : ComputableInPolyTime (fun inp : ℕ × F.Desc × List Bool => (F.order inp.2.1).size)
      (encSimInput F) encUnary := ComputableInPolyTime.binary_size.comp hq
  have hwidth : ComputableInPolyTime
      (fun inp : ℕ × F.Desc × List Bool => inp.1 + threshold inp.2.1 + (F.order inp.2.1).size)
      (encSimInput F) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hn ht) hsize
  have hsample := (isPPTOn_sampleModNat hwidth hq).replicate ht
  unfold simViewWord
  refine hsample.map_with ?_
  let E := encPair (encSimInput F) (encList encNat)
  have hd' : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.1.2.1)
      E F.encDesc := by fun_prop
  have hSw : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.1.2.2)
      E encBits := by fun_prop
  have hks : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.2)
      E (encList encNat) := by fun_prop
  exact computableInPolyTime_simWordViewOf F hd' (hthreshold.comp hd') (hcoalition.comp hd')
    hSw hks

/-- The discrete-logarithm adversary `recoveryToDLWord` is uniformly strict PPT whenever the
secret-recovery adversary is. -/
theorem isPPTOn_recoveryToDLWord {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    {A : ℕ → F.Desc × WordView → ProbComp (List Bool)}
    (hA : IsPPTOn (encAdvInput F) encBits (fun inp => A inp.1 inp.2)) :
    IsPPTOn (encSimInput F) encBits
      (fun inp => recoveryToDLWord F threshold coalition A inp.1 inp.2) := by
  unfold recoveryToDLWord
  refine (isPPTOn_simViewWord F hthreshold hcoalition).bind_with ?_
  refine hA.preprocess
    (prepare := fun pair : (ℕ × F.Desc × List Bool) × WordView =>
      (pair.1.1, pair.1.2.1, pair.2)) ?_
  fun_prop

end Efficiency

/-! ### Statistical closeness of the simulator and the asymptotic DL reduction -/

section Reduction

open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

private theorem eval_sampleModNat_residue (width q : ℕ) :
    ProbComp.eval (ProbComp.sampleModNat width q) =
      (ProbComp.eval ((Nat.cast : ℕ → ZMod q) <$> ProbComp.sampleModNat width q)).map
        ZMod.val := by
  rw [ProbComp.eval_map, ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp]
  congr 1 with i : 1
  simp only [Function.comp_apply, ZMod.val_natCast, Nat.mod_mod]

/-- The law of `simViewWord`: the deterministic simulator applied to independent residues
drawn by `sampleModNat`. -/
theorem eval_simViewWord (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ) (n : ℕ)
    (d : F.Desc) (Sw : List Bool) :
    ProbComp.eval (simViewWord F threshold coalition n d Sw) =
      (Probability.PMF.pi fun _ : Fin (threshold d) =>
          (ProbComp.eval (ProbComp.sampleModNat (n + threshold d + (F.order d).size)
            (F.order d))).map (Nat.cast : ℕ → ZMod (F.order d))).map fun k =>
        simWordViewOf F d (threshold d) (coalition d) Sw (List.ofFn fun i => (k i).val) := by
  rw [simViewWord, ProbComp.eval_map,
    ProbComp.eval_replicateFin_map (eval_sampleModNat_residue _ _), ProbComp.eval_replicateFin,
    PMF.map_comp]
  simp only [ProbComp.eval_map, Function.comp_def]

private theorem natCast_mul_div_two_pow_le (n t q : ℕ) :
    (t : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ (n + t + q.size)) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hq : (q : ℝ≥0∞) ≤ 2 ^ q.size := by exact_mod_cast (Nat.lt_size_self q).le
  have ht : (t : ℝ≥0∞) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hX : (2 : ℝ≥0∞) ^ t * 2 ^ q.size ≠ 0 := by positivity
  have hXt : (2 : ℝ≥0∞) ^ t * 2 ^ q.size ≠ ⊤ := by finiteness
  calc (t : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ (n + t + q.size))
      = (t * q) / 2 ^ (n + t + q.size) := (mul_div_assoc _ _ _).symm
    _ ≤ (2 ^ t * 2 ^ q.size) / 2 ^ (n + t + q.size) := by gcongr
    _ = 1 * (2 ^ t * 2 ^ q.size) / (2 ^ n * (2 ^ t * 2 ^ q.size)) := by
        rw [one_mul, pow_add, pow_add, mul_assoc]
    _ = 1 / 2 ^ n := ENNReal.mul_div_mul_right _ _ hX hXt
    _ = (2 : ℝ≥0∞)⁻¹ ^ n := by rw [one_div, ENNReal.inv_pow]

/-- **Statistical simulation of Feldman views** (Feldman 1987): for a coalition of at most `t`
nonzero nodes and every secret `s`, the computable simulator fed only `(n, d, s • g)` outputs a
view within total-variation distance `2⁻ⁿ` of the real Feldman view. -/
theorem closeTo_realWordViewDist_simViewWord (threshold : F.Desc → ℕ)
    (coalition : F.Desc → List ℕ) (n : ℕ) (d : F.Desc)
    (hlen : (coalition d).length ≤ threshold d)
    (hxs : ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0) (s : ZMod (F.order d)) :
    CloseTo (realWordViewDist F d (threshold d) (coalition d) s)
      (ProbComp.eval (simViewWord F threshold coalition n d (F.encode d (s • F.generator d))))
      ((2 : ℝ≥0∞)⁻¹ ^ n) := by
  rw [realWordViewDist_eq_map_simWordViewOf F d hlen hxs s, eval_simViewWord]
  refine CloseTo.map (CloseTo.mono ?_ (natCast_mul_div_two_pow_le n (threshold d) (F.order d))) _
  have h := (closeTo_uniform_sampleModNat (n + threshold d + (F.order d).size)
    (F.order d)).iid (threshold d)
  simpa only [Probability.PMF.iid_eq_pi, Probability.PMF.pi_uniformOfFintype] using h

/-- **Concrete family-level secret-recovery reduction** (Feldman 1987): at every security
parameter `n`, the probability that `A` recovers the secret from the real view is at most the
discrete-logarithm success probability of `recoveryToDLWord` plus `2⁻ⁿ`. -/
theorem succProbability_secretRecoveryGame_le (setup : ℕ → PMF F.Desc)
    (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (A : ℕ → F.Desc × WordView → ProbComp (List Bool)) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0) :
    Game.succProbability (secretRecoveryGame F setup threshold coalition A n) ≤
      Game.succProbability (F.discreteLogGame setup (recoveryToDLWord F threshold coalition A) n) +
        (2 : ℝ≥0)⁻¹ ^ n := by
  have hclose : CloseTo (secretRecoveryGame F setup threshold coalition A n)
      (F.discreteLogGame setup (recoveryToDLWord F threshold coalition A) n)
      ((2 : ℝ≥0∞)⁻¹ ^ n) := by
    unfold secretRecoveryGame PrimeOrderGroupFamily.discreteLogGame recoveryToDLWord
    refine CloseTo.bind_right _ fun d hd => ?_
    refine CloseTo.bind_right _ fun s _ => ?_
    have key := (closeTo_realWordViewDist_simViewWord F threshold coalition n d (hvalid d hd).1
      (hvalid d hd).2 s).bind_left fun view =>
        (ProbComp.eval (A n (d, view))).bind fun out =>
          PMF.pure (decide ((ofBits out : ZMod (F.order d)) = s))
    simp only [ProbComp.eval_bind]
    convert key using 1
    exact PMF.bind_bind _ _ _
  have h := hclose {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal]
  simpa [ENNReal.inv_pow] using h

/-- **Asymptotic computational secrecy of Feldman VSS under `PrimeOrderGroupFamily.DiscreteLog`**
(Feldman 1987): for polynomial-time threshold and coalition maps whose coalitions have at most
`threshold d` nonzero nodes, every uniform strict-PPT adversary recovers the dealer's secret from
the real Feldman view with negligible probability. -/
theorem negligible_secretRecoveryGame_of_discreteLog (setup : ℕ → PMF F.Desc)
    (hDL : F.DiscreteLog setup) {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0)
    {A : ℕ → F.Desc × WordView → ProbComp (List Bool)}
    (hA : IsPPTOn (encAdvInput F) encBits (fun inp => A inp.1 inp.2)) :
    Negligible fun n => Game.succProbability (secretRecoveryGame F setup threshold coalition A n) :=
  by
  have hpow : Negligible fun n : ℕ => (2 : ℝ≥0)⁻¹ ^ n := by
    simpa only [inv_pow] using negligible_inv_two_pow
  exact negligible_of_le
    ((hDL _ (isPPTOn_recoveryToDLWord F hthreshold hcoalition hA)).add hpow)
    fun n => succProbability_secretRecoveryGame_le F setup threshold coalition A n (hvalid n)

end Reduction

/-! ### Unconditional non-vacuity witness -/

open scoped ENNReal NNReal in
/-- Concrete instantiation on `Cslib.Crypto.schnorrGroups` with `p = 23`, `q = 11`, `g = 2`,
threshold `2`, coalition nodes `[1, 2]` (distinct and nonzero modulo `11`), and the constant setup
law, jointly witnessing polynomial-time parameters, coalition validity, the strict-PPT simulator,
`2⁻ⁿ`-closeness at secret `7`, and the concrete game bound for a strict-PPT adversary. -/
example :
    ∃ d : schnorrGroups.Desc,
      schnorrGroups.order d = 11 ∧
      ComputableInPolyTime (fun _ : schnorrGroups.Desc => 2) schnorrGroups.encDesc encUnary ∧
      ComputableInPolyTime (fun _ : schnorrGroups.Desc => ([1, 2] : List ℕ))
        schnorrGroups.encDesc (encList encNat) ∧
      (∀ d' ∈ (PMF.pure d : PMF schnorrGroups.Desc).support,
        ([1, 2] : List ℕ).length ≤ 2 ∧
          ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0) ∧
      ((1 : ZMod (schnorrGroups.order d)) ≠ 2) ∧
      IsPPTOn (encSimInput schnorrGroups) encWordView (fun inp =>
        simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) inp.1 inp.2.1 inp.2.2) ∧
      (∀ n, CloseTo (realWordViewDist schnorrGroups d 2 [1, 2] 7)
        (ProbComp.eval (simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) n d
          (schnorrGroups.encode d ((7 : ZMod (schnorrGroups.order d)) •
            schnorrGroups.generator d))))
        ((2 : ℝ≥0∞)⁻¹ ^ n)) ∧
      IsPPTOn (encAdvInput schnorrGroups) encBits
        (fun _ => (pure [] : ProbComp (List Bool))) ∧
      (∀ n, Game.succProbability (secretRecoveryGame schnorrGroups (fun _ => PMF.pure d)
          (fun _ => 2) (fun _ => [1, 2]) (fun _ _ => pure []) n) ≤
        Game.succProbability (schnorrGroups.discreteLogGame (fun _ => PMF.pure d)
          (recoveryToDLWord schnorrGroups (fun _ => 2) (fun _ => [1, 2])
            (fun _ _ => pure [])) n) + (2 : ℝ≥0)⁻¹ ^ n) := by
  let d : schnorrGroups.Desc :=
    ⟨(23, 11, 2),
      { prime_modulus := by decide
        prime_order := by decide
        one_lt_generator := by decide
        generator_lt := by decide
        generator_pow := by decide }⟩
  have hvalid : ∀ d' ∈ (PMF.pure d : PMF schnorrGroups.Desc).support,
      ([1, 2] : List ℕ).length ≤ 2 ∧
        ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0 := by
    intro d' hd'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd'
    subst hd'
    refine ⟨by decide, fun x hx => ?_⟩
    change (x : ZMod 11) ≠ 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  refine ⟨d, ?_, ?_, ?_, hvalid, ?_, ?_, fun n => ?_, ?_, fun n => ?_⟩
  · rfl
  · exact .const 2
  · exact .const _
  · change (1 : ZMod 11) ≠ 2
    decide
  · exact isPPTOn_simViewWord schnorrGroups (threshold := fun _ => 2)
      (coalition := fun _ => [1, 2]) (.const 2) (.const _)
  · exact closeTo_realWordViewDist_simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) n d
      (by decide) (hvalid d (by simp)).2 7
  · exact (ComputableInPolyTime.const []).isPPTOn
  · exact succProbability_secretRecoveryGame_le schnorrGroups (fun _ => PMF.pure d) (fun _ => 2)
      (fun _ => [1, 2]) (fun _ _ => pure []) n hvalid

end PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman
