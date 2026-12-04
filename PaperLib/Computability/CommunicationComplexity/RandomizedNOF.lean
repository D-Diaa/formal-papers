/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.NondeterministicNOF
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Public-Coin Randomized NOF Communication Complexity and Separation

This module develops public-coin randomized $k$-player Number-on-the-Forehead (NOF) protocols on
top of `PaperLib.Computability.CommunicationComplexity.NondeterministicNOF`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Public-coin randomized NOF protocols**:
   `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol` models a $c$-bit $k$-player NOF
   protocol using $m$ shared public random coins `r : Fin m → Bool`, together with per-input error
   probabilities (`PublicCoinNOFProtocol.errorProb`), bounded-error
   computation (`PublicCoinNOFProtocol.ComputesWithError`, `PublicCoinNOFProtocol.Computes` at
   $\varepsilon = 1/3$), randomized NOF complexity (`HasRandomizedNOFComplexityWith`,
   `HasRandomizedNOFComplexity`, `randomizedNOFComplexityWith`, `randomizedNOFComplexity`), error
   monotonicity, and deterministic simulation (`randomizedNOFComplexity_le_nofComplexity`).
2. **$\mathbb{F}_2$ inner-product hashing, multiparty equality, and separation**: using balanced
   $\mathbb{F}_2$ inner-product hashing (`card_boolInnerProd_eq_filter_mul_two`,
   `card_forall_boolInnerProd_eq_filter`), we construct constant-bit public-coin NOF protocols for
   $k$-party simultaneous equality (`hasRandomizedNOFComplexityWith_all_eq`,
   `hasRandomizedNOFComplexity_all_eq`), three-party triangle equality in $9$ bits
   (`hasRandomizedNOFComplexity_triple_eq`, `randomizedNOFComplexity_triple_eq_le`), and
   two-party equality in $4$ bits (`hasRandomizedNOFComplexity_two_player_eq`,
   `randomizedNOFComplexity_two_player_eq_le`), separating public-coin randomized from
   nondeterministic NOF complexity (`exists_randomized_lt_nondetNOFComplexity`).

## Main definitions

- `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol`,
  `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol.run`,
  `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol.errorFinset`,
  `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol.errorProb`,
  `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol.ComputesWithError`,
  `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol.Computes`:
  public-coin randomized $k$-player NOF protocols, error sets, and error bounds.
- `PaperLib.CommunicationComplexity.HasRandomizedNOFComplexityWith`,
  `PaperLib.CommunicationComplexity.HasRandomizedNOFComplexity`,
  `PaperLib.CommunicationComplexity.randomizedNOFComplexityWith`,
  `PaperLib.CommunicationComplexity.randomizedNOFComplexity`:
  bounded-error public-coin randomized NOF communication complexity.
- `PaperLib.CommunicationComplexity.NOFProtocol.toPublicCoinNOFProtocol`:
  canonical embedding of a deterministic NOF protocol as a $0$-coin public-coin protocol.

## Main results

- `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol.errorProb_nonneg`,
  `PaperLib.CommunicationComplexity.PublicCoinNOFProtocol.errorProb_le_one`,
  `PaperLib.CommunicationComplexity.HasRandomizedNOFComplexityWith.mono_error`,
  `PaperLib.CommunicationComplexity.randomizedNOFComplexityWith_anti`,
  `PaperLib.CommunicationComplexity.NOFProtocol.computesWithError_toPublicCoinNOFProtocol`,
  `PaperLib.CommunicationComplexity.randomizedNOFComplexity_le_nofComplexity`:
  basic probability bounds, error monotonicity, and deterministic-to-randomized simulation.
- `PaperLib.CommunicationComplexity.card_boolInnerProd_eq_filter_mul_two`,
  `PaperLib.CommunicationComplexity.card_forall_boolInnerProd_eq_filter`:
  balanced $\mathbb{F}_2$ inner-product collision counts for single and $t$-fold hashes.
- `PaperLib.CommunicationComplexity.hasRandomizedNOFComplexityWith_all_eq`,
  `PaperLib.CommunicationComplexity.hasRandomizedNOFComplexity_all_eq`,
  `PaperLib.CommunicationComplexity.hasRandomizedNOFComplexity_triple_eq`,
  `PaperLib.CommunicationComplexity.randomizedNOFComplexity_triple_eq_le`,
  `PaperLib.CommunicationComplexity.hasRandomizedNOFComplexity_two_player_eq`,
  `PaperLib.CommunicationComplexity.randomizedNOFComplexity_two_player_eq_le`,
  `PaperLib.CommunicationComplexity.exists_randomized_lt_nondetNOFComplexity`:
  constant-bit $\mathbb{F}_2$ hashing protocols for multiparty equality and separation from
  nondeterministic NOF complexity.

## References

- L. Babai, N. Nisan, and M. Szegedy, *Multiparty protocols, pseudorandom generators for
  Logspace, and time-space trade-offs*, J. Comput. System Sci. **45** (1992), no. 2, 204–232,
  `doi:10.1016/0022-0000(92)90047-M`, `Zbl 0769.68040`.
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  `ISBN 0-521-56067-5`, `Zbl 0869.68048`.
- A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020, `ISBN 978-1-108-49798-5`, `Zbl 1436.68005`.

## Tags

communication complexity, number-on-the-forehead, public-coin randomized protocol,
inner-product hashing, equality
-/

public section

open CommunicationComplexity

namespace PaperLib.CommunicationComplexity

/-- A $c$-bit public-coin randomized $k$-player NOF protocol using `m` shared random coins
`r : Fin m → Bool`. For each coin realization `r`, `protocol r` is a deterministic $c$-bit
NOF protocol. -/
@[ext] structure PublicCoinNOFProtocol {k : ℕ} (X : Fin k → Type*) (Z : Type*) (m c : ℕ)
    where
  /-- Deterministic $c$-bit NOF protocol executed on public coin realization `r`. -/
  protocol : (Fin m → Bool) → NOFProtocol X Z c

/-! ### Public-Coin Randomized NOF Protocols and Complexity -/

section PublicCoinNOF

variable {k m c : ℕ} {X : Fin k → Type*} {Z : Type*}

/-- Output produced by `P` on coin realization `r` and input profile `x`. -/
@[expose] def PublicCoinNOFProtocol.run (P : PublicCoinNOFProtocol X Z m c) (r : Fin m → Bool)
    (x : ∀ j : Fin k, X j) : Z :=
  (P.protocol r).run x

/-- Finset of public coin realizations `r : Fin m → Bool` on which `P` errs relative to `f` at
input profile `x`. -/
def PublicCoinNOFProtocol.errorFinset [DecidableEq Z]
    (P : PublicCoinNOFProtocol X Z m c) (f : (∀ j : Fin k, X j) → Z) (x : ∀ j : Fin k, X j) :
    Finset (Fin m → Bool) :=
  Finset.univ.filter fun r ↦ P.run r x ≠ f x

/-- Membership characterization for `PublicCoinNOFProtocol.errorFinset`. -/
@[simp, grind =] lemma PublicCoinNOFProtocol.mem_errorFinset [DecidableEq Z]
    (P : PublicCoinNOFProtocol X Z m c) (f : (∀ j : Fin k, X j) → Z)
    (x : ∀ j : Fin k, X j) (r : Fin m → Bool) :
    r ∈ P.errorFinset f x ↔ P.run r x ≠ f x := by
  unfold PublicCoinNOFProtocol.errorFinset; simp

/-- Uniform error probability of `P` relative to `f` at input profile `x` over `Fin m → Bool`. -/
noncomputable def PublicCoinNOFProtocol.errorProb [DecidableEq Z]
    (P : PublicCoinNOFProtocol X Z m c) (f : (∀ j : Fin k, X j) → Z)
    (x : ∀ j : Fin k, X j) : ℝ :=
  ((P.errorFinset f x).card : ℝ) / ((2 : ℝ) ^ m)

/-- Formula expressing `PublicCoinNOFProtocol.errorProb` as error count divided by `2 ^ m`. -/
@[grind =] lemma PublicCoinNOFProtocol.errorProb_eq_card_div [DecidableEq Z]
    (P : PublicCoinNOFProtocol X Z m c) (f : (∀ j : Fin k, X j) → Z)
    (x : ∀ j : Fin k, X j) :
    P.errorProb f x = ((P.errorFinset f x).card : ℝ) / ((2 : ℝ) ^ m) := by
  unfold PublicCoinNOFProtocol.errorProb; rfl

/-- The error probability `P.errorProb f x` is always nonnegative. -/
lemma PublicCoinNOFProtocol.errorProb_nonneg [DecidableEq Z] (P : PublicCoinNOFProtocol X Z m c)
    (f : (∀ j : Fin k, X j) → Z) (x : ∀ j : Fin k, X j) : 0 ≤ P.errorProb f x := by
  rw [PublicCoinNOFProtocol.errorProb_eq_card_div]; positivity

/-- The error probability `P.errorProb f x` is always at most `1`. -/
lemma PublicCoinNOFProtocol.errorProb_le_one [DecidableEq Z] (P : PublicCoinNOFProtocol X Z m c)
    (f : (∀ j : Fin k, X j) → Z) (x : ∀ j : Fin k, X j) : P.errorProb f x ≤ 1 := by
  rw [PublicCoinNOFProtocol.errorProb_eq_card_div]
  have hcard : (P.errorFinset f x).card ≤ 2 ^ m := by
    calc (P.errorFinset f x).card
        ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ m := by simp
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)

/-- `P` computes `f` with public-coin error at most `ε` if `P.errorProb f x ≤ ε` for every input
profile `x`. -/
def PublicCoinNOFProtocol.ComputesWithError [DecidableEq Z]
    (P : PublicCoinNOFProtocol X Z m c) (f : (∀ j : Fin k, X j) → Z) (ε : ℝ) : Prop :=
  ∀ x, P.errorProb f x ≤ ε

/-- Characterization of `PublicCoinNOFProtocol.ComputesWithError` by pointwise error bounds. -/
@[grind =] lemma PublicCoinNOFProtocol.computesWithError_iff [DecidableEq Z]
    {P : PublicCoinNOFProtocol X Z m c} {f : (∀ j : Fin k, X j) → Z} {ε : ℝ} :
    P.ComputesWithError f ε ↔ ∀ x, P.errorProb f x ≤ ε := by
  unfold PublicCoinNOFProtocol.ComputesWithError; rfl

/-- Cardinality characterization of `PublicCoinNOFProtocol.ComputesWithError`. -/
lemma PublicCoinNOFProtocol.computesWithError_iff_card [DecidableEq Z]
    {P : PublicCoinNOFProtocol X Z m c} {f : (∀ j : Fin k, X j) → Z} {ε : ℝ} :
    P.ComputesWithError f ε ↔ ∀ x, ((P.errorFinset f x).card : ℝ) ≤ ε * (2 : ℝ) ^ m := by
  rw [PublicCoinNOFProtocol.computesWithError_iff]
  refine forall_congr' fun x ↦ ?_
  rw [PublicCoinNOFProtocol.errorProb_eq_card_div, div_le_iff₀ (by positivity)]

/-- `P` computes `f` (with standard two-sided error `1 / 3`) if `P.ComputesWithError f (1 / 3)`. -/
def PublicCoinNOFProtocol.Computes [DecidableEq Z] (P : PublicCoinNOFProtocol X Z m c)
    (f : (∀ j : Fin k, X j) → Z) : Prop :=
  P.ComputesWithError f (1 / 3)

/-- Characterization of `PublicCoinNOFProtocol.Computes` as error at most `1 / 3`. -/
@[simp, grind =] lemma PublicCoinNOFProtocol.computes_iff [DecidableEq Z]
    {P : PublicCoinNOFProtocol X Z m c} {f : (∀ j : Fin k, X j) → Z} :
    P.Computes f ↔ P.ComputesWithError f (1 / 3) := by
  unfold PublicCoinNOFProtocol.Computes; rfl

/-- Predicate asserting that `f` admits a $c$-bit public-coin randomized $k$-player NOF protocol
with error at most `ε`. -/
def HasRandomizedNOFComplexityWith [DecidableEq Z] (f : (∀ j : Fin k, X j) → Z)
    (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (m : ℕ) (P : PublicCoinNOFProtocol X Z m c), P.ComputesWithError f ε

/-- Characterization of `HasRandomizedNOFComplexityWith`. -/
@[grind =] lemma hasRandomizedNOFComplexityWith_iff [DecidableEq Z]
    {f : (∀ j : Fin k, X j) → Z} {ε : ℝ} {c : ℕ} :
    HasRandomizedNOFComplexityWith f ε c ↔
      ∃ (m : ℕ) (P : PublicCoinNOFProtocol X Z m c), P.ComputesWithError f ε := by
  unfold HasRandomizedNOFComplexityWith; rfl

/-- Predicate asserting that `f` admits a $c$-bit public-coin randomized $k$-player NOF protocol
with error at most `1 / 3`. -/
def HasRandomizedNOFComplexity [DecidableEq Z] (f : (∀ j : Fin k, X j) → Z)
    (c : ℕ) : Prop :=
  HasRandomizedNOFComplexityWith f (1 / 3) c

/-- Characterization of `HasRandomizedNOFComplexity` at error `1 / 3`. -/
@[simp, grind =] lemma hasRandomizedNOFComplexity_iff [DecidableEq Z]
    {f : (∀ j : Fin k, X j) → Z} {c : ℕ} :
    HasRandomizedNOFComplexity f c ↔ HasRandomizedNOFComplexityWith f (1 / 3) c := by
  unfold HasRandomizedNOFComplexity; rfl

/-- Public-coin randomized $k$-player NOF communication complexity
$R^{\mathrm{pub}}_{k,\varepsilon}(f)$ with error bound `ε`. -/
noncomputable def randomizedNOFComplexityWith [DecidableEq Z]
    (f : (∀ j : Fin k, X j) → Z) (ε : ℝ) : ℕ :=
  sInf {c : ℕ | HasRandomizedNOFComplexityWith f ε c}

/-- Definitional unfolding of `randomizedNOFComplexityWith`. -/
lemma randomizedNOFComplexityWith_def [DecidableEq Z]
    (f : (∀ j : Fin k, X j) → Z) (ε : ℝ) :
    randomizedNOFComplexityWith f ε =
      sInf {c : ℕ | HasRandomizedNOFComplexityWith f ε c} := by
  unfold randomizedNOFComplexityWith; rfl

/-- Standard public-coin randomized $k$-player NOF communication complexity
$R^{\mathrm{pub}}_k(f)$ at error `1 / 3`. -/
noncomputable def randomizedNOFComplexity [DecidableEq Z]
    (f : (∀ j : Fin k, X j) → Z) : ℕ :=
  randomizedNOFComplexityWith f (1 / 3)

/-- Definitional unfolding of `randomizedNOFComplexity`. -/
lemma randomizedNOFComplexity_def [DecidableEq Z] (f : (∀ j : Fin k, X j) → Z) :
    randomizedNOFComplexity f = randomizedNOFComplexityWith f (1 / 3) := by
  unfold randomizedNOFComplexity; rfl

/-- Relaxing the error tolerance `ε₁ ≤ ε₂` preserves `HasRandomizedNOFComplexityWith`. -/
lemma HasRandomizedNOFComplexityWith.mono_error [DecidableEq Z] {f : (∀ j : Fin k, X j) → Z}
    {ε₁ ε₂ : ℝ} {c : ℕ} (hf : HasRandomizedNOFComplexityWith f ε₁ c) (hε : ε₁ ≤ ε₂) :
    HasRandomizedNOFComplexityWith f ε₂ c := by
  rcases hf with ⟨m, P, hP⟩
  exact ⟨m, P, fun x ↦ (hP x).trans hε⟩

/-- Relaxing the error tolerance `ε₁ ≤ ε₂` cannot increase `randomizedNOFComplexityWith`
whenever a protocol exists at `ε₁`. -/
lemma randomizedNOFComplexityWith_anti [DecidableEq Z] {f : (∀ j : Fin k, X j) → Z}
    {ε₁ ε₂ : ℝ} {c₀ : ℕ} (hEx : HasRandomizedNOFComplexityWith f ε₁ c₀) (hε : ε₁ ≤ ε₂) :
    randomizedNOFComplexityWith f ε₂ ≤ randomizedNOFComplexityWith f ε₁ := by
  unfold randomizedNOFComplexityWith
  exact le_csInf ⟨c₀, hEx⟩ fun c hc ↦ Nat.sInf_le (hc.mono_error hε)

/-- Any $c$-bit public-coin protocol computing `f` with error `≤ ε` gives
`randomizedNOFComplexityWith f ε ≤ c`. -/
lemma randomizedNOFComplexityWith_le_of_computesWithError [DecidableEq Z]
    {P : PublicCoinNOFProtocol X Z m c} {f : (∀ j : Fin k, X j) → Z} {ε : ℝ}
    (hP : P.ComputesWithError f ε) : randomizedNOFComplexityWith f ε ≤ c := by
  unfold randomizedNOFComplexityWith
  exact Nat.sInf_le ⟨m, P, hP⟩

/-- Any $c$-bit public-coin protocol computing `f` at error `1 / 3` gives
`randomizedNOFComplexity f ≤ c`. -/
lemma randomizedNOFComplexity_le_of_computes [DecidableEq Z]
    {P : PublicCoinNOFProtocol X Z m c} {f : (∀ j : Fin k, X j) → Z} (hP : P.Computes f) :
    randomizedNOFComplexity f ≤ c := by
  unfold randomizedNOFComplexity
  exact randomizedNOFComplexityWith_le_of_computesWithError
    (PublicCoinNOFProtocol.computes_iff.mp hP)

/-- If `f` admits some `ε`-error public-coin protocol and no protocol of cost `< b` computes `f`
within error `ε`, then `b ≤ randomizedNOFComplexityWith f ε`. -/
lemma le_randomizedNOFComplexityWith_of_forall_not_computesWithError [DecidableEq Z]
    {f : (∀ j : Fin k, X j) → Z} {ε : ℝ} {b c₀ : ℕ}
    (hEx : HasRandomizedNOFComplexityWith f ε c₀)
    (hLow : ∀ c < b, ¬ HasRandomizedNOFComplexityWith f ε c) :
    b ≤ randomizedNOFComplexityWith f ε := by
  unfold randomizedNOFComplexityWith
  refine le_csInf ⟨c₀, hEx⟩ fun c hc ↦ ?_
  by_contra hlt
  exact hLow c (Nat.lt_of_not_ge hlt) hc

/-- Embedding a deterministic $c$-bit NOF protocol `P` as a $0$-coin public-coin NOF protocol. -/
@[expose] def NOFProtocol.toPublicCoinNOFProtocol (P : NOFProtocol X Z c) :
    PublicCoinNOFProtocol X Z 0 c where
  protocol _ := P

/-- Underlying deterministic protocol of `NOFProtocol.toPublicCoinNOFProtocol`. -/
@[simp, grind =] lemma NOFProtocol.toPublicCoinNOFProtocol_protocol (P : NOFProtocol X Z c)
    (r : Fin 0 → Bool) : (NOFProtocol.toPublicCoinNOFProtocol P).protocol r = P := rfl

/-- Evaluation of `NOFProtocol.toPublicCoinNOFProtocol` coincides with `P.run`. -/
@[simp, grind =] lemma NOFProtocol.toPublicCoinNOFProtocol_run (P : NOFProtocol X Z c)
    (r : Fin 0 → Bool) (x : ∀ j : Fin k, X j) :
    (NOFProtocol.toPublicCoinNOFProtocol P).run r x = P.run x := rfl

/-- `NOFProtocol.toPublicCoinNOFProtocol P` computes `f` with error `≤ ε` for every `0 ≤ ε`
whenever `P` computes `f`. -/
theorem NOFProtocol.computesWithError_toPublicCoinNOFProtocol [DecidableEq Z]
    {P : NOFProtocol X Z c} {f : (∀ j : Fin k, X j) → Z} (hP : P.Computes f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (NOFProtocol.toPublicCoinNOFProtocol P).ComputesWithError f ε := by
  intro x
  have hemp : (NOFProtocol.toPublicCoinNOFProtocol P).errorFinset f x = ∅ := by
    ext r
    simp only [PublicCoinNOFProtocol.mem_errorFinset, NOFProtocol.toPublicCoinNOFProtocol_run,
      hP x, ne_eq, not_true_eq_false, Finset.notMem_empty]
  rw [PublicCoinNOFProtocol.errorProb_eq_card_div, hemp]
  simpa using hε

/-- Any $c$-bit deterministic NOF protocol yields a $c$-bit public-coin randomized NOF protocol
with error `≤ ε` for any `0 ≤ ε`. -/
theorem hasRandomizedNOFComplexityWith_of_hasNOFComplexity [DecidableEq Z]
    {f : (∀ j : Fin k, X j) → Z} {c : ℕ} (hf : HasNOFComplexity f c) {ε : ℝ} (hε : 0 ≤ ε) :
    HasRandomizedNOFComplexityWith f ε c := by
  rcases hf with ⟨P, hP⟩
  exact ⟨0, NOFProtocol.toPublicCoinNOFProtocol P,
    NOFProtocol.computesWithError_toPublicCoinNOFProtocol hP hε⟩

/-- Any $c$-bit deterministic NOF protocol yields a $c$-bit public-coin randomized NOF protocol
at error `1 / 3`. -/
theorem hasRandomizedNOFComplexity_of_hasNOFComplexity [DecidableEq Z]
    {f : (∀ j : Fin k, X j) → Z} {c : ℕ} (hf : HasNOFComplexity f c) :
    HasRandomizedNOFComplexity f c :=
  hasRandomizedNOFComplexity_iff.mpr
    (hasRandomizedNOFComplexityWith_of_hasNOFComplexity hf (by norm_num))

/-- Public-coin randomized NOF complexity is bounded above by deterministic NOF complexity
whenever `f` admits at least one deterministic NOF protocol. -/
theorem randomizedNOFComplexity_le_nofComplexity [DecidableEq Z]
    {f : (∀ j : Fin k, X j) → Z} {c₀ : ℕ} (hf : HasNOFComplexity f c₀) :
    randomizedNOFComplexity f ≤ nofComplexity f := by
  refine le_csInf ⟨c₀, hf⟩ fun c hc ↦ ?_
  rcases hasRandomizedNOFComplexity_of_hasNOFComplexity hc with ⟨m, P, hP⟩
  exact randomizedNOFComplexity_le_of_computes hP

end PublicCoinNOF

/-! ### Inner-Product Hashing, Randomized Multiparty Equality, and Separation -/

section EqualityAndSeparation

private lemma zmod2_inner_flip {s : ℕ} (r w : Fin s → Bool) (i₀ : Fin s) :
    (∑ i : Fin s, if Function.update r i₀ (!r i₀) i && w i then (1 : ZMod 2) else 0) =
      (∑ i : Fin s, if r i && w i then (1 : ZMod 2) else 0) +
        (if w i₀ then (1 : ZMod 2) else 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest :
      (∑ i ∈ Finset.univ.erase i₀,
          if Function.update r i₀ (!r i₀) i && w i then (1 : ZMod 2) else 0) =
        ∑ i ∈ Finset.univ.erase i₀, if r i && w i then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  have hbit : ∀ b c : Bool,
      (if (!b && c) = true then (1 : ZMod 2) else 0) =
        (if (b && c) = true then (1 : ZMod 2) else 0) +
          (if c = true then (1 : ZMod 2) else 0) := by decide
  rw [hbit (r i₀) (w i₀)]
  ring

private lemma bool_eq_iff_ite_zmod2 (a b : Bool) :
    (a = b) ↔
      ((if a = true then (1 : ZMod 2) else 0) = if b = true then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

private lemma boolInnerProd_flip_iff {s : ℕ} {u v : Fin s → Bool} {i₀ : Fin s}
    (huv : u i₀ ≠ v i₀) (r : Fin s → Bool) :
    boolInnerProd s (Function.update r i₀ (!r i₀)) u =
        boolInnerProd s (Function.update r i₀ (!r i₀)) v ↔
      boolInnerProd s r u ≠ boolInnerProd s r v := by
  have h1 := bool_eq_iff_ite_zmod2 (boolInnerProd s (Function.update r i₀ (!r i₀)) u)
    (boolInnerProd s (Function.update r i₀ (!r i₀)) v)
  have h2 := bool_eq_iff_ite_zmod2 (boolInnerProd s r u) (boolInnerProd s r v)
  rw [h1, ne_eq, h2, boolInnerProd_toZMod2, boolInnerProd_toZMod2, boolInnerProd_toZMod2,
    boolInnerProd_toZMod2, zmod2_inner_flip r u i₀, zmod2_inner_flip r v i₀]
  have hstep : ∀ (su sv : ZMod 2) (ui vi : Bool), ui ≠ vi →
      ((su + (if ui = true then 1 else 0) = sv + (if vi = true then 1 else 0)) ↔ ¬ su = sv) := by
    decide
  exact hstep _ _ (u i₀) (v i₀) huv

/-- **Balanced Collision Lemma for $\mathbb{F}_2$ Inner-Product Hashing**: for any two distinct
Boolean vectors `u ≠ v` in `Fin s → Bool`, the inner products `⟨r, u⟩` and `⟨r, v⟩` collide on
exactly half (`2 ^ (s - 1)`) of all `2 ^ s` hash vectors `r : Fin s → Bool`. -/
theorem card_boolInnerProd_eq_filter_mul_two {s : ℕ} {u v : Fin s → Bool} (huv : u ≠ v) :
    (Finset.univ.filter fun r : Fin s → Bool ↦ boolInnerProd s r u = boolInnerProd s r v).card *
      2 = 2 ^ s := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv
  let flip : (Fin s → Bool) → (Fin s → Bool) := fun r ↦ Function.update r i₀ (!r i₀)
  have hflip_inv : Function.Involutive flip := fun r ↦ by
    ext i; by_cases hi : i = i₀ <;> simp [flip, hi]
  let S := Finset.univ.filter fun r : Fin s → Bool ↦ boolInnerProd s r u = boolInnerProd s r v
  let T := Finset.univ.filter fun r : Fin s → Bool ↦ boolInnerProd s r u ≠ boolInnerProd s r v
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun r _ ↦ flip r) ?_ (fun _ _ _ _ h ↦ hflip_inv.injective h) ?_
    · intro r hr
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (boolInnerProd_flip_iff hi₀ (flip r)).mp (by simpa [flip, hflip_inv r] using hr)
    · intro r hr
      refine ⟨flip r, ?_, hflip_inv r⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (boolInnerProd_flip_iff hi₀ r).mpr hr
  have hsum : S.card + T.card = 2 ^ s := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s → Bool)))
      (p := fun r ↦ boolInnerProd s r u = boolInnerProd s r v)
    simpa [S, T] using hpart
  change S.card * 2 = 2 ^ s
  omega

/-- **$t$-Fold Independent Inner-Product Collision Count**: for any `u ≠ v` in `Fin s → Bool`,
`t` independent random hash vectors `R : Fin t → Fin s → Bool` collide on all `t` coordinates on
a `2 ^ (-t)` fraction of all `2 ^ (t * s)` hash tuples. -/
theorem card_forall_boolInnerProd_eq_filter {t s : ℕ} {u v : Fin s → Bool} (huv : u ≠ v) :
    (Finset.univ.filter fun R : Fin t → Fin s → Bool ↦
      ∀ l : Fin t, boolInnerProd s (R l) u = boolInnerProd s (R l) v).card * 2 ^ t =
        2 ^ (t * s) := by
  let P : (Fin s → Bool) → Prop := fun r ↦ boolInnerProd s r u = boolInnerProd s r v
  have hsub_eq :
      (Finset.univ.filter fun R : Fin t → Fin s → Bool ↦ ∀ l : Fin t, P (R l)).card =
        Fintype.card {R : Fin t → Fin s → Bool // ∀ l : Fin t, P (R l)} := by
    rw [Fintype.card_subtype]
  have hsingle_eq :
      (Finset.univ.filter fun r : Fin s → Bool ↦ P r).card =
        Fintype.card {r : Fin s → Bool // P r} := by
    rw [Fintype.card_subtype]
  have hequiv :
      {R : Fin t → Fin s → Bool // ∀ l : Fin t, P (R l)} ≃
        (Fin t → {r : Fin s → Bool // P r}) :=
    Equiv.subtypePiEquivPi
  rw [hsub_eq, Fintype.card_congr hequiv, Fintype.card_fun, Fintype.card_fin, ← hsingle_eq,
    ← mul_pow, card_boolInnerProd_eq_filter_mul_two huv, ← pow_mul, mul_comm s t]

private lemma transcript_apply_eq_stepBit {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) (round : Fin c) :
    P.transcript x round =
      P.stepBit x round (P.partialTranscript x round.1 (Nat.le_of_lt round.2)) := by
  rw [NOFProtocol.transcript_eq]
  have hstep : ∀ (r : ℕ) (hr : round.1 + 1 ≤ r) (hrc : r ≤ c),
      P.partialTranscript x r hrc ⟨round.1, lt_of_lt_of_le (Nat.lt_succ_self round.1) hr⟩ =
        P.stepBit x round (P.partialTranscript x round.1 (Nat.le_of_lt round.2)) := by
    intro r
    induction r with
    | zero => intro hr; omega
    | succ r ihr =>
      intro hr hrc
      by_cases hrr : round.1 = r
      · subst hrr; rw [NOFProtocol.partialTranscript_succ_self]
      · have hr_lt : round.1 < r := lt_of_le_of_ne (Nat.le_of_succ_le_succ hr) hrr
        rw [NOFProtocol.partialTranscript_succ_lt P x r hrc hr_lt]
        exact ihr (Nat.succ_le_of_lt hr_lt) (Nat.le_of_succ_le hrc)
  exact hstep c round.2 le_rfl

private def hashAllEqDetProtocol {k t s : ℕ} {X : Fin k → Type*}
    (g : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin s → Bool))
    (R : Fin t → Fin s → Bool) : NOFProtocol X Bool (t * k) where
  speaker round _ :=
    ⟨round.1 % k, Nat.mod_lt round.1 (Nat.pos_of_ne_zero fun hk0 ↦ by
      subst hk0; exact absurd round.2 (by simp))⟩
  sendBit round i others _ :=
    boolInnerProd s (R ⟨round.1 / k, Nat.div_lt_of_lt_mul (mul_comm t k ▸ round.2)⟩) (g i others)
  out τ :=
    decide (∀ (l : Fin t) (i₁ i₂ : Fin k),
      τ ⟨l.1 * k + i₁.1, by nlinarith [l.2, i₁.2]⟩ =
        τ ⟨l.1 * k + i₂.1, by nlinarith [l.2, i₂.2]⟩)

private lemma hashAllEqDetProtocol_run {k t s : ℕ} {X : Fin k → Type*}
    (g : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin s → Bool))
    (R : Fin t → Fin s → Bool) (x : ∀ j : Fin k, X j) :
    (hashAllEqDetProtocol g R).run x =
      decide (∀ (l : Fin t) (i₁ i₂ : Fin k),
        boolInnerProd s (R l) (g i₁ (fun j _ ↦ x j)) =
          boolInnerProd s (R l) (g i₂ (fun j _ ↦ x j))) := by
  rw [NOFProtocol.run_eq]
  have hbit : ∀ (l : Fin t) (i : Fin k),
      (hashAllEqDetProtocol g R).transcript x ⟨l.1 * k + i.1, by nlinarith [l.2, i.2]⟩ =
        boolInnerProd s (R l) (g i (fun j _ ↦ x j)) := by
    intro l i
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 i
    rw [transcript_apply_eq_stepBit, NOFProtocol.stepBit_eq]
    have hmod : (l.1 * k + i.1) % k = i.1 := by
      rw [mul_comm l.1 k, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.2]
    have hdiv : (l.1 * k + i.1) / k = l.1 := by
      rw [mul_comm l.1 k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt i.2, add_zero]
    have hsp : (hashAllEqDetProtocol g R).speaker ⟨l.1 * k + i.1, by nlinarith [l.2, i.2]⟩
        ((hashAllEqDetProtocol g R).partialTranscript x (l.1 * k + i.1)
          (Nat.le_of_lt (by nlinarith [l.2, i.2]))) = i := Fin.ext hmod
    rw [hsp]
    exact congrArg (fun idx ↦ boolInnerProd s (R idx) (g i (fun j _ ↦ x j))) (Fin.ext hdiv)
  change decide (∀ (l : Fin t) (i₁ i₂ : Fin k),
    (hashAllEqDetProtocol g R).transcript x ⟨l.1 * k + i₁.1, by nlinarith [l.2, i₁.2]⟩ =
      (hashAllEqDetProtocol g R).transcript x ⟨l.1 * k + i₂.1, by nlinarith [l.2, i₂.2]⟩) = _
  rw [decide_eq_decide]
  simp only [hbit]

private def coinsEquivHashTuple (t s : ℕ) : (Fin (t * s) → Bool) ≃ (Fin t → Fin s → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).symm.trans (Equiv.curry (Fin t) (Fin s) Bool)

private noncomputable def finTypeToBitVec (M : Type*) [Fintype M] :
    M → (Fin (Nat.clog 2 (Fintype.card M)) → Bool) :=
  fun m b ↦ ((Fintype.equivFin M m).1).testBit b.1

private lemma finTypeToBitVec_injective (M : Type*) [Fintype M] :
    Function.Injective (finTypeToBitVec M) := by
  intro m₁ m₂ h
  apply (Fintype.equivFin M).injective
  ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < Nat.clog 2 (Fintype.card M)
  · exact congrFun h ⟨i, hi⟩
  · have hpow : Fintype.card M ≤ 2 ^ i :=
      le_trans (Nat.le_pow_clog one_lt_two (Fintype.card M))
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fintype.equivFin M m₁).2 hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fintype.equivFin M m₂).2 hpow)]

/-- **Public-Coin Randomized NOF Protocol for $k$-Party Simultaneous Equality**: if each player
`i : Fin k` computes a value `g i (fun j _ ↦ x j)` in a finite type `M` from `(x j)_{j ≠ i}`,
then testing whether all `k` values are equal has $t$-round public-coin NOF complexity at most
`t * k` with error probability at most `(1 / 2) ^ t` (and one-sided error on `true` inputs). -/
theorem hasRandomizedNOFComplexityWith_all_eq {k t : ℕ} {X : Fin k → Type*} {M : Type*}
    [Finite M] [DecidableEq M]
    (g : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → M) :
    HasRandomizedNOFComplexityWith
      (fun x ↦ decide (∀ i₁ i₂ : Fin k, g i₁ (fun j _ ↦ x j) = g i₂ (fun j _ ↦ x j)))
      ((1 / 2 : ℝ) ^ t) (t * k) := by
  let _ : Fintype M := Fintype.ofFinite M
  let s := Nat.clog 2 (Fintype.card M)
  let enc := finTypeToBitVec M
  let gBits : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin s → Bool) :=
    fun i others ↦ enc (g i others)
  let P : PublicCoinNOFProtocol X Bool (t * s) (t * k) :=
    { protocol := fun coins ↦ hashAllEqDetProtocol gBits (coinsEquivHashTuple t s coins) }
  let f : (∀ j : Fin k, X j) → Bool :=
    fun x ↦ decide (∀ i₁ i₂ : Fin k, g i₁ (fun j _ ↦ x j) = g i₂ (fun j _ ↦ x j))
  refine ⟨t * s, P, PublicCoinNOFProtocol.computesWithError_iff_card.mpr fun x ↦ ?_⟩
  by_cases htrue : ∀ i₁ i₂ : Fin k, g i₁ (fun j _ ↦ x j) = g i₂ (fun j _ ↦ x j)
  · -- Step 1: On `true` inputs, all encoded hash bits match, so the protocol has zero error.
    have hemp : P.errorFinset f x = ∅ := by
      ext coins
      simp only [PublicCoinNOFProtocol.mem_errorFinset, PublicCoinNOFProtocol.run, P,
        hashAllEqDetProtocol_run, f, decide_eq_true htrue, gBits, ne_eq, decide_eq_true_eq,
        not_forall, Finset.notMem_empty, iff_false, not_exists, not_not]
      intro l i₁ i₂; rw [htrue i₁ i₂]
    rw [hemp]; simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  · -- Step 2: On `false` inputs, collision on any differing pair occurs on at most `2 ^ (-t)`
    -- of all coin realizations.
    push Not at htrue
    rcases htrue with ⟨i₁, i₂, hne⟩
    have hne_bits : enc (g i₁ (fun j _ ↦ x j)) ≠ enc (g i₂ (fun j _ ↦ x j)) :=
      fun h ↦ hne (finTypeToBitVec_injective M h)
    have hsub : P.errorFinset f x ⊆
        Finset.univ.filter (fun coins : Fin (t * s) → Bool ↦
          ∀ l : Fin t, boolInnerProd s (coinsEquivHashTuple t s coins l)
            (enc (g i₁ (fun j _ ↦ x j))) =
            boolInnerProd s (coinsEquivHashTuple t s coins l)
              (enc (g i₂ (fun j _ ↦ x j)))) := by
      intro coins hcoins
      simp only [PublicCoinNOFProtocol.mem_errorFinset, PublicCoinNOFProtocol.run, P,
        hashAllEqDetProtocol_run, f, Finset.mem_filter, Finset.mem_univ, true_and] at hcoins ⊢
      have hfalse : decide (∀ j₁ j₂ : Fin k, g j₁ (fun j _ ↦ x j) = g j₂ (fun j _ ↦ x j)) =
          false := by simp only [decide_eq_false_iff_not, not_forall]; exact ⟨i₁, i₂, hne⟩
      rw [hfalse] at hcoins
      simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hcoins
      exact fun l ↦ hcoins l i₁ i₂
    have hcard_eq :
        (Finset.univ.filter (fun coins : Fin (t * s) → Bool ↦
          ∀ l : Fin t, boolInnerProd s (coinsEquivHashTuple t s coins l)
            (enc (g i₁ (fun j _ ↦ x j))) =
            boolInnerProd s (coinsEquivHashTuple t s coins l)
              (enc (g i₂ (fun j _ ↦ x j))))).card =
        (Finset.univ.filter (fun R : Fin t → Fin s → Bool ↦
          ∀ l : Fin t, boolInnerProd s (R l) (enc (g i₁ (fun j _ ↦ x j))) =
            boolInnerProd s (R l) (enc (g i₂ (fun j _ ↦ x j))))).card := by
      refine Finset.card_bij (fun coins _ ↦ coinsEquivHashTuple t s coins) ?_
        (fun _ _ _ _ h ↦ (coinsEquivHashTuple t s).injective h) ?_
      · intro coins hc; simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hc
      · intro R hR
        refine ⟨(coinsEquivHashTuple t s).symm R, ?_, (coinsEquivHashTuple t s).apply_symm_apply R⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] using hR
    have hle : (P.errorFinset f x).card * 2 ^ t ≤ 2 ^ (t * s) :=
      (Nat.mul_le_mul_right (2 ^ t) (Finset.card_le_card hsub)).trans_eq
        (hcard_eq ▸ card_forall_boolInnerProd_eq_filter (t := t) hne_bits)
    have hreal : ((P.errorFinset f x).card : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (t * s) := by
      exact_mod_cast hle
    calc ((P.errorFinset f x).card : ℝ)
        = (((P.errorFinset f x).card : ℝ) * (2 : ℝ) ^ t) * (1 / 2 : ℝ) ^ t := by
          rw [one_div, inv_pow, mul_inv_cancel_right₀ (by positivity)]
      _ ≤ (2 : ℝ) ^ (t * s) * (1 / 2 : ℝ) ^ t := mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (t * s) := mul_comm _ _

/-- $k$-party simultaneous equality has $1/3$-error public-coin randomized NOF complexity at most
`3 * k`, independent of the size of `M`. -/
theorem hasRandomizedNOFComplexity_all_eq {k : ℕ} {X : Fin k → Type*} {M : Type*}
    [Finite M] [DecidableEq M] (g : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → M) :
    HasRandomizedNOFComplexity
      (fun x ↦ decide (∀ i₁ i₂ : Fin k, g i₁ (fun j _ ↦ x j) = g i₂ (fun j _ ↦ x j)))
      (3 * k) :=
  hasRandomizedNOFComplexity_iff.mpr
    ((hasRandomizedNOFComplexityWith_all_eq (t := 3) g).mono_error (by norm_num))

/-- **Three-Player Triangle Equality**: for any finite type `M` and pairwise functions
`f₀ : X 1 → X 2 → M`, `f₁ : X 0 → X 2 → M`, `f₂ : X 0 → X 1 → M`, testing whether
`f₀ (x 1) (x 2) = f₁ (x 0) (x 2) = f₂ (x 0) (x 1)` has $9$-bit public-coin randomized NOF
complexity, independent of `M` and `X`. -/
theorem hasRandomizedNOFComplexity_triple_eq {X : Fin 3 → Type*} {M : Type*}
    [Finite M] [DecidableEq M]
    (f₀ : X 1 → X 2 → M) (f₁ : X 0 → X 2 → M) (f₂ : X 0 → X 1 → M) :
    HasRandomizedNOFComplexity
      (fun x : ∀ j : Fin 3, X j ↦
        decide (f₀ (x 1) (x 2) = f₁ (x 0) (x 2) ∧ f₁ (x 0) (x 2) = f₂ (x 0) (x 1))) 9 := by
  let g : ∀ i : Fin 3, (∀ j : Fin 3, j ≠ i → X j) → M
    | ⟨0, _⟩, others => f₀ (others 1 (by simp)) (others 2 (by simp [Fin.ext_iff]))
    | ⟨1, _⟩, others => f₁ (others 0 (by simp)) (others 2 (by simp [Fin.ext_iff]))
    | ⟨2, _⟩, others => f₂ (others 0 (by simp)) (others 1 (by simp [Fin.ext_iff]))
  have hfun :
      (fun x : ∀ j : Fin 3, X j ↦
        decide (f₀ (x 1) (x 2) = f₁ (x 0) (x 2) ∧ f₁ (x 0) (x 2) = f₂ (x 0) (x 1))) =
      (fun x : ∀ j : Fin 3, X j ↦
        decide (∀ i₁ i₂ : Fin 3, g i₁ (fun j _ ↦ x j) = g i₂ (fun j _ ↦ x j))) := by
    ext x
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨h01, h12⟩ i₁ i₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [g]
      · exact h01
      · exact h01.trans h12
      · exact h01.symm
      · exact h12
      · exact (h01.trans h12).symm
      · exact h12.symm
    · intro hall; exact ⟨hall 0 1, hall 1 2⟩
  rw [hfun]
  simpa using hasRandomizedNOFComplexity_all_eq g

/-- Three-player triangle equality has public-coin randomized NOF complexity at most `9`. -/
theorem randomizedNOFComplexity_triple_eq_le {X : Fin 3 → Type*} {M : Type*}
    [Finite M] [DecidableEq M]
    (f₀ : X 1 → X 2 → M) (f₁ : X 0 → X 2 → M) (f₂ : X 0 → X 1 → M) :
    randomizedNOFComplexity
      (fun x : ∀ j : Fin 3, X j ↦
        decide (f₀ (x 1) (x 2) = f₁ (x 0) (x 2) ∧ f₁ (x 0) (x 2) = f₂ (x 0) (x 1))) ≤ 9 := by
  rcases hasRandomizedNOFComplexity_triple_eq f₀ f₁ f₂ with ⟨m, P, hP⟩
  exact randomizedNOFComplexity_le_of_computes hP

/-- Two-player equality `x 0 = x 1` on any finite type `M` has a $4$-bit public-coin randomized
NOF protocol. -/
theorem hasRandomizedNOFComplexity_two_player_eq (M : Type*) [Finite M] [DecidableEq M] :
    HasRandomizedNOFComplexity (fun x : Fin 2 → M ↦ decide (x 0 = x 1)) 4 := by
  let g : ∀ i : Fin 2, (∀ j : Fin 2, j ≠ i → M) → M
    | ⟨0, _⟩, others => others 1 (by simp)
    | ⟨1, _⟩, others => others 0 (by simp)
  have hfun :
      (fun x : Fin 2 → M ↦ decide (x 0 = x 1)) =
      (fun x : Fin 2 → M ↦
        decide (∀ i₁ i₂ : Fin 2, g i₁ (fun j _ ↦ x j) = g i₂ (fun j _ ↦ x j))) := by
    ext x
    simp only [decide_eq_decide]
    constructor
    · intro h01 i₁ i₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [g]
      · exact h01.symm
      · exact h01
    · intro hall; exact (hall 0 1).symm
  rw [hfun]
  exact hasRandomizedNOFComplexity_iff.mpr
    ((hasRandomizedNOFComplexityWith_all_eq (t := 2) g).mono_error (by norm_num))

/-- Two-player equality on any finite type `M` has public-coin randomized NOF complexity at most
`4`. -/
theorem randomizedNOFComplexity_two_player_eq_le (M : Type*) [Finite M] [DecidableEq M] :
    randomizedNOFComplexity (fun x : Fin 2 → M ↦ decide (x 0 = x 1)) ≤ 4 := by
  rcases hasRandomizedNOFComplexity_two_player_eq M with ⟨m, P, hP⟩
  exact randomizedNOFComplexity_le_of_computes hP

/-- **Separation of Public-Coin Randomized and Nondeterministic NOF Complexity**: in every
universe `u`, there exists a finite alphabet `α : Type u` for which two-player equality has
strictly smaller public-coin randomized NOF complexity (`≤ 4`) than nondeterministic NOF
complexity (`= 5`). -/
theorem exists_randomized_lt_nondetNOFComplexity.{u} :
    ∃ (α : Type u) (_ : Finite α) (_ : DecidableEq α),
      randomizedNOFComplexity (fun x : Fin 2 → α ↦ decide (x 0 = x 1)) <
        nondetNOFComplexity (fun x : Fin 2 → α ↦ decide (x 0 = x 1)) := by
  let α : Type u := ULift.{u} (Fin 5 → Bool)
  refine ⟨α, inferInstance, inferInstance, ?_⟩
  have hrand : randomizedNOFComplexity (fun x : Fin 2 → α ↦ decide (x 0 = x 1)) ≤ 4 :=
    randomizedNOFComplexity_two_player_eq_le α
  let P : NondetNOFProtocol (fun _ : Fin 2 ↦ α) 5 :=
    { accept := fun i others τ ↦
        match i with
        | ⟨0, _⟩ => decide ((others 1 (by simp)).down = τ)
        | ⟨1, _⟩ => decide ((others 0 (by simp)).down = τ) }
  have hP : P.Computes (fun x : Fin 2 → α ↦ decide (x 0 = x 1)) := by
    rw [NondetNOFProtocol.computes_iff]
    intro x
    simp only [NondetNOFProtocol.accepts_iff, NondetNOFProtocol.acceptsOn_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨τ, hτ⟩
      have h0 : (x 1).down = τ := by simpa [P] using hτ 0
      have h1 : (x 0).down = τ := by simpa [P] using hτ 1
      exact ULift.ext_iff.mpr (h1.trans h0.symm)
    · intro h01
      refine ⟨(x 1).down, fun i ↦ ?_⟩
      fin_cases i <;> simp [P, h01]
  have hnondet : 5 ≤ nondetNOFComplexity (fun x : Fin 2 → α ↦ decide (x 0 = x 1)) := by
    refine le_nondetNOFComplexity_of_forall_not_computes
      (hasNondetNOFComplexity_iff.mpr ⟨P, hP⟩) fun c hc hcc ↦ ?_
    have hle := card_le_two_pow_of_hasNondetNOFComplexity_two_player_eq hcc
    simp only [α, Fintype.card_ulift, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact not_lt_of_ge ((Nat.pow_le_pow_iff_right one_lt_two).mp hle) hc
  omega

end EqualityAndSeparation

end PaperLib.CommunicationComplexity
