module

public import PaperLib.InformationTheory.Cryptography.HashFunction.PGV64.Broken
public import PaperLib.InformationTheory.Cryptography.HashFunction.PGV64.Group1
public import PaperLib.InformationTheory.Cryptography.HashFunction.PGV64.Iterated
public import CslibFrontier.Foundations.Data.BitString.Basic

import CslibFrontier.Languages.Probabilistic.Notation

/-!
# The Black–Rogaway–Shrimpton classification of the 64 PGV hash functions

Preneel, Govaerts and Vandewalle (CRYPTO '93) list the 64 compression functions
`f(h, m) = E_a(b) + c` with `a, b, c ∈ {h, m, w = h + m, v}` built from a block cipher `E`. Black,
Rogaway and Shrimpton (CRYPTO '02; with Stam, J. Cryptology 2010) analyse all of them in the
ideal-cipher model and prove the exact `12 + 8 + 44` classification:

* **Group 1** (`pgvGroup1`, 12 schemes, BRS Theorem 1): collision resistant and preimage resistant
  as compression functions (`pgvGroup1_collision_le`, `pgvGroup1_preimage_le`,
  `pgvGroup1_inversion_le`);
* **Group 2** (`pgvGroup2`, 8 schemes, BRS Theorem 2): broken by a 2-query free-start collision
  (`pgvGroup2_freeStart_broken`), yet collision and preimage resistant when iterated from a fixed
  initial value (`pgvGroup2_fixedIV_collision_le`, `pgvGroup2_fixedIV_inversion_le`);
* **The other 44** (`pgvBroken`, BRS Theorem 3): each has an explicit iterated-hash collision
  finder with at most 2 queries winning with probability `1` (`pgvBroken_all44_attacked`).

The partition itself is `card_pgvScheme_eq_64`, `card_pgvGroup1_eq_12`, `card_pgvGroup2_eq_8`,
`card_pgvBroken_eq_44` and `pgv_partition_complete`. This module collects the classification in
`pgv_brs_classification` and instantiates it over 4-bit blocks (`Cslib.BitString 4`, 16 blocks)
for Davies–Meyer, Miyaguchi–Preneel, the group-2 scheme `E_m(h) + v` and the broken scheme
`E_m(m) + h`.

## Main results

* `pgv_brs_classification`: BRS Theorems 1–3 for every scheme of each class.
* `daviesMeyer_bitString_collision_le`, `miyaguchiPreneel_bitString_preimage_le`,
  `rabinScheme_bitString_freeStart_broken`, `rabinScheme_bitString_fixedIV_collision_lt_one`,
  `swapScheme_bitString_attacked`: concrete instances over `Cslib.BitString 4`.

## References

* [B. Preneel, R. Govaerts, J. Vandewalle, *Hash functions based on block ciphers: a synthetic
  approach*, CRYPTO '93].
* [J. Black, P. Rogaway, T. Shrimpton, *Black-box analysis of the block-cipher-based hash-function
  constructions from PGV*, CRYPTO '02], Theorems 1–3.
* [J. Black, P. Rogaway, T. Shrimpton, M. Stam, *An analysis of the blockcipher-based hash
  functions from PGV*, J. Cryptology 23 (2010)].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.HashFunction

open Cslib Cslib.IdealCipher Cslib.Probability

/-! ### The classification -/

/-- **The BRS classification of the 64 PGV schemes** (BRS '02, Theorems 1–3), over any finite
additive group of blocks of order `2` with two distinct blocks `u ≠ u'`, constant `v₀` and
initial value `h₀`: group-1 schemes are collision resistant as compression functions; group-2
schemes have a 2-query free-start collision yet their fixed-IV iteration is collision resistant;
each of the 44 remaining schemes has a 2-query iterated-hash collision finder winning with
probability `1`. -/
theorem pgv_brs_classification {B : Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (hB : ∀ x : B, x + x = 0) {u u' : B} (hu : u ≠ u') (v₀ h₀ : B) :
    (∀ s ∈ pgvGroup1, ∀ (A : CollisionFinder B B) (Q : ℕ), A.IsQueryBounded Q →
      Pr[collisionGame (pgvCompress v₀ s) A] ≤
        2 * ((Q + 2).choose 2 : ℝ) * (Fintype.card B : ℝ)⁻¹) ∧
    (∀ s ∈ pgvGroup2, ∃ A : CollisionFinder B B, A.IsQueryBounded 2 ∧
      collisionGame (pgvCompress v₀ s) A = PMF.pure true) ∧
    (∀ s ∈ pgvGroup2, ∀ (L Q : ℕ) (A : ProbOracleComp (Spec B B) (List B × List B)),
      A.IsQueryBounded Q → Pr[pgvMDCollisionGame v₀ s h₀ L A] ≤
        (((Q + 2 * L).choose 2 : ℕ) + 2 * (Q + 2 * L : ℕ) * ((Q + 2 * L : ℕ) + 1) : ℝ) *
          (Fintype.card B : ℝ)⁻¹) ∧
    (∀ s ∈ pgvBroken, ∃ A : ProbOracleComp (Spec B B) (List B × List B),
      A.IsQueryBounded 2 ∧ ∀ L, 2 ≤ L → pgvMDCollisionGame v₀ s h₀ L A = PMF.pure true) :=
  ⟨fun _ hs _ _ hQ => pgvGroup1_collision_le hB v₀ hs hQ,
    fun _ hs => pgvGroup2_freeStart_broken hu v₀ u hs,
    fun _ hs L _ _ hQ => pgvGroup2_fixedIV_collision_le hs h₀ L hQ,
    fun _ hs => pgvBroken_all44_attacked hB hu v₀ h₀ hs⟩

/-! ### Concrete instances over 4-bit blocks -/

/-- The broken scheme `f(h, m) = E_m(m) + h`, whose iterated hash is invariant under swapping
two message blocks. -/
@[expose] def swapScheme : PGVScheme := ⟨.m, .m, .h⟩

theorem swapScheme_mem_pgvBroken : swapScheme ∈ pgvBroken := by decide

theorem swapScheme_mem_pgvBrokenSwap : swapScheme ∈ pgvBrokenSwap := by decide

/-- The all-ones 4-bit block. -/
@[expose] def bitOnes : BitString 4 := fun _ => true

theorem card_bitString_four : Fintype.card (BitString 4) = 16 := by
  simp

theorem bitString_add_self (x : BitString 4) : x + x = 0 := BitString.add_self x

theorem zero_ne_bitOnes : (0 : BitString 4) ≠ bitOnes := fun h =>
  Bool.false_ne_true (congrFun h 0)

/-- Davies–Meyer over 4-bit blocks: a `Q`-query free-start collision finder succeeds with
probability at most `2 · C(Q + 2, 2) / 16`. -/
theorem daviesMeyer_bitString_collision_le (v₀ : BitString 4) {A : CollisionFinder _ _} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    Pr[collisionGame (pgvCompress v₀ daviesMeyerScheme) A] ≤
      2 * ((Q + 2).choose 2 : ℝ) * (16 : ℝ)⁻¹ := by
  have h := pgvGroup1_collision_le bitString_add_self v₀ daviesMeyerScheme_mem_pgvGroup1 hQ
  rwa [card_bitString_four, Nat.cast_ofNat] at h

/-- Miyaguchi–Preneel over 4-bit blocks: a `Q`-query adversary finds a preimage of any target
with probability at most `2 (Q + 1) / 16`. -/
theorem miyaguchiPreneel_bitString_preimage_le (v₀ σ : BitString 4)
    {A : ProbOracleComp (Spec (BitString 4) (BitString 4)) (BitString 4 × BitString 4)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    Pr[pgvPreimageGame (pgvCompress v₀ miyaguchiPreneelScheme) σ A] ≤ 2 * (Q + 1 : ℝ) / 16 := by
  have h := pgvGroup1_preimage_le bitString_add_self v₀ σ miyaguchiPreneelScheme_mem_pgvGroup1 hQ
  rwa [card_bitString_four, Nat.cast_ofNat] at h

/-- The group-2 scheme `f(h, m) = E_m(h) + v` over 4-bit blocks falls to an explicit 2-query
free-start collision with probability `1`. -/
theorem rabinScheme_bitString_freeStart_broken (v₀ y : BitString 4) :
    collisionGame (pgvCompress v₀ rabinScheme)
      (pgvGroup2FreeStartAdversary v₀ rabinScheme 0 bitOnes y) = PMF.pure true :=
  pgvGroup2FreeStartAdversary_wins zero_ne_bitOnes v₀ y rabinScheme_mem_pgvGroup2

/-- Yet its fixed-IV iteration over 4-bit blocks resists every collision finder that makes no
query and outputs single-block messages: the success probability is at most `13 / 16 < 1`. -/
theorem rabinScheme_bitString_fixedIV_collision_lt_one (v₀ h₀ : BitString 4)
    {A : ProbOracleComp (Spec (BitString 4) (BitString 4))
      (List (BitString 4) × List (BitString 4))}
    (hQ : A.IsQueryBounded 0) :
    Pr[pgvMDCollisionGame v₀ rabinScheme h₀ 1 A] < 1 := by
  refine (pgvGroup2_fixedIV_collision_le rabinScheme_mem_pgvGroup2 h₀ 1 hQ).trans_lt ?_
  rw [card_bitString_four]
  norm_num

/-- The broken scheme `f(h, m) = E_m(m) + h` over 4-bit blocks: the swapped messages `0 1` and
`1 0` collide with probability `1`, with no query. -/
theorem swapScheme_bitString_attacked (v₀ h₀ : BitString 4) :
    pgvMDCollisionGame v₀ swapScheme h₀ 2 (pgvSwapAdversary 0 bitOnes) = PMF.pure true :=
  pgvSwapAdversary_wins zero_ne_bitOnes swapScheme_mem_pgvBrokenSwap le_rfl

end PaperLib.InformationTheory.Cryptography.HashFunction
