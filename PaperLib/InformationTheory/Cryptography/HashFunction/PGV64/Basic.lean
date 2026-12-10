module

public import CslibFrontier.Crypto.Primitives.IdealCipher.Compression
public import Mathlib.Data.Fintype.Prod
public import Cslib.Probability.PMF

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# The 64 PGV block-cipher compression functions: definitions and classification

Preneel, Govaerts and Vandewalle (PGV, CRYPTO '93) consider the 64 ways to build a compression
function `f : B × B → B` from a block cipher `E : B → Equiv.Perm B` (keys and blocks of equal
size) as `f(h, m) = E_a(b) + c`, where each of the key `a`, the input `b` and the mask `c` is one
of the chaining value `h`, the message block `m`, their sum `w = h + m`, or a fixed constant
`v`. Black, Rogaway and Shrimpton (BRS, CRYPTO '02; J. Cryptology 2010) classify them in the
ideal-cipher model: 12 *group-1* schemes are collision resistant as compression functions,
8 further *group-2* schemes are collision resistant only when iterated from a fixed initial
value, and the remaining 44 are broken.

Here the block space is any finite additive commutative group `B`; for bit strings
(`Cslib.BitString n`) the sum is exclusive or and every block has order `2`, which the
classification lemmas assume as `∀ x : B, x + x = 0`.

## Main definitions

* `PGVArg`, `PGVScheme`, `PGVArg.eval`: the four PGV arguments and the 64 schemes.
* `pgvCompress`: the PGV compression function `f(h, m) = E_a(b) + c`.
* `pgvMD`: its fixed-IV Merkle–Damgård iteration `H(m₁ ⋯ mₗ)` (no length strengthening).
* `pgvGroup1`, `pgvGroup2`, `pgvBroken`: the BRS classification as finite sets of schemes.
* `pgvInversionGame`, `pgvMDCollisionGame`, `pgvMDInversionGame`: ideal-cipher inversion of the
  compression function and collision and inversion of the iterated hash.
* `pgvQuery`: one ideal-cipher query evaluating the compression function.

## Main results

* `card_pgvScheme_eq_64`, `card_pgvGroup1_eq_12`, `card_pgvGroup2_eq_8`,
  `card_pgvBroken_eq_44`, `pgv_partition_complete`: the exact `12 + 8 + 44 = 64` partition.

## References

* [B. Preneel, R. Govaerts, J. Vandewalle, *Hash functions based on block ciphers: a synthetic
  approach*, CRYPTO '93].
* [J. Black, P. Rogaway, T. Shrimpton, *Black-box analysis of the block-cipher-based hash-function
  constructions from PGV*, CRYPTO '02; J. Cryptology 23 (2010)].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.HashFunction

open Cslib Cslib.IdealCipher Cslib.OracleComp Cslib.RandomPermutation

/-! ### The 64 schemes -/

/-- The four PGV arguments: chaining value `h`, message block `m`, their sum `w = h + m`, and the
fixed constant `v`. -/
inductive PGVArg
  | h
  | m
  | w
  | v

/-- A PGV scheme `f(h, m) = E_a(b) + c`: the choice of key `a`, cipher input `b`, and mask `c`. -/
structure PGVScheme where
  /-- The key argument `a`. -/
  keyArg : PGVArg
  /-- The cipher input argument `b`. -/
  inputArg : PGVArg
  /-- The feed-forward mask argument `c`. -/
  maskArg : PGVArg

/-- The index of a PGV argument. -/
@[expose]
def PGVArg.toFin : PGVArg → Fin 4
  | .h => 0
  | .m => 1
  | .w => 2
  | .v => 3

theorem PGVArg.toFin_injective : Function.Injective PGVArg.toFin := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance : DecidableEq PGVArg := fun a b =>
  decidable_of_iff (a.toFin = b.toFin) PGVArg.toFin_injective.eq_iff

instance : Fintype PGVArg :=
  ⟨{.h, .m, .w, .v}, fun x => by cases x <;> decide⟩

/-- `PGVScheme` is equivalent to the triple `(keyArg, inputArg, maskArg)`. -/
@[expose]
def PGVScheme.equivTriple : PGVScheme ≃ PGVArg × PGVArg × PGVArg where
  toFun s := (s.keyArg, s.inputArg, s.maskArg)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : DecidableEq PGVScheme := fun a b =>
  decidable_of_iff (PGVScheme.equivTriple a = PGVScheme.equivTriple b)
    PGVScheme.equivTriple.injective.eq_iff

instance : Fintype PGVScheme :=
  Fintype.ofEquiv _ PGVScheme.equivTriple.symm

variable {B : Type}

/-- The value of a PGV argument at chaining value `h`, message block `m`, and constant `v₀`. -/
@[expose]
def PGVArg.eval [Add B] (v₀ h m : B) : PGVArg → B
  | .h => h
  | .m => m
  | .w => h + m
  | .v => v₀

@[simp] theorem PGVArg.eval_h [Add B] (v₀ h m : B) : PGVArg.h.eval v₀ h m = h := rfl
@[simp] theorem PGVArg.eval_m [Add B] (v₀ h m : B) : PGVArg.m.eval v₀ h m = m := rfl
@[simp] theorem PGVArg.eval_w [Add B] (v₀ h m : B) : PGVArg.w.eval v₀ h m = h + m := rfl
@[simp] theorem PGVArg.eval_v [Add B] (v₀ h m : B) : PGVArg.v.eval v₀ h m = v₀ := rfl

/-- The PGV compression function `f(h, m) = E_a(b) + c` of scheme `s` with constant `v₀`, as a
function of the cipher `E` and the input pair `(h, m)`. -/
@[expose]
def pgvCompress [Add B] (v₀ : B) (s : PGVScheme) (E : B → Equiv.Perm B) (p : B × B) : B :=
  E (s.keyArg.eval v₀ p.1 p.2) (s.inputArg.eval v₀ p.1 p.2) + s.maskArg.eval v₀ p.1 p.2

/-- The fixed-IV Merkle–Damgård iteration `H(m₁ ⋯ mₗ) = f(⋯ f(f(h₀, m₁), m₂) ⋯, mₗ)` of a PGV
compression function, without length strengthening. -/
@[expose]
def pgvMD [Add B] (v₀ : B) (s : PGVScheme) (E : B → Equiv.Perm B) (h₀ : B) (M : List B) : B :=
  M.foldl (fun h m => pgvCompress v₀ s E (h, m)) h₀

@[simp] theorem pgvMD_nil [Add B] (v₀ : B) (s : PGVScheme) (E : B → Equiv.Perm B) (h₀ : B) :
    pgvMD v₀ s E h₀ [] = h₀ := rfl

@[simp] theorem pgvMD_cons [Add B] (v₀ : B) (s : PGVScheme) (E : B → Equiv.Perm B)
    (h₀ m : B) (M : List B) :
    pgvMD v₀ s E h₀ (m :: M) = pgvMD v₀ s E (pgvCompress v₀ s E (h₀, m)) M := rfl

/-! ### Decoding `(h, m)` from the key and the cipher input -/

/-- For a scheme whose key and input arguments are distinct elements of `{h, m, w}`, the pair
`(h, m)` with key value `k` and input value `x` (and junk `(0, 0)` otherwise). -/
@[expose]
def PGVScheme.decode [AddCommGroup B] (s : PGVScheme) (k x : B) : B × B :=
  match s.keyArg, s.inputArg with
  | .m, .h => (x, k)
  | .m, .w => (x - k, k)
  | .w, .h => (x, k - x)
  | .w, .m => (k - x, x)
  | .h, .m => (k, x)
  | .h, .w => (k, x - k)
  | _, _ => (0, 0)

/-- The key and input arguments are distinct elements of `{h, m, w}`, so that
`(h, m) ↦ (a, b)` is invertible. -/
@[expose]
def PGVScheme.IsDecodable (s : PGVScheme) : Prop :=
  s.keyArg ≠ .v ∧ s.inputArg ≠ .v ∧ s.inputArg ≠ s.keyArg

theorem PGVScheme.decode_eval [AddCommGroup B] {s : PGVScheme} (hs : s.IsDecodable)
    (v₀ k x : B) :
    s.keyArg.eval v₀ (s.decode k x).1 (s.decode k x).2 = k ∧
      s.inputArg.eval v₀ (s.decode k x).1 (s.decode k x).2 = x := by
  obtain ⟨s₁, s₂, s₃⟩ := s
  obtain ⟨h₁, h₂, h₃⟩ := hs
  cases s₁ <;> cases s₂ <;> simp_all [PGVScheme.decode]

theorem PGVScheme.decode_eval_eq [AddCommGroup B] {s : PGVScheme} (hs : s.IsDecodable)
    (v₀ h m : B) :
    s.decode (s.keyArg.eval v₀ h m) (s.inputArg.eval v₀ h m) = (h, m) := by
  obtain ⟨s₁, s₂, s₃⟩ := s
  obtain ⟨h₁, h₂, h₃⟩ := hs
  cases s₁ <;> cases s₂ <;> simp_all [PGVScheme.decode]

/-! ### The BRS classification -/

/-- Group 1 (BRS Table 1, `f₁`–`f₁₂`): `a ∈ {h, m, w}` and `b, c ∈ {h, m, w} \ {a}`. -/
@[expose]
def pgvGroup1 : Finset PGVScheme :=
  Finset.univ.filter fun s => s.keyArg ≠ .v ∧ s.inputArg ≠ .v ∧ s.maskArg ≠ .v ∧
    s.inputArg ≠ s.keyArg ∧ s.maskArg ≠ s.keyArg

/-- Group 2 (BRS Table 1, `f₁₃`–`f₂₀`): `a ∈ {m, w}`, `b ∈ {h, m, w} \ {a}` and `c ∈ {a, v}`. -/
@[expose]
def pgvGroup2 : Finset PGVScheme :=
  Finset.univ.filter fun s => (s.keyArg = .m ∨ s.keyArg = .w) ∧ s.inputArg ≠ .v ∧
    s.inputArg ≠ s.keyArg ∧ (s.maskArg = s.keyArg ∨ s.maskArg = .v)

/-- The 44 remaining schemes, all broken (BRS Theorem 3). -/
@[expose]
def pgvBroken : Finset PGVScheme :=
  Finset.univ \ (pgvGroup1 ∪ pgvGroup2)

/-- There are `4³ = 64` PGV schemes. -/
theorem card_pgvScheme_eq_64 : Fintype.card PGVScheme = 64 := by decide

/-- Group 1 has exactly `12` schemes. -/
theorem card_pgvGroup1_eq_12 : pgvGroup1.card = 12 := by decide

/-- Group 2 has exactly `8` schemes. -/
theorem card_pgvGroup2_eq_8 : pgvGroup2.card = 8 := by decide

/-- Exactly `44` schemes are broken. -/
theorem card_pgvBroken_eq_44 : pgvBroken.card = 44 := by decide

/-- The three classes are pairwise disjoint and cover all 64 schemes. -/
theorem pgv_partition_complete :
    Disjoint pgvGroup1 pgvGroup2 ∧ Disjoint pgvGroup1 pgvBroken ∧ Disjoint pgvGroup2 pgvBroken ∧
      pgvGroup1 ∪ pgvGroup2 ∪ pgvBroken = Finset.univ := by
  decide

/-- Every group-1 scheme is decodable. -/
theorem isDecodable_of_mem_pgvGroup1 {s : PGVScheme} (hs : s ∈ pgvGroup1) : s.IsDecodable :=
  (by decide : ∀ s ∈ pgvGroup1, s.keyArg ≠ .v ∧ s.inputArg ≠ .v ∧ s.inputArg ≠ s.keyArg) s hs

/-- Every group-2 scheme is decodable. -/
theorem isDecodable_of_mem_pgvGroup2 {s : PGVScheme} (hs : s ∈ pgvGroup2) : s.IsDecodable :=
  (by decide : ∀ s ∈ pgvGroup2, s.keyArg ≠ .v ∧ s.inputArg ≠ .v ∧ s.inputArg ≠ s.keyArg) s hs

/-! ### Named schemes -/

/-- Davies–Meyer, `f(h, m) = E_m(h) + h` (BRS `f₁`). -/
@[expose] def daviesMeyerScheme : PGVScheme := ⟨.m, .h, .h⟩

/-- Matyas–Meyer–Oseas, `f(h, m) = E_h(m) + m` (BRS `f₅`). -/
@[expose] def matyasMeyerOseasScheme : PGVScheme := ⟨.h, .m, .m⟩

/-- Miyaguchi–Preneel, `f(h, m) = E_h(m) + w` (BRS `f₇`). -/
@[expose] def miyaguchiPreneelScheme : PGVScheme := ⟨.h, .m, .w⟩

/-- Rabin-type group-2 scheme `f(h, m) = E_m(h) + v` (BRS `f₁₃`). -/
@[expose] def rabinScheme : PGVScheme := ⟨.m, .h, .v⟩

theorem daviesMeyerScheme_mem_pgvGroup1 : daviesMeyerScheme ∈ pgvGroup1 := by decide
theorem matyasMeyerOseasScheme_mem_pgvGroup1 : matyasMeyerOseasScheme ∈ pgvGroup1 := by decide
theorem miyaguchiPreneelScheme_mem_pgvGroup1 : miyaguchiPreneelScheme ∈ pgvGroup1 := by decide
theorem rabinScheme_mem_pgvGroup2 : rabinScheme ∈ pgvGroup2 := by decide

/-! ### Ideal-cipher games -/

/-- Run a randomized ideal-cipher adversary against the fixed cipher `E`. -/
@[expose]
noncomputable def icRun {α : Type} (E : B → Equiv.Perm B) (A : ProbOracleComp (Spec B B) α) :
    PMF α :=
  interpret (sumHandler ProbComp.unifOracle fun (q : Query B B) =>
    PMF.pure (evalPerm (E q.1) q.2)) A

variable [DecidableEq B] [Fintype B]

/-- Inversion of a compression function `H` at a fixed target `σ` (the inner experiment of BRS's
`Adv^inv`): the adversary, given `σ` and ideal-cipher access, wins if it outputs `p` with
`H E p = σ`. -/
@[expose]
noncomputable def pgvPreimageGame (H : (B → Equiv.Perm B) → B × B → B) (σ : B)
    (A : ProbOracleComp (Spec B B) (B × B)) : PMF Bool :=
  (complete fun _ => []).bind fun E => (icRun E A).map fun p => decide (H E p = σ)

/-- BRS's inversion game `Adv^inv` for a compression function: a uniformly random target `σ`. -/
@[expose]
noncomputable def pgvInversionGame [Nonempty B] (H : (B → Equiv.Perm B) → B × B → B)
    (A : B → ProbOracleComp (Spec B B) (B × B)) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype B).bind fun σ => pgvPreimageGame H σ (A σ)

/-- Collision resistance of the fixed-IV iterated hash `pgvMD` (BRS `Adv^coll_H`): the adversary
wins if it outputs distinct messages of at most `L` blocks with equal digests. -/
@[expose]
noncomputable def pgvMDCollisionGame [Add B] (v₀ : B) (s : PGVScheme) (h₀ : B) (L : ℕ)
    (A : ProbOracleComp (Spec B B) (List B × List B)) : PMF Bool :=
  (complete fun _ => []).bind fun E => (icRun E A).map fun M =>
    decide (M.1 ≠ M.2 ∧ M.1.length ≤ L ∧ M.2.length ≤ L ∧
      pgvMD v₀ s E h₀ M.1 = pgvMD v₀ s E h₀ M.2)

/-- Inversion of the fixed-IV iterated hash at a fixed target `σ`: the adversary wins if it outputs
a nonempty message of at most `L` blocks hashing to `σ`. -/
@[expose]
noncomputable def pgvMDPreimageGame [Add B] (v₀ : B) (s : PGVScheme) (h₀ : B) (L : ℕ) (σ : B)
    (A : ProbOracleComp (Spec B B) (List B)) : PMF Bool :=
  (complete fun _ => []).bind fun E => (icRun E A).map fun M =>
    decide (M ≠ [] ∧ M.length ≤ L ∧ pgvMD v₀ s E h₀ M = σ)

/-- BRS's inversion game `Adv^inv_H` for the iterated hash: a uniformly random target `σ`. -/
@[expose]
noncomputable def pgvMDInversionGame [Add B] [Nonempty B] (v₀ : B) (s : PGVScheme) (h₀ : B) (L : ℕ)
    (A : B → ProbOracleComp (Spec B B) (List B)) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype B).bind fun σ => pgvMDPreimageGame v₀ s h₀ L σ (A σ)

/-! ### Evaluating the compression function through the oracle -/

omit [DecidableEq B] [Fintype B] in
/-- One forward ideal-cipher query evaluating `pgvCompress v₀ s E (h, m)`. -/
@[expose]
def pgvQuery [Add B] (v₀ : B) (s : PGVScheme) (p : B × B) : ProbOracleComp (Spec B B) B := do
  let y ← ProbOracleComp.query (spec := Spec B B)
    (s.keyArg.eval v₀ p.1 p.2, PermQuery.forward (s.inputArg.eval v₀ p.1 p.2))
  return y + s.maskArg.eval v₀ p.1 p.2

omit [DecidableEq B] [Fintype B] in
/-- `pgvQuery` makes one ideal-cipher query. -/
theorem isQueryBounded_pgvQuery [Add B] (v₀ : B) (s : PGVScheme) (p : B × B) :
    (pgvQuery v₀ s p).IsQueryBounded 1 :=
  IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ => IsCostBounded.pure _ 0

omit [DecidableEq B] [Fintype B] in
/-- Against the cipher `E`, `pgvQuery` returns `pgvCompress v₀ s E p`. -/
@[simp]
theorem icRun_pgvQuery [Add B] (E : B → Equiv.Perm B) (v₀ : B) (s : PGVScheme) (p : B × B) :
    icRun E (pgvQuery v₀ s p) = PMF.pure (pgvCompress v₀ s E p) := by
  simp [icRun, pgvQuery, pgvCompress, interp_norm, pmf_norm]

/-! ### Winning with probability one -/

/-- A free-start collision finder that, against every cipher, deterministically outputs a
collision of `H E` wins `collisionGame H` with probability `1`. -/
theorem collisionGame_eq_pure_true {H : (B → Equiv.Perm B) → B × B → B}
    {A : CollisionFinder B B} (out : (B → Equiv.Perm B) → (B × B) × (B × B))
    (hrun : ∀ E, icRun E A = PMF.pure (out E))
    (hwin : ∀ E, (out E).1 ≠ (out E).2 ∧ H E (out E).1 = H E (out E).2) :
    collisionGame H A = PMF.pure true := by
  have h : ∀ E : B → Equiv.Perm B, (interpret (sumHandler ProbComp.unifOracle
      fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2)) A).map
        (fun x => collides x.1 x.2 (H E x.1) (H E x.2)) = PMF.pure true := fun E => by
    rw [show interpret _ A = icRun E A from rfl, hrun E, PMF.pure_map]
    simp [collides, hwin E]
  simp only [collisionGame, h, PMF.bind_const]

/-- An iterated-hash adversary that, against every cipher, deterministically outputs a collision of
messages of at most `L` blocks wins `pgvMDCollisionGame` with probability `1`. -/
theorem pgvMDCollisionGame_eq_pure_true [AddCommGroup B] {v₀ h₀ : B} {s : PGVScheme} {L : ℕ}
    {A : ProbOracleComp (Spec B B) (List B × List B)}
    (out : (B → Equiv.Perm B) → List B × List B) (hrun : ∀ E, icRun E A = PMF.pure (out E))
    (hwin : ∀ E, (out E).1 ≠ (out E).2 ∧ (out E).1.length ≤ L ∧ (out E).2.length ≤ L ∧
      pgvMD v₀ s E h₀ (out E).1 = pgvMD v₀ s E h₀ (out E).2) :
    pgvMDCollisionGame v₀ s h₀ L A = PMF.pure true := by
  have h : ∀ E, decide ((out E).1 ≠ (out E).2 ∧ (out E).1.length ≤ L ∧ (out E).2.length ≤ L ∧
      pgvMD v₀ s E h₀ (out E).1 = pgvMD v₀ s E h₀ (out E).2) = true :=
    fun E => decide_eq_true (hwin E)
  simp only [pgvMDCollisionGame, hrun, PMF.pure_map, h, PMF.bind_const]

end PaperLib.InformationTheory.Cryptography.HashFunction
