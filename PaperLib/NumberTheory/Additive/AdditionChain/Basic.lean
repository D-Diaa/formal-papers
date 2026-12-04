module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Addition Chains, Brauer Chains, Minimal Lengths, and Dyadic Counts

This module develops the foundational theory of addition chains, Brauer (star) chains,
minimal addition-chain lengths $\ell(n)$ and $\ell_*(n)$, Brauer's 1939 theorem on $2^m - 1$,
the one-step padding lemma, dyadic counting functions $F(m, r)$, $F_*(m, r)$, and $G(m, r)$,
and Scholz's conjecture. All definitions and theorems are verified under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.IsAdditionChain`, `PaperLib.Nat.IsBrauerChain`: addition-chain and Brauer
  (star) chain predicates on `Fin (k + 1) → ℕ`.
- `PaperLib.Nat.AdditionChain`, `PaperLib.Nat.AdditionChain.val`, `PaperLib.Nat.AdditionChain.mk`,
  `PaperLib.Nat.AdditionChain.target`, `PaperLib.Nat.AdditionChain.IsBrauer`,
  `PaperLib.Nat.AdditionChain.incrementChain`: bundled addition chains of length `k`, targets,
  the Brauer property, and the trivial increment chain `(1, 2, ..., m)`.
- `PaperLib.Nat.additionChainsTo`, `PaperLib.Nat.brauerChainsTo`: finite sets of addition and
  Brauer chains of length `k` reaching target `n`.
- `PaperLib.Nat.minAddChainLength`, `PaperLib.Nat.minBrauerChainLength`: minimal chain lengths
  $\ell(n)$ and $\ell_*(n)$.
- `PaperLib.Nat.addChainTailCount`, `PaperLib.Nat.brauerChainTailCount`,
  `PaperLib.Nat.dyadicAdditionChains`, `PaperLib.Nat.exactAddChainCount`: dyadic counts
  $F(m, r)$, $F_*(m, r)$, and $G(m, r)$.
- `PaperLib.Nat.ScholzConjecture`: canonical `Prop` statement of Scholz's conjecture (1937).

## Main results

- `PaperLib.Nat.IsAdditionChain.pos`, `PaperLib.Nat.IsAdditionChain.one_le`,
  `PaperLib.Nat.IsAdditionChain.le_two_mul_pred`, `PaperLib.Nat.IsAdditionChain.le_two_pow`,
  `PaperLib.Nat.IsAdditionChain.one_eq_two`, `PaperLib.Nat.IsAdditionChain.ge_add_one`:
  positivity, doubling bounds, and growth bounds for addition chains.
- `PaperLib.Nat.IsBrauerChain.strictMono`, `PaperLib.Nat.IsBrauerChain.of_step_exists`:
  strict monotonicity and automatic addition-chain construction for Brauer chains.
- `PaperLib.Nat.AdditionChain.target_zero`, `PaperLib.Nat.AdditionChain.appendBrauer`,
  `PaperLib.Nat.AdditionChain.powDoubleBrauer`: length-`0` target evaluation and Brauer chain
  extension lemmas by single steps and repeated doublings.
- `PaperLib.Nat.minAddChainLength_spec`, `PaperLib.Nat.minBrauerChainLength_spec`,
  `PaperLib.Nat.minAddChainLength_le_minBrauerChainLength`,
  `PaperLib.Nat.le_two_pow_minAddChainLength`, `PaperLib.Nat.logb_le_minAddChainLength`:
  attainment and binary-logarithm lower bounds for minimal lengths.
- `PaperLib.Nat.brauer_minBrauerChainLength_two_pow_sub_one`: Brauer's theorem (1939)
  $\ell_*(2^m - 1) \le m - 1 + \ell_*(m)$ for `m ≥ 1`.
- `PaperLib.Nat.exists_additionChain_of_minAddChainLength_le`: padding lemma showing that any `k`
  with $\ell(n) \le k < n$ is realized by an addition chain of length `k` with target `n`.
- `PaperLib.Nat.card_dyadicAdditionChains_eq_sum`,
  `PaperLib.Nat.brauerChainTailCount_le_addChainTailCount`,
  `PaperLib.Nat.addChainTailCount_le_two_pow`,
  `PaperLib.Nat.addChainTailCount_le_exactAddChainCount_of_lt`: dyadic counting identities and
  bounds.
- `PaperLib.Nat.scholzConjecture_iff_one_le`,
  `PaperLib.Nat.minAddChainLength_two_pow_sub_one_le_of_scholz`,
  `PaperLib.Nat.scholzConjecture_zero`, `PaperLib.Nat.scholzConjecture_one`,
  `PaperLib.Nat.minAddChainLength_three`, `PaperLib.Nat.minAddChainLength_five`,
  `PaperLib.Nat.additionChainsTo_three_five_card`, `PaperLib.Nat.minAddChainLength_ten`:
  equivalent `1 ≤ m` formulation and base cases of Scholz's conjecture, and exact small values.

## References

- Alfred Brauer (1939), *On addition chains*, Bull. Amer. Math. Soc.,
  doi:10.1090/s0002-9904-1939-07068-7.
- Paul Erdős (1960), *Remarks on number theory III. On addition chains*, Acta Arith.,
  doi:10.4064/aa-6-1-77-81.
- Anthony A. Gioia, M. Venkata Subbarao, and M. Sugunamma (1962),
  *The Scholz-Brauer problem in addition chains*, Duke Math. J.,
  doi:10.1215/s0012-7094-62-02948-4.
- Edward G. Thurber (1973), *On addition chains $\ell(mn) \le \ell(n) - b$ and lower bounds
  for $c(r)$*, Duke Math. J., doi:10.1215/s0012-7094-73-04085-4.
- Edward G. Thurber (1973), *The Scholz-Brauer problem on addition chains*, Pacific J. Math.,
  doi:10.2140/pjm.1973.49.229.
- Donald E. Knuth (1981), *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*,
  Addison-Wesley.
- Richard K. Guy (2004), *Unsolved Problems in Number Theory*, Springer,
  doi:10.1007/978-0-387-26677-0.
- Neill Michael Clift (2010), *Calculating optimal addition chains*, Computing,
  doi:10.1007/s00607-010-0118-8.

## Tags

addition chain, Brauer chain, star chain, Scholz conjecture, dyadic counting
-/

public section

namespace PaperLib.Nat

/-! ### 1. Addition Chains and Brauer Chains -/

/-- A sequence `a : Fin (k + 1) → ℕ` is an *addition chain* of length `k` if `a 0 = 1`, `a` is
strictly increasing, and each term `a j.succ` is the sum of two earlier terms `a s + a t` with
`s, t ≤ j`. -/
@[expose] def IsAdditionChain {k : ℕ} (a : Fin (k + 1) → ℕ) : Prop :=
  a 0 = 1 ∧ StrictMono a ∧
    ∀ j : Fin k, ∃ s t : Fin (j.1 + 1), a j.succ = a ⟨s.1, by omega⟩ + a ⟨t.1, by omega⟩

/-- Definitional equality for `PaperLib.Nat.IsAdditionChain`. -/
theorem isAdditionChain_def {k : ℕ} (a : Fin (k + 1) → ℕ) :
    IsAdditionChain a =
      (a 0 = 1 ∧ StrictMono a ∧
        ∀ j : Fin k, ∃ s t : Fin (j.1 + 1), a j.succ = a ⟨s.1, by omega⟩ + a ⟨t.1, by omega⟩) :=
  rfl

namespace IsAdditionChain

/-- The initial element of an addition chain is `1`. -/
theorem zero_eq {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) : a 0 = 1 :=
  ha.1

/-- An addition chain is strictly monotone. -/
theorem strictMono {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) : StrictMono a :=
  ha.2.1

/-- Every step of an addition chain is the sum of two earlier terms. -/
theorem step_exists {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) (j : Fin k) :
    ∃ s t : Fin (j.1 + 1), a j.succ = a ⟨s.1, by omega⟩ + a ⟨t.1, by omega⟩ :=
  ha.2.2 j

/-- Every term in an addition chain is strictly positive. -/
theorem pos {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) (i : Fin (k + 1)) :
    0 < a i := by
  have hle : a 0 ≤ a i := ha.strictMono.monotone (Fin.zero_le i)
  rw [ha.zero_eq] at hle
  omega

/-- Every term in an addition chain is at least `1`. -/
theorem one_le {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) (i : Fin (k + 1)) :
    1 ≤ a i :=
  ha.pos i

/-- Each term of an addition chain is at most twice its immediate predecessor. -/
theorem le_two_mul_pred {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) (j : Fin k) :
    a j.succ ≤ 2 * a j.castSucc := by
  obtain ⟨s, t, hst⟩ := ha.step_exists j
  have hs : a ⟨s.1, by omega⟩ ≤ a j.castSucc :=
    ha.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp s.2))
  have ht : a ⟨t.1, by omega⟩ ≤ a j.castSucc :=
    ha.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp t.2))
  omega

/-- The `i`-th term of an addition chain satisfies `a i ≤ 2 ^ i.1`. -/
theorem le_two_pow {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) (i : Fin (k + 1)) :
    a i ≤ 2 ^ i.1 := by
  have hmain : ∀ m (hm : m < k + 1), a ⟨m, hm⟩ ≤ 2 ^ m := by
    intro m
    induction m with
    | zero =>
      intro hm
      change a 0 ≤ 2 ^ 0
      rw [ha.zero_eq]
      norm_num
    | succ m ih =>
      intro hm
      have hpred := ih (by omega)
      let j : Fin k := ⟨m, by omega⟩
      have hdouble := ha.le_two_mul_pred j
      change a ⟨m + 1, hm⟩ ≤ 2 ^ (m + 1)
      have hj : a j.succ = a ⟨m + 1, hm⟩ := rfl
      have hc : a j.castSucc = a ⟨m, by omega⟩ := rfl
      rw [← hj, pow_succ']
      omega
  exact hmain i.1 i.2

/-- When `1 ≤ k`, the second term of an addition chain is `2`. -/
theorem one_eq_two {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) (hk : 1 ≤ k) :
    a ⟨1, by omega⟩ = 2 := by
  obtain ⟨s, t, hst⟩ := ha.step_exists ⟨0, hk⟩
  have hs : s.1 = 0 := Nat.lt_one_iff.mp s.2
  have ht : t.1 = 0 := Nat.lt_one_iff.mp t.2
  have hs0 : (⟨s.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hs
  have ht0 : (⟨t.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext ht
  have h1 : (⟨0, hk⟩ : Fin k).succ = ⟨1, by omega⟩ := rfl
  rw [← h1, hst, hs0, ht0, ha.zero_eq]

/-- Every term of an addition chain satisfies `i.1 + 1 ≤ a i`. -/
theorem ge_add_one {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsAdditionChain a) (i : Fin (k + 1)) :
    i.1 + 1 ≤ a i := by
  have hmain : ∀ m (hm : m < k + 1), m + 1 ≤ a ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      change 1 ≤ a 0
      rw [ha.zero_eq]
    | succ m ih =>
      intro hm
      have hpred := ih (by omega)
      have hlt : a ⟨m, by omega⟩ < a ⟨m + 1, hm⟩ :=
        ha.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      omega
  exact hmain i.1 i.2

end IsAdditionChain

/-- A sequence `a : Fin (k + 1) → ℕ` is a *Brauer chain* (or *star chain*) if it is an addition
chain in which every step adds an earlier term to the immediately preceding term:
`a j.succ = a j.castSucc + a t` for some `t ≤ j`. -/
@[expose] def IsBrauerChain {k : ℕ} (a : Fin (k + 1) → ℕ) : Prop :=
  IsAdditionChain a ∧
    ∀ j : Fin k, ∃ t : Fin (j.1 + 1), a j.succ = a j.castSucc + a ⟨t.1, by omega⟩

/-- Definitional equality for `PaperLib.Nat.IsBrauerChain`. -/
theorem isBrauerChain_def {k : ℕ} (a : Fin (k + 1) → ℕ) :
    IsBrauerChain a =
      (IsAdditionChain a ∧
        ∀ j : Fin k, ∃ t : Fin (j.1 + 1), a j.succ = a j.castSucc + a ⟨t.1, by omega⟩) :=
  rfl

namespace IsBrauerChain

/-- Every Brauer chain is an addition chain. -/
theorem isAdditionChain {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsBrauerChain a) :
    IsAdditionChain a :=
  ha.1

/-- Every step of a Brauer chain adds some earlier term to the immediately preceding term. -/
theorem step_exists {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsBrauerChain a) (j : Fin k) :
    ∃ t : Fin (j.1 + 1), a j.succ = a j.castSucc + a ⟨t.1, by omega⟩ :=
  ha.2 j

/-- Every Brauer chain is strictly monotone. -/
theorem strictMono {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : IsBrauerChain a) : StrictMono a :=
  ha.isAdditionChain.strictMono

/-- Any sequence starting at `1` in which each term equals its predecessor plus an earlier term
automatically satisfies `1 ≤ a i`, `StrictMono a`, and hence `IsBrauerChain a`. -/
theorem of_step_exists {k : ℕ} {a : Fin (k + 1) → ℕ} (h0 : a 0 = 1)
    (hstep : ∀ j : Fin k, ∃ t : Fin (j.1 + 1), a j.succ = a j.castSucc + a ⟨t.1, by omega⟩) :
    IsBrauerChain a := by
  have hpos : ∀ i : Fin (k + 1), 1 ≤ a i := by
    intro ⟨m, hm⟩
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · change 1 ≤ a 0
        omega
      · have hmlt : m < k := Nat.lt_of_succ_lt_succ hm
        obtain ⟨t, ht⟩ := hstep ⟨m, hmlt⟩
        have hm1 : 1 ≤ a ⟨m, Nat.lt_succ_of_lt hmlt⟩ :=
          ih m (Nat.lt_succ_self m) (Nat.lt_succ_of_lt hmlt)
        have hsucc : (⟨m + 1, hm⟩ : Fin (k + 1)) = (⟨m, hmlt⟩ : Fin k).succ := rfl
        have hcast : (⟨m, hmlt⟩ : Fin k).castSucc = ⟨m, Nat.lt_succ_of_lt hmlt⟩ := rfl
        rw [hsucc, ht, hcast]
        omega
  have hmono : StrictMono a := by
    refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
    obtain ⟨t, ht⟩ := hstep j
    have ht1 : 1 ≤ a ⟨t.1, by omega⟩ := hpos ⟨t.1, by omega⟩
    omega
  refine ⟨⟨h0, hmono, fun j ↦ ?_⟩, hstep⟩
  obtain ⟨t, ht⟩ := hstep j
  exact ⟨⟨j.1, Nat.lt_succ_self j.1⟩, t, ht⟩

end IsBrauerChain

/-! ### 2. Bundled Addition Chains and Brauer Extensions -/

/-- A bundled addition chain of length `k`, represented as a sequence `Fin (k + 1) → ℕ`
satisfying `PaperLib.Nat.IsAdditionChain`. -/
@[expose] def AdditionChain (k : ℕ) : Type :=
  {a : Fin (k + 1) → ℕ // IsAdditionChain a}

namespace AdditionChain

/-- The underlying sequence `Fin (k + 1) → ℕ` of a bundled addition chain. -/
@[expose] def val {k : ℕ} (c : AdditionChain k) : Fin (k + 1) → ℕ :=
  Subtype.val c

/-- Construct a bundled addition chain from a sequence `a : Fin (k + 1) → ℕ` and a proof of
`PaperLib.Nat.IsAdditionChain a`. -/
@[expose] def mk {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : IsAdditionChain a) : AdditionChain k :=
  ⟨a, ha⟩

/-- Coercion from `PaperLib.Nat.AdditionChain k` to functions `Fin (k + 1) → ℕ`. -/
instance instFunLike (k : ℕ) : FunLike (AdditionChain k) (Fin (k + 1)) ℕ where
  coe := val
  coe_injective _ _ h := Subtype.ext h

/-- Extensionality for bundled addition chains. -/
@[ext]
theorem ext {k : ℕ} {c₁ c₂ : AdditionChain k} (h : ∀ i, c₁ i = c₂ i) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

/-- Decidable equality on `PaperLib.Nat.AdditionChain k`. -/
instance instDecidableEq (k : ℕ) : DecidableEq (AdditionChain k) :=
  fun c₁ c₂ ↦ decidable_of_iff (∀ i, c₁ i = c₂ i) ⟨fun h ↦ ext h, fun h _ ↦ h ▸ rfl⟩

/-- Coercion of `PaperLib.Nat.AdditionChain.mk a ha` recovers the underlying function `a`. -/
@[simp, grind =]
theorem coe_mk {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : IsAdditionChain a) :
    (mk a ha : Fin (k + 1) → ℕ) = a :=
  rfl

/-- `PaperLib.Nat.AdditionChain.val` coincides with the `FunLike` coercion. -/
@[simp, grind =]
theorem val_eq_coe {k : ℕ} (c : AdditionChain k) : c.val = c :=
  rfl

/-- The underlying sequence of a bundled addition chain satisfies
`PaperLib.Nat.IsAdditionChain`. -/
theorem isAdditionChain {k : ℕ} (c : AdditionChain k) : IsAdditionChain c :=
  c.2

/-- The target (final) element `c (Fin.last k)` of a bundled addition chain of length `k`. -/
@[expose] def target {k : ℕ} (c : AdditionChain k) : ℕ :=
  c (Fin.last k)

/-- Definitional evaluation of `PaperLib.Nat.AdditionChain.target`. -/
@[grind =]
theorem target_def {k : ℕ} (c : AdditionChain k) : c.target = c (Fin.last k) :=
  rfl

/-- The initial term of a bundled addition chain is `1`. -/
theorem zero_eq {k : ℕ} (c : AdditionChain k) : c 0 = 1 :=
  c.isAdditionChain.zero_eq

/-- The target of a bundled addition chain of length `0` is `1`. -/
@[simp, grind =]
theorem target_zero (c : AdditionChain 0) : c.target = 1 := by
  simpa [target_def] using c.zero_eq

/-- A bundled addition chain is strictly monotone. -/
theorem strictMono {k : ℕ} (c : AdditionChain k) : StrictMono c :=
  c.isAdditionChain.strictMono

/-- A bundled addition chain is monotone nondecreasing. -/
theorem monotone {k : ℕ} (c : AdditionChain k) : Monotone c :=
  c.strictMono.monotone

/-- Every term of a bundled addition chain is strictly positive. -/
theorem pos {k : ℕ} (c : AdditionChain k) (i : Fin (k + 1)) : 0 < c i :=
  c.isAdditionChain.pos i

/-- Every term of a bundled addition chain is at least `1`. -/
theorem one_le {k : ℕ} (c : AdditionChain k) (i : Fin (k + 1)) : 1 ≤ c i :=
  c.isAdditionChain.one_le i

/-- Every term of a bundled addition chain is at most its target. -/
theorem le_target {k : ℕ} (c : AdditionChain k) (i : Fin (k + 1)) : c i ≤ c.target :=
  c.monotone (Fin.le_last i)

/-- The `i`-th term of a bundled addition chain satisfies `c i ≤ 2 ^ i.1`. -/
theorem le_two_pow {k : ℕ} (c : AdditionChain k) (i : Fin (k + 1)) : c i ≤ 2 ^ i.1 :=
  c.isAdditionChain.le_two_pow i

/-- The target of a bundled addition chain is strictly positive. -/
theorem pos_target {k : ℕ} (c : AdditionChain k) : 0 < c.target :=
  c.pos (Fin.last k)

/-- The target of a bundled addition chain is at least `1`. -/
theorem one_le_target {k : ℕ} (c : AdditionChain k) : 1 ≤ c.target :=
  c.one_le (Fin.last k)

/-- The target of a bundled addition chain of length `k` is at most `2 ^ k`. -/
theorem target_le_two_pow {k : ℕ} (c : AdditionChain k) : c.target ≤ 2 ^ k := by
  simpa [target_def] using c.le_two_pow (Fin.last k)

/-- Every term of a bundled addition chain satisfies `i.1 + 1 ≤ c i`. -/
theorem ge_add_one {k : ℕ} (c : AdditionChain k) (i : Fin (k + 1)) : i.1 + 1 ≤ c i :=
  c.isAdditionChain.ge_add_one i

/-- The target of a bundled addition chain of length `k` is at least `k + 1`. -/
theorem add_one_le_target {k : ℕ} (c : AdditionChain k) : k + 1 ≤ c.target := by
  simpa [target_def] using c.ge_add_one (Fin.last k)

/-- A bundled addition chain is a *Brauer chain* if its underlying sequence satisfies
`PaperLib.Nat.IsBrauerChain`. -/
@[expose] def IsBrauer {k : ℕ} (c : AdditionChain k) : Prop :=
  IsBrauerChain c

/-- Definitional equality for `PaperLib.Nat.AdditionChain.IsBrauer`. -/
theorem isBrauer_def {k : ℕ} (c : AdditionChain k) : c.IsBrauer = IsBrauerChain c :=
  rfl

/-- Every step of a bundled Brauer chain adds some earlier term to the immediately preceding term.
-/
theorem IsBrauer.step_exists {k : ℕ} {c : AdditionChain k} (hc : c.IsBrauer) (j : Fin k) :
    ∃ t : Fin (j.1 + 1), c j.succ = c j.castSucc + c ⟨t.1, by omega⟩ :=
  IsBrauerChain.step_exists hc j

/-- The trivial increment chain `(1, 2, ..., m)` of length `m - 1` (computing `m` when `m ≥ 1`).
-/
@[expose] def incrementChain (m : ℕ) : AdditionChain (m - 1) :=
  mk (fun j ↦ j.1 + 1)
    (IsBrauerChain.of_step_exists rfl fun j ↦ ⟨0, by simp⟩).isAdditionChain

/-- Evaluation of `PaperLib.Nat.AdditionChain.incrementChain` at index `i`. -/
@[grind =]
theorem apply_incrementChain (m : ℕ) (i : Fin (m - 1 + 1)) :
    incrementChain m i = i.1 + 1 :=
  rfl

/-- For `m ≥ 1`, `PaperLib.Nat.AdditionChain.incrementChain m` computes `m`. -/
theorem target_incrementChain {m : ℕ} (hm : 1 ≤ m) : (incrementChain m).target = m := by
  simp only [target_def, apply_incrementChain, Fin.val_last]
  omega

/-- Every `PaperLib.Nat.AdditionChain.incrementChain m` is a Brauer chain. -/
theorem isBrauer_incrementChain (m : ℕ) : (incrementChain m).IsBrauer :=
  IsBrauerChain.of_step_exists rfl fun j ↦ ⟨0, by simp [apply_incrementChain]⟩

/-- One-step extension of a Brauer chain `c` by appending `c.target + c i`, preserving all
existing terms and the Brauer property. -/
theorem appendBrauer {len : ℕ} (c : AdditionChain len) (hc : c.IsBrauer) (i : Fin (len + 1)) :
    ∃ c' : AdditionChain (len + 1), c'.IsBrauer ∧ c'.target = c.target + c i ∧
      ∀ u : Fin (len + 1), c' ⟨u.1, by omega⟩ = c u := by
  let a : Fin (len + 2) → ℕ := fun u ↦
    if hu : u.1 < len + 1 then c ⟨u.1, hu⟩ else c.target + c i
  have ha_lt : ∀ {u : ℕ} (hu : u < len + 2) (h : u < len + 1),
      a ⟨u, hu⟩ = c ⟨u, h⟩ := fun hu h ↦ by simp only [a, h, ↓reduceDIte]
  have ha_last : a (Fin.last (len + 1)) = c.target + c i := by
    have hnot : ¬ (len + 1) < len + 1 := lt_irrefl _
    simp only [a, Fin.val_last, hnot, ↓reduceDIte]
  have ha0 : a 0 = 1 := by
    change a ⟨0, Nat.zero_lt_succ _⟩ = 1
    rw [ha_lt (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)]
    exact c.zero_eq
  have ha_brauer : IsBrauerChain a := by
    refine IsBrauerChain.of_step_exists ha0 fun j ↦ ?_
    by_cases hj : j.1 < len
    · let j0 : Fin len := ⟨j.1, hj⟩
      obtain ⟨t, ht⟩ := hc.step_exists j0
      refine ⟨t, ?_⟩
      have hj_succ : a j.succ = c j0.succ := ha_lt j.succ.2 (by simp; omega)
      have hj_cast : a j.castSucc = c j0.castSucc := ha_lt j.castSucc.2 (by simp; omega)
      have ht_eq : a ⟨t.1, by omega⟩ = c ⟨t.1, by omega⟩ := ha_lt _ (by omega)
      rw [hj_succ, hj_cast, ht_eq]
      exact ht
    · have hj_eq : j.1 = len := by omega
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      have hj_succ : j.succ = Fin.last (len + 1) := Fin.ext (by simp; omega)
      have hj_cast : a j.castSucc = c.target := by
        have hj_lt : j.castSucc.1 < len + 1 := by
          rw [Fin.val_castSucc]
          omega
        calc
          a j.castSucc = a ⟨j.castSucc.1, j.castSucc.2⟩ := rfl
          _ = c ⟨j.castSucc.1, hj_lt⟩ := ha_lt j.castSucc.2 hj_lt
          _ = c (Fin.last len) :=
            congrArg c (Fin.ext (by rw [Fin.val_castSucc, Fin.val_last, hj_eq]))
          _ = c.target := c.target_def.symm
      have hi_eq : a ⟨i.1, by omega⟩ = c i := ha_lt _ i.2
      rw [hj_succ, ha_last, hj_cast, hi_eq]
  refine ⟨mk a ha_brauer.isAdditionChain, ha_brauer, ?_, ?_⟩
  · simpa [target_def] using ha_last
  · intro u
    simpa using ha_lt (by omega) u.2

/-- Extending a Brauer chain `c` by `d` consecutive doublings yields a Brauer chain of length
`len + d` with target `2 ^ d * c.target`, preserving all terms of `c`. -/
theorem powDoubleBrauer {len : ℕ} (c : AdditionChain len) (hc : c.IsBrauer) (d : ℕ) :
    ∃ c' : AdditionChain (len + d), c'.IsBrauer ∧ c'.target = 2 ^ d * c.target ∧
      ∀ u : Fin (len + 1), c' ⟨u.1, by omega⟩ = c u := by
  induction d with
  | zero =>
    refine ⟨c, hc, by simp, fun _ ↦ rfl⟩
  | succ d ih =>
    obtain ⟨c1, hc1_b, hc1_t, hc1_pres⟩ := ih
    obtain ⟨c2, hc2_b, hc2_t, hc2_pres⟩ := appendBrauer c1 hc1_b (Fin.last (len + d))
    refine ⟨c2, hc2_b, ?_, fun u ↦ ?_⟩
    · rw [hc2_t, ← target_def c1, hc1_t, pow_succ']
      ring
    · rw [hc2_pres ⟨u.1, by omega⟩, hc1_pres u]

end AdditionChain

/-! ### 3. Finite Sets of Addition and Brauer Chains -/

/-- Finiteness of the set of addition chains of length `k` with target `n`. -/
theorem finite_additionChainsTo (k n : ℕ) :
    ({c : AdditionChain k | c.target = n} : Set (AdditionChain k)).Finite := by
  let embed : AdditionChain k → (Fin (k + 1) → Fin (n + 1)) :=
    fun c i ↦ ⟨min (c i) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  refine Set.Finite.of_injOn (f := embed) (t := Set.univ) (fun _ _ ↦ trivial) ?_ Set.finite_univ
  intro c₁ hc₁ c₂ hc₂ h
  ext i
  have hi := congrArg (fun f ↦ (f i).1) h
  dsimp only [embed] at hi
  have h1 : c₁ i ≤ n := (c₁.le_target i).trans_eq hc₁
  have h2 : c₂ i ≤ n := (c₂.le_target i).trans_eq hc₂
  rwa [min_eq_left h1, min_eq_left h2] at hi

/-- The finite set of all addition chains of length `k` with target `n`. -/
noncomputable def additionChainsTo (k n : ℕ) : Finset (AdditionChain k) :=
  (finite_additionChainsTo k n).toFinset

/-- Membership characterization for `PaperLib.Nat.additionChainsTo`. -/
@[simp, grind =]
theorem mem_additionChainsTo_iff {k n : ℕ} {c : AdditionChain k} :
    c ∈ additionChainsTo k n ↔ c.target = n :=
  Set.Finite.mem_toFinset _

/-- Finiteness of the set of Brauer chains of length `k` with target `n`. -/
theorem finite_brauerChainsTo (k n : ℕ) :
    ({c : AdditionChain k | c.IsBrauer ∧ c.target = n} : Set (AdditionChain k)).Finite :=
  (finite_additionChainsTo k n).subset fun _ hc ↦ hc.2

/-- The finite set of all Brauer chains of length `k` with target `n`. -/
noncomputable def brauerChainsTo (k n : ℕ) : Finset (AdditionChain k) :=
  (finite_brauerChainsTo k n).toFinset

/-- Membership characterization for `PaperLib.Nat.brauerChainsTo`. -/
@[simp, grind =]
theorem mem_brauerChainsTo_iff {k n : ℕ} {c : AdditionChain k} :
    c ∈ brauerChainsTo k n ↔ c.IsBrauer ∧ c.target = n :=
  Set.Finite.mem_toFinset _

/-- Every Brauer chain of length `k` with target `n` is an addition chain of length `k` with
target `n`. -/
theorem brauerChainsTo_subset_additionChainsTo (k n : ℕ) :
    brauerChainsTo k n ⊆ additionChainsTo k n := by
  intro c hc
  rw [mem_additionChainsTo_iff]
  exact (mem_brauerChainsTo_iff.mp hc).2

/-- Every positive integer `n ≥ 1` is realized by the trivial Brauer chain
`1, 2, ..., n` of length `n - 1`. -/
theorem exists_brauerChain_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : AdditionChain (n - 1), c.IsBrauer ∧ c.target = n :=
  ⟨AdditionChain.incrementChain n, AdditionChain.isBrauer_incrementChain n,
    AdditionChain.target_incrementChain hn⟩

/-! ### 4. Minimal Addition-Chain and Brauer-Chain Lengths -/

/-- The minimal length $\ell(n)$ of an addition chain with target `n` (defaulting to `0` when
`n = 0`). -/
noncomputable def minAddChainLength (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ c : AdditionChain k, c.target = n}

/-- Definitional equality for `PaperLib.Nat.minAddChainLength`. -/
theorem minAddChainLength_def (n : ℕ) :
    minAddChainLength n = sInf {k : ℕ | ∃ c : AdditionChain k, c.target = n} := by
  rfl

/-- For `n ≥ 1`, there exists an addition chain of length `PaperLib.Nat.minAddChainLength n` with
target `n`. -/
theorem minAddChainLength_spec {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : AdditionChain (minAddChainLength n), c.target = n := by
  obtain ⟨c, _, hc⟩ := exists_brauerChain_of_pos hn
  exact Nat.sInf_mem (s := {k : ℕ | ∃ c : AdditionChain k, c.target = n}) ⟨n - 1, c, hc⟩

/-- If `c` is an addition chain of length `k` with target `n`, then
`PaperLib.Nat.minAddChainLength n ≤ k`. -/
theorem minAddChainLength_le_of_target {k n : ℕ} {c : AdditionChain k} (hc : c.target = n) :
    minAddChainLength n ≤ k :=
  Nat.sInf_le ⟨c, hc⟩

/-- For `n ≥ 1`, `m ≤ PaperLib.Nat.minAddChainLength n` holds if and only if every addition chain
with target `n` has length at least `m`. -/
theorem le_minAddChainLength_iff {n m : ℕ} (hn : 1 ≤ n) :
    m ≤ minAddChainLength n ↔ ∀ k, (∃ c : AdditionChain k, c.target = n) → m ≤ k := by
  obtain ⟨c₀, _, hc₀⟩ := exists_brauerChain_of_pos hn
  exact ⟨fun h _ hk ↦ h.trans (Nat.sInf_le hk),
    fun h ↦ le_csInf ⟨n - 1, c₀, hc₀⟩ h⟩

/-- The minimal length $\ell_*(n)$ of a Brauer chain with target `n` (defaulting to `0` when
`n = 0`). -/
noncomputable def minBrauerChainLength (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ c : AdditionChain k, c.IsBrauer ∧ c.target = n}

/-- Definitional equality for `PaperLib.Nat.minBrauerChainLength`. -/
theorem minBrauerChainLength_def (n : ℕ) :
    minBrauerChainLength n = sInf {k : ℕ | ∃ c : AdditionChain k, c.IsBrauer ∧ c.target = n} := by
  rfl

/-- For `n ≥ 1`, there exists a Brauer chain of length `PaperLib.Nat.minBrauerChainLength n`
with target `n`. -/
theorem minBrauerChainLength_spec {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : AdditionChain (minBrauerChainLength n), c.IsBrauer ∧ c.target = n :=
  Nat.sInf_mem (s := {k : ℕ | ∃ c : AdditionChain k, c.IsBrauer ∧ c.target = n})
    ⟨n - 1, exists_brauerChain_of_pos hn⟩

/-- If `c` is a Brauer chain of length `k` with target `n`, then
`PaperLib.Nat.minBrauerChainLength n ≤ k`. -/
theorem minBrauerChainLength_le_of_target {k n : ℕ} {c : AdditionChain k} (hb : c.IsBrauer)
    (hc : c.target = n) : minBrauerChainLength n ≤ k :=
  Nat.sInf_le ⟨c, hb, hc⟩

/-- For `n ≥ 1`, `m ≤ PaperLib.Nat.minBrauerChainLength n` holds if and only if every Brauer chain
with target `n` has length at least `m`. -/
theorem le_minBrauerChainLength_iff {n m : ℕ} (hn : 1 ≤ n) :
    m ≤ minBrauerChainLength n ↔
      ∀ k, (∃ c : AdditionChain k, c.IsBrauer ∧ c.target = n) → m ≤ k :=
  ⟨fun h _ hk ↦ h.trans (Nat.sInf_le hk),
    fun h ↦ le_csInf ⟨n - 1, exists_brauerChain_of_pos hn⟩ h⟩

/-- Every Brauer chain is an addition chain, so $\ell(n) \le \ell_*(n)$ for all `n`. -/
theorem minAddChainLength_le_minBrauerChainLength (n : ℕ) :
    minAddChainLength n ≤ minBrauerChainLength n := by
  by_cases hn : 1 ≤ n
  · obtain ⟨c, _, hc⟩ := minBrauerChainLength_spec hn
    exact minAddChainLength_le_of_target hc
  · have hn0 : n = 0 := by omega
    subst hn0
    have hzero : minAddChainLength 0 = 0 := by
      have hempty : {k : ℕ | ∃ c : AdditionChain k, c.target = 0} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro c hc
        have := c.pos_target
        omega
      rw [minAddChainLength_def, hempty, Nat.sInf_empty]
    omega

/-- For `n ≥ 1`, `PaperLib.Nat.minBrauerChainLength n ≤ n - 1`. -/
theorem minBrauerChainLength_le_sub_one {n : ℕ} (hn : 1 ≤ n) :
    minBrauerChainLength n ≤ n - 1 := by
  obtain ⟨c, hb, hc⟩ := exists_brauerChain_of_pos hn
  exact minBrauerChainLength_le_of_target hb hc

/-- For `n ≥ 1`, `PaperLib.Nat.minAddChainLength n ≤ n - 1`. -/
theorem minAddChainLength_le_sub_one {n : ℕ} (hn : 1 ≤ n) :
    minAddChainLength n ≤ n - 1 :=
  (minAddChainLength_le_minBrauerChainLength n).trans (minBrauerChainLength_le_sub_one hn)

/-- For `n ≥ 1`, `n ≤ 2 ^ PaperLib.Nat.minAddChainLength n`. -/
theorem le_two_pow_minAddChainLength {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ minAddChainLength n := by
  obtain ⟨c, hc⟩ := minAddChainLength_spec hn
  calc
    n = c.target := hc.symm
    _ ≤ 2 ^ minAddChainLength n := c.target_le_two_pow

/-- For `n ≥ 1`, `Real.logb 2 n ≤ PaperLib.Nat.minAddChainLength n`. -/
theorem logb_le_minAddChainLength {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 n ≤ minAddChainLength n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hn_pos, Real.rpow_natCast]
  exact_mod_cast le_two_pow_minAddChainLength hn

/-- `PaperLib.Nat.minAddChainLength 1 = 0`. -/
theorem minAddChainLength_one : minAddChainLength 1 = 0 :=
  Nat.eq_zero_of_le_zero (minAddChainLength_le_sub_one (le_refl 1))

/-- `PaperLib.Nat.minAddChainLength 2 = 1`. -/
theorem minAddChainLength_two : minAddChainLength 2 = 1 := by
  have hle : minAddChainLength 2 ≤ 1 := minAddChainLength_le_sub_one (by omega)
  have hge : 1 ≤ minAddChainLength 2 := by
    have hpow := le_two_pow_minAddChainLength (n := 2) (by omega)
    by_contra hlt
    have hzero : minAddChainLength 2 = 0 := by omega
    rw [hzero] at hpow
    norm_num at hpow
  omega

/-! ### 5. Brauer's Theorem on $2^m - 1$ -/

private structure BrauerPrefix {ℓ : ℕ} (c : AdditionChain ℓ) (r : ℕ) (hr : r ≤ ℓ) where
  len : ℕ
  len_eq : len = c ⟨r, Nat.lt_succ_of_le hr⟩ - 1 + r
  chain : AdditionChain len
  isBrauer : chain.IsBrauer
  mem_pow : ∀ (s : ℕ) (hs : s ≤ r),
    ∃ idx : Fin (len + 1), chain idx = 2 ^ c ⟨s, Nat.lt_succ_of_le (hs.trans hr)⟩ - 1
  target_eq : chain.target = 2 ^ c ⟨r, Nat.lt_succ_of_le hr⟩ - 1

private noncomputable def brauerPrefixZero {ℓ : ℕ} (c : AdditionChain ℓ) :
    BrauerPrefix c 0 (Nat.zero_le ℓ) where
  len := 0
  len_eq := by
    have h0 : c ⟨0, Nat.zero_lt_succ ℓ⟩ = 1 := c.zero_eq
    rw [h0]
  chain := AdditionChain.incrementChain 1
  isBrauer := AdditionChain.isBrauer_incrementChain 1
  mem_pow s hs := by
    obtain rfl : s = 0 := Nat.le_zero.mp hs
    have h0 : c ⟨0, Nat.zero_lt_succ ℓ⟩ = 1 := c.zero_eq
    refine ⟨0, ?_⟩
    rw [AdditionChain.apply_incrementChain, h0]
    norm_num
  target_eq := by
    have h0 : c ⟨0, Nat.zero_lt_succ ℓ⟩ = 1 := c.zero_eq
    rw [AdditionChain.target_incrementChain le_rfl, h0]
    norm_num

private noncomputable def brauerPrefixSucc {ℓ : ℕ} {c : AdditionChain ℓ} (hc : c.IsBrauer)
    {r : ℕ} (hr : r < ℓ) (P : BrauerPrefix c r hr.le) :
    BrauerPrefix c (r + 1) hr :=
  let ir : Fin ℓ := ⟨r, hr⟩
  let t_step := (hc.step_exists ir).choose
  let ht_step := (hc.step_exists ir).choose_spec
  let d := c ⟨t_step.1, by omega⟩
  let hpow := AdditionChain.powDoubleBrauer P.chain P.isBrauer d
  let b₁ := hpow.choose
  let hb₁_b := hpow.choose_spec.1
  let hb₁_t := hpow.choose_spec.2.1
  let hb₁_pres := hpow.choose_spec.2.2
  let hidx_ex := P.mem_pow t_step.1 (Nat.lt_succ_iff.mp t_step.2)
  let idx_j : Fin (P.len + 1) := hidx_ex.choose
  let happ := AdditionChain.appendBrauer b₁ hb₁_b ⟨idx_j.1, by omega⟩
  let b₂ := happ.choose
  let hb₂_b := happ.choose_spec.1
  let hb₂_t := happ.choose_spec.2.1
  let hb₂_pres := happ.choose_spec.2.2
  have hstep_eq : c ⟨r + 1, Nat.lt_succ_of_le hr⟩ = c ⟨r, Nat.lt_succ_of_le hr.le⟩ + d :=
    ht_step
  have hlen : P.len + d + 1 = c ⟨r + 1, Nat.lt_succ_of_le hr⟩ - 1 + (r + 1) := by
    have hr1 : 1 ≤ c ⟨r, Nat.lt_succ_of_le hr.le⟩ := c.one_le _
    rw [P.len_eq, hstep_eq]
    omega
  have hb₂_target : b₂.target = 2 ^ c ⟨r + 1, Nat.lt_succ_of_le hr⟩ - 1 := by
    have hidx_val : P.chain idx_j = 2 ^ d - 1 := hidx_ex.choose_spec
    rw [hb₂_t, hb₁_t, P.target_eq, hb₁_pres idx_j, hidx_val, hstep_eq]
    have ha_pos : 1 ≤ 2 ^ c ⟨r, Nat.lt_succ_of_le hr.le⟩ := Nat.one_le_two_pow
    have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have had_pos : 1 ≤ 2 ^ (c ⟨r, Nat.lt_succ_of_le hr.le⟩ + d) := Nat.one_le_two_pow
    zify [ha_pos, hd_pos, had_pos]
    rw [pow_add]
    ring
  { len := P.len + d + 1
    len_eq := hlen
    chain := b₂
    isBrauer := hb₂_b
    mem_pow := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hslt
      · refine ⟨Fin.last (P.len + d + 1), ?_⟩
        simpa [AdditionChain.target_def] using hb₂_target
      · have hsle : s ≤ r := Nat.lt_succ_iff.mp hslt
        obtain ⟨idx, hidx_val⟩ := P.mem_pow s hsle
        refine ⟨⟨idx.1, by omega⟩, ?_⟩
        rw [hb₂_pres ⟨idx.1, by omega⟩, hb₁_pres idx, hidx_val]
    target_eq := hb₂_target }

private noncomputable def brauerPrefixAt {ℓ : ℕ} {c : AdditionChain ℓ} (hc : c.IsBrauer) :
    ∀ (r : ℕ) (hr : r ≤ ℓ), BrauerPrefix c r hr
  | 0, _ => brauerPrefixZero c
  | r + 1, hr => brauerPrefixSucc hc hr (brauerPrefixAt hc r (Nat.le_of_lt hr))

/-- **Brauer's theorem (1939)**: for every integer `m ≥ 1`, the minimal Brauer chain length
satisfies
`PaperLib.Nat.minBrauerChainLength (2 ^ m - 1) ≤ m - 1 + PaperLib.Nat.minBrauerChainLength m`. -/
theorem brauer_minBrauerChainLength_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    minBrauerChainLength (2 ^ m - 1) ≤ m - 1 + minBrauerChainLength m := by
  obtain ⟨c, hc, hct⟩ := minBrauerChainLength_spec hm
  let P := brauerPrefixAt hc (minBrauerChainLength m) le_rfl
  have hlast : (⟨minBrauerChainLength m, Nat.lt_succ_of_le le_rfl⟩ :
      Fin (minBrauerChainLength m + 1)) = Fin.last (minBrauerChainLength m) := rfl
  have hlen : P.len = m - 1 + minBrauerChainLength m := by
    rw [P.len_eq, hlast, ← AdditionChain.target_def, hct]
  have htgt : P.chain.target = 2 ^ m - 1 := by
    rw [P.target_eq, hlast, ← AdditionChain.target_def, hct]
  exact hlen ▸ minBrauerChainLength_le_of_target P.isBrauer htgt

/-! ### 6. Padding Lemma -/

private lemma insertNat_additionChain {len x : ℕ} (c : AdditionChain len) (p r : Fin (len + 1))
    (hr0 : r ≠ 0) (hp : c p = x - 1) (hx2 : 2 ≤ x) (hp_lt_r : p.1 < r.1)
    (hlt_r : ∀ i : Fin (len + 1), i.1 < r.1 → c i < x)
    (hge_r : ∀ i : Fin (len + 1), r.1 ≤ i.1 → x < c i) :
    ∃ c' : AdditionChain (len + 1), c'.target = c.target := by
  have hr_lt : r.1 < len + 1 := r.2
  let a : Fin (len + 2) → ℕ := fun i ↦
    if _ : i.1 < r.1 then c ⟨i.1, by omega⟩
    else if _ : i.1 = r.1 then x
    else c ⟨i.1 - 1, by omega⟩
  have ha_lt : ∀ {i : ℕ} (hi : i < len + 2) (hir : i < r.1),
      a ⟨i, hi⟩ = c ⟨i, by omega⟩ := fun hi hir ↦ by simp only [a, hir, ↓reduceDIte]
  have ha_eq : ∀ (hr : r.1 < len + 2), a ⟨r.1, hr⟩ = x := fun hr ↦ by
    simp only [a, lt_irrefl, ↓reduceDIte]
  have ha_gt : ∀ {i : ℕ} (hi : i < len + 2) (_hir : r.1 < i),
      a ⟨i, hi⟩ = c ⟨i - 1, by omega⟩ := by
    intro i hi hir
    have h1 : ¬ i < r.1 := by omega
    have h2 : i ≠ r.1 := by omega
    simp only [a, h1, ↓reduceDIte, h2]
  have ha0 : a 0 = 1 := by
    have h0r : 0 < r.1 := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
    change a ⟨0, Nat.zero_lt_succ _⟩ = 1
    rw [ha_lt (Nat.zero_lt_succ _) h0r]
    exact c.zero_eq
  have ha_mono : StrictMono a := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    rcases lt_trichotomy i.1 r.1 with hi | hi | hi
    · rcases lt_trichotomy j.1 r.1 with hj | hj | hj
      · rw [show i = ⟨i.1, i.2⟩ from rfl, ha_lt i.2 hi,
          show j = ⟨j.1, j.2⟩ from rfl, ha_lt j.2 hj]
        exact c.strictMono (Fin.mk_lt_mk.mpr hij')
      · rw [show i = ⟨i.1, i.2⟩ from rfl, ha_lt i.2 hi,
          show j = ⟨r.1, by omega⟩ from Fin.ext hj, ha_eq _]
        exact hlt_r ⟨i.1, by omega⟩ hi
      · rw [show i = ⟨i.1, i.2⟩ from rfl, ha_lt i.2 hi,
          show j = ⟨j.1, j.2⟩ from rfl, ha_gt j.2 hj]
        exact (hlt_r ⟨i.1, by omega⟩ hi).trans (hge_r ⟨j.1 - 1, by omega⟩ (by dsimp; omega))
    · have hj : r.1 < j.1 := by omega
      rw [show i = ⟨r.1, by omega⟩ from Fin.ext hi, ha_eq _,
        show j = ⟨j.1, j.2⟩ from rfl, ha_gt j.2 hj]
      exact hge_r ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
    · have hj : r.1 < j.1 := by omega
      rw [show i = ⟨i.1, i.2⟩ from rfl, ha_gt i.2 hi,
        show j = ⟨j.1, j.2⟩ from rfl, ha_gt j.2 hj]
      exact c.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have ha_step : ∀ j : Fin (len + 1),
      ∃ s t : Fin (j.1 + 1), a j.succ = a ⟨s.1, by omega⟩ + a ⟨t.1, by omega⟩ := by
    intro j
    have hj_bound : j.1 < len + 1 := j.2
    rcases lt_trichotomy (j.1 + 1) r.1 with hj | hj | hj
    · have hj_lt : j.1 < len := by omega
      obtain ⟨s₀, t₀, hst⟩ := c.isAdditionChain.step_exists ⟨j.1, hj_lt⟩
      have hs₀ : s₀.1 < j.1 + 1 := s₀.2
      have ht₀ : t₀.1 < j.1 + 1 := t₀.2
      refine ⟨s₀, t₀, ?_⟩
      have hsucc : a j.succ = c ⟨j.1 + 1, by omega⟩ := ha_lt j.succ.2 hj
      have hs : a ⟨s₀.1, by omega⟩ = c ⟨s₀.1, by omega⟩ := ha_lt _ (by omega)
      have ht : a ⟨t₀.1, by omega⟩ = c ⟨t₀.1, by omega⟩ := ha_lt _ (by omega)
      rw [hsucc, hs, ht]
      exact hst
    · refine ⟨⟨p.1, by omega⟩, 0, ?_⟩
      have hsucc : a j.succ = x := by
        rw [show j.succ = ⟨r.1, by omega⟩ from Fin.ext hj]
        exact ha_eq _
      have hp_a : a ⟨p.1, by omega⟩ = c p := ha_lt _ hp_lt_r
      have h0_a : a ⟨(0 : Fin (j.1 + 1)).1, by omega⟩ = a 0 := rfl
      rw [hsucc, hp_a, h0_a, ha0, hp]
      omega
    · have hj1 : 1 ≤ j.1 := by omega
      have hj_lt : j.1 - 1 < len := by omega
      obtain ⟨s₀, t₀, hst⟩ := c.isAdditionChain.step_exists ⟨j.1 - 1, hj_lt⟩
      let shift : Fin ((j.1 - 1) + 1) → Fin (j.1 + 1) := fun u ↦
        if _ : u.1 < r.1 then ⟨u.1, by omega⟩ else ⟨u.1 + 1, by omega⟩
      have hshift : ∀ u : Fin ((j.1 - 1) + 1),
          a ⟨(shift u).1, by omega⟩ = c ⟨u.1, by omega⟩ := by
        intro u
        by_cases hu : u.1 < r.1
        · simp only [shift, hu, ↓reduceDIte]
          exact ha_lt _ hu
        · simp only [shift, hu, ↓reduceDIte]
          rw [ha_gt _ (by omega)]
          rfl
      refine ⟨shift s₀, shift t₀, ?_⟩
      have hsucc : a j.succ = c ⟨j.1, by omega⟩ := by
        rw [show j.succ = ⟨j.1 + 1, by omega⟩ from rfl, ha_gt _ hj]
        rfl
      have hfst : (⟨(⟨j.1 - 1, hj_lt⟩ : Fin len).succ.1, by omega⟩ : Fin (len + 1)) =
          ⟨j.1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hsucc, hshift s₀, hshift t₀, ← hfst]
      exact hst
  have ha : IsAdditionChain a := ⟨ha0, ha_mono, ha_step⟩
  refine ⟨AdditionChain.mk a ha, ?_⟩
  rw [AdditionChain.target_def, AdditionChain.coe_mk]
  have hlast : r.1 < len + 1 := by omega
  rw [show Fin.last (len + 1) = ⟨len + 1, Nat.lt_succ_self _⟩ from rfl,
    ha_gt (Nat.lt_succ_self _) hlast]
  rfl

private lemma exists_succ_additionChain_of_lt {len n : ℕ} (c : AdditionChain len)
    (hc : c.target = n) (hlt : len + 1 < n) :
    ∃ c' : AdditionChain (len + 1), c'.target = n := by
  let S : Finset ℕ := Finset.Icc 1 n \ Finset.univ.image c
  have himg_sub : Finset.univ.image c ⊆ Finset.Icc 1 n := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_Icc]
    exact ⟨c.ge_add_one i |>.trans' (by omega), (c.le_target i).trans_eq hc⟩
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos]
    have hcard_Icc : (Finset.Icc 1 n).card = n := by simp
    have hcard_img : (Finset.univ.image c).card = len + 1 := by
      rw [Finset.card_image_of_injective _ c.strictMono.injective, Finset.card_fin]
    rw [Finset.card_sdiff_of_subset himg_sub, hcard_Icc, hcard_img]
    omega
  let x := S.min' hS_ne
  have hxS : x ∈ S := Finset.min'_mem S hS_ne
  have hxIcc : x ∈ Finset.Icc 1 n := (Finset.mem_sdiff.mp hxS).1
  have hx_not_img : x ∉ Finset.univ.image c := (Finset.mem_sdiff.mp hxS).2
  have hx_ne : ∀ i : Fin (len + 1), c i ≠ x := fun i hi ↦
    hx_not_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  have hx_ge1 : 1 ≤ x := (Finset.mem_Icc.mp hxIcc).1
  have hx_le : x ≤ n := (Finset.mem_Icc.mp hxIcc).2
  have hx_ne1 : x ≠ 1 := fun h1 ↦ hx_ne 0 (c.zero_eq.trans h1.symm)
  have hx_ge2 : 2 ≤ x := by omega
  have hx_lt_n : x < n := by
    have hne : x ≠ n := fun hn ↦ hx_ne (Fin.last len) (hc.trans hn.symm)
    omega
  have hpred_mem : x - 1 ∈ Finset.univ.image c := by
    by_contra hnot
    have hpredS : x - 1 ∈ S := Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩
    have hle := Finset.min'_le S (x - 1) hpredS
    change x ≤ x - 1 at hle
    omega
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hpred_mem
  let upper : Finset (Fin (len + 1)) := Finset.univ.filter (fun i ↦ x < c i)
  have hupper_ne : upper.Nonempty := by
    refine ⟨Fin.last len, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [← hc] at hx_lt_n
  let r : Fin (len + 1) := upper.min' hupper_ne
  have hr_gt : x < c r := (Finset.mem_filter.mp (Finset.min'_mem upper hupper_ne)).2
  have hr_ne0 : r ≠ 0 := by
    intro h0
    rw [h0, c.zero_eq] at hr_gt
    omega
  have hlt_r : ∀ i : Fin (len + 1), i.1 < r.1 → c i < x := by
    intro i hi
    have hnot : i ∉ upper := fun hmem ↦
      Nat.not_le_of_gt hi (Fin.mk_le_mk.mp (Finset.min'_le upper i hmem))
    have hle : c i ≤ x := by
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      exact hnot (Finset.mem_univ i)
    have hne := hx_ne i
    omega
  have hge_r : ∀ i : Fin (len + 1), r.1 ≤ i.1 → x < c i :=
    fun i hi ↦ lt_of_lt_of_le hr_gt (c.monotone (Fin.mk_le_mk.mpr hi))
  have hp_lt_r : p.1 < r.1 := by
    by_contra hge
    have hp_ge : r.1 ≤ p.1 := Nat.le_of_not_lt hge
    have hgt := hge_r p hp_ge
    omega
  obtain ⟨c', hc'⟩ := insertNat_additionChain c p r hr_ne0 hp hx_ge2 hp_lt_r hlt_r hge_r
  exact ⟨c', hc'.trans hc⟩

/-- **Padding lemma**: for every `n ≥ 1` and every `k` with
`PaperLib.Nat.minAddChainLength n ≤ k < n`, there exists an addition chain of length `k` with
target `n`. -/
theorem exists_additionChain_of_minAddChainLength_le {n k : ℕ} (hn : 1 ≤ n)
    (hle : minAddChainLength n ≤ k) (hlt : k < n) :
    ∃ c : AdditionChain k, c.target = n := by
  have hstep : ∀ d len, len + d < n → (∃ c : AdditionChain len, c.target = n) →
      ∃ c : AdditionChain (len + d), c.target = n := by
    intro d
    induction d with
    | zero =>
      intro len _ hc
      exact hc
    | succ d ih =>
      intro len hlen hc
      obtain ⟨c, hc_target⟩ := ih len (by omega) hc
      exact exists_succ_additionChain_of_lt c hc_target (by omega)
  have hres := hstep (k - minAddChainLength n) (minAddChainLength n) (by omega)
    (minAddChainLength_spec hn)
  rwa [Nat.add_sub_cancel' hle] at hres

/-! ### 7. Dyadic Counting Functions -/

/-- The count $F(m, r)$ of integers `n ∈ [2 ^ m, 2 ^ (m + 1))` with
`PaperLib.Nat.minAddChainLength n ≤ m + r`. -/
noncomputable def addChainTailCount (m r : ℕ) : ℕ :=
  ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n ↦ minAddChainLength n ≤ m + r)).card

/-- Definitional equality for `PaperLib.Nat.addChainTailCount`. -/
theorem addChainTailCount_def (m r : ℕ) :
    addChainTailCount m r =
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n ↦ minAddChainLength n ≤ m + r)).card := by
  rfl

/-- The count $F_*(m, r)$ of integers `n ∈ [2 ^ m, 2 ^ (m + 1))` with
`PaperLib.Nat.minBrauerChainLength n ≤ m + r`. -/
noncomputable def brauerChainTailCount (m r : ℕ) : ℕ :=
  ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n ↦ minBrauerChainLength n ≤ m + r)).card

/-- Definitional equality for `PaperLib.Nat.brauerChainTailCount`. -/
theorem brauerChainTailCount_def (m r : ℕ) :
    brauerChainTailCount m r =
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun n ↦ minBrauerChainLength n ≤ m + r)).card := by
  rfl

/-- The finite set of all addition chains of length `k` whose target lies in the dyadic interval
`[2 ^ m, 2 ^ (m + 1))`. -/
noncomputable def dyadicAdditionChains (k m : ℕ) : Finset (AdditionChain k) :=
  (Finset.Ico (2 ^ m) (2 ^ (m + 1))).biUnion (additionChainsTo k)

/-- Definitional equality for `PaperLib.Nat.dyadicAdditionChains`. -/
theorem dyadicAdditionChains_def (k m : ℕ) :
    dyadicAdditionChains k m =
      (Finset.Ico (2 ^ m) (2 ^ (m + 1))).biUnion (additionChainsTo k) := by
  rfl

/-- Membership characterization for `PaperLib.Nat.dyadicAdditionChains`. -/
@[simp, grind =]
theorem mem_dyadicAdditionChains_iff {k m : ℕ} {c : AdditionChain k} :
    c ∈ dyadicAdditionChains k m ↔ 2 ^ m ≤ c.target ∧ c.target < 2 ^ (m + 1) := by
  simp only [dyadicAdditionChains, Finset.mem_biUnion, Finset.mem_Ico, mem_additionChainsTo_iff]
  constructor
  · rintro ⟨n, ⟨hlo, hhi⟩, rfl⟩
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨c.target, ⟨hlo, hhi⟩, rfl⟩

/-- The cardinality of `PaperLib.Nat.dyadicAdditionChains k m` equals the sum of
`(PaperLib.Nat.additionChainsTo k n).card` over `n ∈ [2 ^ m, 2 ^ (m + 1))`. -/
theorem card_dyadicAdditionChains_eq_sum (k m : ℕ) :
    (dyadicAdditionChains k m).card =
      ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (additionChainsTo k n).card := by
  rw [dyadicAdditionChains_def, Finset.card_biUnion]
  intro n₁ _ n₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_additionChainsTo_iff] at hc₁ hc₂
  exact hne (hc₁.symm.trans hc₂)

/-- The count $G(m, r)$ of addition chains of length `m + r` whose target lies in the dyadic
interval `[2 ^ m, 2 ^ (m + 1))`. -/
noncomputable def exactAddChainCount (m r : ℕ) : ℕ :=
  (dyadicAdditionChains (m + r) m).card

/-- Definitional equality for `PaperLib.Nat.exactAddChainCount`. -/
theorem exactAddChainCount_def (m r : ℕ) :
    exactAddChainCount m r = (dyadicAdditionChains (m + r) m).card := by
  rfl

/-- Since $\ell(n) \le \ell_*(n)$, we have $F_*(m, r) \le F(m, r)$. -/
theorem brauerChainTailCount_le_addChainTailCount (m r : ℕ) :
    brauerChainTailCount m r ≤ addChainTailCount m r := by
  rw [brauerChainTailCount_def, addChainTailCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, (minAddChainLength_le_minBrauerChainLength n).trans hn.2⟩

/-- The tail count $F(m, r)$ is bounded above by the dyadic interval length `2 ^ m`. -/
theorem addChainTailCount_le_two_pow (m r : ℕ) : addChainTailCount m r ≤ 2 ^ m := by
  rw [addChainTailCount_def]
  calc
    ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n ↦ minAddChainLength n ≤ m + r)).card
      ≤ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card := Finset.card_filter_le _ _
    _ = 2 ^ m := by
      rw [Nat.card_Ico, pow_succ']
      omega

/-- Whenever `m + r < 2 ^ m`, the padding lemma implies $F(m, r) \le G(m, r)$. -/
theorem addChainTailCount_le_exactAddChainCount_of_lt {m r : ℕ} (h : m + r < 2 ^ m) :
    addChainTailCount m r ≤ exactAddChainCount m r := by
  let S := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun n ↦ minAddChainLength n ≤ m + r)
  calc
    addChainTailCount m r = S.card := rfl
    _ = ∑ _n ∈ S, 1 := by simp
    _ ≤ ∑ n ∈ S, (additionChainsTo (m + r) n).card := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnIco : n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := (Finset.mem_filter.mp hn).1
      have hlen : minAddChainLength n ≤ m + r := (Finset.mem_filter.mp hn).2
      have hn_ge : 2 ^ m ≤ n := (Finset.mem_Ico.mp hnIco).1
      have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      obtain ⟨c, hc⟩ := exists_additionChain_of_minAddChainLength_le (by omega) hlen (by omega)
      exact Finset.card_pos.mpr ⟨c, mem_additionChainsTo_iff.mpr hc⟩
    _ ≤ ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (additionChainsTo (m + r) n).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = exactAddChainCount m r := by
      rw [exactAddChainCount_def, card_dyadicAdditionChains_eq_sum]

/-! ### 8. Scholz's Conjecture and Concrete Examples -/

/-- **Scholz's conjecture** (1937): for every `n : ℕ`,
`PaperLib.Nat.minAddChainLength (2 ^ (n + 1) - 1) ≤ n + PaperLib.Nat.minAddChainLength (n + 1)`. -/
@[expose] def ScholzConjecture : Prop :=
  ∀ n : ℕ, minAddChainLength (2 ^ (n + 1) - 1) ≤ n + minAddChainLength (n + 1)

/-- Definitional equality for `PaperLib.Nat.ScholzConjecture`. -/
theorem scholzConjecture_def :
    ScholzConjecture =
      (∀ n : ℕ, minAddChainLength (2 ^ (n + 1) - 1) ≤ n + minAddChainLength (n + 1)) :=
  rfl

/-- Equivalent `1 ≤ m` formulation of `PaperLib.Nat.ScholzConjecture`. -/
theorem scholzConjecture_iff_one_le :
    ScholzConjecture ↔
      ∀ m : ℕ, 1 ≤ m → minAddChainLength (2 ^ m - 1) ≤ m - 1 + minAddChainLength m := by
  constructor
  · intro h m hm
    have hm0 : m ≠ 0 := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    simpa using h n
  · intro h n
    simpa using h (n + 1) (Nat.succ_pos n)

/-- Conditional consequence of `PaperLib.Nat.ScholzConjecture` for `m ≥ 1`. -/
theorem minAddChainLength_two_pow_sub_one_le_of_scholz (hS : ScholzConjecture) {m : ℕ}
    (hm : 1 ≤ m) :
    minAddChainLength (2 ^ m - 1) ≤ m - 1 + minAddChainLength m :=
  scholzConjecture_iff_one_le.mp hS m hm

private def chain123 : AdditionChain 2 :=
  let a : Fin 3 → ℕ := fun i ↦ match i.1 with | 0 => 1 | 1 => 2 | _ => 3
  AdditionChain.mk a (IsBrauerChain.of_step_exists rfl fun j ↦ by
    fin_cases j <;> exact ⟨0, rfl⟩).isAdditionChain

private def chain1235 : AdditionChain 3 :=
  let a : Fin 4 → ℕ := fun i ↦ match i.1 with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 5
  AdditionChain.mk a (IsBrauerChain.of_step_exists rfl fun j ↦ by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩).isAdditionChain

private def chain1245 : AdditionChain 3 :=
  let a : Fin 4 → ℕ := fun i ↦ match i.1 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 5
  AdditionChain.mk a (IsBrauerChain.of_step_exists rfl fun j ↦ by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩).isAdditionChain

private def chain124810 : AdditionChain 4 :=
  let a : Fin 5 → ℕ := fun i ↦ match i.1 with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 10
  AdditionChain.mk a (IsBrauerChain.of_step_exists rfl fun j ↦ by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩).isAdditionChain

private lemma minAddChainLength_eq_of_lt_two_pow {n k : ℕ} {c : AdditionChain k}
    (hc : c.target = n) (hpow : 2 ^ (k - 1) < n) :
    minAddChainLength n = k := by
  have hle : minAddChainLength n ≤ k := minAddChainLength_le_of_target hc
  have hn : 1 ≤ n := Nat.one_le_of_lt hpow
  have hlb := le_two_pow_minAddChainLength hn
  have hk_le : k ≤ minAddChainLength n := by
    by_contra hlt
    have hsub : minAddChainLength n ≤ k - 1 := by omega
    have hpow2 : 2 ^ minAddChainLength n ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by omega) hsub
    omega
  omega

/-- `PaperLib.Nat.minAddChainLength 3 = 2` (witnessed by `1, 2, 3`). -/
theorem minAddChainLength_three : minAddChainLength 3 = 2 :=
  minAddChainLength_eq_of_lt_two_pow (c := chain123) rfl (by norm_num)

/-- The `n = 0` base case of Scholz's conjecture:
`PaperLib.Nat.minAddChainLength (2 ^ (0 + 1) - 1) ≤ 0 + PaperLib.Nat.minAddChainLength (0 + 1)`.
-/
theorem scholzConjecture_zero :
    minAddChainLength (2 ^ (0 + 1) - 1) ≤ 0 + minAddChainLength (0 + 1) := by
  norm_num [minAddChainLength_one]

/-- The `n = 1` base case of Scholz's conjecture:
`PaperLib.Nat.minAddChainLength (2 ^ (1 + 1) - 1) ≤ 1 + PaperLib.Nat.minAddChainLength (1 + 1)`.
-/
theorem scholzConjecture_one :
    minAddChainLength (2 ^ (1 + 1) - 1) ≤ 1 + minAddChainLength (1 + 1) := by
  norm_num [minAddChainLength_three, minAddChainLength_two]

/-- `PaperLib.Nat.minAddChainLength 5 = 3` (witnessed by `1, 2, 4, 5`). -/
theorem minAddChainLength_five : minAddChainLength 5 = 3 :=
  minAddChainLength_eq_of_lt_two_pow (c := chain1245) rfl (by norm_num)

/-- There are exactly two addition chains of length `3` with target `5`, namely
`1, 2, 3, 5` and `1, 2, 4, 5`. -/
theorem additionChainsTo_three_five_card : (additionChainsTo 3 5).card = 2 := by
  have hset : additionChainsTo 3 5 = {chain1235, chain1245} := by
    ext c
    simp only [mem_additionChainsTo_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc
      have hc0 : c 0 = 1 := c.zero_eq
      have hc1 : c 1 = 2 := c.isAdditionChain.one_eq_two (by omega)
      have hc3 : c 3 = 5 := hc
      have hlt12 : c 1 < c 2 := c.strictMono (by decide)
      have hlt23 : c 2 < c 3 := c.strictMono (by decide)
      have hcases : c 2 = 3 ∨ c 2 = 4 := by omega
      rcases hcases with h2 | h2
      · left
        ext i
        fin_cases i <;> simp [chain1235, hc0, hc1, h2, hc3]
      · right
        ext i
        fin_cases i <;> simp [chain1245, hc0, hc1, h2, hc3]
    · rintro (rfl | rfl) <;> rfl
  have hne : chain1235 ≠ chain1245 := by
    intro h
    have h2 : chain1235 2 = chain1245 2 := congrFun (congrArg DFunLike.coe h) 2
    norm_num [chain1235, chain1245] at h2
  rw [hset, Finset.card_pair hne]

/-- `PaperLib.Nat.minAddChainLength 10 = 4` (witnessed by `1, 2, 4, 8, 10`). -/
theorem minAddChainLength_ten : minAddChainLength 10 = 4 :=
  minAddChainLength_eq_of_lt_two_pow (c := chain124810) rfl (by norm_num)

example : ∃ c : AdditionChain 4, c.IsBrauer ∧ c.target = 16 := by
  let a : Fin 5 → ℕ := fun i ↦ match i.1 with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
  have hb : IsBrauerChain a := IsBrauerChain.of_step_exists rfl fun j ↦ by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  exact ⟨AdditionChain.mk a hb.isAdditionChain, hb, rfl⟩

example : minBrauerChainLength 5 ≤ 3 ∧
    minBrauerChainLength (2 ^ 5 - 1) ≤ 5 - 1 + minBrauerChainLength 5 := by
  let a : Fin 4 → ℕ := fun i ↦ match i.1 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 5
  have hb : IsBrauerChain a := IsBrauerChain.of_step_exists rfl fun j ↦ by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  let c : AdditionChain 3 := AdditionChain.mk a hb.isAdditionChain
  exact ⟨minBrauerChainLength_le_of_target (c := c) hb rfl,
    brauer_minBrauerChainLength_two_pow_sub_one (by omega)⟩

end PaperLib.Nat
