module

public import PaperLib.Computability.ProbabilisticProof.UniqueGames

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Pi

/-!
# Khot–Regev Reduction (under standard Lean axioms) from Unique Games to $d$-Ary Unique Games

This module constructs the explicit polynomial-time gap reduction `Computability.khotRegevMap`
transforming any bipartite `UniqueGame σ` into a distinct-variable `DAryUniqueGame d σ`, proving
the Khot–Regev $d$-ary Unique Games theorem unconditionally under standard
Lean axioms:

1. **Polynomial-time extractors for `encodeUniqueGame` (`UniqueGames` API)**:
   - Uses `computableInPolyTime_ugNumVars`, `computableInPolyTime_ugNumConstraints`,
     `computableInPolyTime_ugConstraintSrc`, `computableInPolyTime_ugConstraintDst`, and
     `computableInPolyTime_ugConstraintInvPermAt` to decode vertex, edge, and permutation fields.
2. **Explicit $d$-ary blow-up `khotRegevMap` (`V' = V × Fin d`, multiplicity
   $W_u = \lfloor 2 m^d / d_u^{d-1} \rfloor$)**:
   - Distinct-variable guarantee `(khotRegevMap d σ G).HasDistinctConstraints` and nonemptiness
     `(khotRegevMap d σ G).constraints ≠ []` (for $d \ge 1$).
   - Polynomial-time computability `computableInPolyTime_khotRegevMap` built purely from
     `PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine` combinators.
   - Completeness: `1 - δ ≤ G.optValue` implies
     `1 - 2 * d * δ ≤ (khotRegevMap d σ G).strongValue`.
   - Soundness: on bipartite games, `G.optValue ≤ δ` implies
     `(khotRegevMap d σ G).weakValue ≤ 2 * d ^ 2 * δ`.
   - Conditional corollary `khotRegev_dAryUniqueGame_promiseNPHard_of_uniqueGamesConjecture`:
     under `UniqueGamesConjecture`, distinguishing strong value $\ge 1 - \gamma$ from weak value
     $\le \gamma$ on distinct-variable $d$-ary Unique Games is `IsPromiseNPHard`.

## Main declarations

* `Computability.trivialSatDAryUG`, `Computability.baseMDigit`, `Computability.finTupleEquivPow`,
  `Computability.ugOutDeg`, `Computability.khotRegevWeight`, `Computability.khotRegevSlot`,
  `Computability.khotRegevMap`.
* `Computability.computableInPolyTime_khotRegevMap`,
  `Computability.khotRegevMap_hasDistinctConstraints`,
  `Computability.khotRegevMap_constraints_ne_nil`,
  `Computability.khotRegevMap_strongValue_ge`,
  `Computability.khotRegevMap_weakValue_le`,
  `Computability.khotRegev_dAryUniqueGame_promiseNPHard_of_uniqueGamesConjecture`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Computability

/-! ### 1. Local Combinators and Unary Token Decoding for `encodeUniqueGame` -/

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma ppow [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ∀ k : ℕ, ComputableInPolyTime ea unaryUnit (fun x ↦ f x ^ k)
  | 0 => pconst 1
  | k + 1 => (pmul (ppow hf k) hf).of_eq fun x ↦ (pow_succ (f x) k).symm

end LocalCombinators


private abbrev poly_numVars_ug := @computableInPolyTime_ugNumVars

private abbrev poly_numConstraints_ug := @computableInPolyTime_ugNumConstraints

private abbrev poly_ugConstraintSrc := @computableInPolyTime_ugConstraintSrc

private abbrev poly_ugConstraintDst := @computableInPolyTime_ugConstraintDst

private abbrev poly_ugConstraintInvPermAt := @computableInPolyTime_ugConstraintInvPermAt

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, g x = eb (f x)) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [← heq a] using M.outputsFun a }⟩


/-! ### 2. Explicit Khot–Regev Blow-Up and Polynomial-Time Computability -/

/-- Trivial $1$-constraint satisfiable $d$-ary Unique Game used when the input game has $0$
constraints. -/
def trivialSatDAryUG (d σ : ℕ) : DAryUniqueGame d σ where
  numVars := d
  constraints := [⟨id, fun _ ↦ 1⟩]

private lemma trivialSatDAryUG_props {d σ : ℕ} (hσ : 1 ≤ σ) :
    (trivialSatDAryUG d σ).HasDistinctConstraints ∧
      (trivialSatDAryUG d σ).constraints ≠ [] ∧
      (trivialSatDAryUG d σ).strongValue = 1 := by
  refine ⟨fun c hc ↦ ?_, by simp [trivialSatDAryUG], ?_⟩
  · rcases List.mem_singleton.mp hc with rfl
    exact Function.injective_id
  · have hge := (trivialSatDAryUG d σ).strongAssignValue_le_strongValue (fun _ ↦ ⟨0, by omega⟩)
    have hval : (trivialSatDAryUG d σ).strongAssignValue (fun _ ↦ ⟨0, by omega⟩) = 1 := by
      rw [DAryUniqueGame.strongAssignValue_def]
      simp [trivialSatDAryUG, DAryUniqueGameConstraint.stronglySatisfies_def]
    have hle : (trivialSatDAryUG d σ).strongValue ≤ 1 := by
      rw [DAryUniqueGame.strongValue_def]
      split_ifs with hne
      · rw [sup'_le_iff]; intro A _
        rw [DAryUniqueGame.strongAssignValue_def]
        simp only [trivialSatDAryUG, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton, Nat.cast_one, div_one]
        exact_mod_cast (List.countP_le_length : _ ≤ 1)
      · norm_num
    linarith

/-- Base-$m$ digit extraction `p ↦ (tup / m ^ p) % m`. -/
def baseMDigit (m tup p : ℕ) : ℕ := (tup / m ^ p) % m

/-- Every base-$m$ digit lies strictly below $m$ when $1 \le m$. -/
theorem baseMDigit_lt {m : ℕ} (hm : 1 ≤ m) (tup p : ℕ) : baseMDigit m tup p < m :=
  Nat.mod_lt _ (by omega)

/-- Equivalence `(Fin d → Fin m) ≃ Fin (m ^ d)` inverse to `baseMDigit` for $m \ge 1$. -/
def finTupleEquivPow {m : ℕ} (hm : 1 ≤ m) : ∀ d : ℕ, (Fin d → Fin m) ≃ Fin (m ^ d)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun f ↦ by ext i; exact Fin.elim0 i
      right_inv := fun x ↦ by ext; simp [Nat.lt_one_iff.mp x.2] }
  | d + 1 =>
    let e := finTupleEquivPow hm d
    { toFun := fun f ↦ ⟨(f 0).1 + m * (e (fun i ↦ f i.succ)).1, by
        have h1 := (f 0).2
        have h2 := (e (fun i ↦ f i.succ)).2
        rw [pow_succ']
        nlinarith⟩
      invFun := fun t ↦ Fin.cons ⟨t.1 % m, Nat.mod_lt _ (by omega)⟩
        (e.symm ⟨t.1 / m, by rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact t.2⟩)
      left_inv := fun f ↦ by
        ext i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).2]
        | succ j =>
          simp only [Fin.cons_succ]
          have hdiv : ((f 0).1 + m * (e (fun i ↦ f i.succ)).1) / m =
              (e (fun i ↦ f i.succ)).1 := by
            rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (f 0).2, zero_add]
          have hfin : (⟨((f 0).1 + m * (e (fun i ↦ f i.succ)).1) / m,
              by rw [hdiv]; exact (e _).2⟩ : Fin (m ^ d)) = e (fun i ↦ f i.succ) :=
            Fin.ext hdiv
          rw [hfin, e.symm_apply_apply]
      right_inv := fun t ↦ by
        ext
        simp only [Fin.cons_zero, Fin.cons_succ, e.apply_symm_apply]
        exact Nat.mod_add_div t.1 m }

/-- Digit characterization of `(finTupleEquivPow hm d).symm`. -/
theorem finTupleEquivPow_symm_val {m : ℕ} (hm : 1 ≤ m) :
    ∀ (d : ℕ) (t : Fin (m ^ d)) (p : Fin d),
      ((finTupleEquivPow hm d).symm t p).1 = baseMDigit m t.1 p.1
  | 0, _, p => Fin.elim0 p
  | d + 1, t, p => by
    cases p using Fin.cases with
    | zero =>
      simp [finTupleEquivPow, baseMDigit]
    | succ q =>
      simp only [finTupleEquivPow, Equiv.coe_fn_symm_mk, Fin.cons_succ]
      rw [finTupleEquivPow_symm_val hm d]
      simp [baseMDigit, pow_succ', ← Nat.div_div_eq_div_mul]

/-- Out-degree $d_u$ of left variable `u` in `G`. -/
def ugOutDeg {σ : ℕ} (G : UniqueGame σ) (u : ℕ) : ℕ :=
  (List.range G.constraints.length).countP fun j ↦ decide (ugConstraintSrc G j = u)

/-- Integer vertex multiplicity $W_u = \lfloor 2 m^d / d_u^{d-1} \rfloor$ in Khot–Regev. -/
def khotRegevWeight (d m du : ℕ) : ℕ :=
  if du = 0 then 0 else (2 * m ^ d) / (du ^ (d - 1))

/-- Single slot emission in `khotRegevMap` for `1 ≤ m` and `idx < n * (2 * m ^ d) * m ^ d`. -/
def khotRegevSlot {σ : ℕ} (d : ℕ) (G : UniqueGame σ) (hm : 1 ≤ G.constraints.length)
    (idx : ℕ) : List (DAryUniqueGameConstraint d (G.numVars * d) σ) :=
  let m := G.constraints.length
  let B := 2 * m ^ d
  let u := idx / (B * m ^ d)
  let rep := (idx / m ^ d) % B
  let tup := idx % m ^ d
  let du := ugOutDeg G u
  let wu := khotRegevWeight d m du
  if u < G.numVars ∧ 1 ≤ du ∧ rep < wu ∧
      (∀ p : Fin d, (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 = u)
  then
    [ { vars := fun p ↦
          let cj := G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)
          ⟨cj.dst.1 * d + p.1, by have := cj.dst.2; have := p.2; nlinarith⟩
        perms := fun p ↦
          (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).perm.symm } ]
  else []

/-- **Khot–Regev polynomial-time reduction** mapping any `G : UniqueGame σ` to a distinct-variable
`DAryUniqueGame d σ`. -/
def khotRegevMap (d σ : ℕ) (G : UniqueGame σ) : DAryUniqueGame d σ :=
  if hm : 1 ≤ G.constraints.length then
    let m := G.constraints.length
    let B := 2 * m ^ d
    { numVars := G.numVars * d
      constraints := (List.range (G.numVars * B * m ^ d)).flatMap
        (khotRegevSlot d G hm) }
  else
    trivialSatDAryUG d σ

private lemma khotRegevMap_of_pos (d σ : ℕ) (G : UniqueGame σ) (hm : 1 ≤ G.constraints.length) :
    khotRegevMap d σ G =
      { numVars := G.numVars * d
        constraints := (List.range (G.numVars * (2 * G.constraints.length ^ d) *
          G.constraints.length ^ d)).flatMap (khotRegevSlot d G hm) } := by
  rw [khotRegevMap]
  split_ifs
  rfl

private lemma khotRegevMap_of_not_pos (d σ : ℕ) (G : UniqueGame σ)
    (hm : ¬ 1 ≤ G.constraints.length) :
    khotRegevMap d σ G = trivialSatDAryUG d σ := by
  rw [khotRegevMap]
  split_ifs
  rfl

/-- Every constraint emitted by `khotRegevMap` queries $d$ pairwise distinct variables. -/
theorem khotRegevMap_hasDistinctConstraints (d σ : ℕ) (G : UniqueGame σ) :
    (khotRegevMap d σ G).HasDistinctConstraints := by
  by_cases hm : 1 ≤ G.constraints.length
  · rw [khotRegevMap_of_pos d σ G hm]
    simp only [DAryUniqueGame.hasDistinctConstraints_def, List.mem_flatMap, List.mem_range]
    rintro c ⟨idx, -, hc⟩
    dsimp [khotRegevSlot] at hc
    split_ifs at hc
    swap
    · cases hc
    rcases List.mem_singleton.mp hc with rfl
    intro p q hpq
    have hval : _ * d + p.1 = _ * d + q.1 := congr_arg Fin.val hpq
    have hmod := congr_arg (· % d) hval
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt p.2, Nat.mod_eq_of_lt q.2] at hmod
    exact Fin.ext hmod
  · rw [khotRegevMap_of_not_pos d σ G hm]
    intro c hc
    rcases List.mem_singleton.mp hc with rfl
    exact Function.injective_id

private lemma computableInPolyTime_khotRegevSlotBits (d σ : ℕ) :
    ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit)
      (id : List Bool → List Bool)
      (fun p ↦
        let m := p.1.constraints.length
        let B := 2 * m ^ d
        let u := p.2 / (B * m ^ d)
        let rep := (p.2 / m ^ d) % B
        let tup := p.2 % m ^ d
        let du := ugOutDeg p.1 u
        let wu := khotRegevWeight d m du
        if (decide (u < p.1.numVars) && decide (1 ≤ du) && decide (rep < wu) &&
            (List.finRange d).all fun p0 ↦
              decide (ugConstraintSrc p.1 (baseMDigit m tup p0.1) = u)) then
          (List.finRange d).flatMap fun p0 ↦
            encodeUnaryNat (ugConstraintDst p.1 (baseMDigit m tup p0.1) * d + p0.1) ++
              (List.finRange σ).flatMap fun b ↦
                encodeUnaryNat (ugConstraintInvPermAt p.1 (baseMDigit m tup p0.1) b)
        else []) := by
  let enc1 := encodeProdList (encodeUniqueGame σ) unaryUnit
  have hm1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.constraints.length) :=
    pfst.comp (poly_numConstraints_ug σ)
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.numVars) :=
    pfst.comp (poly_numVars_ug σ)
  have hmd1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.constraints.length ^ d) :=
    ppow hm1 d
  have hB1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ 2 * p.1.constraints.length ^ d) :=
    pmul (pconst 2) hmd1
  have hu1 : ComputableInPolyTime enc1 unaryUnit
      (fun p ↦ p.2 / ((2 * p.1.constraints.length ^ d) * p.1.constraints.length ^ d)) :=
    pdiv psnd (pmul hB1 hmd1)
  have hrep1 : ComputableInPolyTime enc1 unaryUnit
      (fun p ↦ (p.2 / p.1.constraints.length ^ d) % (2 * p.1.constraints.length ^ d)) :=
    pmod (pdiv psnd hmd1) hB1
  have htup1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.2 % p.1.constraints.length ^ d) :=
    pmod psnd hmd1
  have hdu1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦
      ugOutDeg p.1 (p.2 / ((2 * p.1.constraints.length ^ d) * p.1.constraints.length ^ d))) := by
    let enc2 := encodeProdList enc1 unaryUnit
    have hG2 : ComputableInPolyTime enc2 (encodeUniqueGame σ) (fun q ↦ q.1.1) := pfst.comp pfst
    have hsrc2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ ugConstraintSrc q.1.1 q.2) :=
      (hG2.prodMk psnd).comp (poly_ugConstraintSrc σ)
    exact (hm1.count_lt (peq hsrc2 (pfst.comp hu1))).of_eq fun ⟨G, idx⟩ ↦ by
      simp [ugOutDeg, List.countP_eq_length_filter]
  have hwu1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦
      khotRegevWeight d p.1.constraints.length
        (ugOutDeg p.1 (p.2 / ((2 * p.1.constraints.length ^ d) * p.1.constraints.length ^ d)))) :=
    (ComputableInPolyTime.ite (peq hdu1 (pconst 0)) (pconst 0)
      (pdiv hB1 (ppow hdu1 (d - 1)))).of_eq fun p ↦ by
      simp only [khotRegevWeight, decide_eq_true_eq]
  have hjp1 : ∀ p0 : Fin d, ComputableInPolyTime enc1 unaryUnit
      (fun p ↦ baseMDigit p.1.constraints.length (p.2 % p.1.constraints.length ^ d) p0.1) :=
    fun p0 ↦ pmod (pdiv htup1 (ppow hm1 p0.1)) hm1
  have hall_src : ∀ L : List (Fin d), ComputableInPolyTime enc1 encodeBool
      (fun p ↦ L.all fun p0 ↦
        decide (ugConstraintSrc p.1
          (baseMDigit p.1.constraints.length (p.2 % p.1.constraints.length ^ d) p0.1) =
          p.2 / ((2 * p.1.constraints.length ^ d) * p.1.constraints.length ^ d))) := by
    intro L; induction L with
    | nil => exact pconst true
    | cons p0 ps ih =>
      have hsrc_p0 := ((pfst.prodMk (hjp1 p0)).comp (poly_ugConstraintSrc σ))
      exact ((peq hsrc_p0 hu1).and ih).of_eq fun _ ↦ rfl
  have hguard := (((plt hu1 hn1).and (ple (pconst 1) hdu1)).and (plt hrep1 hwu1)).and
    (hall_src (List.finRange d))
  have hemit_perm : ∀ (p0 : Fin d) (L : List (Fin σ)),
      ComputableInPolyTime enc1 (id : List Bool → List Bool)
        (fun p ↦ L.flatMap fun b ↦ encodeUnaryNat
          (ugConstraintInvPermAt p.1
            (baseMDigit p.1.constraints.length (p.2 % p.1.constraints.length ^ d) p0.1) b)) := by
    intro p0 L; induction L with
    | nil => exact pconst []
    | cons b bs ih =>
      have hinv := ((pfst.prodMk (hjp1 p0)).comp (poly_ugConstraintInvPermAt σ b)).comp
        computableInPolyTime_encodeUnaryNat
      exact (papp hinv ih).of_eq fun _ ↦ rfl
  have hemit_all : ∀ L : List (Fin d),
      ComputableInPolyTime enc1 (id : List Bool → List Bool)
        (fun p ↦ L.flatMap fun p0 ↦
          encodeUnaryNat (ugConstraintDst p.1
            (baseMDigit p.1.constraints.length (p.2 % p.1.constraints.length ^ d) p0.1) * d + p0.1)
          ++ (List.finRange σ).flatMap fun b ↦ encodeUnaryNat
            (ugConstraintInvPermAt p.1
              (baseMDigit p.1.constraints.length (p.2 % p.1.constraints.length ^ d) p0.1) b)) := by
    intro L; induction L with
    | nil => exact pconst []
    | cons p0 ps ih =>
      have hdst := padd (pmul ((pfst.prodMk (hjp1 p0)).comp (poly_ugConstraintDst σ)) (pconst d))
        (pconst p0.1)
      exact (papp (papp (hdst.comp computableInPolyTime_encodeUnaryNat)
        (hemit_perm p0 (List.finRange σ))) ih).of_eq fun _ ↦ rfl
  exact ComputableInPolyTime.ite hguard (hemit_all (List.finRange d)) (pconst [])

/-- `khotRegevMap d σ` is computable in polynomial time under `(encodeUniqueGame σ,
encodeDAryUniqueGame d σ)`. -/
theorem computableInPolyTime_khotRegevMap (d σ : ℕ) :
    ComputableInPolyTime (encodeUniqueGame σ) (encodeDAryUniqueGame d σ) (khotRegevMap d σ) := by
  have hslot_bits := computableInPolyTime_khotRegevSlotBits d σ
  have htotal_slots : ComputableInPolyTime (encodeUniqueGame σ) unaryUnit
      (fun G ↦ G.numVars * (2 * G.constraints.length ^ d) * G.constraints.length ^ d) :=
    pmul (pmul (poly_numVars_ug σ) (pmul (pconst 2) (ppow (poly_numConstraints_ug σ) d)))
      (ppow (poly_numConstraints_ug σ) d)
  have hpos_bits : ComputableInPolyTime (encodeUniqueGame σ) (id : List Bool → List Bool)
      (fun G ↦ encodeUnaryNat (G.numVars * d) ++
        (List.range (G.numVars * (2 * G.constraints.length ^ d) *
          G.constraints.length ^ d)).flatMap fun idx ↦
            let m := G.constraints.length
            let B := 2 * m ^ d
            let u := idx / (B * m ^ d)
            let rep := (idx / m ^ d) % B
            let tup := idx % m ^ d
            let du := ugOutDeg G u
            let wu := khotRegevWeight d m du
            if (decide (u < G.numVars) && decide (1 ≤ du) && decide (rep < wu) &&
                (List.finRange d).all fun p0 ↦
                  decide (ugConstraintSrc G (baseMDigit m tup p0.1) = u)) then
              (List.finRange d).flatMap fun p0 ↦
                encodeUnaryNat (ugConstraintDst G (baseMDigit m tup p0.1) * d + p0.1) ++
                  (List.finRange σ).flatMap fun b ↦
                    encodeUnaryNat (ugConstraintInvPermAt G (baseMDigit m tup p0.1) b)
            else []) :=
    papp ((pmul (poly_numVars_ug σ) (pconst d)).comp computableInPolyTime_encodeUnaryNat)
      (htotal_slots.build_flatMap_bool hslot_bits)
  have hfull_bits := ComputableInPolyTime.ite
    (ple (pconst 1) (poly_numConstraints_ug σ))
    hpos_bits
    (pconst (encodeDAryUniqueGame d σ (trivialSatDAryUG d σ)))
  refine of_encode_eq hfull_bits fun G ↦ ?_
  by_cases hm : 1 ≤ G.constraints.length
  · rw [khotRegevMap_of_pos d σ G hm]
    simp only [hm, decide_true, ↓reduceIte, encodeDAryUniqueGame_def, List.flatMap_assoc]
    congr 1
    refine List.flatMap_congr fun idx _ ↦ ?_
    have hall_eq : ((List.finRange d).all fun p0 ↦
        decide (ugConstraintSrc G (baseMDigit G.constraints.length
          (idx % G.constraints.length ^ d) p0.1) =
          idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d))) =
        decide (∀ p0 : Fin d, (G.constraints[baseMDigit G.constraints.length
          (idx % G.constraints.length ^ d) p0.1]'
            (baseMDigit_lt hm (idx % G.constraints.length ^ d) p0.1)).src.1 =
          idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d)) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h p0
        have hp0 := of_decide_eq_true (h p0 (List.mem_finRange p0))
        have hlt := baseMDigit_lt hm (idx % G.constraints.length ^ d) p0.1
        simpa [ugConstraintSrc_def, List.getElem?_eq_getElem hlt] using hp0
      · intro h p0 _
        have hlt := baseMDigit_lt hm (idx % G.constraints.length ^ d) p0.1
        rw [decide_eq_true_eq]
        simpa [ugConstraintSrc_def, List.getElem?_eq_getElem hlt] using h p0
    dsimp only [khotRegevSlot]
    rw [hall_eq]
    by_cases hcond : idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d) < G.numVars ∧
        1 ≤ ugOutDeg G (idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d)) ∧
        (idx / G.constraints.length ^ d) % (2 * G.constraints.length ^ d) <
          khotRegevWeight d G.constraints.length
            (ugOutDeg G (idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d))) ∧
        ∀ p0 : Fin d, (G.constraints[baseMDigit G.constraints.length
          (idx % G.constraints.length ^ d) p0.1]'
            (baseMDigit_lt hm (idx % G.constraints.length ^ d) p0.1)).src.1 =
          idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d)
    · rcases hcond with ⟨hc1, hc2, hc3, hc4⟩
      simp only [eq_true hc1, eq_true hc2, eq_true hc3, eq_true hc4, and_self, decide_true,
        Bool.and_self, ↓reduceIte,
        List.flatMap_singleton]
      refine List.flatMap_congr fun p0 _ ↦ ?_
      have hlt := baseMDigit_lt hm (idx % G.constraints.length ^ d) p0.1
      have hdst_eq : ugConstraintDst G
          (baseMDigit G.constraints.length (idx % G.constraints.length ^ d) p0.1) =
          (G.constraints[baseMDigit G.constraints.length
            (idx % G.constraints.length ^ d) p0.1]'hlt).dst.1 := by
        simp [ugConstraintDst_def, List.getElem?_eq_getElem hlt]
      rw [hdst_eq]
      congr 1
      refine List.flatMap_congr fun b _ ↦ ?_
      rw [ugConstraintInvPermAt_of_lt G hlt b]
    · have hbool_false : (decide (idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d)
            < G.numVars) &&
          decide (1 ≤ ugOutDeg G
            (idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d))) &&
          decide ((idx / G.constraints.length ^ d) % (2 * G.constraints.length ^ d) <
            khotRegevWeight d G.constraints.length
              (ugOutDeg G (idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d)))) &&
          decide (∀ p0 : Fin d, (G.constraints[baseMDigit G.constraints.length
            (idx % G.constraints.length ^ d) p0.1]'
              (baseMDigit_lt hm (idx % G.constraints.length ^ d) p0.1)).src.1 =
            idx / (2 * G.constraints.length ^ d * G.constraints.length ^ d))) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at htrue
        exact hcond htrue
      simp only [eq_false hcond, hbool_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil]
  · rw [khotRegevMap_of_not_pos d σ G hm]
    simp [hm]

/-! ### 3. Combinatorial Completeness, Soundness, and Khot–Regev Theorem -/

section CompletenessAndSoundness

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc]

private lemma flatMap_mul_range {α : Type*} (A C : ℕ) (hC : 0 < C) (g : ℕ → ℕ → List α) :
    (List.range (A * C)).flatMap (fun k ↦ g (k / C) (k % C)) =
      (List.range A).flatMap fun a ↦ (List.range C).flatMap fun c ↦ g a c := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show (A + 1) * C = A * C + C by ring, list_range_add, List.flatMap_append, ih,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun c hc ↦ ?_
    have hc_lt : c < C := List.mem_range.mp hc
    have hdiv : (A * C + c) / C = A := by
      rw [Nat.mul_comm A C, Nat.mul_add_div hC, Nat.div_eq_of_lt hc_lt, Nat.add_zero]
    have hmod : (A * C + c) % C = c := by
      rw [Nat.mul_comm A C, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
    rw [hdiv, hmod]

private lemma flatMap_triple_range {α : Type*} (n B M : ℕ) (hB : 0 < B) (hM : 0 < M)
    (f : ℕ → ℕ → ℕ → List α) :
    (List.range (n * B * M)).flatMap
      (fun idx ↦ f (idx / (B * M)) ((idx / M) % B) (idx % M)) =
    (List.range n).flatMap fun u ↦
      (List.range B).flatMap fun rep ↦
        (List.range M).flatMap fun tup ↦ f u rep tup := by
  have h1 := flatMap_mul_range (n * B) M hM
    (fun q tup ↦ f (q / B) (q % B) tup)
  have h2 := flatMap_mul_range n B hB
    (fun u rep ↦ (List.range M).flatMap fun tup ↦ f u rep tup)
  rw [← h2, ← h1]
  refine List.flatMap_congr fun idx _ ↦ ?_
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm M B]

private lemma pow_sub_pow_le_mul_sub (d : ℕ) {a b : ℕ} (hba : b ≤ a) :
    a ^ d - b ^ d ≤ d * a ^ (d - 1) * (a - b) := by
  induction d with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hbk : b ^ (k' + 1) ≤ a ^ (k' + 1) := Nat.pow_le_pow_left hba _
      have hsplit : a ^ (k' + 2) - b ^ (k' + 2) =
          a ^ (k' + 1) * (a - b) + b * (a ^ (k' + 1) - b ^ (k' + 1)) := by
        zify [hba, hbk, Nat.pow_le_pow_left hba (k' + 2)]
        ring
      have hstep : b * (a ^ (k' + 1) - b ^ (k' + 1)) ≤
          (k' + 1) * a ^ (k' + 1) * (a - b) := by
        calc b * (a ^ (k' + 1) - b ^ (k' + 1))
          _ ≤ a * ((k' + 1) * a ^ k' * (a - b)) :=
              Nat.mul_le_mul hba (by simpa using ih)
          _ = (k' + 1) * a ^ (k' + 1) * (a - b) := by
              rw [pow_succ']; ring
      rw [hsplit]
      calc a ^ (k' + 1) * (a - b) + b * (a ^ (k' + 1) - b ^ (k' + 1))
        _ ≤ a ^ (k' + 1) * (a - b) + (k' + 1) * a ^ (k' + 1) * (a - b) :=
            Nat.add_le_add_left hstep _
        _ = (k' + 2) * a ^ (k' + 1) * (a - b) := by ring

private lemma countP_eq_sum_fin {α : Type*} :
    ∀ (L : List α) (P : α → Bool),
      L.countP P = ∑ j : Fin L.length, if P (L[j.1]'j.2) then 1 else 0
  | [], _ => by simp
  | a :: as, P => by
    dsimp only [List.length_cons]
    rw [List.countP_cons, Fin.sum_univ_succ, countP_eq_sum_fin as P]
    by_cases h : P a = true <;> simp [h, Nat.add_comm]

private lemma countP_range_eq_sum_fin (P : ℕ → Bool) :
    ∀ n : ℕ, (List.range n).countP P = ∑ j : Fin n, if P j.1 then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.countP_append, List.countP_singleton, Fin.sum_univ_castSucc,
      countP_range_eq_sum_fin P n]
    rfl

private def incidentFinset {σ : ℕ} (G : UniqueGame σ) (u : Fin G.numVars) :
    Finset (Fin G.constraints.length) :=
  univ.filter fun j : Fin G.constraints.length ↦ (G.constraints[j.1]'j.2).src = u

private lemma ugOutDeg_eq_card_incidentFinset {σ : ℕ} (G : UniqueGame σ) (u : Fin G.numVars) :
    ugOutDeg G u.1 = (incidentFinset G u).card := by
  rw [ugOutDeg, countP_range_eq_sum_fin, incidentFinset, card_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  have hsrc : ugConstraintSrc G j.1 = (G.constraints[j.1]'j.2).src.1 := by
    simp [ugConstraintSrc_def]
  rw [hsrc]
  by_cases h : (G.constraints[j.1]'j.2).src = u
  · simp [h]
  · have hne : (G.constraints[j.1]'j.2).src.1 ≠ u.1 := fun hv ↦ h (Fin.ext hv)
    simp [h, hne]

private lemma sum_incidentFinset_card {σ : ℕ} (G : UniqueGame σ) :
    (∑ u : Fin G.numVars, (incidentFinset G u).card) = G.constraints.length := by
  simp_rw [incidentFinset, card_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

private def mkKhotRegevConstraint {σ : ℕ} (d : ℕ) (G : UniqueGame σ)
    (f : Fin d → Fin G.constraints.length) : DAryUniqueGameConstraint d (G.numVars * d) σ where
  vars p :=
    let cj := G.constraints[(f p).1]'(f p).2
    ⟨cj.dst.1 * d + p.1, by have := cj.dst.2; have := p.2; nlinarith⟩
  perms p := (G.constraints[(f p).1]'(f p).2).perm.symm

private lemma countP_khotRegevTuple_eq_filter_card {d σ : ℕ} (hd : 1 ≤ d) (G : UniqueGame σ)
    (hm : 1 ≤ G.constraints.length) (u : Fin G.numVars)
    (P : DAryUniqueGameConstraint d (G.numVars * d) σ → Bool) :
    (((List.range (G.constraints.length ^ d)).flatMap fun tup ↦
      if 1 ≤ (incidentFinset G u).card ∧
          ∀ p : Fin d, (G.constraints[baseMDigit G.constraints.length tup p.1]'
            (baseMDigit_lt hm tup p.1)).src.1 = u.1
      then [mkKhotRegevConstraint d G fun p ↦
        ⟨baseMDigit G.constraints.length tup p.1, baseMDigit_lt hm tup p.1⟩]
      else []).countP P) =
      (univ.filter fun f : Fin d → Fin G.constraints.length ↦
        (∀ p : Fin d, f p ∈ incidentFinset G u) ∧
          P (mkKhotRegevConstraint d G f) = true).card := by
  let m := G.constraints.length
  by_cases hdu : 1 ≤ (incidentFinset G u).card
  · have hrng_m : List.range (m ^ d) = (List.finRange (m ^ d)).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [hrng_m, List.flatMap_map, List.countP_flatMap, ← Fin.sum_univ_def,
      ← Equiv.sum_comp (finTupleEquivPow hm d), card_filter]
    refine sum_congr rfl fun f _ ↦ ?_
    have hfun_eq : (fun p : Fin d ↦
        (⟨baseMDigit m ((finTupleEquivPow hm d f).1) p.1,
          baseMDigit_lt hm ((finTupleEquivPow hm d f).1) p.1⟩ : Fin m)) = f := by
      ext p; dsimp only
      rw [← finTupleEquivPow_symm_val hm d (finTupleEquivPow hm d f) p, Equiv.symm_apply_apply]
    have hmem_iff : (∀ p : Fin d,
        (G.constraints[baseMDigit m ((finTupleEquivPow hm d f).1) p.1]'
          (baseMDigit_lt hm ((finTupleEquivPow hm d f).1) p.1)).src.1 = u.1) ↔
        (∀ p : Fin d, f p ∈ incidentFinset G u) := by
      refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
      · rw [← hfun_eq, incidentFinset, mem_filter]; exact ⟨mem_univ _, Fin.ext (h p)⟩
      · have hp := (mem_filter.mp (h p)).2
        have hfp := congr_arg Fin.val (congr_fun hfun_eq p); dsimp only at hfp
        simp_rw [hfp]; exact congr_arg Fin.val hp
    dsimp only [m] at hfun_eq hmem_iff ⊢
    by_cases hf_inc : ∀ p : Fin d, f p ∈ incidentFinset G u
    · have hsrc_ok := hmem_iff.mpr hf_inc
      simp only [Function.comp_def, eq_true hdu, eq_true hsrc_ok, eq_true hf_inc, and_self,
        ↓reduceIte, List.countP_singleton]
      by_cases hP : P (mkKhotRegevConstraint d G f) = true <;> simp [hfun_eq, hP]
    · have hsrc_no : ¬ (∀ p : Fin d,
          (G.constraints[baseMDigit G.constraints.length ((finTupleEquivPow hm d f).1) p.1]'
            (baseMDigit_lt hm ((finTupleEquivPow hm d f).1) p.1)).src.1 = u.1) :=
        fun h ↦ hf_inc (hmem_iff.mp h)
      simp [hsrc_no, hf_inc]
  · have hempty_inc : incidentFinset G u = ∅ := card_eq_zero.mp (by omega)
    have hno_f : ∀ f : Fin d → Fin m, ¬ (∀ p : Fin d, f p ∈ incidentFinset G u) := fun f hf ↦ by
      have h0 := hf ⟨0, by omega⟩; rw [hempty_inc] at h0; exact notMem_empty _ h0
    have hnil : ((List.range (m ^ d)).flatMap fun tup ↦
        if 1 ≤ (incidentFinset G u).card ∧
            ∀ p : Fin d, (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 =
              u.1
        then [mkKhotRegevConstraint d G fun p ↦ ⟨baseMDigit m tup p.1, baseMDigit_lt hm tup p.1⟩]
        else []) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro _ _; simp [hdu]
    rw [hnil]; simp [hno_f]

private lemma countP_khotRegevMap_eq_sum {d σ : ℕ} (hd : 1 ≤ d) (G : UniqueGame σ)
    (hm : 1 ≤ G.constraints.length)
    (P : DAryUniqueGameConstraint d (G.numVars * d) σ → Bool) :
    ((List.range (G.numVars * (2 * G.constraints.length ^ d) *
        G.constraints.length ^ d)).flatMap (khotRegevSlot d G hm)).countP P =
      ∑ u : Fin G.numVars,
        khotRegevWeight d G.constraints.length (incidentFinset G u).card *
          (univ.filter fun f : Fin d → Fin G.constraints.length ↦
            (∀ p : Fin d, f p ∈ incidentFinset G u) ∧
              P (mkKhotRegevConstraint d G f) = true).card := by
  let m := G.constraints.length
  let B := 2 * m ^ d
  have hM_pos : 0 < m ^ d := Nat.pow_pos (by omega)
  have hB_pos : 0 < B := by dsimp [B]; omega
  let slotF : ℕ → ℕ → ℕ → List (DAryUniqueGameConstraint d (G.numVars * d) σ) :=
    fun u rep tup ↦
      if u < G.numVars ∧ 1 ≤ ugOutDeg G u ∧ rep < khotRegevWeight d m (ugOutDeg G u) ∧
          ∀ p : Fin d, (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 = u
      then [mkKhotRegevConstraint d G fun p ↦ ⟨baseMDigit m tup p.1, baseMDigit_lt hm tup p.1⟩]
      else []
  have hslot_eq : khotRegevSlot d G hm =
      fun idx ↦ slotF (idx / (B * m ^ d)) ((idx / m ^ d) % B) (idx % m ^ d) := rfl
  change ((List.range (G.numVars * B * m ^ d)).flatMap (khotRegevSlot d G hm)).countP P = _
  rw [hslot_eq, flatMap_triple_range G.numVars B (m ^ d) hB_pos hM_pos slotF]
  dsimp only [slotF]
  rw [List.countP_flatMap]
  have hrng_n : List.range G.numVars = (List.finRange G.numVars).map Fin.val := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_; simp
  rw [hrng_n, List.map_map, ← Fin.sum_univ_def]
  refine sum_congr rfl fun u _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [List.countP_flatMap]
  have hwu_le : khotRegevWeight d m (ugOutDeg G u.1) ≤ B := by
    dsimp [khotRegevWeight, B]
    split_ifs
    · omega
    · exact Nat.div_le_self _ _
  have hrep_sum : ((List.range B).map fun rep ↦
      ((List.range (m ^ d)).flatMap fun tup ↦
        if u.1 < G.numVars ∧ 1 ≤ ugOutDeg G u.1 ∧ rep < khotRegevWeight d m (ugOutDeg G u.1) ∧
            ∀ p : Fin d, (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 =
              u.1
        then [mkKhotRegevConstraint d G fun p ↦ ⟨baseMDigit m tup p.1, baseMDigit_lt hm tup p.1⟩]
        else []).countP P).sum =
      khotRegevWeight d m (ugOutDeg G u.1) *
        ((List.range (m ^ d)).flatMap fun tup ↦
          if 1 ≤ ugOutDeg G u.1 ∧
              ∀ p : Fin d, (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 =
                u.1
          then [mkKhotRegevConstraint d G fun p ↦ ⟨baseMDigit m tup p.1, baseMDigit_lt hm tup p.1⟩]
          else []).countP P := by
    let repF : ℕ → ℕ := fun rep ↦
      ((List.range (m ^ d)).flatMap fun tup ↦
        if u.1 < G.numVars ∧ 1 ≤ ugOutDeg G u.1 ∧ rep < khotRegevWeight d m (ugOutDeg G u.1) ∧
            ∀ p : Fin d, (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 =
              u.1
        then [mkKhotRegevConstraint d G fun p ↦ ⟨baseMDigit m tup p.1, baseMDigit_lt hm tup p.1⟩]
        else []).countP P
    let innerCnt := ((List.range (m ^ d)).flatMap fun tup ↦
      if 1 ≤ ugOutDeg G u.1 ∧
          ∀ p : Fin d, (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 = u.1
      then [mkKhotRegevConstraint d G fun p ↦ ⟨baseMDigit m tup p.1, baseMDigit_lt hm tup p.1⟩]
      else []).countP P
    change ((List.range B).map repF).sum = _
    have hsplit := list_range_add (khotRegevWeight d m (ugOutDeg G u.1))
      (B - khotRegevWeight d m (ugOutDeg G u.1))
    rw [Nat.add_sub_cancel' hwu_le] at hsplit
    rw [hsplit, List.map_append, List.sum_append]
    have hleft : ((List.range (khotRegevWeight d m (ugOutDeg G u.1))).map repF).sum =
        khotRegevWeight d m (ugOutDeg G u.1) * innerCnt := by
      have heq_map : ((List.range (khotRegevWeight d m (ugOutDeg G u.1))).map fun rep ↦
          ((List.range (m ^ d)).flatMap fun tup ↦
            if u.1 < G.numVars ∧ 1 ≤ ugOutDeg G u.1 ∧
                rep < khotRegevWeight d m (ugOutDeg G u.1) ∧
                ∀ p : Fin d,
                  (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 = u.1
            then [mkKhotRegevConstraint d G
              fun p ↦ ⟨baseMDigit m tup p.1, baseMDigit_lt hm tup p.1⟩]
            else []).countP P) =
          List.replicate (khotRegevWeight d m (ugOutDeg G u.1)) innerCnt := by
        refine List.ext_getElem (by simp) fun r hr1 hr2 ↦ ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        have hr_lt : r < khotRegevWeight d m (ugOutDeg G u.1) := by simpa using hr1
        congr 1
        refine List.flatMap_congr fun tup _ ↦ ?_
        simp [u.2, hr_lt]
      rw [heq_map, List.sum_replicate, smul_eq_mul]
    have hright : (((List.range (B - khotRegevWeight d m (ugOutDeg G u.1))).map
        (khotRegevWeight d m (ugOutDeg G u.1) + ·)).map repF).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro v hv
      rcases List.mem_map.mp hv with ⟨rep, hrep, rfl⟩
      rcases List.mem_map.mp hrep with ⟨q, -, rfl⟩
      have hnot : ¬ (khotRegevWeight d m (ugOutDeg G u.1) + q <
          khotRegevWeight d m (ugOutDeg G u.1)) := by omega
      have hnil : ((List.range (m ^ d)).flatMap fun tup ↦
          if u.1 < G.numVars ∧ 1 ≤ ugOutDeg G u.1 ∧
              khotRegevWeight d m (ugOutDeg G u.1) + q < khotRegevWeight d m (ugOutDeg G u.1) ∧
              ∀ p : Fin d,
                (G.constraints[baseMDigit m tup p.1]'(baseMDigit_lt hm tup p.1)).src.1 = u.1
          then [mkKhotRegevConstraint d G
            fun p ↦ ⟨baseMDigit m tup p.1, baseMDigit_lt hm tup p.1⟩]
          else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro tup _
        simp [hnot]
      dsimp only [repF]
      rw [hnil]; rfl
    rw [hleft, hright, Nat.add_zero]
  rw [ugOutDeg_eq_card_incidentFinset G u] at hrep_sum ⊢
  dsimp only [Function.comp_def, m] at hrep_sum ⊢
  rw [hrep_sum, countP_khotRegevTuple_eq_filter_card hd G hm u P]

private lemma length_khotRegevMap_bounds {d σ : ℕ} (hd : 1 ≤ d) (G : UniqueGame σ)
    (hm : 1 ≤ G.constraints.length) :
    G.constraints.length ^ (d + 1) ≤ (khotRegevMap d σ G).constraints.length ∧
      (khotRegevMap d σ G).constraints.length ≤ 2 * G.constraints.length ^ (d + 1) := by
  let m := G.constraints.length
  have hlen_eq : (khotRegevMap d σ G).constraints.length =
      ∑ u : Fin G.numVars,
        khotRegevWeight d m (incidentFinset G u).card * (incidentFinset G u).card ^ d := by
    rw [khotRegevMap_of_pos d σ G hm, ← List.countP_true,
      countP_khotRegevMap_eq_sum hd G hm (fun _ ↦ true)]
    refine sum_congr rfl fun u _ ↦ ?_
    congr 1
    have hset : (univ.filter fun f : Fin d → Fin m ↦
        (∀ p : Fin d, f p ∈ incidentFinset G u) ∧ true = true) =
        Fintype.piFinset (fun _ : Fin d ↦ incidentFinset G u) := by
      ext f; simp [Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have hpt : ∀ u : Fin G.numVars,
      (incidentFinset G u).card * m ^ d ≤
        khotRegevWeight d m (incidentFinset G u).card * (incidentFinset G u).card ^ d ∧
      khotRegevWeight d m (incidentFinset G u).card * (incidentFinset G u).card ^ d ≤
        2 * (incidentFinset G u).card * m ^ d := by
    intro u
    let du := (incidentFinset G u).card
    have hdu_le : du ≤ m := by
      have hsub : incidentFinset G u ⊆ univ := subset_univ _
      exact (card_le_card hsub).trans_eq (by simp [m])
    by_cases h0 : du = 0
    · simp [du, h0, khotRegevWeight]
    · have hdu_pos : 1 ≤ du := by omega
      have hd1 : d = (d - 1) + 1 := by omega
      have hpow_split : du ^ d = du ^ (d - 1) * du := by conv_lhs => rw [hd1, pow_succ]
      have hwu_def : khotRegevWeight d m du = (2 * m ^ d) / du ^ (d - 1) := by
        simp [khotRegevWeight, h0]
      have hupper : khotRegevWeight d m du * du ^ d ≤ 2 * du * m ^ d := by
        rw [hpow_split, ← Nat.mul_assoc, hwu_def]
        calc (2 * m ^ d) / du ^ (d - 1) * du ^ (d - 1) * du
          _ ≤ (2 * m ^ d) * du := Nat.mul_le_mul_right du (Nat.div_mul_le_self _ _)
          _ = 2 * du * m ^ d := by ring
      have hlower : du * m ^ d ≤ khotRegevWeight d m du * du ^ d := by
        rw [hpow_split, ← Nat.mul_assoc, hwu_def]
        have hrem_lt : (2 * m ^ d) % du ^ (d - 1) < du ^ (d - 1) :=
          Nat.mod_lt _ (Nat.pow_pos (by omega))
        have hdu_pow_le : du ^ (d - 1) ≤ m ^ d :=
          (Nat.pow_le_pow_left hdu_le (d - 1)).trans (Nat.pow_le_pow_right hm (by omega))
        have hdiv_mod := Nat.div_add_mod (2 * m ^ d) (du ^ (d - 1))
        have hge_md : m ^ d ≤ (2 * m ^ d) / du ^ (d - 1) * du ^ (d - 1) := by
          have hmul_comm : du ^ (d - 1) * ((2 * m ^ d) / du ^ (d - 1)) =
              (2 * m ^ d) / du ^ (d - 1) * du ^ (d - 1) := Nat.mul_comm _ _
          omega
        calc du * m ^ d
          _ = m ^ d * du := Nat.mul_comm _ _
          _ ≤ (2 * m ^ d) / du ^ (d - 1) * du ^ (d - 1) * du := Nat.mul_le_mul_right du hge_md
      exact ⟨hlower, hupper⟩
  rw [hlen_eq]
  constructor
  · calc m ^ (d + 1)
      _ = m * m ^ d := by rw [pow_succ']
      _ = (∑ u : Fin G.numVars, (incidentFinset G u).card) * m ^ d := by
          rw [sum_incidentFinset_card]
      _ = ∑ u : Fin G.numVars, (incidentFinset G u).card * m ^ d := sum_mul _ _ _
      _ ≤ ∑ u : Fin G.numVars,
            khotRegevWeight d m (incidentFinset G u).card * (incidentFinset G u).card ^ d :=
          sum_le_sum fun u _ ↦ (hpt u).1
  · calc (∑ u : Fin G.numVars,
            khotRegevWeight d m (incidentFinset G u).card * (incidentFinset G u).card ^ d)
      _ ≤ ∑ u : Fin G.numVars, 2 * (incidentFinset G u).card * m ^ d :=
          sum_le_sum fun u _ ↦ (hpt u).2
      _ = 2 * (∑ u : Fin G.numVars, (incidentFinset G u).card) * m ^ d := by
          simp_rw [mul_assoc, ← mul_sum, ← sum_mul]
      _ = 2 * m ^ (d + 1) := by rw [sum_incidentFinset_card, pow_succ']; ring

/-- For $d \ge 1$, `khotRegevMap d σ G` always has a nonempty constraint list. -/
theorem khotRegevMap_constraints_ne_nil {d σ : ℕ} (hd : 1 ≤ d) (G : UniqueGame σ) :
    (khotRegevMap d σ G).constraints ≠ [] := by
  by_cases hm : 1 ≤ G.constraints.length
  · have hpos : 1 ≤ (khotRegevMap d σ G).constraints.length :=
      (Nat.one_le_pow _ _ hm).trans (length_khotRegevMap_bounds hd G hm).1
    exact List.length_pos_iff.mp (by omega)
  · rw [khotRegevMap_of_not_pos d σ G hm]
    simp [trivialSatDAryUG]

private lemma khotRegev_unsat_le {d σ : ℕ} (G : UniqueGame σ)
    (A : Fin G.numVars → Fin σ) (lenH satH : ℕ)
    (hsum_sat : (∑ u : Fin G.numVars,
        ((incidentFinset G u).filter fun j ↦ (G.constraints[j.1]'j.2).Satisfies A).card) =
      G.constraints.countP fun c ↦ decide (c.Satisfies A))
    (hsat_ge : (∑ u : Fin G.numVars,
        khotRegevWeight d G.constraints.length (incidentFinset G u).card *
          ((incidentFinset G u).filter fun j ↦ (G.constraints[j.1]'j.2).Satisfies A).card ^ d) ≤
      satH)
    (hlen_eq : lenH = ∑ u : Fin G.numVars,
        khotRegevWeight d G.constraints.length (incidentFinset G u).card *
          (incidentFinset G u).card ^ d) :
    lenH - satH ≤ 2 * d * G.constraints.length ^ d *
      (G.constraints.length - (G.constraints.countP fun c ↦ decide (c.Satisfies A))) := by
  let m := G.constraints.length
  let satSet : Fin G.numVars → Finset (Fin m) := fun u ↦
    (incidentFinset G u).filter fun j ↦ (G.constraints[j.1]'j.2).Satisfies A
  have hsub_le : lenH - satH ≤ ∑ u : Fin G.numVars,
      khotRegevWeight d m (incidentFinset G u).card *
        ((incidentFinset G u).card ^ d - (satSet u).card ^ d) := by
    have hsum_add : (∑ u : Fin G.numVars,
        khotRegevWeight d m (incidentFinset G u).card * (satSet u).card ^ d) +
      (∑ u : Fin G.numVars,
        khotRegevWeight d m (incidentFinset G u).card *
          ((incidentFinset G u).card ^ d - (satSet u).card ^ d)) = lenH := by
      rw [hlen_eq, ← sum_add_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.pow_le_pow_left (card_filter_le _ _) d)]
    dsimp only [satSet, m] at hsum_add ⊢
    omega
  refine hsub_le.trans ?_
  have hterm_le : ∀ u : Fin G.numVars,
      khotRegevWeight d m (incidentFinset G u).card *
        ((incidentFinset G u).card ^ d - (satSet u).card ^ d) ≤
      2 * d * m ^ d * ((incidentFinset G u).card - (satSet u).card) := by
    intro u
    let du := (incidentFinset G u).card; let su := (satSet u).card
    have hpow_diff := pow_sub_pow_le_mul_sub d (card_filter_le _ _ : su ≤ du)
    have hwu_mul : khotRegevWeight d m du * du ^ (d - 1) ≤ 2 * m ^ d := by
      dsimp [khotRegevWeight]; split_ifs
      · simp
      · exact Nat.div_mul_le_self _ _
    calc khotRegevWeight d m du * (du ^ d - su ^ d)
      _ ≤ khotRegevWeight d m du * (d * du ^ (d - 1) * (du - su)) :=
          Nat.mul_le_mul_left _ hpow_diff
      _ = d * (khotRegevWeight d m du * du ^ (d - 1)) * (du - su) := by ring
      _ ≤ d * (2 * m ^ d) * (du - su) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hwu_mul)
      _ = 2 * d * m ^ d * (du - su) := by ring
  calc (∑ u : Fin G.numVars,
          khotRegevWeight d m (incidentFinset G u).card *
            ((incidentFinset G u).card ^ d - (satSet u).card ^ d))
    _ ≤ ∑ u : Fin G.numVars, 2 * d * m ^ d * ((incidentFinset G u).card - (satSet u).card) :=
        sum_le_sum fun u _ ↦ hterm_le u
    _ = 2 * d * m ^ d * ∑ u : Fin G.numVars, ((incidentFinset G u).card - (satSet u).card) :=
        (mul_sum _ _ _).symm
    _ = 2 * d * m ^ d * (m - (G.constraints.countP fun c ↦ decide (c.Satisfies A))) := by
        congr 1
        have hsum_split : (∑ u : Fin G.numVars, (satSet u).card) +
            (∑ u : Fin G.numVars, ((incidentFinset G u).card - (satSet u).card)) =
            ∑ u : Fin G.numVars, (incidentFinset G u).card := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun u _ ↦ Nat.add_sub_of_le (card_filter_le _ _)
        change (∑ u : Fin G.numVars, (satSet u).card) = _ at hsum_sat
        rw [hsum_sat, sum_incidentFinset_card] at hsum_split
        omega

/-- **Completeness of `khotRegevMap`**: if $\sigma \ge 1$, $d \ge 1$, and
$1 - \delta \le G.\mathrm{optValue}$ ($\delta \ge 0$), then
$$1 - 2 d \delta \le (\mathrm{khotRegevMap}\,d\,\sigma\,G).\mathrm{strongValue}.$$ -/
theorem khotRegevMap_strongValue_ge {d σ : ℕ} (hd : 1 ≤ d) (hσ : 1 ≤ σ) (G : UniqueGame σ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hval : 1 - δ ≤ G.optValue) :
    1 - 2 * (d : ℝ) * δ ≤ (khotRegevMap d σ G).strongValue := by
  by_cases hm : 1 ≤ G.constraints.length
  · obtain ⟨A, hA⟩ := UniqueGame.exists_assignValue_eq_optValue hσ G
    rw [← hA] at hval
    let m := G.constraints.length
    have hemp_G : G.constraints.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.length_pos_iff.mp (by omega))
    rw [UniqueGame.assignValue_def, hemp_G] at hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hval
    let B : Fin (G.numVars * d) → Fin σ := fun w ↦
      A ⟨w.1 / d, (Nat.div_lt_iff_lt_mul (by omega)).mpr w.2⟩
    have hH_eq : (khotRegevMap d σ G).numVars = G.numVars * d := by
      rw [khotRegevMap_of_pos d σ G hm]
    let B' : Fin (khotRegevMap d σ G).numVars → Fin σ := B ∘ Fin.cast hH_eq
    refine le_trans ?_ ((khotRegevMap d σ G).strongAssignValue_le_strongValue B')
    have hne_H := khotRegevMap_constraints_ne_nil hd G
    have hemp_H : (khotRegevMap d σ G).constraints.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr hne_H
    rw [DAryUniqueGame.strongAssignValue_def, hemp_H]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let satSet : Fin G.numVars → Finset (Fin m) := fun u ↦
      (incidentFinset G u).filter fun j ↦ (G.constraints[j.1]'j.2).Satisfies A
    have hsum_sat : (∑ u : Fin G.numVars, (satSet u).card) =
        G.constraints.countP fun c ↦ decide (c.Satisfies A) := by
      simp_rw [satSet, incidentFinset, filter_filter, card_filter]
      rw [sum_comm]
      have hinner : ∀ j : Fin m,
          (∑ u : Fin G.numVars,
            if (G.constraints[j.1]'j.2).src = u ∧
              (G.constraints[j.1]'j.2).Satisfies A then 1 else 0)
          = if (G.constraints[j.1]'j.2).Satisfies A then 1 else 0 := by
        intro j
        by_cases hs : (G.constraints[j.1]'j.2).Satisfies A <;> simp [hs]
      simp_rw [hinner]
      rw [countP_eq_sum_fin]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hs : (G.constraints[j.1]'j.2).Satisfies A <;> simp [hs]
    have hsat_H_ge : (∑ u : Fin G.numVars,
        khotRegevWeight d m (incidentFinset G u).card * (satSet u).card ^ d) ≤
        (khotRegevMap d σ G).constraints.countP fun c ↦ decide (c.StronglySatisfies B') := by
      have hcnt_eq : ((khotRegevMap d σ G).constraints.countP
          fun c ↦ decide (c.StronglySatisfies B')) =
          ((List.range (G.numVars * (2 * m ^ d) * m ^ d)).flatMap
            (khotRegevSlot d G hm)).countP fun c ↦ decide (c.StronglySatisfies B) := by
        have hmap := khotRegevMap_of_pos d σ G hm
        dsimp only [B', m]
        generalize khotRegevMap d σ G = H at hmap hH_eq ⊢
        subst hmap
        rfl
      rw [hcnt_eq, countP_khotRegevMap_eq_sum hd G hm]
      refine sum_le_sum fun u _ ↦ Nat.mul_le_mul_left _ ?_
      have hpi : (Fintype.piFinset fun _ : Fin d ↦ satSet u).card = (satSet u).card ^ d := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      rw [← hpi]
      refine card_le_card fun f hf ↦ ?_
      rw [Fintype.mem_piFinset] at hf
      rw [mem_filter]
      refine ⟨mem_univ f, fun p ↦ (mem_filter.mp (hf p)).1, decide_eq_true ?_⟩
      intro p q
      have hp_sat : (G.constraints[(f p).1]'(f p).2).Satisfies A := (mem_filter.mp (hf p)).2
      have hq_sat : (G.constraints[(f q).1]'(f q).2).Satisfies A := (mem_filter.mp (hf q)).2
      have hp_src : (G.constraints[(f p).1]'(f p).2).src = u :=
        (mem_filter.mp (mem_filter.mp (hf p)).1).2
      have hq_src : (G.constraints[(f q).1]'(f q).2).src = u :=
        (mem_filter.mp (mem_filter.mp (hf q)).1).2
      have hdiv_p : (((G.constraints[(f p).1]'(f p).2).dst.1 * d + p.1) / d) =
          (G.constraints[(f p).1]'(f p).2).dst.1 := by
        rw [Nat.mul_comm _ d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.2, Nat.add_zero]
      have hdiv_q : (((G.constraints[(f q).1]'(f q).2).dst.1 * d + q.1) / d) =
          (G.constraints[(f q).1]'(f q).2).dst.1 := by
        rw [Nat.mul_comm _ d, Nat.mul_add_div hd, Nat.div_eq_of_lt q.2, Nat.add_zero]
      have hBp : B ((mkKhotRegevConstraint d G f).vars p) =
          A (G.constraints[(f p).1]'(f p).2).dst := by
        dsimp [B, mkKhotRegevConstraint]; congr 1; exact Fin.ext hdiv_p
      have hBq : B ((mkKhotRegevConstraint d G f).vars q) =
          A (G.constraints[(f q).1]'(f q).2).dst := by
        dsimp [B, mkKhotRegevConstraint]; congr 1; exact Fin.ext hdiv_q
      dsimp [mkKhotRegevConstraint] at hBp hBq ⊢
      rw [hBp, hBq, hp_sat, hq_sat, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        hp_src, hq_src]
    have hlen_eq : (khotRegevMap d σ G).constraints.length =
        ∑ u : Fin G.numVars,
          khotRegevWeight d m (incidentFinset G u).card * (incidentFinset G u).card ^ d := by
      rw [khotRegevMap_of_pos d σ G hm, ← List.countP_true,
        countP_khotRegevMap_eq_sum hd G hm (fun _ ↦ true)]
      refine sum_congr rfl fun u _ ↦ ?_
      congr 1
      have hset : (univ.filter fun f : Fin d → Fin m ↦
          (∀ p : Fin d, f p ∈ incidentFinset G u) ∧ true = true) =
          Fintype.piFinset (fun _ : Fin d ↦ incidentFinset G u) := by
        ext f; simp [Fintype.mem_piFinset]
      rw [hset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    let unsat_H := (khotRegevMap d σ G).constraints.length -
      ((khotRegevMap d σ G).constraints.countP fun c ↦ decide (c.StronglySatisfies B'))
    have hunsat_le : unsat_H ≤
        2 * d * m ^ d * (m - (G.constraints.countP fun c ↦ decide (c.Satisfies A))) :=
      khotRegev_unsat_le G A _ _ hsum_sat hsat_H_ge hlen_eq
    have hL_ge : (m : ℝ) ^ (d + 1) ≤ (khotRegevMap d σ G).constraints.length := by
      exact_mod_cast (length_khotRegevMap_bounds hd G hm).1
    have hL_pos : (0 : ℝ) < (khotRegevMap d σ G).constraints.length :=
      lt_of_lt_of_le (by positivity) hL_ge
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsat_le_len : ((khotRegevMap d σ G).constraints.countP
        fun c ↦ decide (c.StronglySatisfies B')) ≤
        (khotRegevMap d σ G).constraints.length := List.countP_le_length
    have hunsat_real : ((khotRegevMap d σ G).constraints.length : ℝ) -
        ((khotRegevMap d σ G).constraints.countP fun c ↦ decide (c.StronglySatisfies B') : ℝ) ≤
        2 * (d : ℝ) * ((m : ℝ) ^ (d + 1) * δ) := by
      have hle_G : (G.constraints.countP fun c ↦ decide (c.Satisfies A)) ≤ m :=
        List.countP_le_length
      have h1 : ((khotRegevMap d σ G).constraints.length : ℝ) -
          ((khotRegevMap d σ G).constraints.countP fun c ↦ decide (c.StronglySatisfies B') : ℝ) ≤
          2 * (d : ℝ) * (m : ℝ) ^ d *
            ((m : ℝ) - (G.constraints.countP fun c ↦ decide (c.Satisfies A) : ℝ)) := by
        have hc := (Nat.cast_le (α := ℝ)).mpr hunsat_le
        dsimp only [unsat_H] at hc
        rwa [Nat.cast_sub hsat_le_len, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_pow, Nat.cast_sub hle_G] at hc
      have h2 : (m : ℝ) - (G.constraints.countP fun c ↦ decide (c.Satisfies A) : ℝ) ≤
          (m : ℝ) * δ := by
        have hv := (le_div_iff₀ hm_pos).mp hval
        linarith
      calc ((khotRegevMap d σ G).constraints.length : ℝ) -
            ((khotRegevMap d σ G).constraints.countP fun c ↦ decide (c.StronglySatisfies B') : ℝ)
        _ ≤ 2 * (d : ℝ) * (m : ℝ) ^ d *
              ((m : ℝ) - (G.constraints.countP fun c ↦ decide (c.Satisfies A) : ℝ)) := h1
        _ ≤ 2 * (d : ℝ) * (m : ℝ) ^ d * ((m : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * (d : ℝ) * ((m : ℝ) ^ (d + 1) * δ) := by rw [pow_succ]; ring
    rw [le_div_iff₀ hL_pos]
    have hprod_le : (m : ℝ) ^ (d + 1) * δ ≤
        ((khotRegevMap d σ G).constraints.length : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hL_ge hδ
    nlinarith
  · rw [khotRegevMap_of_not_pos d σ G hm, (trivialSatDAryUG_props hσ).2.2]
    nlinarith

private lemma khotRegev_weak_tuple_card_le {d σ : ℕ} (hd : 2 ≤ d) (G : UniqueGame σ)
    (B : Fin (G.numVars * d) → Fin σ)
    (αStar : Fin G.numVars → Fin d → Fin σ)
    (hcup_le_star : ∀ (u : Fin G.numVars) (p : Fin d) (α : Fin σ),
      ((incidentFinset G u).filter fun j ↦
        (G.constraints[j.1]'j.2).perm.symm
          (B ⟨(G.constraints[j.1]'j.2).dst.1 * d + p.1,
            by have := (G.constraints[j.1]'j.2).dst.2; have := p.2; nlinarith⟩) = α).card ≤
      ((incidentFinset G u).filter fun j ↦
        (G.constraints[j.1]'j.2).perm.symm
          (B ⟨(G.constraints[j.1]'j.2).dst.1 * d + p.1,
            by have := (G.constraints[j.1]'j.2).dst.2; have := p.2; nlinarith⟩) =
            αStar u p).card)
    (u : Fin G.numVars) :
    (univ.filter fun f : Fin d → Fin G.constraints.length ↦
      (∀ p : Fin d, f p ∈ incidentFinset G u) ∧
        decide ((mkKhotRegevConstraint d G f).WeaklySatisfies B) = true).card ≤
      d * (incidentFinset G u).card ^ (d - 1) *
        ∑ p : Fin d, ((incidentFinset G u).filter fun j ↦
          (G.constraints[j.1]'j.2).perm.symm
            (B ⟨(G.constraints[j.1]'j.2).dst.1 * d + p.1,
              by have := (G.constraints[j.1]'j.2).dst.2; have := p.2; nlinarith⟩) =
              αStar u p).card := by
  let m := G.constraints.length
  let evalEdge : Fin m → Fin d → Fin σ := fun j p ↦
    let cj := G.constraints[j.1]'j.2
    cj.perm.symm (B ⟨cj.dst.1 * d + p.1, by have := cj.dst.2; have := p.2; nlinarith⟩)
  let cup : Fin d → Fin σ → ℕ := fun p α ↦
    ((incidentFinset G u).filter fun j ↦ evalEdge j p = α).card
  have hsum_cup : ∀ p, (∑ α : Fin σ, cup p α) = (incidentFinset G u).card := fun p ↦ by
    simp_rw [cup, card_filter]; rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, smul_eq_mul, mul_one]
  let du := (incidentFinset G u).card
  let pairSet : Fin d → Fin d → Fin σ → Finset (Fin d → Fin m) := fun p q α ↦
    Fintype.piFinset fun r : Fin d ↦
      if r = p then (incidentFinset G u).filter (fun j ↦ evalEdge j p = α)
      else if r = q then (incidentFinset G u).filter (fun j ↦ evalEdge j q = α)
      else incidentFinset G u
  have hsub : (univ.filter fun f : Fin d → Fin m ↦
      (∀ p : Fin d, f p ∈ incidentFinset G u) ∧
        decide ((mkKhotRegevConstraint d G f).WeaklySatisfies B) = true) ⊆
      univ.biUnion fun p : Fin d ↦ (univ.erase p).biUnion fun q ↦
        univ.biUnion fun α : Fin σ ↦ pairSet p q α := by
    intro f hf
    rcases (mem_filter.mp hf).2 with ⟨hf_inc, hweak⟩
    rcases of_decide_eq_true hweak with ⟨p, q, hpq, heq_pq⟩
    rw [mem_biUnion]; refine ⟨p, mem_univ p, ?_⟩
    rw [mem_biUnion]; refine ⟨q, mem_erase.mpr ⟨hpq.symm, mem_univ q⟩, ?_⟩
    rw [mem_biUnion]; refine ⟨evalEdge (f p) p, mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]; intro r
    by_cases hrp : r = p
    · subst hrp; simp only [↓reduceIte]; exact mem_filter.mpr ⟨hf_inc r, rfl⟩
    · by_cases hrq : r = q
      · subst hrq; simp only [hrp, ↓reduceIte]; exact mem_filter.mpr ⟨hf_inc r, heq_pq.symm⟩
      · simp [hrp, hrq, hf_inc r]
  have hpair_card : ∀ (p q : Fin d), q ≠ p → ∀ α : Fin σ,
      (pairSet p q α).card = cup p α * cup q α * du ^ (d - 2) := by
    intro p q hqp α; dsimp [pairSet]; rw [Fintype.card_piFinset]
    rw [← mul_prod_erase univ _ (mem_univ p)]; simp only [↓reduceIte]
    have hq_mem : q ∈ univ.erase p := mem_erase.mpr ⟨hqp, mem_univ q⟩
    rw [← mul_prod_erase (univ.erase p) _ hq_mem]; simp only [hqp, ↓reduceIte]
    have hrest : (∏ r ∈ (univ.erase p).erase q,
        (if r = p then (incidentFinset G u).filter (fun j ↦ evalEdge j p = α)
         else if r = q then (incidentFinset G u).filter (fun j ↦ evalEdge j q = α)
         else incidentFinset G u).card) = du ^ (d - 2) := by
      have hcongr : (∏ r ∈ (univ.erase p).erase q,
          (if r = p then (incidentFinset G u).filter (fun j ↦ evalEdge j p = α)
           else if r = q then (incidentFinset G u).filter (fun j ↦ evalEdge j q = α)
           else incidentFinset G u).card) = ∏ _r ∈ (univ.erase p).erase q, du :=
        prod_congr rfl fun r hr ↦ by
          simp [(mem_erase.mp (mem_erase.mp hr).2).1, (mem_erase.mp hr).1, du]
      rw [hcongr, prod_const, card_erase_of_mem hq_mem, card_erase_of_mem (mem_univ p),
        card_univ, Fintype.card_fin]
      congr 1
    rw [hrest]; dsimp [cup]; ring
  calc (univ.filter fun f : Fin d → Fin m ↦
        (∀ p : Fin d, f p ∈ incidentFinset G u) ∧
          decide ((mkKhotRegevConstraint d G f).WeaklySatisfies B) = true).card
    _ ≤ (univ.biUnion fun p : Fin d ↦ (univ.erase p).biUnion fun q ↦
          univ.biUnion fun α : Fin σ ↦ pairSet p q α).card := card_le_card hsub
    _ ≤ ∑ p : Fin d, ∑ q ∈ univ.erase p, ∑ α : Fin σ, (pairSet p q α).card :=
        card_biUnion_le.trans (sum_le_sum fun p _ ↦
          card_biUnion_le.trans (sum_le_sum fun q _ ↦ card_biUnion_le))
    _ = ∑ p : Fin d, ∑ q ∈ univ.erase p, (∑ α : Fin σ, cup p α * cup q α) * du ^ (d - 2) := by
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q hq ↦ ?_
        rw [sum_mul]; exact sum_congr rfl fun α _ ↦ hpair_card p q (mem_erase.mp hq).1 α
    _ ≤ ∑ p : Fin d, ∑ _q ∈ univ.erase p, (cup p (αStar u p) * du) * du ^ (d - 2) := by
        refine sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ Nat.mul_le_mul_right _ ?_
        calc (∑ α : Fin σ, cup p α * cup q α)
          _ ≤ ∑ α : Fin σ, cup p (αStar u p) * cup q α :=
              sum_le_sum fun α _ ↦ Nat.mul_le_mul_right _ (hcup_le_star u p α)
          _ = cup p (αStar u p) * ∑ α : Fin σ, cup q α := (mul_sum _ _ _).symm
          _ = cup p (αStar u p) * du := by rw [hsum_cup]
    _ ≤ ∑ p : Fin d, d * (cup p (αStar u p) * du ^ (d - 1)) := by
        refine sum_le_sum fun p _ ↦ ?_
        rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]
        have hd_pow : du * du ^ (d - 2) = du ^ (d - 1) := by
          rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
        calc (d - 1) * (cup p (αStar u p) * du * du ^ (d - 2))
          _ = (d - 1) * (cup p (αStar u p) * (du * du ^ (d - 2))) := by ring
          _ = (d - 1) * (cup p (αStar u p) * du ^ (d - 1)) := by rw [hd_pow]
          _ ≤ d * (cup p (αStar u p) * du ^ (d - 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = d * du ^ (d - 1) * ∑ p : Fin d, cup p (αStar u p) := by
        rw [mul_sum]; exact sum_congr rfl fun p _ ↦ by ring

/-- **Soundness of `khotRegevMap`**: if $\sigma \ge 1$, $d \ge 2$, `G.IsBipartite`,
`G.constraints ≠ []`, and $G.\mathrm{optValue} \le \delta$, then
$$(\mathrm{khotRegevMap}\,d\,\sigma\,G).\mathrm{weakValue} \le 2 d^2 \delta.$$ -/
theorem khotRegevMap_weakValue_le {d σ : ℕ} (hd : 2 ≤ d) (hσ : 1 ≤ σ) (G : UniqueGame σ)
    (hbip : G.IsBipartite) (hne : G.constraints ≠ []) {δ : ℝ} (hval : G.optValue ≤ δ) :
    (khotRegevMap d σ G).weakValue ≤ 2 * (d : ℝ) ^ 2 * δ := by
  have hm : 1 ≤ G.constraints.length := List.length_pos_iff.mpr hne
  have hd1 : 1 ≤ d := by omega
  obtain ⟨side, hside⟩ := hbip
  let m := G.constraints.length
  refine DAryUniqueGame.weakValue_le_of_forall hσ _ fun B' ↦ ?_
  have hH_eq : (khotRegevMap d σ G).numVars = G.numVars * d := by
      rw [khotRegevMap_of_pos d σ G hm]
  let B : Fin (G.numVars * d) → Fin σ := B' ∘ Fin.cast hH_eq.symm
  have hemp_H : (khotRegevMap d σ G).constraints.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (khotRegevMap_constraints_ne_nil hd1 G)
  rw [DAryUniqueGame.weakAssignValue_def, hemp_H]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let evalEdge : Fin m → Fin d → Fin σ := fun j p ↦
    let cj := G.constraints[j.1]'j.2
    cj.perm.symm (B ⟨cj.dst.1 * d + p.1, by have := cj.dst.2; have := p.2; nlinarith⟩)
  let cup : Fin G.numVars → Fin d → Fin σ → ℕ := fun u p α ↦
    ((incidentFinset G u).filter fun j ↦ evalEdge j p = α).card
  have hne_σ : (univ : Finset (Fin σ)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hex_star : ∃ αStar : Fin G.numVars → Fin d → Fin σ,
      ∀ u p α, cup u p α ≤ cup u p (αStar u p) := by
    refine ⟨fun u p ↦ (exists_mem_eq_sup' hne_σ (cup u p)).choose, fun u p α ↦ ?_⟩
    rw [← (exists_mem_eq_sup' hne_σ (cup u p)).choose_spec.2]
    exact le_sup' (cup u p) (mem_univ α)
  obtain ⟨αStar, hcup_le_star⟩ := hex_star
  have hsum_star_le : ∀ p : Fin d,
      ((∑ u : Fin G.numVars, cup u p (αStar u p) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
    intro p
    let Ap : Fin G.numVars → Fin σ := fun w ↦
      if side w then B ⟨w.1 * d + p.1, by have := w.2; have := p.2; nlinarith⟩
      else αStar w p
    have hsum_eq_sat : (∑ u : Fin G.numVars, cup u p (αStar u p)) =
        G.constraints.countP fun c ↦ decide (c.Satisfies Ap) := by
      simp_rw [cup, incidentFinset, filter_filter, card_filter]
      rw [sum_comm]
      have hinner : ∀ j : Fin m,
          (∑ u : Fin G.numVars,
            if (G.constraints[j.1]'j.2).src = u ∧ evalEdge j p = αStar u p then 1 else 0) =
          if (G.constraints[j.1]'j.2).Satisfies Ap then 1 else 0 := by
        intro j
        rcases hside (G.constraints[j.1]'j.2) (List.getElem_mem j.2) with ⟨hsrc_f, hdst_t⟩
        have hsat_iff : evalEdge j p = αStar (G.constraints[j.1]'j.2).src p ↔
            (G.constraints[j.1]'j.2).Satisfies Ap := by
          rw [UniqueGameConstraint.satisfies_def]
          dsimp [evalEdge, Ap]
          simp only [hdst_t, ↓reduceIte, hsrc_f, Bool.false_eq_true]
          exact Equiv.symm_apply_eq (G.constraints[j.1]'j.2).perm
        simp only [ite_and, sum_ite_eq, mem_univ, ↓reduceIte, hsat_iff]
      simp_rw [hinner]
      rw [countP_eq_sum_fin]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hs : (G.constraints[j.1]'j.2).Satisfies Ap <;> simp [hs]
    have hAp_le : G.assignValue Ap ≤ δ := (G.assignValue_le_optValue Ap).trans hval
    have hemp_G : G.constraints.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    rw [UniqueGame.assignValue_def, hemp_G] at hAp_le
    simp only [Bool.false_eq_true, ↓reduceIte] at hAp_le
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [hsum_eq_sat]
    linarith [(div_le_iff₀ hm_pos).mp hAp_le]
  have hcnt_eq : ((khotRegevMap d σ G).constraints.countP
      fun c ↦ decide (c.WeaklySatisfies B')) =
      ((List.range (G.numVars * (2 * m ^ d) * m ^ d)).flatMap
        (khotRegevSlot d G hm)).countP fun c ↦ decide (c.WeaklySatisfies B) := by
    have hmap := khotRegevMap_of_pos d σ G hm
    dsimp only [B, m]
    generalize khotRegevMap d σ G = H at hmap hH_eq B' ⊢
    subst hmap
    rfl
  have hweak_u : ∀ u : Fin G.numVars,
      (univ.filter fun f : Fin d → Fin m ↦
        (∀ p : Fin d, f p ∈ incidentFinset G u) ∧
          decide ((mkKhotRegevConstraint d G f).WeaklySatisfies B) = true).card ≤
      d * (incidentFinset G u).card ^ (d - 1) * ∑ p : Fin d, cup u p (αStar u p) :=
    khotRegev_weak_tuple_card_le hd G B αStar hcup_le_star
  have htot_weak : ((khotRegevMap d σ G).constraints.countP
      fun c ↦ decide (c.WeaklySatisfies B')) ≤
      2 * d * m ^ d * ∑ p : Fin d, ∑ u : Fin G.numVars, cup u p (αStar u p) := by
    rw [hcnt_eq, countP_khotRegevMap_eq_sum hd1 G hm]
    calc (∑ u : Fin G.numVars,
            khotRegevWeight d m (incidentFinset G u).card *
              (univ.filter fun f : Fin d → Fin m ↦
                (∀ p : Fin d, f p ∈ incidentFinset G u) ∧
                  decide ((mkKhotRegevConstraint d G f).WeaklySatisfies B) = true).card)
      _ ≤ ∑ u : Fin G.numVars,
            khotRegevWeight d m (incidentFinset G u).card *
              (d * (incidentFinset G u).card ^ (d - 1) * ∑ p : Fin d, cup u p (αStar u p)) :=
          sum_le_sum fun u _ ↦ Nat.mul_le_mul_left _ (hweak_u u)
      _ ≤ ∑ u : Fin G.numVars, 2 * d * m ^ d * ∑ p : Fin d, cup u p (αStar u p) := by
          refine sum_le_sum fun u _ ↦ ?_
          have hwu_mul : khotRegevWeight d m (incidentFinset G u).card *
              (incidentFinset G u).card ^ (d - 1) ≤ 2 * m ^ d := by
            dsimp [khotRegevWeight]
            split_ifs
            · simp
            · exact Nat.div_mul_le_self _ _
          calc khotRegevWeight d m (incidentFinset G u).card *
                (d * (incidentFinset G u).card ^ (d - 1) * ∑ p : Fin d, cup u p (αStar u p))
            _ = d * (khotRegevWeight d m (incidentFinset G u).card *
                  (incidentFinset G u).card ^ (d - 1)) * ∑ p : Fin d, cup u p (αStar u p) := by
                ring
            _ ≤ d * (2 * m ^ d) * ∑ p : Fin d, cup u p (αStar u p) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hwu_mul)
            _ = 2 * d * m ^ d * ∑ p : Fin d, cup u p (αStar u p) := by ring
      _ = 2 * d * m ^ d * ∑ p : Fin d, ∑ u : Fin G.numVars, cup u p (αStar u p) := by
          rw [← mul_sum, sum_comm]
  have hL_ge : (m : ℝ) ^ (d + 1) ≤ (khotRegevMap d σ G).constraints.length := by
    exact_mod_cast (length_khotRegevMap_bounds hd1 G hm).1
  have hL_pos : (0 : ℝ) < (khotRegevMap d σ G).constraints.length :=
    lt_of_lt_of_le (by positivity) hL_ge
  have hδ_nn : 0 ≤ δ := (G.optValue_mem_Icc).1.trans hval
  rw [div_le_iff₀ hL_pos]
  have hreal_weak : ((khotRegevMap d σ G).constraints.countP
      fun c ↦ decide (c.WeaklySatisfies B') : ℝ) ≤
      2 * (d : ℝ) ^ 2 * δ * (m : ℝ) ^ (d + 1) := by
    have hcast : ((khotRegevMap d σ G).constraints.countP
        fun c ↦ decide (c.WeaklySatisfies B') : ℝ) ≤
        2 * (d : ℝ) * (m : ℝ) ^ d *
          ∑ p : Fin d, ((∑ u : Fin G.numVars, cup u p (αStar u p) : ℕ) : ℝ) := by
      have hc := (Nat.cast_le (α := ℝ)).mpr htot_weak
      simpa [Nat.cast_sum] using hc
    have hsum_p : (∑ p : Fin d, ((∑ u : Fin G.numVars, cup u p (αStar u p) : ℕ) : ℝ)) ≤
        (d : ℝ) * ((m : ℝ) * δ) := by
      calc (∑ p : Fin d, ((∑ u : Fin G.numVars, cup u p (αStar u p) : ℕ) : ℝ))
        _ ≤ ∑ _p : Fin d, (m : ℝ) * δ := sum_le_sum fun p _ ↦ hsum_star_le p
        _ = (d : ℝ) * ((m : ℝ) * δ) := by simp [nsmul_eq_mul]
    calc ((khotRegevMap d σ G).constraints.countP
          fun c ↦ decide (c.WeaklySatisfies B') : ℝ)
      _ ≤ 2 * (d : ℝ) * (m : ℝ) ^ d * ((d : ℝ) * ((m : ℝ) * δ)) :=
          hcast.trans (mul_le_mul_of_nonneg_left hsum_p (by positivity))
      _ = 2 * (d : ℝ) ^ 2 * δ * (m : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
  exact hreal_weak.trans (mul_le_mul_of_nonneg_left hL_ge (by positivity))

/-- **Khot–Regev $d$-Ary Unique Games Theorem**: assuming
`UniqueGamesConjecture`, for every arity $d \ge 2$ and gap parameter $\gamma > 0$, there exists an
alphabet size $\sigma \ge 2$ such that distinguishing distinct-variable $d$-ary Unique Games of
strong value at least $1 - \gamma$ from those of weak value at most $\gamma$ is
`IsPromiseNPHard`. -/
theorem khotRegev_dAryUniqueGame_promiseNPHard_of_uniqueGamesConjecture
    (hUGC : UniqueGamesConjecture) {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ σ : ℕ, 2 ≤ σ ∧ IsPromiseNPHard (encodeDAryUniqueGame d σ)
      {H : DAryUniqueGame d σ | H.HasDistinctConstraints ∧ H.constraints ≠ [] ∧
        1 - γ ≤ H.strongValue}
      {H : DAryUniqueGame d σ | H.HasDistinctConstraints ∧ H.constraints ≠ [] ∧
        H.weakValue ≤ γ} := by
  let δ : ℝ := min (γ / (2 * (d : ℝ) ^ 2 + 1)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hγ (by positivity)) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h2d2_δ : 2 * (d : ℝ) ^ 2 * δ ≤ γ := by
    have hle : δ ≤ γ / (2 * (d : ℝ) ^ 2 + 1) := min_le_left _ _
    have hden : (0 : ℝ) < 2 * (d : ℝ) ^ 2 + 1 := by positivity
    calc 2 * (d : ℝ) ^ 2 * δ
      _ ≤ 2 * (d : ℝ) ^ 2 * (γ / (2 * (d : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (2 * (d : ℝ) ^ 2 + 1) * (γ / (2 * (d : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = γ := mul_div_cancel₀ γ hden.ne'
  have h2d_δ : 2 * (d : ℝ) * δ ≤ γ := by
    have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith
    calc 2 * (d : ℝ) * δ
      _ ≤ 2 * (d : ℝ) ^ 2 * δ := by nlinarith [hδ_pos]
      _ ≤ γ := h2d2_δ
  obtain ⟨σ, hσ_ge1, hHard_δ⟩ := hUGC δ hδ_pos
  have hσ_ne1 : σ ≠ 1 := by
    intro h1; subst h1
    exact not_uniqueGamesConjectureBipartiteAt_one_of_lt_one hδ_lt_one ⟨le_refl 1, hHard_δ⟩
  refine ⟨σ, by omega,
    IsPromiseNPHard.trans hHard_δ (computableInPolyTime_khotRegevMap d σ) ?_ ?_⟩
  · intro G hG_mem
    have hG_yes : 1 - δ ≤ G.optValue := hG_mem.2
    refine ⟨khotRegevMap_hasDistinctConstraints d σ G,
      khotRegevMap_constraints_ne_nil (by omega) G, ?_⟩
    have hc := khotRegevMap_strongValue_ge (d := d) (σ := σ) (by omega) hσ_ge1 G hδ_pos.le hG_yes
    linarith
  · intro G hG_mem
    have hbip : G.IsBipartite := hG_mem.1
    have hG_no : G.optValue ≤ δ := hG_mem.2
    have hne : G.constraints ≠ [] := by
      intro hnil
      have hopt1 : G.optValue = 1 := by
        obtain ⟨A, hA⟩ := UniqueGame.exists_assignValue_eq_optValue hσ_ge1 G
        rw [← hA, UniqueGame.assignValue_def, hnil]; rfl
      rw [hopt1] at hG_no
      linarith
    refine ⟨khotRegevMap_hasDistinctConstraints d σ G,
      khotRegevMap_constraints_ne_nil (by omega) G, ?_⟩
    exact (khotRegevMap_weakValue_le hd hσ_ge1 G hbip hne hG_no).trans h2d2_δ

end CompletenessAndSoundness

end Computability
