/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.WeakArithmeticPrinciples

import PaperLib.Logic.ReverseMathematics.WeakArithmetic
import Mathlib.Tactic.FinCases

/-!
# Tuple Coding, Minimal-Bitwidth Prefix Codes, and Binary Sequence Codes in $\mathsf{RCA}_0$

Develops left-nested tuple coding (`PaperLib.ExpArith.tupleCode`,
`PaperLib.ExpArith.decodeTuple`, `PaperLib.ExpArith.packCall`), minimal-bitwidth prefix coding
(`PaperLib.ExpArith.IsPrefCode`, `PaperLib.ExpArith.prefCode`, `PaperLib.ExpArith.prefAt`,
`PaperLib.ExpArith.prefTrunc`), binary sequence prefix codes (`PaperLib.ExpArith.IsBinSeq`,
`PaperLib.ExpArith.binPrefCode`), and $\Sigma^0_0$/witnessed coded-function combinators over
`ExpArith` models of $\mathsf{I}\Sigma^0_0$, $\mathsf{RCA}_0^*$, and $\mathsf{RCA}_0$, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ExpArith.tupleCode`, `PaperLib.ExpArith.decodeTuple`,
  `PaperLib.ExpArith.tupleCodeEqFormula`: left-nested Cantor-pair encoding and decoding of finite
  tuples `Fin n → M₀` and its $\Sigma^0_0$ graph formula.
- `PaperLib.ExpArith.packCall`, `PaperLib.ExpArith.packCallEqFormula`: packed prefix-length and
  argument-tuple code and its $\Sigma^0_0$ graph formula.
- `PaperLib.ExpArith.funGraph`: Cantor-pair graph of a total function `M₀ → M₀`.
- `PaperLib.ExpArith.IsPrefCode`, `PaperLib.ExpArith.isPrefCodeFormula`,
  `PaperLib.ExpArith.prefCode`, `PaperLib.ExpArith.prefAt`, `PaperLib.ExpArith.prefTrunc`,
  `PaperLib.ExpArith.prefTruncEqFormula`: canonical minimal-bitwidth prefix codes, coordinate
  extraction, and direct prefix truncation with $\Sigma^0_0$ graph formulas.
- `PaperLib.ExpArith.IsBinSeq`, `PaperLib.ExpArith.binPrefCode`,
  `PaperLib.ExpArith.binPrefCodeEqFormula`: binary-valued sequences and their bitwidth-$\le 1$
  prefix codes.

## Main results

- `PaperLib.ExpArith.decodeTuple_tupleCode`, `PaperLib.ExpArith.le_tupleCode`,
  `PaperLib.ExpArith.tupleCode_inj`, `PaperLib.ExpArith.packCall_inj`: inversion, coordinate
  bounds, and injectivity for left-nested tuples and packed calls.
- `PaperLib.ExpArith.exists_isPrefCode_of_isCodedFun`, `PaperLib.ExpArith.isPrefCode_unique`,
  `PaperLib.ExpArith.prefCode_spec`, `PaperLib.ExpArith.isCodedFun_prefCode`: existence,
  uniqueness, specification, and $\mathcal{S}$-codedness of canonical prefix codes over
  $\mathsf{RCA}_0$.
- `PaperLib.ExpArith.prefTrunc_spec`, `PaperLib.ExpArith.prefTrunc_prefCode`,
  `PaperLib.ExpArith.prefTrunc_prefTrunc`: canonical specification and coherence of direct prefix
  truncation over $\mathsf{I}\Sigma^0_0$ and $\mathsf{RCA}_0$.
- `PaperLib.ExpArith.binPrefCode_eq_prefCode`, `PaperLib.ExpArith.exists_binPrefCode_eq_prefCode`,
  `PaperLib.ExpArith.prefCode_eq_binPrefCode_of_isBinSeq`: equivalence of binary prefix codes and
  canonical prefix codes for binary-valued functions.
- `PaperLib.ExpArith.isCodedFun_sigma0_param`, `PaperLib.ExpArith.isCodedFun_sigma0_witnessed`:
  coded-function combinators from $\Sigma^0_0$ parameterized graphs and witnessed $\Delta^0_1$
  specifications over $\mathsf{RCA}_0^*$.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Ch. II (§II.2–II.3).
* P. Hájek and P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in
  Mathematical Logic, Springer-Verlag, Berlin, 1993, Ch. I (§I.1).
* U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001*, Lecture Notes
  in Logic 21, Assoc. Symbol. Logic, 2005, pp. 281–295.
-/

public section

namespace PaperLib.ExpArith

open _root_.ExpArith

variable {M₀ : Type*} [ExpArith M₀]

private theorem mPair_zero_zero : mPair (0 : M₀) 0 = 0 := by
  rw [mPair_def, zero_add, zero_mul, add_zero]
  exact (divM_eq_and_modM_eq (a := 0) (b := 2) (q := 0) (r := 0)
    (by simp) _root_.ExpArith.two_pos).1

/-- The first Cantor projection of `0` is `0` under $\mathsf{I}\Sigma^0_0$. -/
theorem mUnpair1_zero {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) :
    mUnpair1 (0 : M₀) = 0 := by
  have h := mUnpair1_mPair hI0 (0 : M₀) 0
  rwa [mPair_zero_zero] at h

/-- The second Cantor projection of `0` is `0` under $\mathsf{I}\Sigma^0_0$. -/
theorem mUnpair2_zero {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) :
    mUnpair2 (0 : M₀) = 0 := by
  have h := mUnpair2_mPair hI0 (0 : M₀) 0
  rwa [mPair_zero_zero] at h

private theorem lt_one_iff_eq_zero {x : M₀} : x < 1 ↔ x = 0 :=
  ⟨fun hx ↦ le_antisymm (lt_add_one_iff.mp (by rwa [zero_add])) zero_le, fun h ↦ h ▸ zero_lt_one⟩

/-- Left-nested Cantor-pair encoding of a finite tuple `v : Fin n → M₀`. -/
@[expose] noncomputable def tupleCode : {n : ℕ} → (Fin n → M₀) → M₀
  | 0, _ => 0
  | _ + 1, v => mPair (v 0) (tupleCode (v ∘ Fin.succ))

/-- The left-nested tuple code of the empty tuple is `0`. -/
@[simp, grind =] theorem tupleCode_zero (v : Fin 0 → M₀) : tupleCode v = 0 := rfl

/-- Recursion equation for `tupleCode` on `Fin.cons x xs`. -/
@[simp, grind =] theorem tupleCode_cons {n : ℕ} (x : M₀) (xs : Fin n → M₀) :
    tupleCode (Fin.cons x xs) = mPair x (tupleCode xs) := by
  dsimp [tupleCode]
  rfl

/-- Left-nested decoding inverse to `tupleCode`. -/
@[expose] noncomputable def decodeTuple : (n : ℕ) → M₀ → (Fin n → M₀)
  | 0, _ => Fin.elim0
  | n + 1, p => Fin.cons (mUnpair1 p) (decodeTuple n (mUnpair2 p))

/-- Decoding at length `0` yields `Fin.elim0`. -/
@[simp, grind =] theorem decodeTuple_zero (p : M₀) :
    decodeTuple 0 p = (Fin.elim0 : Fin 0 → M₀) := rfl

/-- Recursion equation for `decodeTuple` at length `n + 1`. -/
@[simp, grind =] theorem decodeTuple_succ (n : ℕ) (p : M₀) :
    decodeTuple (n + 1) p = Fin.cons (mUnpair1 p) (decodeTuple n (mUnpair2 p)) := rfl

/-- Left-nested decoding inverts `tupleCode` under $\mathsf{I}\Sigma^0_0$. -/
theorem decodeTuple_tupleCode {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) :
    ∀ {n : ℕ} (v : Fin n → M₀), decodeTuple n (tupleCode v) = v
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | _ + 1, v => by
    simp only [tupleCode, decodeTuple, mUnpair1_mPair hI0, mUnpair2_mPair hI0,
      decodeTuple_tupleCode hI0]
    ext i
    cases i using Fin.cases <;> simp

/-- Every coordinate `v i` is bounded above by `tupleCode v` under $\mathsf{I}\Sigma^0_0$. -/
theorem le_tupleCode {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) :
    ∀ {n : ℕ} (v : Fin n → M₀) (i : Fin n), v i ≤ tupleCode v
  | 0, _, i => Fin.elim0 i
  | _ + 1, v, i => by
    cases i using Fin.cases with
    | zero => exact le_mPair_left hI0 _ _
    | succ j => exact le_trans (le_tupleCode hI0 (v ∘ Fin.succ) j) (le_mPair_right hI0 _ _)

/-- Left-nested tuple coding is injective under $\mathsf{I}\Sigma^0_0$. -/
theorem tupleCode_injective {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) {n : ℕ} :
    Function.Injective (tupleCode (M₀ := M₀) (n := n)) := by
  intro v₁ v₂ h
  have hd := congrArg (decodeTuple n) h
  rwa [decodeTuple_tupleCode hI0, decodeTuple_tupleCode hI0] at hd

/-- Injectivity equivalence for `tupleCode` under $\mathsf{I}\Sigma^0_0$. -/
theorem tupleCode_inj {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) {n : ℕ}
    {v₁ v₂ : Fin n → M₀} : tupleCode v₁ = tupleCode v₂ ↔ v₁ = v₂ :=
  (tupleCode_injective hI0).eq_iff

/-- $\Sigma^0_0$ formula expressing `tupleCode (fun i ↦ (ts i).eval v) = tp.eval v`. -/
@[expose] def tupleCodeEqFormula :
    {m k : ℕ} → (n : ℕ) → (Fin n → L2Term m) → L2Term m → L2Formula m k
  | _, _, 0, _, tp => .eq .zero tp
  | m, _, n + 1, ts, tp => L2Formula.bdExLe tp
      (.and (mPairEqFormula (ts 0).lift (.var (Fin.last m)) tp.lift)
        (tupleCodeEqFormula n (fun i ↦ (ts i.succ).lift) (.var (Fin.last m))))

/-- `tupleCodeEqFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_tupleCodeEqFormula :
    ∀ {m k : ℕ} (n : ℕ) (ts : Fin n → L2Term m) (tp : L2Term m),
      (tupleCodeEqFormula (k := k) n ts tp).IsSigma0
  | _, _, 0, _, _ => .eq _ _
  | _, _, n + 1, ts, _ => .bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _)
      (isSigma0_tupleCodeEqFormula n (fun i ↦ (ts i.succ).lift) _))

/-- Semantic characterization of `tupleCodeEqFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_tupleCodeEqFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) :
    ∀ {m k : ℕ} (n : ℕ) (ts : Fin n → L2Term m) (tp : L2Term m) (v : Fin m → M₀)
      (S : Fin k → Set M₀),
      (tupleCodeEqFormula n ts tp).Holds v S ↔ tupleCode (fun i ↦ (ts i).eval v) = tp.eval v
  | _, _, 0, _, tp, v, S => by simp [tupleCodeEqFormula]
  | _, _, n + 1, ts, tp, v, S => by
    simp only [tupleCodeEqFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
      holds_mPairEqFormula_iff hI0, holds_tupleCodeEqFormula_iff hI0, L2Term.eval_lift,
      L2Term.eval_var, Fin.snoc_last]
    refine ⟨fun ⟨_, _, hmp, htail⟩ ↦ by rw [← htail] at hmp; exact hmp, fun h ↦
      ⟨tupleCode (fun i ↦ (ts i.succ).eval v), h ▸ le_mPair_right hI0 _ _, h, rfl⟩⟩

/-- Packs a prefix length `L` together with an `r`-tuple of arguments `us`. -/
@[expose] noncomputable def packCall {r : ℕ} (L : M₀) (us : Fin r → M₀) : M₀ :=
  mPair L (tupleCode us)

/-- Definitional expansion of `packCall`. -/
theorem packCall_def {r : ℕ} (L : M₀) (us : Fin r → M₀) :
    packCall L us = mPair L (tupleCode us) := rfl

/-- The prefix length `L` is bounded above by `packCall L us` under $\mathsf{I}\Sigma^0_0$. -/
theorem le_packCall_left {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) {r : ℕ}
    (L : M₀) (us : Fin r → M₀) : L ≤ packCall L us := le_mPair_left hI0 L (tupleCode us)

/-- Every packed argument `us i` is bounded above by `packCall L us` under
$\mathsf{I}\Sigma^0_0$. -/
theorem arg_le_packCall {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) {r : ℕ}
    (L : M₀) (us : Fin r → M₀) (i : Fin r) : us i ≤ packCall L us :=
  le_trans (le_tupleCode hI0 us i) (le_mPair_right hI0 L (tupleCode us))

/-- Injectivity equivalence for `packCall` under $\mathsf{I}\Sigma^0_0$. -/
theorem packCall_inj {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) {r : ℕ}
    {L₁ L₂ : M₀} {us₁ us₂ : Fin r → M₀} :
    packCall L₁ us₁ = packCall L₂ us₂ ↔ L₁ = L₂ ∧ us₁ = us₂ :=
  ⟨fun h ↦ let ⟨hL, ht⟩ := mPair_injective hI0 h; ⟨hL, (tupleCode_inj hI0).mp ht⟩,
   fun ⟨hL, hu⟩ ↦ by rw [hL, hu]⟩

/-- $\Sigma^0_0$ formula expressing `packCall (tL.eval v) (fun i ↦ (tus i).eval v) = tp.eval v`. -/
@[expose] def packCallEqFormula {m k r : ℕ} (tL : L2Term m) (tus : Fin r → L2Term m)
    (tp : L2Term m) : L2Formula m k :=
  L2Formula.bdExLe tp (.and (mPairEqFormula tL.lift (.var (Fin.last m)) tp.lift)
    (tupleCodeEqFormula r (fun i ↦ (tus i).lift) (.var (Fin.last m))))

/-- `packCallEqFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_packCallEqFormula {m k r : ℕ} (tL : L2Term m) (tus : Fin r → L2Term m)
    (tp : L2Term m) : (packCallEqFormula (k := k) tL tus tp).IsSigma0 :=
  .bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _) (isSigma0_tupleCodeEqFormula _ _ _))

/-- Semantic characterization of `packCallEqFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_packCallEqFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k r : ℕ} (tL : L2Term m) (tus : Fin r → L2Term m) (tp : L2Term m)
    (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (packCallEqFormula tL tus tp).Holds v S ↔
      packCall (tL.eval v) (fun i ↦ (tus i).eval v) = tp.eval v := by
  simp only [packCallEqFormula, packCall_def, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, holds_tupleCodeEqFormula_iff hI0, L2Term.eval_lift,
    L2Term.eval_var, Fin.snoc_last]
  refine ⟨fun ⟨_, _, hmp, htu⟩ ↦ by rw [← htu] at hmp; exact hmp, fun h ↦
    ⟨tupleCode (fun i ↦ (tus i).eval v), h ▸ le_mPair_right hI0 _ _, h, rfl⟩⟩

/-- Cantor-pair graph `{mPair x (f x) | x ∈ M₀}` of a total function `f : M₀ → M₀`. -/
@[expose] def funGraph (f : M₀ → M₀) : Set M₀ := {p : M₀ | ∃ x : M₀, p = mPair x (f x)}

/-- Definitional expansion of `funGraph`. -/
theorem funGraph_def (f : M₀ → M₀) :
    funGraph f = {p : M₀ | ∃ x : M₀, p = mPair x (f x)} := rfl

/-- Membership characterization for Cantor pairs in `funGraph f` under $\mathsf{I}\Sigma^0_0$. -/
theorem mem_funGraph_mPair_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (f : M₀ → M₀) (x y : M₀) : mPair x y ∈ funGraph f ↔ f x = y :=
  ⟨fun ⟨_, hx'⟩ ↦ let ⟨hx, hy⟩ := mPair_injective hI0 hx'; hx ▸ hy.symm, fun h ↦ ⟨x, by rw [h]⟩⟩

/-- Predicate asserting that `u = mPair K c` is the canonical minimal-bitwidth prefix code for
`(a i)_{i < L}`. -/
@[expose] def IsPrefCode (a : M₀ → M₀) (L u : M₀) : Prop :=
  let K := mUnpair1 u; let c := mUnpair2 u
  c < exp2 (K * L) ∧ (∀ i < L, seqAt K c i = a i) ∧ ∀ K' < K, ¬ (∀ i < L, a i < exp2 K')

/-- Definitional expansion of `IsPrefCode`. -/
theorem isPrefCode_def (a : M₀ → M₀) (L u : M₀) : IsPrefCode a L u = (let K := mUnpair1 u
    let c := mUnpair2 u; c < exp2 (K * L) ∧ (∀ i < L, seqAt K c i = a i) ∧
      ∀ K' < K, ¬ (∀ i < L, a i < exp2 K')) := rfl

/-- Unfolded characterization of `IsPrefCode` in terms of `mUnpair1` and `mUnpair2`. -/
theorem isPrefCode_iff (a : M₀ → M₀) (L u : M₀) : IsPrefCode a L u ↔
    mUnpair2 u < exp2 (mUnpair1 u * L) ∧ (∀ i < L, seqAt (mUnpair1 u) (mUnpair2 u) i = a i) ∧
      ∀ K' < mUnpair1 u, ¬ (∀ i < L, a i < exp2 K') := Iff.rfl

private theorem isPrefCode_congr {a₁ a₂ : M₀ → M₀} {L u : M₀}
    (h : ∀ i < L, a₁ i = a₂ i) (hu : IsPrefCode a₁ L u) : IsPrefCode a₂ L u :=
  ⟨hu.1, fun i hi ↦ (hu.2.1 i hi).trans (h i hi),
   fun K' hK' hlt ↦ hu.2.2 K' hK' fun i hi ↦ h i hi ▸ hlt i hi⟩

/-- The empty prefix `L = 0` always has canonical prefix code `0` under $\mathsf{I}\Sigma^0_0$. -/
theorem isPrefCode_zero {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) (a : M₀ → M₀) :
    IsPrefCode a 0 0 := by
  refine ⟨?_, fun i hi ↦ absurd hi (not_lt_of_ge zero_le), fun K' hK' ↦ absurd hK' ?_⟩
  · rw [mUnpair2_zero hI0, mUnpair1_zero hI0, zero_mul, exp2_zero]
    exact zero_lt_one
  · rw [mUnpair1_zero hI0]
    exact not_lt_of_ge zero_le

private def graphAllLtPow2Formula {m k : ℕ} (j : Fin k) (tL tK : L2Term m) : L2Formula m k :=
  L2Formula.bdAllLt tL (L2Formula.bdExLt (.exp2 tK.lift)
    (mPairMemFormula j (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))))

private theorem holds_graphAllLtPow2Formula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (j : Fin k) (tL tK : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀)
    {a : M₀ → M₀} (hSj : S j = funGraph a) :
    (graphAllLtPow2Formula j tL tK).Holds v S ↔ ∀ i < tL.eval v, a i < exp2 (tK.eval v) := by
  simp only [graphAllLtPow2Formula, L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt,
    holds_mPairMemFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_lift,
    Fin.snoc_last, Fin.snoc_castSucc, hSj, mem_funGraph_mPair_iff hI0]
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨_, hy, ha⟩ ↦ ha ▸ hy, fun hi ↦ ⟨a i, hi, rfl⟩⟩

private theorem exists_seqCode_funGraph {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {a : M₀ → M₀} (ha : IsCodedFun M₀ 𝒮 a) (K L : M₀) (hbound : ∀ i < L, a i < exp2 K) :
    ∃ c < exp2 (K * L), ∀ i < L, seqAt K c i = a i := by
  let φ : L2Formula 2 1 := mPairMemFormula 0 (.var (Fin.last 0).castSucc) (.var (Fin.last 1))
  have hev : ∀ i y : M₀, φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 i) y) ![funGraph a] ↔ a i = y :=
    fun i y ↦ by simp only [φ, holds_mPairMemFormula_iff hI0, L2Term.eval_var, Fin.snoc_last,
      Fin.snoc_castSucc, Matrix.cons_val_zero, mem_funGraph_mPair_iff hI0]
  obtain ⟨c, hc, hsat⟩ := exists_seq_code_of_isigma0 hI0 φ (isSigma0_mPairMemFormula _ _ _)
    Fin.elim0 ![funGraph a] (fun j ↦ by fin_cases j; exact ha) K L
    fun i hi ↦ ⟨a i, hbound i hi, (hev i _).mpr rfl⟩
  exact ⟨c, hc, fun i hi ↦ ((hev i _).mp (hsat i hi)).symm⟩

/-- $\Sigma^0_0$ formula for `IsPrefCode a (tL.eval v) (tu.eval v)` when `S j = funGraph a`. -/
@[expose] def isPrefCodeFormula {m k : ℕ} (j : Fin k) (tL tu : L2Term m) : L2Formula m k :=
  let tK : L2Term (m + 2) := .var (Fin.last m).castSucc
  let tc : L2Term (m + 2) := .var (Fin.last (m + 1))
  let hSeq := L2Formula.bdAllLt tL.lift.lift (L2Formula.bdExLt (.exp2 tK.lift)
    (.and (seqAtEqFormula tK.lift.lift tc.lift.lift (.var (Fin.last (m + 2)).castSucc)
        (.var (Fin.last (m + 3))))
      (mPairMemFormula j (.var (Fin.last (m + 2)).castSucc) (.var (Fin.last (m + 3))))))
  let hMin := L2Formula.bdAllLt tK (.not (L2Formula.bdAllLt tL.lift.lift.lift
    (L2Formula.bdExLt (.exp2 (.var (Fin.last (m + 2)).castSucc))
      (mPairMemFormula j (.var (Fin.last (m + 3)).castSucc) (.var (Fin.last (m + 4)))))))
  L2Formula.bdExLe tu (L2Formula.bdExLe tu.lift (.and (mPairEqFormula tK tc tu.lift.lift)
    (.and (.lt tc (.exp2 (.mul tK tL.lift.lift))) (.and hSeq hMin))))

/-- `isPrefCodeFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_isPrefCodeFormula {m k : ℕ} (j : Fin k) (tL tu : L2Term m) :
    (isPrefCodeFormula j tL tu).IsSigma0 := by
  dsimp only [isPrefCodeFormula]
  exact .bdExLe _ (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _) (.and (.lt _ _)
    (.and (.bdAllLt _ (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
      (isSigma0_mPairMemFormula _ _ _))))
      (.bdAllLt _ (.not (.bdAllLt _ (.bdExLt _ (isSigma0_mPairMemFormula _ _ _)))))))))

/-- Semantic characterization of `isPrefCodeFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_isPrefCodeFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (j : Fin k) (tL tu : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀)
    {a : M₀ → M₀} (hSj : S j = funGraph a) :
    (isPrefCodeFormula j tL tu).Holds v S ↔ IsPrefCode a (tL.eval v) (tu.eval v) := by
  simp only [isPrefCodeFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, L2Formula.holds_lt, L2Formula.holds_bdAllLt,
    L2Formula.holds_bdExLt, holds_seqAtEqFormula_iff hI0, holds_mPairMemFormula_iff hI0,
    L2Formula.holds_not, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_lift,
    Fin.snoc_last, Fin.snoc_castSucc, hSj, mem_funGraph_mPair_iff hI0]
  constructor
  · rintro ⟨K, _, c, _, hmp, hc, hseq, hmin⟩
    have hK : mUnpair1 (tu.eval v) = K := by rw [← hmp, mUnpair1_mPair hI0]
    have hC : mUnpair2 (tu.eval v) = c := by rw [← hmp, mUnpair2_mPair hI0]
    refine ⟨hC ▸ hK ▸ hc, fun i hi ↦ let ⟨_, _, hyseq, hya⟩ := hseq i hi
      by rw [hK, hC, hyseq, hya], fun K' hK' hall ↦
      hmin K' (hK ▸ hK') fun i hi ↦ ⟨a i, hall i hi, rfl⟩⟩
  · intro h
    refine ⟨mUnpair1 _, le_mPair_left hI0 _ _ |>.trans_eq (mPair_mUnpair hI0 _),
      mUnpair2 _, le_mPair_right hI0 _ _ |>.trans_eq (mPair_mUnpair hI0 _),
      mPair_mUnpair hI0 _, h.1, fun i hi ↦ ⟨a i, h.2.1 i hi ▸ seqAt_lt hI0 _ _ _, h.2.1 i hi, rfl⟩,
      fun K' hK' hall ↦ h.2.2 K' hK' fun i hi ↦ let ⟨_, hy, ha⟩ := hall i hi; ha ▸ hy⟩

/-- Every coded function `a : M₀ → M₀` in $\mathsf{RCA}_0$ admits a minimal prefix code. -/
theorem exists_isPrefCode_of_isCodedFun {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {a : M₀ → M₀} (ha : IsCodedFun M₀ 𝒮 a) (L : M₀) : ∃ u : M₀, IsPrefCode a L u := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let φB : L2Formula 2 1 := mPairMemFormula 0 (.var (Fin.last 0).castSucc) (.var (Fin.last 1))
  have hS : ∀ j : Fin 1, (![funGraph a] : Fin 1 → Set M₀) j ∈ 𝒮 :=
    fun j ↦ by fin_cases j; exact ha
  have hφB : ∀ i y : M₀, φB.Holds (Fin.snoc (Fin.snoc Fin.elim0 i) y) ![funGraph a] ↔ a i = y :=
    fun i y ↦ by simp only [φB, holds_mPairMemFormula_iff hI0, L2Term.eval_var, Fin.snoc_last,
      Fin.snoc_castSucc, Matrix.cons_val_zero, mem_funGraph_mPair_iff hI0]
  obtain ⟨B, hB⟩ := (ModelsISigma.modelsBSigma_one hI0 hRCA.2) φB
    (.of_isSigma0 (isSigma0_mPairMemFormula _ _ _)) Fin.elim0 ![funGraph a] hS L
    fun i _ ↦ ⟨a i, (hφB i (a i)).mpr rfl⟩
  let φK : L2Formula 2 1 :=
    graphAllLtPow2Formula 0 (.var (Fin.last 0).castSucc) (.var (Fin.last 1))
  let vK : M₀ → Fin 2 → M₀ := fun K ↦ Fin.snoc (Fin.snoc Fin.elim0 L) K
  have hφK : ∀ K : M₀, φK.Holds (vK K) ![funGraph a] ↔ ∀ i < L, a i < exp2 K := fun K ↦ by
    simpa only [vK, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc] using
      holds_graphAllLtPow2Formula_iff hI0 0 (.var (Fin.last 0).castSucc) (.var (Fin.last 1))
        (vK K) ![funGraph a] rfl
  obtain ⟨K, hKall, hKmin⟩ := exists_least_sigma0 hI0 φK (.bdAllLt _ (.bdExLt _
    (isSigma0_mPairMemFormula _ _ _))) (Fin.snoc Fin.elim0 L) ![funGraph a] hS
    ⟨B, (hφK B).mpr fun i hi ↦ let ⟨y, hyB, hy⟩ := hB i hi
      ((hφB i y).mp hy) ▸ lt_trans hyB (lt_exp2 B)⟩
  obtain ⟨c, hc, hsat⟩ := exists_seqCode_funGraph hI0 ha K L ((hφK K).mp hKall)
  refine ⟨mPair K c, by rwa [mUnpair2_mPair hI0, mUnpair1_mPair hI0],
    fun i hi ↦ by rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact hsat i hi,
    fun K' hK' ↦ by rw [mUnpair1_mPair hI0] at hK'; exact (hφK K').mpr.mt (hKmin K' hK')⟩

/-- Canonical minimal-bitwidth prefix codes are unique under $\mathsf{I}\Sigma^0_0$. -/
theorem isPrefCode_unique {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {a : M₀ → M₀} {L u₁ u₂ : M₀} (h₁ : IsPrefCode a L u₁) (h₂ : IsPrefCode a L u₂) : u₁ = u₂ := by
  have hK : mUnpair1 u₁ = mUnpair1 u₂ := le_antisymm
    (not_lt.mp fun h ↦ h₁.2.2 _ h fun i hi ↦ h₂.2.1 i hi ▸ seqAt_lt hI0 _ _ _)
    (not_lt.mp fun h ↦ h₂.2.2 _ h fun i hi ↦ h₁.2.1 i hi ▸ seqAt_lt hI0 _ _ _)
  have hc : mUnpair2 u₁ = mUnpair2 u₂ :=
    seqAt_ext hI0 h₁.1 (hK ▸ h₂.1) fun i hi ↦ by rw [h₁.2.1 i hi, ← h₂.2.1 i hi, hK]
  rw [← mPair_mUnpair hI0 u₁, ← mPair_mUnpair hI0 u₂, hK, hc]

/-- Canonical minimal-bitwidth prefix code of `(a i)_{i < L}`. -/
@[expose] noncomputable def prefCode (a : M₀ → M₀) (L : M₀) : M₀ :=
  by classical exact if h : ∃ u : M₀, IsPrefCode a L u then Classical.choose h else 0

/-- Definitional expansion of `prefCode`. -/
theorem prefCode_def (a : M₀ → M₀) (L : M₀) : prefCode a L =
    (by classical exact if h : ∃ u : M₀, IsPrefCode a L u then Classical.choose h else 0) := rfl

/-- Any witness `u` satisfying `IsPrefCode a L u` equals `prefCode a L` under
$\mathsf{I}\Sigma^0_0$. -/
theorem prefCode_eq_of_isPrefCode {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {a : M₀ → M₀} {L u : M₀} (hu : IsPrefCode a L u) : prefCode a L = u := by
  classical
  have hex : ∃ u' : M₀, IsPrefCode a L u' := ⟨u, hu⟩
  rw [prefCode_def]
  split_ifs
  exact isPrefCode_unique hI0 (Classical.choose_spec hex) hu

/-- Over $\mathsf{RCA}_0$, `prefCode a L` satisfies `IsPrefCode a L` whenever `a` is coded. -/
theorem prefCode_spec {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {a : M₀ → M₀} (ha : IsCodedFun M₀ 𝒮 a) (L : M₀) : IsPrefCode a L (prefCode a L) := by
  classical
  obtain ⟨u, hu⟩ := exists_isPrefCode_of_isCodedFun hRCA ha L
  have hex : ∃ u' : M₀, IsPrefCode a L u' := ⟨u, hu⟩
  rw [prefCode_def]
  split_ifs
  exact Classical.choose_spec hex

/-- Code-payload bound `mUnpair2 (prefCode a L) < exp2 (mUnpair1 (prefCode a L) * L)` over
$\mathsf{RCA}_0$. -/
theorem mUnpair2_prefCode_lt {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {a : M₀ → M₀} (ha : IsCodedFun M₀ 𝒮 a) (L : M₀) :
    mUnpair2 (prefCode a L) < exp2 (mUnpair1 (prefCode a L) * L) := (prefCode_spec hRCA ha L).1

/-- Coordinate recovery `seqAt (mUnpair1 (prefCode a L)) (mUnpair2 (prefCode a L)) i = a i` for
`i < L` over $\mathsf{RCA}_0$. -/
theorem seqAt_prefCode {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {a : M₀ → M₀} (ha : IsCodedFun M₀ 𝒮 a) {L i : M₀} (hi : i < L) :
    seqAt (mUnpair1 (prefCode a L)) (mUnpair2 (prefCode a L)) i = a i :=
  (prefCode_spec hRCA ha L).2.1 i hi

/-- Extensional congruence for `prefCode` on functions agreeing below `L` over $\mathsf{RCA}_0$. -/
theorem prefCode_congr {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {a₁ a₂ : M₀ → M₀} (ha₁ : IsCodedFun M₀ 𝒮 a₁) (ha₂ : IsCodedFun M₀ 𝒮 a₂)
    {L : M₀} (h : ∀ i < L, a₁ i = a₂ i) : prefCode a₁ L = prefCode a₂ L :=
  isPrefCode_unique hRCA.1.1 (isPrefCode_congr h (prefCode_spec hRCA ha₁ L))
    (prefCode_spec hRCA ha₂ L)

/-- The canonical prefix code of length `0` is `0` under $\mathsf{I}\Sigma^0_0$. -/
theorem prefCode_zero {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) (a : M₀ → M₀) :
    prefCode a 0 = 0 := prefCode_eq_of_isPrefCode hI0 (isPrefCode_zero hI0 a)

/-- Coordinate extraction from a minimal-bitwidth prefix code `u`. -/
@[expose] noncomputable def prefAt (u i : M₀) : M₀ := seqAt (mUnpair1 u) (mUnpair2 u) i

/-- Definitional expansion of `prefAt`. -/
theorem prefAt_def (u i : M₀) : prefAt u i = seqAt (mUnpair1 u) (mUnpair2 u) i := rfl

/-- Every extracted prefix coordinate is bounded by `exp2 (mUnpair1 u)` under
$\mathsf{I}\Sigma^0_0$. -/
theorem prefAt_lt {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) (u i : M₀) :
    prefAt u i < exp2 (mUnpair1 u) := seqAt_lt hI0 _ _ _

/-- Extracting any coordinate from the empty prefix code `0` gives `0` under $\mathsf{I}\Sigma^0_0$.
-/
theorem prefAt_zero {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) (i : M₀) :
    prefAt 0 i = 0 := by rw [prefAt_def, mUnpair1_zero hI0, mUnpair2_zero hI0, seqAt_zero]

/-- Evaluating `prefAt (prefCode a L) i` recovers `a i` for `i < L` over $\mathsf{RCA}_0$. -/
theorem prefAt_prefCode {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {a : M₀ → M₀} (ha : IsCodedFun M₀ 𝒮 a) {L i : M₀} (hi : i < L) :
    prefAt (prefCode a L) i = a i := seqAt_prefCode hRCA ha hi

/-- Direct minimal-bitwidth prefix truncation of a prefix code `u` to length `L'`. -/
@[expose] noncomputable def prefTrunc (u L' : M₀) : M₀ := prefCode (prefAt u) L'

/-- Definitional expansion of `prefTrunc`. -/
theorem prefTrunc_def (u L' : M₀) : prefTrunc u L' = prefCode (prefAt u) L' := rfl

private theorem exists_isPrefCode_prefAt {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (u L' : M₀) : ∃ v : M₀, IsPrefCode (prefAt u) L' v ∧ mUnpair1 v ≤ mUnpair1 u := by
  let Ku := mUnpair1 u
  let cu := mUnpair2 u
  let ψB : L2Formula 4 0 := L2Formula.bdAllLt (.var (Fin.last 2).castSucc)
    (L2Formula.bdExLt (.exp2 (L2Term.var (Fin.last 3)).lift)
      (seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last 1).castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last 4).castSucc) (.var (Fin.last 5))))
  let v0 : Fin 3 → M₀ := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 Ku) cu) L'
  have hψB : ∀ K' : M₀, ψB.Holds (Fin.snoc v0 K') Fin.elim0 ↔ ∀ i < L', prefAt u i < exp2 K' :=
    fun K' ↦ by
      simp only [ψB, v0, L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt,
        holds_seqAtEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_lift,
        Fin.snoc_last, Fin.snoc_castSucc, prefAt_def, Ku, cu]
      exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦
        ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hi ↦ ⟨_, hi, rfl⟩⟩
  obtain ⟨K', hK'all, hK'min⟩ := exists_least_sigma0 hI0 ψB
    (.bdAllLt _ (.bdExLt _ (isSigma0_seqAtEqFormula _ _ _ _))) v0 Fin.elim0
    (fun j ↦ Fin.elim0 j) ⟨Ku, (hψB Ku).mpr fun i _ ↦ prefAt_lt hI0 u i⟩
  let ψSeq : L2Formula 4 0 := seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc)
    (.var (Fin.last 1).castSucc.castSucc) (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
  let v1 : Fin 2 → M₀ := Fin.snoc (Fin.snoc Fin.elim0 Ku) cu
  have hψS : ∀ i val : M₀, ψSeq.Holds (Fin.snoc (Fin.snoc v1 i) val) Fin.elim0 ↔ prefAt u i = val :=
    fun i val ↦ by simp only [ψSeq, v1, holds_seqAtEqFormula_iff hI0, L2Term.eval_var,
      Fin.snoc_last, Fin.snoc_castSucc, prefAt_def, Ku, cu]
  obtain ⟨c', hc', hsat⟩ := exists_seq_code_of_isigma0 hI0 ψSeq (isSigma0_seqAtEqFormula _ _ _ _)
    v1 Fin.elim0 (fun j ↦ Fin.elim0 j) K' L'
    fun i hi ↦ ⟨prefAt u i, (hψB K').mp hK'all i hi, (hψS i _).mpr rfl⟩
  refine ⟨mPair K' c', ⟨by rwa [mUnpair2_mPair hI0, mUnpair1_mPair hI0],
    fun i hi ↦ by rw [mUnpair1_mPair hI0,
      mUnpair2_mPair hI0]; exact ((hψS i _).mp (hsat i hi)).symm,
    fun K'' hK'' hlt ↦ hK'min K'' (mUnpair1_mPair hI0 K' c' ▸ hK'') ((hψB K'').mpr hlt)⟩,
    by rw [mUnpair1_mPair hI0]; exact not_lt.mp fun hlt ↦
      hK'min Ku hlt ((hψB Ku).mpr fun i _ ↦ prefAt_lt hI0 u i)⟩

/-- Direct prefix truncation satisfies `IsPrefCode (prefAt u) L'` under $\mathsf{I}\Sigma^0_0$. -/
theorem prefTrunc_spec {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) (u L' : M₀) :
    IsPrefCode (prefAt u) L' (prefTrunc u L') := by
  classical
  obtain ⟨v, hv, _⟩ := exists_isPrefCode_prefAt hI0 u L'
  have hex : ∃ v' : M₀, IsPrefCode (prefAt u) L' v' := ⟨v, hv⟩
  rw [prefTrunc_def, prefCode_def]
  split_ifs
  exact Classical.choose_spec hex

/-- Truncating any prefix code to length `0` yields `0` under $\mathsf{I}\Sigma^0_0$. -/
theorem prefTrunc_zero {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) (u : M₀) :
    prefTrunc u 0 = 0 := prefCode_zero hI0 (prefAt u)

/-- Truncation does not increase the minimal bitwidth under $\mathsf{I}\Sigma^0_0$. -/
theorem mUnpair1_prefTrunc_le {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) (u L' : M₀) :
    mUnpair1 (prefTrunc u L') ≤ mUnpair1 u := by
  obtain ⟨v, hv, hle⟩ := exists_isPrefCode_prefAt hI0 u L'
  rwa [prefTrunc_def, prefCode_eq_of_isPrefCode hI0 hv]

/-- Coordinates below `L'` are preserved by `prefTrunc u L'` under $\mathsf{I}\Sigma^0_0$. -/
theorem prefAt_prefTrunc {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) {u L' i : M₀}
    (hi : i < L') : prefAt (prefTrunc u L') i = prefAt u i := (prefTrunc_spec hI0 u L').2.1 i hi

/-- Truncating `prefCode a L` to `L' ≤ L` recovers `prefCode a L'` over $\mathsf{RCA}_0$. -/
theorem prefTrunc_prefCode {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {a : M₀ → M₀} (ha : IsCodedFun M₀ 𝒮 a) {L L' : M₀} (hL : L' ≤ L) :
    prefTrunc (prefCode a L) L' = prefCode a L' :=
  isPrefCode_unique hRCA.1.1 (isPrefCode_congr
    (fun _ hi ↦ prefAt_prefCode hRCA ha (lt_of_lt_of_le hi hL)) (prefTrunc_spec hRCA.1.1 _ L'))
    (prefCode_spec hRCA ha L')

/-- Iterated prefix truncation `prefTrunc (prefTrunc u L') L'' = prefTrunc u L''` for `L'' ≤ L'`. -/
theorem prefTrunc_prefTrunc {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {u L' L'' : M₀} (hL : L'' ≤ L') : prefTrunc (prefTrunc u L') L'' = prefTrunc u L'' :=
  isPrefCode_unique hI0 (isPrefCode_congr
    (fun _ hi ↦ prefAt_prefTrunc hI0 (lt_of_lt_of_le hi hL)) (prefTrunc_spec hI0 _ L''))
    (prefTrunc_spec hI0 u L'')

/-- $\Sigma^0_0$ graph formula for `prefTrunc (tu.eval v) (tL'.eval v) = tv.eval v`. -/
@[expose] def prefTruncEqFormula {m k : ℕ} (tu tL' tv : L2Term m) : L2Formula m k :=
  let tKu : L2Term (m + 4) := .var (Fin.last m).castSucc.castSucc.castSucc
  let tcu : L2Term (m + 4) := .var (Fin.last (m + 1)).castSucc.castSucc
  let tK' : L2Term (m + 4) := .var (Fin.last (m + 2)).castSucc
  let tc' : L2Term (m + 4) := .var (Fin.last (m + 3))
  let hAgree := L2Formula.bdAllLt tL'.lift.lift.lift.lift (L2Formula.bdExLt (.exp2 tKu.lift)
    (.and (seqAtEqFormula tKu.lift.lift tcu.lift.lift (.var (Fin.last (m + 4)).castSucc)
        (.var (Fin.last (m + 5))))
      (seqAtEqFormula tK'.lift.lift tc'.lift.lift (.var (Fin.last (m + 4)).castSucc)
        (.var (Fin.last (m + 5))))))
  let hMin := L2Formula.bdAllLt tK' (.not (L2Formula.bdAllLt tL'.lift.lift.lift.lift.lift
    (L2Formula.bdExLt (.exp2 (.var (Fin.last (m + 4)).castSucc))
      (seqAtEqFormula tKu.lift.lift.lift tcu.lift.lift.lift (.var (Fin.last (m + 5)).castSucc)
        (.var (Fin.last (m + 6)))))))
  L2Formula.bdExLe tu (L2Formula.bdExLe tu.lift (L2Formula.bdExLe tv.lift.lift
    (L2Formula.bdExLe tv.lift.lift.lift (.and (mPairEqFormula tKu tcu tu.lift.lift.lift.lift)
      (.and (mPairEqFormula tK' tc' tv.lift.lift.lift.lift)
        (.and (.lt tc' (.exp2 (.mul tK' tL'.lift.lift.lift.lift))) (.and hAgree hMin)))))))

/-- `prefTruncEqFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_prefTruncEqFormula {m k : ℕ} (tu tL' tv : L2Term m) :
    (prefTruncEqFormula (k := k) tu tL' tv).IsSigma0 := by
  dsimp only [prefTruncEqFormula]
  exact .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _)
    (.and (isSigma0_mPairEqFormula _ _ _) (.and (.lt _ _)
      (.and (.bdAllLt _ (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
        (isSigma0_seqAtEqFormula _ _ _ _))))
        (.bdAllLt _ (.not (.bdAllLt _ (.bdExLt _ (isSigma0_seqAtEqFormula _ _ _ _))))))))))))

/-- Semantic characterization of `prefTruncEqFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_prefTruncEqFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (tu tL' tv : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (prefTruncEqFormula tu tL' tv).Holds v S ↔ prefTrunc (tu.eval v) (tL'.eval v) = tv.eval v := by
  simp only [prefTruncEqFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, L2Formula.holds_lt, L2Formula.holds_bdAllLt,
    L2Formula.holds_bdExLt, holds_seqAtEqFormula_iff hI0, L2Formula.holds_not,
    L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_lift,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨Ku, _, cu, _, K', _, c', _, hmpu, hmpv, hc', hseq, hmin⟩
    have hKu : mUnpair1 (tu.eval v) = Ku := by rw [← hmpu, mUnpair1_mPair hI0]
    have hcu : mUnpair2 (tu.eval v) = cu := by rw [← hmpu, mUnpair2_mPair hI0]
    have hK' : mUnpair1 (tv.eval v) = K' := by rw [← hmpv, mUnpair1_mPair hI0]
    have hc'v : mUnpair2 (tv.eval v) = c' := by rw [← hmpv, mUnpair2_mPair hI0]
    refine isPrefCode_unique hI0 (prefTrunc_spec hI0 (tu.eval v) (tL'.eval v))
      ⟨hc'v ▸ hK' ▸ hc', fun i hi ↦ let ⟨_, _, hyu, hyv⟩ := hseq i hi
        by rw [hK', hc'v, hyv, ← hyu, prefAt_def, hKu, hcu],
      fun K'' hK'' hall ↦ hmin K'' (hK' ▸ hK'')
        fun i hi ↦ ⟨prefAt (tu.eval v) i, hall i hi, by rw [prefAt_def, hKu, hcu]⟩⟩
  · intro heq
    rw [← heq]
    refine ⟨_, (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 _), _,
      (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 _), _,
      (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 _), _,
      (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 _), mPair_mUnpair hI0 _,
      mPair_mUnpair hI0 _, (prefTrunc_spec hI0 _ _).1,
      fun i hi ↦ ⟨prefAt _ i, prefAt_lt hI0 _ i, rfl, (prefTrunc_spec hI0 _ _).2.1 i hi⟩,
      fun K'' hK'' hall ↦ (prefTrunc_spec hI0 _ _).2.2 K'' hK''
        fun i hi ↦ let ⟨_, hy, hseq⟩ := hall i hi; by rw [prefAt_def, hseq]; exact hy⟩

/-- If `a : M₀ → M₀` is coded in $\mathsf{RCA}_0$, then `prefCode a` is coded in $\mathcal{S}$. -/
theorem isCodedFun_prefCode {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮)
    {a : M₀ → M₀} (ha : IsCodedFun M₀ 𝒮 a) : IsCodedFun M₀ 𝒮 (prefCode a) := by
  let φ : L2Formula 2 1 := isPrefCodeFormula 0 (.var (Fin.last 0).castSucc) (.var (Fin.last 1))
  refine hRCA.1.isCodedFun_of_isSigma0 φ (isSigma0_isPrefCodeFormula _ _ _)
    Fin.elim0 ![funGraph a] (fun j ↦ by fin_cases j; exact ha) (prefCode a) fun L u ↦ ?_
  have hiff := holds_isPrefCodeFormula_iff hRCA.1.1 0 (.var (Fin.last 0).castSucc)
    (.var (Fin.last 1)) (Fin.snoc (Fin.snoc Fin.elim0 L) u) ![funGraph a] rfl
  simp only [L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc] at hiff
  rw [hiff]
  exact ⟨fun h ↦ prefCode_eq_of_isPrefCode hRCA.1.1 h, by rintro rfl; exact prefCode_spec hRCA ha L⟩

/-- Predicate asserting that `f : M₀ → M₀` is binary-valued (`∀ i, f i ≤ 1`). -/
@[expose] def IsBinSeq (f : M₀ → M₀) : Prop := ∀ i : M₀, f i ≤ 1

/-- Definitional expansion of `IsBinSeq`. -/
theorem isBinSeq_def (f : M₀ → M₀) : IsBinSeq f = (∀ i : M₀, f i ≤ 1) := rfl

/-- Characterization of `IsBinSeq f` as `∀ i, f i ≤ 1`. -/
theorem isBinSeq_iff {f : M₀ → M₀} : IsBinSeq f ↔ ∀ i : M₀, f i ≤ 1 := Iff.rfl

/-- Every coordinate of a binary-valued sequence is bounded by `1`. -/
theorem IsBinSeq.le_one {f : M₀ → M₀} (hf : IsBinSeq f) (i : M₀) : f i ≤ 1 := hf i

/-- The bit-extraction map `seqAt 1 b` is binary-valued under $\mathsf{I}\Sigma^0_0$. -/
theorem isBinSeq_seqAt_one {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮) (b : M₀) :
    IsBinSeq (seqAt 1 b) := fun i ↦ lt_add_one_iff.mp
  (by rw [one_add_one_eq_two]; simpa only [exp2_one] using seqAt_lt hI0 1 b i)

/-- Minimal-bitwidth prefix code of the binary sequence `(seqAt 1 b i)_{i < L}`. -/
@[expose] noncomputable def binPrefCode (b L : M₀) : M₀ :=
  by classical exact if seqPrefix 1 b L = 0 then 0 else mPair 1 (seqPrefix 1 b L)

/-- Definitional expansion of `binPrefCode`. -/
theorem binPrefCode_def (b L : M₀) : binPrefCode b L =
    (by classical exact if seqPrefix 1 b L = 0 then 0 else mPair 1 (seqPrefix 1 b L)) := rfl

/-- The binary prefix code of length `0` is `0`. -/
@[simp, grind =] theorem binPrefCode_zero (b : M₀) : binPrefCode b 0 = 0 := by
  classical simp [binPrefCode_def, seqPrefix_zero]

/-- The binary prefix code of the all-zero bit code `0` is `0`. -/
@[simp, grind =] theorem binPrefCode_zero_left (L : M₀) : binPrefCode (0 : M₀) L = 0 := by
  classical
  have hz : seqPrefix (1 : M₀) 0 L = 0 :=
    (divM_eq_and_modM_eq (a := (0 : M₀)) (b := exp2 (1 * L)) (q := 0) (r := 0)
      (by simp) (exp2_pos _)).2
  simp [binPrefCode_def, hz]

/-- Simplification of `binPrefCode b L` when `b < exp2 L`. -/
theorem binPrefCode_of_lt {b L : M₀} (hb : b < exp2 L) :
    binPrefCode b L = (by classical exact if b = 0 then 0 else mPair 1 b) := by
  classical rw [binPrefCode_def, seqPrefix_eq_self (K := 1) (c := b) (t := L) (by simpa using hb)]

private theorem isPrefCode_binPrefCode {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (b L : M₀) : IsPrefCode (seqAt 1 b) L (binPrefCode b L) := by
  classical
  set b' := seqPrefix 1 b L
  have hb' : b' < exp2 (1 * L) := seqPrefix_lt hI0 1 b L
  have hag : ∀ i < L, seqAt 1 b' i = seqAt 1 b i := fun i hi ↦ seqAt_seqPrefix hI0 hi
  rw [binPrefCode_def]
  split_ifs with hz
  · refine ⟨by rw [mUnpair2_zero hI0, mUnpair1_zero hI0, zero_mul, exp2_zero]; exact zero_lt_one,
      fun i hi ↦ by rw [mUnpair1_zero hI0, mUnpair2_zero hI0, seqAt_zero, ← hag i hi,
        show b' = 0 from hz, seqAt_zero],
      fun K' hK' ↦ by rw [mUnpair1_zero hI0] at hK'; exact absurd hK' (not_lt_of_ge zero_le)⟩
  · refine ⟨by rwa [mUnpair2_mPair hI0, mUnpair1_mPair hI0],
      fun i hi ↦ by rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0, hag i hi], fun K' hK' hall ↦ ?_⟩
    rw [mUnpair1_mPair hI0] at hK'
    exact hz (seqAt_ext hI0 hb' (exp2_pos _) fun i hi ↦ by
      rw [hag i hi, seqAt_zero]
      exact lt_one_iff_eq_zero.mp (by simpa [lt_one_iff_eq_zero.mp hK', exp2_zero] using hall i hi))

/-- `binPrefCode b L` equals `prefCode f L` whenever `f` matches `seqAt 1 b` below `L`. -/
theorem binPrefCode_eq_prefCode {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {b L : M₀} {f : M₀ → M₀} (hagree : ∀ i < L, f i = seqAt 1 b i) :
    binPrefCode b L = prefCode f L :=
  (prefCode_eq_of_isPrefCode hI0
    (isPrefCode_congr (fun i hi ↦ (hagree i hi).symm) (isPrefCode_binPrefCode hI0 b L))).symm

/-- Every coded function bounded by `1` on `[0, L)` is prefix-coded by `binPrefCode b L` for some
`b < exp2 L`. -/
theorem exists_binPrefCode_eq_prefCode {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {f : M₀ → M₀} (hf : IsCodedFun M₀ 𝒮 f) (L : M₀) (hbin : ∀ i < L, f i ≤ 1) :
    ∃ b < exp2 L, (∀ i < L, seqAt 1 b i = f i) ∧ binPrefCode b L = prefCode f L := by
  obtain ⟨b, hb, hsat⟩ := exists_seqCode_funGraph hI0 hf 1 L fun i hi ↦ by
    rw [exp2_one, ← one_add_one_eq_two]
    exact lt_add_one_iff.mpr (hbin i hi)
  rw [one_mul] at hb
  exact ⟨b, hb, hsat, binPrefCode_eq_prefCode hI0 fun i hi ↦ (hsat i hi).symm⟩

/-- Every coded binary sequence `IsBinSeq f` is represented below `L` by some `binPrefCode b L`
with `b < exp2 L`. -/
theorem exists_binPrefCode_eq_prefCode_of_isBinSeq {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) {f : M₀ → M₀} (hf : IsCodedFun M₀ 𝒮 f) (hbin : IsBinSeq f)
    (L : M₀) :
    ∃ b < exp2 L, (∀ i < L, seqAt 1 b i = f i) ∧ binPrefCode b L = prefCode f L :=
  exists_binPrefCode_eq_prefCode hI0 hf L fun i _ ↦ hbin i

/-- For a coded binary sequence `IsBinSeq f`, `prefCode f L` has bitwidth `≤ 1`, code payload
`< exp2 L`, and equals `binPrefCode (mUnpair2 (prefCode f L)) L`. -/
theorem prefCode_eq_binPrefCode_of_isBinSeq {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {f : M₀ → M₀} (hf : IsCodedFun M₀ 𝒮 f) (hbin : IsBinSeq f) (L : M₀) :
    mUnpair1 (prefCode f L) ≤ 1 ∧ mUnpair2 (prefCode f L) < exp2 L ∧
      binPrefCode (mUnpair2 (prefCode f L)) L = prefCode f L := by
  obtain ⟨b, hbL, _, hbp⟩ := exists_binPrefCode_eq_prefCode_of_isBinSeq hI0 hf hbin L
  classical
  have hlt := binPrefCode_of_lt hbL
  rw [← hbp, hlt]
  split_ifs with hb0
  · exact ⟨by rw [mUnpair1_zero hI0]; exact zero_le,
      by rw [mUnpair2_zero hI0]; exact exp2_pos L, by rw [mUnpair2_zero hI0, binPrefCode_zero_left]⟩
  · exact ⟨by rw [mUnpair1_mPair hI0], by rwa [mUnpair2_mPair hI0],
      by rw [mUnpair2_mPair hI0, hlt]; simp [hb0]⟩

/-- $\Sigma^0_0$ graph formula for `binPrefCode (tb.eval v) (tL.eval v) = tu.eval v`. -/
@[expose] def binPrefCodeEqFormula {m k : ℕ} (tb tL tu : L2Term m) : L2Formula m k :=
  L2Formula.bdExLt (.exp2 tL) (.and (seqPrefixEqFormula .one tb.lift tL.lift (.var (Fin.last m)))
    (.or (.and (.eq (.var (Fin.last m)) .zero) (.eq tu.lift .zero))
      (.and (.not (.eq (.var (Fin.last m)) .zero))
        (mPairEqFormula .one (.var (Fin.last m)) tu.lift))))

/-- `binPrefCodeEqFormula` is a $\Sigma^0_0$ formula. -/
theorem isSigma0_binPrefCodeEqFormula {m k : ℕ} (tb tL tu : L2Term m) :
    (binPrefCodeEqFormula (k := k) tb tL tu).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_seqPrefixEqFormula _ _ _ _)
    (.or (.and (.eq _ _) (.eq _ _)) (.and (.not (.eq _ _)) (isSigma0_mPairEqFormula _ _ _))))

/-- Semantic characterization of `binPrefCodeEqFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_binPrefCodeEqFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (tb tL tu : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (binPrefCodeEqFormula tb tL tu).Holds v S ↔
      binPrefCode (tb.eval v) (tL.eval v) = tu.eval v := by
  simp only [binPrefCodeEqFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_seqPrefixEqFormula_iff hI0, L2Formula.holds_or, L2Formula.holds_eq, L2Formula.holds_not,
    holds_mPairEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_one,
    L2Term.eval_zero, L2Term.eval_lift, Fin.snoc_last]
  constructor
  · rintro ⟨r, _, hr, ⟨hr0, hu0⟩ | ⟨hrne, hmp⟩⟩ <;> classical simp [binPrefCode_def, *]
  · intro hu
    classical rw [binPrefCode_def] at hu
    refine ⟨_, by simpa using seqPrefix_lt hI0 1 (tb.eval v) (tL.eval v), rfl, ?_⟩
    by_cases hz : seqPrefix 1 (tb.eval v) (tL.eval v) = 0
    · exact Or.inl ⟨hz, by simpa [hz] using hu.symm⟩
    · exact Or.inr ⟨hz, by simpa [hz] using hu⟩

/-- Any function whose graph is $\Sigma^0_0$-definable from parameters `v` and coded functions
`fs` is coded in $\mathcal{S}$ over $\mathsf{RCA}_0^*$. -/
theorem isCodedFun_sigma0_param {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0Star M₀ 𝒮)
    {m k : ℕ} (φ : L2Formula (m + 2) k) (hφ : φ.IsSigma0) (v : Fin m → M₀)
    (fs : Fin k → M₀ → M₀) (hfs : ∀ j, IsCodedFun M₀ 𝒮 (fs j)) (g : M₀ → M₀)
    (hgraph : ∀ x y : M₀, φ.Holds (Fin.snoc (Fin.snoc v x) y) (fun j ↦ funGraph (fs j)) ↔
      g x = y) : IsCodedFun M₀ 𝒮 g :=
  hRCA.isCodedFun_of_isSigma0 φ hφ v (fun j ↦ funGraph (fs j)) hfs g hgraph

/-- Any total function `g` definable via an intermediate witness `w` with $\Sigma^0_0$ spec
`ψ₁(v, x, w)` and value relation `ψ₂(v, x, w, y)` is coded over $\mathsf{RCA}_0^*$. -/
theorem isCodedFun_sigma0_witnessed {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0Star M₀ 𝒮)
    {m k : ℕ} (ψ₁ : L2Formula (m + 2) k) (hψ₁ : ψ₁.IsSigma0)
    (ψ₂ : L2Formula (m + 3) k) (hψ₂ : ψ₂.IsSigma0) (v : Fin m → M₀) (S : Fin k → Set M₀)
    (hS : ∀ j, S j ∈ 𝒮) (g : M₀ → M₀)
    (hw : ∀ x : M₀, ∃ w : M₀, ψ₁.Holds (Fin.snoc (Fin.snoc v x) w) S)
    (hg : ∀ x w y : M₀, ψ₁.Holds (Fin.snoc (Fin.snoc v x) w) S →
      (ψ₂.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) w) y) S ↔ g x = y)) : IsCodedFun M₀ 𝒮 g := by
  let ρ₁ : Fin (m + 2) → Fin (m + 3) := Fin.snoc (Fin.snoc
    (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last m).castSucc.castSucc) (Fin.last (m + 2))
  let ρ₂ : Fin (m + 3) → Fin (m + 3) := Fin.snoc (Fin.snoc (Fin.snoc
    (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last m).castSucc.castSucc) (Fin.last (m + 2)))
    (Fin.last (m + 1)).castSucc
  have hv₁ : ∀ x y w : M₀, (Fin.snoc (Fin.snoc (Fin.snoc v x) y) w ∘ ρ₁) =
      Fin.snoc (Fin.snoc v x) w := fun _ _ _ ↦ by
    ext j
    cases j using Fin.lastCases with
    | last => simp [ρ₁]
    | cast j => cases j using Fin.lastCases <;> simp [ρ₁]
  have hv₂ : ∀ x y w : M₀, (Fin.snoc (Fin.snoc (Fin.snoc v x) y) w ∘ ρ₂) =
      Fin.snoc (Fin.snoc (Fin.snoc v x) w) y := fun _ _ _ ↦ by
    ext j
    cases j using Fin.lastCases with
    | last => simp [ρ₂]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [ρ₂]
      | cast j => cases j using Fin.lastCases <;> simp [ρ₂]
  have hEx : ∀ x y : M₀, (L2Formula.and (ψ₁.renameVars ρ₁) (ψ₂.renameVars ρ₂)).ex.Holds
      (Fin.snoc (Fin.snoc v x) y) S ↔ g x = y := fun x y ↦ by
    simp only [L2Formula.holds_ex, L2Formula.holds_and, L2Formula.holds_renameVars, hv₁, hv₂]
    exact ⟨fun ⟨w, hw1, hw2⟩ ↦ (hg x w y hw1).mp hw2,
      fun h ↦ let ⟨w, hw1⟩ := hw x; ⟨w, hw1, (hg x w y hw1).mpr h⟩⟩
  have hAll : ∀ x y : M₀, (L2Formula.and (ψ₁.renameVars ρ₁) (ψ₂.renameVars ρ₂)).ex.Holds
      (Fin.snoc (Fin.snoc v x) y) S ↔ (L2Formula.imp (ψ₁.renameVars ρ₁)
        (ψ₂.renameVars ρ₂)).all.Holds (Fin.snoc (Fin.snoc v x) y) S := fun x y ↦ by
    rw [hEx x y]
    simp only [L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_renameVars, hv₁, hv₂]
    exact ⟨fun h w hw1 ↦ (hg x w y hw1).mpr h, fun h ↦
      let ⟨w, hw1⟩ := hw x; (hg x w y hw1).mp (h w hw1)⟩
  exact hRCA.isCodedFun_of_delta1 _ _
    (.ex_isSigma0 (.and (hψ₁.renameVars ρ₁) (hψ₂.renameVars ρ₂)))
    (.all_isSigma0 (.imp (hψ₁.renameVars ρ₁) (hψ₂.renameVars ρ₂))) v S hS g hEx hAll

section Examples

example : IsBinSeq (seqAt (M := ℕ) 1 5) :=
  isBinSeq_seqAt_one (modelsISigma_nat 0 Set.univ) 5

example (hI0 : ModelsISigma 0 ℕ (Set.univ : Set (Set ℕ))) :
    decodeTuple (M₀ := ℕ) 2 (tupleCode ![3, 7]) = ![3, 7] :=
  decodeTuple_tupleCode hI0 ![3, 7]

end Examples

end PaperLib.ExpArith
