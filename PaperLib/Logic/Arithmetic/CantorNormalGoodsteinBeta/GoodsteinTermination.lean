module

public import Mathlib.Logic.Godel.GodelBetaFunction
public import Mathlib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.SetTheory.Ordinal.Veblen

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Gödel's $\beta$-Function, Hereditary Base-$b$ Cantor Normal Form, and Goodstein Termination

This module develops three interconnected pillars of formal arithmetic and ordinal analysis under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gödel's $\beta$-Function Sequence Coding** (`GodelBeta`): We define `GodelBeta.modulus` and
   `GodelBeta.decode` with direct bridges to Mathlib's `Nat.beta` and `Nat.unbeta`, prove pairwise
   coprimality of the moduli `1 + (i + 1) * d` whenever `n! ∣ d`, deduce that every finite sequence
   of natural numbers (`List ℕ` and `Fin n → ℕ`) is encoded by some pair `(c, d)`, and exhibit
   explicit concrete witnesses.

2. **Hereditary Base-$b$ Expressions and Cantor Normal Form Ordinals below $\varepsilon_0$**
   (`Goodstein.HereditaryBaseExpr`): We define the inductive syntax tree
   `Goodstein.HereditaryBaseExpr` with base-$b$ evaluation `evalNat`, ordinal evaluation
   `evalOrdinal` into `Ordinal.{0}`, canonicalness `IsCanonical`, Cantor Normal Form list
   translation `toCNFList`, and prove that every tree evaluates strictly below
   `Ordinal.epsilon 0`, establish order-isomorphism between `evalNat b` and `evalOrdinal`, and
   connect directly to `Ordinal.CNF Ordinal.omega0`.

3. **Goodstein's Theorem** (`Goodstein`): We define the canonical hereditary base-$b$ decomposition
   `Goodstein.toHereditaryBase`, base-change bump `Goodstein.hereditaryBaseBump`, hereditary ordinal
   `Goodstein.hereditaryBaseOrdinal`, Goodstein step `Goodstein.step`, and Goodstein sequence
   `Goodstein.sequence`. We prove base-change ordinal invariance, strict ordinal descent on nonzero
   steps, unconditional termination `Goodstein.terminates_at_zero` via well-founded induction on
   `Ordinal.{0}`, and verify explicit termination witnesses for initial values `0, 1, 2, 3`.

## Main declarations

- `GodelBeta.modulus`, `GodelBeta.decode`, `GodelBeta.decode_eq_natBeta`,
  `GodelBeta.natBeta_eq_decode`: Gödel moduli, decoding, and Cantor-pairing bridges to `Nat.beta`.
- `GodelBeta.encodes_list_pos`, `GodelBeta.encodes_list`, `GodelBeta.encodes_natUnbeta`,
  `GodelBeta.encodes_finFunction`, `GodelBeta.encodes_nil`: Gödel's $\beta$-function coding lemma
  for finite lists and finite functions.
- `Goodstein.HereditaryBaseExpr`, `Goodstein.HereditaryBaseExpr.evalNat`,
  `Goodstein.HereditaryBaseExpr.evalOrdinal`, `Goodstein.HereditaryBaseExpr.IsCanonical`,
  `Goodstein.HereditaryBaseExpr.toCNFList`: hereditary base-$b$ syntax trees and canonicalness.
- `Goodstein.HereditaryBaseExpr.evalOrdinal_lt_epsilon0`,
  `Goodstein.HereditaryBaseExpr.evalOrdinal_lt_iff_evalNat_lt`,
  `Goodstein.HereditaryBaseExpr.eq_of_evalOrdinal_eq`,
  `Goodstein.HereditaryBaseExpr.cnf_evalOrdinal_eq_toCNFList`:
  $\varepsilon_0$-boundedness, order-isomorphism, uniqueness, and `Ordinal.CNF` compatibility.
- `Goodstein.toHereditaryBase`, `Goodstein.hereditaryBaseBump`, `Goodstein.hereditaryBaseOrdinal`:
  canonical hereditary decomposition, base-change bump, and ordinal assignment.
- `Goodstein.step`, `Goodstein.sequence`, `Goodstein.strictOrdinalDescent`,
  `Goodstein.terminates_at_zero`: Goodstein sequences, strict ordinal descent, and Goodstein's
  termination theorem.
-/

public section

/-! ### 1. Gödel's $\beta$-Function Sequence Coding -/

namespace GodelBeta

/-- The `i`-th Gödel modulus `1 + (i + 1) * d` associated with step `d`. -/
@[expose] def modulus (d i : ℕ) : ℕ :=
  1 + (i + 1) * d

/-- Unfolding lemma for `GodelBeta.modulus`. -/
@[simp] theorem modulus_def (d i : ℕ) :
    modulus d i = 1 + (i + 1) * d :=
  rfl

/-- Every Gödel modulus is strictly positive. -/
theorem modulus_pos (d i : ℕ) : 0 < modulus d i := by
  simp [modulus]

/-- Every Gödel modulus is nonzero. -/
theorem modulus_ne_zero (d i : ℕ) : modulus d i ≠ 0 :=
  (modulus_pos d i).ne'

/-- When `0 < d`, `GodelBeta.modulus d` is strictly increasing in the index `i`. -/
theorem modulus_strictMono {d : ℕ} (hd : 0 < d) :
    StrictMono (modulus d) := by
  intro i j hij
  simp only [modulus]
  have h1 : i + 1 < j + 1 := Nat.succ_lt_succ hij
  have h2 : (i + 1) * d < (j + 1) * d := Nat.mul_lt_mul_of_pos_right h1 hd
  omega

/-- Gödel's $\beta$-decoding function `GodelBeta.decode c d i = c % (1 + (i + 1) * d)`. -/
@[expose] def decode (c d i : ℕ) : ℕ :=
  c % modulus d i

/-- Unfolding lemma for `GodelBeta.decode`. -/
@[simp] theorem decode_def (c d i : ℕ) :
    decode c d i = c % (1 + (i + 1) * d) :=
  rfl

/-- The decoded value is strictly less than the corresponding modulus. -/
theorem decode_lt_modulus (c d i : ℕ) :
    decode c d i < modulus d i :=
  Nat.mod_lt c (modulus_pos d i)

/-- Direct bridge between `GodelBeta.decode` and Mathlib's `Nat.beta` via `Nat.pair`. -/
theorem decode_eq_natBeta (c d i : ℕ) :
    decode c d i = Nat.beta (Nat.pair c d) i := by
  simp [decode, Nat.beta, Nat.unpair_pair, Nat.add_comm]

/-- Inverse bridge expressing `Nat.beta` in terms of `GodelBeta.decode` and `Nat.unpair`. -/
theorem natBeta_eq_decode (n i : ℕ) :
    Nat.beta n i = decode n.unpair.1 n.unpair.2 i := by
  simp [decode, Nat.beta, Nat.add_comm]

/-- Two Gödel moduli at indices `i` and `j` are coprime whenever `j - i` divides `d`. -/
theorem coprime_modulus_of_sub_dvd {d i j : ℕ} (hd : j - i ∣ d) :
    Nat.Coprime (modulus d i) (modulus d j) := by
  have hsub : (j + 1) - (i + 1) ∣ d := by
    simpa [Nat.succ_sub_succ] using hd
  simpa [modulus, Nat.add_comm] using Nat.coprime_mul_succ hsub

/-- Pairwise coprimality of `GodelBeta.modulus d` on `Fin n` whenever `n! ∣ d`. -/
theorem pairwise_coprime_modulus {n d : ℕ} (hd : Nat.factorial n ∣ d) :
    Pairwise (fun i j : Fin n ↦ Nat.Coprime (modulus d i) (modulus d j)) := by
  intro i j hij
  wlog hlt : i < j
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
    exact (this hd hij.symm hji).symm
  have hdvd : (j : ℕ) - (i : ℕ) ∣ d := by
    refine Nat.dvd_trans (Nat.dvd_factorial ?_ ?_) hd
    · omega
    · exact le_of_lt (lt_of_le_of_lt (Nat.sub_le j i) j.isLt)
  exact coprime_modulus_of_sub_dvd hdvd

/-- Pairwise coprimality of `GodelBeta.modulus d` on `Finset.range n` whenever `n! ∣ d`. -/
theorem pairwise_coprime_modulus_range {n d : ℕ} (hd : Nat.factorial n ∣ d) :
    Set.Pairwise (Finset.range n : Set ℕ)
      (fun i j ↦ Nat.Coprime (modulus d i) (modulus d j)) := by
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  exact @pairwise_coprime_modulus n d hd ⟨i, hi⟩ ⟨j, hj⟩
    (fun h ↦ hij (congrArg Fin.val h))

/-- Gödel's $\beta$-Function Sequence Coding Lemma (with positive `d`) proved via the Chinese
Remainder Theorem on the pairwise coprime moduli `GodelBeta.modulus d i`. -/
theorem encodes_list_pos (s : List ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ (i : ℕ) (hi : i < s.length), decode c d i = s[i] := by
  let m : ℕ := max s.length (Finset.sup Finset.univ (fun i : Fin s.length ↦ s[i])) + 1
  let d : ℕ := Nat.factorial m
  have hd_pos : 0 < d := Nat.factorial_pos m
  have hm_dvd : Nat.factorial s.length ∣ d :=
    Nat.factorial_dvd_factorial (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hcop : Set.Pairwise ((Finset.univ : Finset (Fin s.length)) : Set (Fin s.length))
      (fun i j ↦ Nat.Coprime (modulus d i) (modulus d j)) := by
    rw [Finset.coe_univ]
    exact Set.pairwise_univ.mpr (pairwise_coprime_modulus hm_dvd)
  let crt := Nat.chineseRemainderOfFinset (fun i : Fin s.length ↦ s[i])
    (fun i : Fin s.length ↦ modulus d i) Finset.univ
    (fun i _ ↦ modulus_ne_zero d i) hcop
  refine ⟨(crt : ℕ), d, hd_pos, fun i hi ↦ ?_⟩
  let fi : Fin s.length := ⟨i, hi⟩
  have hmod : (crt : ℕ) ≡ s[fi] [MOD modulus d fi] :=
    crt.prop fi (Finset.mem_univ fi)
  have hlt_m : s[fi] < m := by
    have hsup : s[fi] ≤ Finset.sup Finset.univ (fun j : Fin s.length ↦ s[j]) :=
      Finset.le_sup (Finset.mem_univ fi)
    exact Nat.lt_succ_of_le (le_trans hsup (le_max_right _ _))
  have hlt_mod : s[fi] < modulus d fi := by
    have hd_ge : m ≤ d := Nat.self_le_factorial m
    have hmul : d ≤ ((fi : ℕ) + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos _)
    simp only [modulus]
    omega
  exact Nat.mod_eq_of_modEq hmod hlt_mod

/-- Gödel's $\beta$-Function Sequence Coding Lemma for arbitrary `List ℕ`. -/
theorem encodes_list (s : List ℕ) :
    ∃ c d : ℕ, ∀ (i : ℕ) (hi : i < s.length), decode c d i = s[i] := by
  obtain ⟨c, d, -, h⟩ := encodes_list_pos s
  exact ⟨c, d, h⟩

/-- Bridge lemma showing that Mathlib's `(Nat.unbeta s).unpair` encodes `s` under
`GodelBeta.decode`. -/
theorem encodes_natUnbeta (s : List ℕ) (i : ℕ) (hi : i < s.length) :
    decode (Nat.unbeta s).unpair.1 (Nat.unbeta s).unpair.2 i = s[i] := by
  rw [← natBeta_eq_decode]
  exact Nat.beta_unbeta_coe s ⟨i, hi⟩

/-- Corollary of Gödel's $\beta$-Function Lemma for finite functions `Fin n → ℕ`. -/
theorem encodes_finFunction {n : ℕ} (f : Fin n → ℕ) :
    ∃ c d : ℕ, ∀ i : Fin n, decode c d i = f i := by
  obtain ⟨c, d, h⟩ := encodes_list (List.ofFn f)
  refine ⟨c, d, fun i ↦ ?_⟩
  have hi : (i : ℕ) < (List.ofFn f).length := by simp
  simpa using h i hi

/-- Explicit encoding of the empty sequence `[]`. -/
theorem encodes_nil :
    ∃ c d : ℕ, ∀ (i : ℕ) (hi : i < ([] : List ℕ).length),
      decode c d i = ([] : List ℕ)[i] :=
  ⟨0, 1, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩

/-- Concrete non-vacuity witness: `(612, 6)` encodes `[3, 1, 4]` via `GodelBeta.decode`. -/
theorem decode_witness_pi314 :
    (∀ (i : ℕ) (hi : i < [3, 1, 4].length), decode 612 6 i = [3, 1, 4][i]) ∧
      decode 612 6 0 = 3 ∧
      decode 612 6 1 = 1 ∧
      decode 612 6 2 = 4 := by
  refine ⟨fun i hi ↦ ?_, by decide, by decide, by decide⟩
  simp only [List.length_cons, List.length_nil] at hi
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi3 with rfl | rfl | rfl <;>
    simp only [decode_def, List.getElem_cons_zero, List.getElem_cons_succ]

/-- Concrete non-vacuity witness: `(51, 2)` encodes `[0, 1, 2]` via `GodelBeta.decode`. -/
theorem decode_witness_012 :
    decode 51 2 0 = 0 ∧
      decode 51 2 1 = 1 ∧
      decode 51 2 2 = 2 := by
  decide

end GodelBeta

/-! ### 2. Hereditary Base-$b$ Expressions and Cantor Normal Form Ordinals $< \varepsilon_0$ -/

namespace Goodstein

/-- Explicit inductive syntax tree for hereditary base-$b$ representations (equivalently,
nested Cantor Normal Form trees below $\varepsilon_0$). -/
inductive HereditaryBaseExpr : Type
  /-- The zero expression representing `0`. -/
  | zero : HereditaryBaseExpr
  /-- A Cantor-normal term `coeff * b ^ exp + rest`. -/
  | term (exp : HereditaryBaseExpr) (coeff : ℕ) (rest : HereditaryBaseExpr) : HereditaryBaseExpr
  deriving DecidableEq, Repr

namespace HereditaryBaseExpr

/-- Evaluates a `HereditaryBaseExpr` as a natural number in base `b`. -/
@[expose] def evalNat (b : ℕ) : HereditaryBaseExpr → ℕ
  | .zero => 0
  | .term e c r => c * b ^ e.evalNat b + r.evalNat b

/-- Evaluation of `.zero` in base `b` is `0`. -/
@[simp] theorem evalNat_zero (b : ℕ) : evalNat b .zero = 0 :=
  rfl

/-- Evaluation of `.term e c r` in base `b`. -/
@[simp] theorem evalNat_term (b : ℕ) (e : HereditaryBaseExpr) (c : ℕ)
    (r : HereditaryBaseExpr) :
    evalNat b (.term e c r) = c * b ^ e.evalNat b + r.evalNat b :=
  rfl

/-- Evaluates a `HereditaryBaseExpr` as an ordinal below $\varepsilon_0$ by replacing the base
with $\omega$. -/
@[expose] noncomputable def evalOrdinal : HereditaryBaseExpr → Ordinal.{0}
  | .zero => 0
  | .term e c r => Ordinal.omega0 ^ e.evalOrdinal * (c : Ordinal.{0}) + r.evalOrdinal

/-- Ordinal evaluation of `.zero` is `0`. -/
@[simp] theorem evalOrdinal_zero : evalOrdinal .zero = 0 :=
  rfl

/-- Ordinal evaluation of `.term e c r`. -/
@[simp] theorem evalOrdinal_term (e : HereditaryBaseExpr) (c : ℕ) (r : HereditaryBaseExpr) :
    evalOrdinal (.term e c r) =
      Ordinal.omega0 ^ e.evalOrdinal * (c : Ordinal.{0}) + r.evalOrdinal :=
  rfl

/-- Canonicalness predicate for a hereditary base-$b$ tree: every exponent and remainder is
canonical, every coefficient satisfies `0 < c < b`, and the remainder ordinal lies strictly
below $\omega^{e}$. -/
@[expose] def IsCanonical (b : ℕ) : HereditaryBaseExpr → Prop
  | .zero => True
  | .term e c r =>
      e.IsCanonical b ∧ 0 < c ∧ c < b ∧ r.IsCanonical b ∧
        r.evalOrdinal < Ordinal.omega0 ^ e.evalOrdinal

/-- `.zero` is canonical in every base `b`. -/
@[simp] theorem isCanonical_zero (b : ℕ) : IsCanonical b .zero :=
  trivial

/-- Unfolding characterization of `IsCanonical` for `.term e c r`. -/
@[simp] theorem isCanonical_term (b : ℕ) (e : HereditaryBaseExpr) (c : ℕ)
    (r : HereditaryBaseExpr) :
    IsCanonical b (.term e c r) ↔
      e.IsCanonical b ∧ 0 < c ∧ c < b ∧ r.IsCanonical b ∧
        r.evalOrdinal < Ordinal.omega0 ^ e.evalOrdinal :=
  Iff.rfl

/-- Converts a `HereditaryBaseExpr` into a list of `(exponent, coefficient)` pairs matching
`Ordinal.CNF Ordinal.omega0`. -/
@[expose] noncomputable def toCNFList : HereditaryBaseExpr → List (Ordinal.{0} × Ordinal.{0})
  | .zero => []
  | .term e c r => (e.evalOrdinal, (c : Ordinal.{0})) :: r.toCNFList

/-- `toCNFList` of `.zero` is `[]`. -/
@[simp] theorem toCNFList_zero : toCNFList .zero = [] :=
  rfl

/-- `toCNFList` of `.term e c r`. -/
@[simp] theorem toCNFList_term (e : HereditaryBaseExpr) (c : ℕ) (r : HereditaryBaseExpr) :
    toCNFList (.term e c r) = (e.evalOrdinal, (c : Ordinal.{0})) :: r.toCNFList :=
  rfl

/-- Canonicalness is monotone in the base `b`. -/
theorem isCanonical_mono {b b' : ℕ} (hbb' : b ≤ b') {t : HereditaryBaseExpr}
    (ht : t.IsCanonical b) : t.IsCanonical b' := by
  induction t with
  | zero => exact trivial
  | term e c r ihe ihr =>
      rcases ht with ⟨he, hc0, hcb, hr, hlt⟩
      exact ⟨ihe he, hc0, lt_of_lt_of_le hcb hbb', ihr hr, hlt⟩

/-- Every `HereditaryBaseExpr` evaluates to an ordinal strictly below `Ordinal.epsilon 0`. -/
theorem evalOrdinal_lt_epsilon0 (t : HereditaryBaseExpr) :
    t.evalOrdinal < Ordinal.epsilon 0 := by
  have hmul : Ordinal.IsPrincipal (· * ·) (Ordinal.epsilon 0) :=
    (Ordinal.isPrincipal_opow_epsilon 0).mul_of_opow
  have hadd : Ordinal.IsPrincipal (· + ·) (Ordinal.epsilon 0) := by
    rw [← Ordinal.omega0_opow_epsilon 0]
    exact Ordinal.isPrincipal_add_omega0_opow _
  induction t with
  | zero =>
      exact Ordinal.epsilon_pos 0
  | term e c r ihe ihr =>
      have hpow : Ordinal.omega0 ^ e.evalOrdinal < Ordinal.epsilon 0 := by
        calc Ordinal.omega0 ^ e.evalOrdinal
            < Ordinal.omega0 ^ Ordinal.epsilon 0 :=
              (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr ihe
          _ = Ordinal.epsilon 0 := Ordinal.omega0_opow_epsilon 0
      have hc : (c : Ordinal.{0}) < Ordinal.epsilon 0 := Ordinal.natCast_lt_epsilon c 0
      exact hadd (hmul hpow hc) ihr

private theorem sizeOf_term_eq (e : HereditaryBaseExpr) (c : ℕ) (r : HereditaryBaseExpr) :
    sizeOf (HereditaryBaseExpr.term e c r) = 1 + sizeOf e + sizeOf c + sizeOf r :=
  rfl

private theorem mutual_order_and_bound {b : ℕ} (hb : 2 ≤ b) :
    ∀ N : ℕ,
      (∀ t₁ t₂ : HereditaryBaseExpr, sizeOf t₁ + sizeOf t₂ ≤ N →
        t₁.IsCanonical b → t₂.IsCanonical b →
        (t₁.evalOrdinal < t₂.evalOrdinal ↔ t₁.evalNat b < t₂.evalNat b)) ∧
      (∀ e : HereditaryBaseExpr, ∀ c : ℕ, ∀ r : HereditaryBaseExpr,
        sizeOf (HereditaryBaseExpr.term e c r) ≤ N →
        (HereditaryBaseExpr.term e c r).IsCanonical b →
        r.evalNat b < b ^ e.evalNat b) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hb0 : 0 < b := by omega
    have ih_ord : ∀ {t₁ t₂ : HereditaryBaseExpr}, sizeOf t₁ + sizeOf t₂ < N →
        t₁.IsCanonical b → t₂.IsCanonical b →
        (t₁.evalOrdinal < t₂.evalOrdinal ↔ t₁.evalNat b < t₂.evalNat b) := by
      intro t₁ t₂ hsz ht₁ ht₂
      exact (ih (sizeOf t₁ + sizeOf t₂) hsz).1 t₁ t₂ le_rfl ht₁ ht₂
    have ih_rem : ∀ {e c r}, sizeOf (HereditaryBaseExpr.term e c r) < N →
        (HereditaryBaseExpr.term e c r).IsCanonical b → r.evalNat b < b ^ e.evalNat b := by
      intro e c r hsz ht
      exact (ih (sizeOf (HereditaryBaseExpr.term e c r)) hsz).2 e c r le_rfl ht
    have hrem_cur : ∀ e c r, sizeOf (HereditaryBaseExpr.term e c r) ≤ N →
        (HereditaryBaseExpr.term e c r).IsCanonical b → r.evalNat b < b ^ e.evalNat b := by
      intro e c r hsz ht
      rcases ht with ⟨he, _, _, hr, hord⟩
      cases r with
      | zero =>
          simpa using pow_pos hb0 (e.evalNat b)
      | term e' c' r' =>
          have hr_sz : sizeOf (HereditaryBaseExpr.term e' c' r') < N := by
            have := sizeOf_term_eq e c (HereditaryBaseExpr.term e' c' r')
            omega
          have hr'_lt : r'.evalNat b < b ^ e'.evalNat b := ih_rem hr_sz hr
          rcases hr with ⟨he', hc'0, hc'b, _, _⟩
          have he'_lt_ord : e'.evalOrdinal < e.evalOrdinal := by
            have h1 : Ordinal.omega0 ^ e'.evalOrdinal ≤
                (HereditaryBaseExpr.term e' c' r').evalOrdinal := by
              have hc1 : (1 : Ordinal.{0}) ≤ (c' : Ordinal.{0}) := by exact_mod_cast hc'0
              calc Ordinal.omega0 ^ e'.evalOrdinal
                  = Ordinal.omega0 ^ e'.evalOrdinal * 1 := (mul_one _).symm
                _ ≤ Ordinal.omega0 ^ e'.evalOrdinal * (c' : Ordinal.{0}) :=
                    mul_le_mul_right hc1 _
                _ ≤ Ordinal.omega0 ^ e'.evalOrdinal * (c' : Ordinal.{0}) + r'.evalOrdinal :=
                    le_self_add
            exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp
              (lt_of_le_of_lt h1 hord)
          have he'_sz : sizeOf e' + sizeOf e < N := by
            have h1 := sizeOf_term_eq e c (HereditaryBaseExpr.term e' c' r')
            have h2 := sizeOf_term_eq e' c' r'
            omega
          have he'_lt_nat : e'.evalNat b < e.evalNat b :=
            (ih_ord he'_sz he' he).mp he'_lt_ord
          calc c' * b ^ e'.evalNat b + r'.evalNat b
              < c' * b ^ e'.evalNat b + b ^ e'.evalNat b := Nat.add_lt_add_left hr'_lt _
            _ = (c' + 1) * b ^ e'.evalNat b := by ring
            _ ≤ b * b ^ e'.evalNat b := Nat.mul_le_mul_right _ (by omega)
            _ = b ^ (e'.evalNat b + 1) := by rw [pow_succ']
            _ ≤ b ^ e.evalNat b := Nat.pow_le_pow_right hb0 he'_lt_nat
    refine ⟨?_, hrem_cur⟩
    intro t₁ t₂ hsz ht₁ ht₂
    cases t₁ with
    | zero =>
        cases t₂ with
        | zero => simp
        | term e₂ c₂ r₂ =>
            rcases ht₂ with ⟨_, hc₂0, _, _, _⟩
            have hpos_ord : 0 < (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal := by
              have hc₂ : (c₂ : Ordinal.{0}) ≠ 0 := by exact_mod_cast hc₂0.ne'
              exact Ordinal.opow_mul_add_pos Ordinal.omega0_ne_zero _ hc₂ _
            have hpos_nat : 0 < (HereditaryBaseExpr.term e₂ c₂ r₂).evalNat b := by
              have hp : 0 < b ^ e₂.evalNat b := pow_pos hb0 _
              have hm : 0 < c₂ * b ^ e₂.evalNat b := Nat.mul_pos hc₂0 hp
              exact Nat.add_pos_left hm _
            exact iff_of_true hpos_ord hpos_nat
    | term e₁ c₁ r₁ =>
        cases t₂ with
        | zero =>
            rcases ht₁ with ⟨_, hc₁0, _, _, _⟩
            have hpos_ord : 0 < (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal := by
              have hc₁ : (c₁ : Ordinal.{0}) ≠ 0 := by exact_mod_cast hc₁0.ne'
              exact Ordinal.opow_mul_add_pos Ordinal.omega0_ne_zero _ hc₁ _
            have hpos_nat : 0 < (HereditaryBaseExpr.term e₁ c₁ r₁).evalNat b := by
              have hp : 0 < b ^ e₁.evalNat b := pow_pos hb0 _
              have hm : 0 < c₁ * b ^ e₁.evalNat b := Nat.mul_pos hc₁0 hp
              exact Nat.add_pos_left hm _
            exact iff_of_false hpos_ord.not_gt hpos_nat.not_gt
        | term e₂ c₂ r₂ =>
            have ht₁_sz : sizeOf (HereditaryBaseExpr.term e₁ c₁ r₁) ≤ N := by
              have : 0 < sizeOf (HereditaryBaseExpr.term e₂ c₂ r₂) := by
                rw [sizeOf_term_eq]; omega
              omega
            have ht₂_sz : sizeOf (HereditaryBaseExpr.term e₂ c₂ r₂) ≤ N := by
              have : 0 < sizeOf (HereditaryBaseExpr.term e₁ c₁ r₁) := by
                rw [sizeOf_term_eq]; omega
              omega
            have hr₁_nat : r₁.evalNat b < b ^ e₁.evalNat b := hrem_cur e₁ c₁ r₁ ht₁_sz ht₁
            have hr₂_nat : r₂.evalNat b < b ^ e₂.evalNat b := hrem_cur e₂ c₂ r₂ ht₂_sz ht₂
            rcases ht₁ with ⟨he₁, hc₁0, hc₁b, hr₁, hord₁⟩
            rcases ht₂ with ⟨he₂, hc₂0, hc₂b, hr₂, hord₂⟩
            have he_sz : sizeOf e₁ + sizeOf e₂ < N := by
              have h1 := sizeOf_term_eq e₁ c₁ r₁
              have h2 := sizeOf_term_eq e₂ c₂ r₂
              omega
            have he_sz_symm : sizeOf e₂ + sizeOf e₁ < N := by omega
            have hr_sz : sizeOf r₁ + sizeOf r₂ < N := by
              have h1 := sizeOf_term_eq e₁ c₁ r₁
              have h2 := sizeOf_term_eq e₂ c₂ r₂
              omega
            have he_iff := ih_ord he_sz he₁ he₂
            have he_iff_symm := ih_ord he_sz_symm he₂ he₁
            have hr_iff := ih_ord hr_sz hr₁ hr₂
            rcases lt_trichotomy e₁.evalOrdinal e₂.evalOrdinal with he_lt | he_eq | he_gt
            · have he_nat : e₁.evalNat b < e₂.evalNat b := he_iff.mp he_lt
              have hLHS : (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal <
                  (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal := by
                have h1 : (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal <
                    Ordinal.omega0 ^ e₂.evalOrdinal :=
                  Ordinal.opow_mul_add_lt_opow (Ordinal.natCast_lt_omega0 c₁) hord₁ he_lt
                have hc₂1 : (1 : Ordinal.{0}) ≤ (c₂ : Ordinal.{0}) := by exact_mod_cast hc₂0
                have h2 : Ordinal.omega0 ^ e₂.evalOrdinal ≤
                    (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal := by
                  calc Ordinal.omega0 ^ e₂.evalOrdinal
                      = Ordinal.omega0 ^ e₂.evalOrdinal * 1 := (mul_one _).symm
                    _ ≤ Ordinal.omega0 ^ e₂.evalOrdinal * (c₂ : Ordinal.{0}) :=
                        mul_le_mul_right hc₂1 _
                    _ ≤ Ordinal.omega0 ^ e₂.evalOrdinal * (c₂ : Ordinal.{0}) +
                          r₂.evalOrdinal :=
                        le_self_add
                exact lt_of_lt_of_le h1 h2
              have hRHS : (HereditaryBaseExpr.term e₁ c₁ r₁).evalNat b <
                  (HereditaryBaseExpr.term e₂ c₂ r₂).evalNat b := by
                calc c₁ * b ^ e₁.evalNat b + r₁.evalNat b
                    < c₁ * b ^ e₁.evalNat b + b ^ e₁.evalNat b := Nat.add_lt_add_left hr₁_nat _
                  _ = (c₁ + 1) * b ^ e₁.evalNat b := by ring
                  _ ≤ b * b ^ e₁.evalNat b := Nat.mul_le_mul_right _ (by omega)
                  _ = b ^ (e₁.evalNat b + 1) := by rw [pow_succ']
                  _ ≤ b ^ e₂.evalNat b := Nat.pow_le_pow_right hb0 he_nat
                  _ = 1 * b ^ e₂.evalNat b := (one_mul _).symm
                  _ ≤ c₂ * b ^ e₂.evalNat b := Nat.mul_le_mul_right _ hc₂0
                  _ ≤ c₂ * b ^ e₂.evalNat b + r₂.evalNat b := Nat.le_add_right _ _
              exact iff_of_true hLHS hRHS
            · have he_nat : e₁.evalNat b = e₂.evalNat b := by
                rcases lt_trichotomy (e₁.evalNat b) (e₂.evalNat b) with h | h | h
                · exact absurd (he_iff.mpr h) (by rw [he_eq]; exact lt_irrefl _)
                · exact h
                · exact absurd (he_iff_symm.mpr h) (by rw [he_eq]; exact lt_irrefl _)
              rcases lt_trichotomy c₁ c₂ with hc_lt | rfl | hc_gt
              · have hLHS : (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal <
                    (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal := by
                  simp only [evalOrdinal_term, he_eq] at hord₁ ⊢
                  have h1 :
                      Ordinal.omega0 ^ e₂.evalOrdinal * (c₁ : Ordinal.{0}) + r₁.evalOrdinal <
                        Ordinal.omega0 ^ e₂.evalOrdinal * (c₂ : Ordinal.{0}) :=
                    Ordinal.opow_mul_add_lt_opow_mul hord₁ (Nat.cast_lt.mpr hc_lt)
                  exact lt_of_lt_of_le h1 le_self_add
                have hRHS : (HereditaryBaseExpr.term e₁ c₁ r₁).evalNat b <
                    (HereditaryBaseExpr.term e₂ c₂ r₂).evalNat b := by
                  simp only [evalNat_term, he_nat] at hr₁_nat ⊢
                  calc c₁ * b ^ e₂.evalNat b + r₁.evalNat b
                      < c₁ * b ^ e₂.evalNat b + b ^ e₂.evalNat b := Nat.add_lt_add_left hr₁_nat _
                    _ = (c₁ + 1) * b ^ e₂.evalNat b := by ring
                    _ ≤ c₂ * b ^ e₂.evalNat b := Nat.mul_le_mul_right _ hc_lt
                    _ ≤ c₂ * b ^ e₂.evalNat b + r₂.evalNat b := Nat.le_add_right _ _
                exact iff_of_true hLHS hRHS
              · simp only [evalOrdinal_term, evalNat_term, he_eq, he_nat, add_lt_add_iff_left]
                exact hr_iff
              · have hLHS : (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal <
                    (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal := by
                  simp only [evalOrdinal_term, ← he_eq] at hord₂ ⊢
                  have h1 :
                      Ordinal.omega0 ^ e₁.evalOrdinal * (c₂ : Ordinal.{0}) + r₂.evalOrdinal <
                        Ordinal.omega0 ^ e₁.evalOrdinal * (c₁ : Ordinal.{0}) :=
                    Ordinal.opow_mul_add_lt_opow_mul hord₂ (Nat.cast_lt.mpr hc_gt)
                  exact lt_of_lt_of_le h1 le_self_add
                have hRHS : (HereditaryBaseExpr.term e₂ c₂ r₂).evalNat b <
                    (HereditaryBaseExpr.term e₁ c₁ r₁).evalNat b := by
                  simp only [evalNat_term, ← he_nat] at hr₂_nat ⊢
                  calc c₂ * b ^ e₁.evalNat b + r₂.evalNat b
                      < c₂ * b ^ e₁.evalNat b + b ^ e₁.evalNat b := Nat.add_lt_add_left hr₂_nat _
                    _ = (c₂ + 1) * b ^ e₁.evalNat b := by ring
                    _ ≤ c₁ * b ^ e₁.evalNat b := Nat.mul_le_mul_right _ hc_gt
                    _ ≤ c₁ * b ^ e₁.evalNat b + r₁.evalNat b := Nat.le_add_right _ _
                exact iff_of_false hLHS.not_gt hRHS.not_gt
            · have he_nat : e₂.evalNat b < e₁.evalNat b := he_iff_symm.mp he_gt
              have hLHS : (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal <
                  (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal := by
                have h1 : (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal <
                    Ordinal.omega0 ^ e₁.evalOrdinal :=
                  Ordinal.opow_mul_add_lt_opow (Ordinal.natCast_lt_omega0 c₂) hord₂ he_gt
                have hc₁1 : (1 : Ordinal.{0}) ≤ (c₁ : Ordinal.{0}) := by exact_mod_cast hc₁0
                have h2 : Ordinal.omega0 ^ e₁.evalOrdinal ≤
                    (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal := by
                  calc Ordinal.omega0 ^ e₁.evalOrdinal
                      = Ordinal.omega0 ^ e₁.evalOrdinal * 1 := (mul_one _).symm
                    _ ≤ Ordinal.omega0 ^ e₁.evalOrdinal * (c₁ : Ordinal.{0}) :=
                        mul_le_mul_right hc₁1 _
                    _ ≤ Ordinal.omega0 ^ e₁.evalOrdinal * (c₁ : Ordinal.{0}) +
                          r₁.evalOrdinal :=
                        le_self_add
                exact lt_of_lt_of_le h1 h2
              have hRHS : (HereditaryBaseExpr.term e₂ c₂ r₂).evalNat b <
                  (HereditaryBaseExpr.term e₁ c₁ r₁).evalNat b := by
                calc c₂ * b ^ e₂.evalNat b + r₂.evalNat b
                    < c₂ * b ^ e₂.evalNat b + b ^ e₂.evalNat b := Nat.add_lt_add_left hr₂_nat _
                  _ = (c₂ + 1) * b ^ e₂.evalNat b := by ring
                  _ ≤ b * b ^ e₂.evalNat b := Nat.mul_le_mul_right _ (by omega)
                  _ = b ^ (e₂.evalNat b + 1) := by rw [pow_succ']
                  _ ≤ b ^ e₁.evalNat b := Nat.pow_le_pow_right hb0 he_nat
                  _ = 1 * b ^ e₁.evalNat b := (one_mul _).symm
                  _ ≤ c₁ * b ^ e₁.evalNat b := Nat.mul_le_mul_right _ hc₁0
                  _ ≤ c₁ * b ^ e₁.evalNat b + r₁.evalNat b := Nat.le_add_right _ _
              exact iff_of_false hLHS.not_gt hRHS.not_gt

/-- For canonical expressions in base `b ≥ 2`, `evalOrdinal` and `evalNat b` induce the exact
same strict linear ordering. -/
theorem evalOrdinal_lt_iff_evalNat_lt {b : ℕ} (hb : 2 ≤ b) {t₁ t₂ : HereditaryBaseExpr}
    (ht₁ : t₁.IsCanonical b) (ht₂ : t₂.IsCanonical b) :
    t₁.evalOrdinal < t₂.evalOrdinal ↔ t₁.evalNat b < t₂.evalNat b :=
  (mutual_order_and_bound hb (sizeOf t₁ + sizeOf t₂)).1 t₁ t₂ le_rfl ht₁ ht₂

/-- For canonical expressions in base `b ≥ 2`, `evalOrdinal` and `evalNat b` have identical
equality conditions. -/
theorem evalOrdinal_eq_iff_evalNat_eq {b : ℕ} (hb : 2 ≤ b) {t₁ t₂ : HereditaryBaseExpr}
    (ht₁ : t₁.IsCanonical b) (ht₂ : t₂.IsCanonical b) :
    t₁.evalOrdinal = t₂.evalOrdinal ↔ t₁.evalNat b = t₂.evalNat b := by
  constructor <;> intro h
  · rcases lt_trichotomy (t₁.evalNat b) (t₂.evalNat b) with hlt | heq | hgt
    · exact absurd ((evalOrdinal_lt_iff_evalNat_lt hb ht₁ ht₂).mpr hlt) (by simp [h])
    · exact heq
    · exact absurd ((evalOrdinal_lt_iff_evalNat_lt hb ht₂ ht₁).mpr hgt) (by simp [h])
  · rcases lt_trichotomy t₁.evalOrdinal t₂.evalOrdinal with hlt | heq | hgt
    · exact absurd ((evalOrdinal_lt_iff_evalNat_lt hb ht₁ ht₂).mp hlt) (by simp [h])
    · exact heq
    · exact absurd ((evalOrdinal_lt_iff_evalNat_lt hb ht₂ ht₁).mp hgt) (by simp [h])

/-- In any canonical `.term e c r`, the base-`b` remainder value is strictly below
`b ^ e.evalNat b`. -/
theorem evalNat_lt_pow_of_isCanonical {b : ℕ} (hb : 2 ≤ b) {e : HereditaryBaseExpr} {c : ℕ}
    {r : HereditaryBaseExpr} (ht : (HereditaryBaseExpr.term e c r).IsCanonical b) :
    r.evalNat b < b ^ e.evalNat b :=
  (mutual_order_and_bound hb (sizeOf (HereditaryBaseExpr.term e c r))).2 e c r le_rfl ht

/-- Uniqueness of canonical hereditary base expressions with equal ordinal value. -/
theorem eq_of_evalOrdinal_eq {b : ℕ} {t₁ t₂ : HereditaryBaseExpr}
    (ht₁ : t₁.IsCanonical b) (ht₂ : t₂.IsCanonical b)
    (heq : t₁.evalOrdinal = t₂.evalOrdinal) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | zero =>
      cases t₂ with
      | zero => rfl
      | term e₂ c₂ r₂ =>
          rcases ht₂ with ⟨_, hc₂0, _, _, _⟩
          have hc₂ : (c₂ : Ordinal.{0}) ≠ 0 := by exact_mod_cast hc₂0.ne'
          have hpos : 0 < (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal :=
            Ordinal.opow_mul_add_pos Ordinal.omega0_ne_zero _ hc₂ _
          simp [← heq] at hpos
  | term e₁ c₁ r₁ ihe ihr =>
      cases t₂ with
      | zero =>
          rcases ht₁ with ⟨_, hc₁0, _, _, _⟩
          have hc₁ : (c₁ : Ordinal.{0}) ≠ 0 := by exact_mod_cast hc₁0.ne'
          have hpos : 0 < (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal :=
            Ordinal.opow_mul_add_pos Ordinal.omega0_ne_zero _ hc₁ _
          simp [heq] at hpos
      | term e₂ c₂ r₂ =>
          rcases ht₁ with ⟨he₁, hc₁0, _, hr₁, hord₁⟩
          rcases ht₂ with ⟨he₂, hc₂0, _, hr₂, hord₂⟩
          have he_ord : e₁.evalOrdinal = e₂.evalOrdinal := by
            rcases lt_trichotomy e₁.evalOrdinal e₂.evalOrdinal with hlt | h | hgt
            · have h1 : (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal <
                  Ordinal.omega0 ^ e₂.evalOrdinal :=
                Ordinal.opow_mul_add_lt_opow (Ordinal.natCast_lt_omega0 c₁) hord₁ hlt
              have hc₂1 : (1 : Ordinal.{0}) ≤ (c₂ : Ordinal.{0}) := by exact_mod_cast hc₂0
              have h2 : Ordinal.omega0 ^ e₂.evalOrdinal ≤
                  (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal := by
                calc Ordinal.omega0 ^ e₂.evalOrdinal
                    = Ordinal.omega0 ^ e₂.evalOrdinal * 1 := (mul_one _).symm
                  _ ≤ Ordinal.omega0 ^ e₂.evalOrdinal * (c₂ : Ordinal.{0}) :=
                      mul_le_mul_right hc₂1 _
                  _ ≤ Ordinal.omega0 ^ e₂.evalOrdinal * (c₂ : Ordinal.{0}) + r₂.evalOrdinal :=
                      le_self_add
              exact absurd (lt_of_lt_of_le h1 h2) (by rw [heq]; exact lt_irrefl _)
            · exact h
            · have h1 : (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal <
                  Ordinal.omega0 ^ e₁.evalOrdinal :=
                Ordinal.opow_mul_add_lt_opow (Ordinal.natCast_lt_omega0 c₂) hord₂ hgt
              have hc₁1 : (1 : Ordinal.{0}) ≤ (c₁ : Ordinal.{0}) := by exact_mod_cast hc₁0
              have h2 : Ordinal.omega0 ^ e₁.evalOrdinal ≤
                  (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal := by
                calc Ordinal.omega0 ^ e₁.evalOrdinal
                    = Ordinal.omega0 ^ e₁.evalOrdinal * 1 := (mul_one _).symm
                  _ ≤ Ordinal.omega0 ^ e₁.evalOrdinal * (c₁ : Ordinal.{0}) :=
                      mul_le_mul_right hc₁1 _
                  _ ≤ Ordinal.omega0 ^ e₁.evalOrdinal * (c₁ : Ordinal.{0}) + r₁.evalOrdinal :=
                      le_self_add
              exact absurd (lt_of_lt_of_le h1 h2) (by rw [← heq]; exact lt_irrefl _)
          have hc_eq : c₁ = c₂ := by
            rcases lt_trichotomy c₁ c₂ with hlt | h | hgt
            · have h1 := Ordinal.opow_mul_add_lt_opow_mul hord₁ (Nat.cast_lt.mpr hlt)
              rw [he_ord] at h1
              have h2 : (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal <
                  (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal :=
                lt_of_lt_of_le (by simpa [he_ord] using h1) le_self_add
              exact absurd h2 (by rw [heq]; exact lt_irrefl _)
            · exact h
            · have h1 := Ordinal.opow_mul_add_lt_opow_mul hord₂ (Nat.cast_lt.mpr hgt)
              rw [← he_ord] at h1
              have h2 : (HereditaryBaseExpr.term e₂ c₂ r₂).evalOrdinal <
                  (HereditaryBaseExpr.term e₁ c₁ r₁).evalOrdinal :=
                lt_of_lt_of_le (by simpa [he_ord] using h1) le_self_add
              exact absurd h2 (by rw [← heq]; exact lt_irrefl _)
          subst hc_eq
          have hr_ord : r₁.evalOrdinal = r₂.evalOrdinal := by
            have heq' :
                Ordinal.omega0 ^ e₁.evalOrdinal * (c₁ : Ordinal.{0}) + r₁.evalOrdinal =
                  Ordinal.omega0 ^ e₁.evalOrdinal * (c₁ : Ordinal.{0}) + r₂.evalOrdinal := by
              simpa [he_ord] using heq
            exact add_left_cancel heq'
          rw [ihe he₁ he₂ he_ord, ihr hr₁ hr₂ hr_ord]

/-- Uniqueness of canonical hereditary base expressions with equal base-`b` value. -/
theorem eq_of_evalNat_eq {b : ℕ} (hb : 2 ≤ b) {t₁ t₂ : HereditaryBaseExpr}
    (ht₁ : t₁.IsCanonical b) (ht₂ : t₂.IsCanonical b)
    (heq : t₁.evalNat b = t₂.evalNat b) : t₁ = t₂ :=
  eq_of_evalOrdinal_eq ht₁ ht₂ ((evalOrdinal_eq_iff_evalNat_eq hb ht₁ ht₂).mpr heq)

/-- For a canonical `HereditaryBaseExpr`, Mathlib's `Ordinal.CNF Ordinal.omega0 t.evalOrdinal`
coincides with `t.toCNFList`. -/
theorem cnf_evalOrdinal_eq_toCNFList {b : ℕ} {t : HereditaryBaseExpr}
    (ht : t.IsCanonical b) :
    Ordinal.CNF Ordinal.omega0 t.evalOrdinal = t.toCNFList := by
  induction t with
  | zero =>
      simp
  | term e c r _ ihr =>
      rcases ht with ⟨_, hc0, _, hr, hord⟩
      have hc_ne : (c : Ordinal.{0}) ≠ 0 := by exact_mod_cast hc0.ne'
      simp only [evalOrdinal_term, toCNFList_term]
      rw [Ordinal.CNF.opow_mul_add Ordinal.one_lt_omega0 hc_ne
        (Ordinal.natCast_lt_omega0 c) hord, ihr hr]

end HereditaryBaseExpr

private theorem evalOrdinal_lt_opow_of_evalNat_lt_pow {b : ℕ} (hb : 2 ≤ b)
    {r e : HereditaryBaseExpr} (hr : r.IsCanonical b) (he : e.IsCanonical b)
    (hlt : r.evalNat b < b ^ e.evalNat b) :
    r.evalOrdinal < Ordinal.omega0 ^ e.evalOrdinal := by
  cases r with
  | zero =>
      simpa using Ordinal.opow_pos e.evalOrdinal Ordinal.omega0_pos
  | term e' c' r' =>
      rcases hr with ⟨he', hc'0, _, _, hord'⟩
      have hpow_lt : b ^ e'.evalNat b < b ^ e.evalNat b := by
        have h1 : b ^ e'.evalNat b ≤ c' * b ^ e'.evalNat b + r'.evalNat b := by
          calc b ^ e'.evalNat b = 1 * b ^ e'.evalNat b := (one_mul _).symm
            _ ≤ c' * b ^ e'.evalNat b := Nat.mul_le_mul_right _ hc'0
            _ ≤ c' * b ^ e'.evalNat b + r'.evalNat b := Nat.le_add_right _ _
        exact lt_of_le_of_lt h1 hlt
      have he'_nat : e'.evalNat b < e.evalNat b :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hpow_lt
      have he'_ord : e'.evalOrdinal < e.evalOrdinal :=
        (HereditaryBaseExpr.evalOrdinal_lt_iff_evalNat_lt hb he' he).mpr he'_nat
      exact Ordinal.opow_mul_add_lt_opow (Ordinal.natCast_lt_omega0 c') hord' he'_ord

/-! ### 3. Goodstein's Theorem -/

/-- Constructs the canonical hereditary base-`b` expression for a natural number `n` when `b ≥ 2`
(and returns `.zero` when `b ≤ 1`). -/
def toHereditaryBase (b n : ℕ) : HereditaryBaseExpr :=
  if b ≤ 1 then .zero
  else if n = 0 then .zero
  else
    let k := Nat.log b n
    .term (toHereditaryBase b k) (n / b ^ k) (toHereditaryBase b (n % b ^ k))
termination_by n
decreasing_by
  · have h2b : 2 ≤ b := by omega
    have hn0 : n ≠ 0 := by assumption
    calc Nat.log b n < 2 ^ Nat.log b n := Nat.lt_two_pow_self
      _ ≤ b ^ Nat.log b n := Nat.pow_le_pow_left h2b _
      _ ≤ n := Nat.pow_log_le_self b hn0
  · have hn0 : n ≠ 0 := by assumption
    calc n % b ^ Nat.log b n < b ^ Nat.log b n := Nat.mod_lt _ (pow_pos (by omega) _)
      _ ≤ n := Nat.pow_log_le_self b hn0

/-- `Goodstein.toHereditaryBase b 0 = .zero`. -/
@[simp] theorem toHereditaryBase_zero (b : ℕ) : toHereditaryBase b 0 = .zero := by
  rw [toHereditaryBase]
  split_ifs with h1 h2 <;> simp_all

/-- Recursive unfolding equation for `Goodstein.toHereditaryBase b n` when `2 ≤ b` and
`0 < n`. -/
theorem toHereditaryBase_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    toHereditaryBase b n =
      .term (toHereditaryBase b (Nat.log b n))
        (n / b ^ Nat.log b n)
        (toHereditaryBase b (n % b ^ Nat.log b n)) := by
  rw [toHereditaryBase]
  have hb1 : ¬ b ≤ 1 := by omega
  have hn0 : n ≠ 0 := hn.ne'
  simp [hb1, hn0]

/-- `Goodstein.toHereditaryBase` is a left inverse to `evalNat b` on `ℕ` whenever `2 ≤ b`, and
always produces a canonical tree. -/
theorem evalNat_and_isCanonical_toHereditaryBase {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ,
      (toHereditaryBase b n).evalNat b = n ∧ (toHereditaryBase b n).IsCanonical b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have h1b : 1 < b := by omega
      have hb0 : 0 < b := by omega
      let k := Nat.log b n
      have hk_lt : k < n := by
        calc k < 2 ^ k := Nat.lt_two_pow_self
          _ ≤ b ^ k := Nat.pow_le_pow_left hb _
          _ ≤ n := Nat.pow_log_le_self b hn
      have hr_lt : n % b ^ k < n := by
        calc n % b ^ k < b ^ k := Nat.mod_lt _ (pow_pos hb0 _)
          _ ≤ n := Nat.pow_log_le_self b hn
      obtain ⟨ihe_val, ihe_can⟩ := ih k hk_lt
      obtain ⟨ihr_val, ihr_can⟩ := ih (n % b ^ k) hr_lt
      rw [toHereditaryBase_pos hb hn_pos]
      refine ⟨?_, ?_⟩
      · rw [HereditaryBaseExpr.evalNat_term, ihe_val, ihr_val]
        exact Nat.div_add_mod' n (b ^ k)
      · have hpow_le : b ^ k ≤ n := Nat.pow_log_le_self b hn
        have hn_lt : n < b ^ (k + 1) := Nat.lt_pow_succ_log_self h1b n
        have hc0 : 0 < n / b ^ k := Nat.div_pos hpow_le (pow_pos hb0 _)
        have hcb : n / b ^ k < b := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 _)]
          simpa [pow_succ'] using hn_lt
        have hr_pow : (toHereditaryBase b (n % b ^ k)).evalNat b <
            b ^ (toHereditaryBase b k).evalNat b := by
          rw [ihe_val, ihr_val]
          exact Nat.mod_lt _ (pow_pos hb0 _)
        exact ⟨ihe_can, hc0, hcb, ihr_can,
          evalOrdinal_lt_opow_of_evalNat_lt_pow hb ihr_can ihe_can hr_pow⟩

/-- Evaluating `Goodstein.toHereditaryBase b n` in base `b ≥ 2` recovers `n`. -/
@[simp] theorem evalNat_toHereditaryBase {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (toHereditaryBase b n).evalNat b = n :=
  (evalNat_and_isCanonical_toHereditaryBase hb n).1

/-- `Goodstein.toHereditaryBase b n` is always canonical. -/
theorem isCanonical_toHereditaryBase (b n : ℕ) :
    (toHereditaryBase b n).IsCanonical b := by
  by_cases hb : b ≤ 1
  · have hzero : toHereditaryBase b n = .zero := by
      rw [toHereditaryBase]; simp [hb]
    rw [hzero]; simp
  · exact (evalNat_and_isCanonical_toHereditaryBase (by omega) n).2

/-- Round-trip theorem: `Goodstein.toHereditaryBase b` is a left inverse to `evalNat b` on
canonical hereditary base-`b` expressions for `2 ≤ b`. -/
theorem toHereditaryBase_evalNat {b : ℕ} (hb : 2 ≤ b) {t : HereditaryBaseExpr}
    (ht : t.IsCanonical b) : toHereditaryBase b (t.evalNat b) = t :=
  HereditaryBaseExpr.eq_of_evalNat_eq hb (isCanonical_toHereditaryBase b _) ht
    (evalNat_toHereditaryBase hb _)

/-- For `0 < n < b`, `Goodstein.toHereditaryBase b n` is the single constant term
`.term .zero n .zero`. -/
theorem toHereditaryBase_of_lt {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hnb : n < b) :
    toHereditaryBase b n = .term .zero n .zero := by
  have hlog : Nat.log b n = 0 := Nat.log_of_lt hnb
  rw [toHereditaryBase_pos hb hn, hlog, pow_zero, Nat.div_one, Nat.mod_one,
    toHereditaryBase_zero]

/-- Base-change bump operation replacing base `b` by `b + 1` everywhere in the hereditary base-`b`
representation of `n`. -/
def hereditaryBaseBump (b n : ℕ) : ℕ :=
  (toHereditaryBase b n).evalNat (b + 1)

/-- Definition of `Goodstein.hereditaryBaseBump` in terms of `toHereditaryBase` and `evalNat`. -/
theorem hereditaryBaseBump_def (b n : ℕ) :
    hereditaryBaseBump b n = (toHereditaryBase b n).evalNat (b + 1) := by
  rw [hereditaryBaseBump]

/-- Bumping `0` in any base returns `0`. -/
@[simp] theorem hereditaryBaseBump_zero (b : ℕ) : hereditaryBaseBump b 0 = 0 := by
  simp [hereditaryBaseBump]

/-- Recursive formula for `Goodstein.hereditaryBaseBump b n` when `2 ≤ b` and `0 < n`. -/
theorem hereditaryBaseBump_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    hereditaryBaseBump b n =
      (n / b ^ Nat.log b n) * (b + 1) ^ hereditaryBaseBump b (Nat.log b n) +
        hereditaryBaseBump b (n % b ^ Nat.log b n) := by
  rw [hereditaryBaseBump, toHereditaryBase_pos hb hn]
  rfl

/-- When `n < b` and `2 ≤ b`, bumping base `b ↦ b + 1` leaves `n` unchanged. -/
theorem hereditaryBaseBump_of_lt {b n : ℕ} (hb : 2 ≤ b) (hn : n < b) :
    hereditaryBaseBump b n = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [hereditaryBaseBump, toHereditaryBase_of_lt hb (Nat.pos_of_ne_zero hn0) hn]
    simp

/-- Bumping `b` in base `b ≥ 2` yields `b + 1`. -/
theorem hereditaryBaseBump_self {b : ℕ} (hb : 2 ≤ b) :
    hereditaryBaseBump b b = b + 1 := by
  have hb_pos : 0 < b := by omega
  have hlog : Nat.log b b = 1 := by
    simpa using Nat.log_pow (by omega : 1 < b) 1
  rw [hereditaryBaseBump_pos hb hb_pos, hlog, pow_one, Nat.div_self hb_pos,
    Nat.mod_self, hereditaryBaseBump_of_lt hb (by omega), hereditaryBaseBump_zero]
  ring

/-- For `2 ≤ b` and `0 < n`, `Goodstein.hereditaryBaseBump b n` is strictly positive. -/
theorem hereditaryBaseBump_pos_of_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    0 < hereditaryBaseBump b n := by
  rw [hereditaryBaseBump_pos hb hn]
  have hpow : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn.ne'
  have hc : 0 < n / b ^ Nat.log b n := Nat.div_pos hpow (pow_pos (by omega) _)
  have hp : 0 < (b + 1) ^ hereditaryBaseBump b (Nat.log b n) := pow_pos (by omega) _
  have hm : 0 < (n / b ^ Nat.log b n) * (b + 1) ^ hereditaryBaseBump b (Nat.log b n) :=
    Nat.mul_pos hc hp
  omega

/-- The hereditary base-`b` ordinal assigned to `n` by replacing base `b` with `ω`. -/
noncomputable def hereditaryBaseOrdinal (b n : ℕ) : Ordinal.{0} :=
  (toHereditaryBase b n).evalOrdinal

/-- Definition of `Goodstein.hereditaryBaseOrdinal` in terms of `toHereditaryBase` and
`evalOrdinal`. -/
theorem hereditaryBaseOrdinal_def (b n : ℕ) :
    hereditaryBaseOrdinal b n = (toHereditaryBase b n).evalOrdinal := by
  rw [hereditaryBaseOrdinal]

/-- `Goodstein.hereditaryBaseOrdinal b 0 = 0`. -/
@[simp] theorem hereditaryBaseOrdinal_zero (b : ℕ) : hereditaryBaseOrdinal b 0 = 0 := by
  simp [hereditaryBaseOrdinal]

/-- Recursive formula for `Goodstein.hereditaryBaseOrdinal b n` when `2 ≤ b` and `0 < n`. -/
theorem hereditaryBaseOrdinal_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    hereditaryBaseOrdinal b n =
      Ordinal.omega0 ^ hereditaryBaseOrdinal b (Nat.log b n) *
          ((n / b ^ Nat.log b n : ℕ) : Ordinal.{0}) +
        hereditaryBaseOrdinal b (n % b ^ Nat.log b n) := by
  rw [hereditaryBaseOrdinal, toHereditaryBase_pos hb hn]
  rfl

/-- For `n < b` and `2 ≤ b`, `Goodstein.hereditaryBaseOrdinal b n` is the finite ordinal
`(n : Ordinal.{0})`. -/
theorem hereditaryBaseOrdinal_of_lt {b n : ℕ} (hb : 2 ≤ b) (hn : n < b) :
    hereditaryBaseOrdinal b n = (n : Ordinal.{0}) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [hereditaryBaseOrdinal, toHereditaryBase_of_lt hb (Nat.pos_of_ne_zero hn0) hn]
    simp

/-- Every hereditary base-`b` ordinal lies strictly below `Ordinal.epsilon 0`. -/
theorem hereditaryBaseOrdinal_lt_epsilon0 (b n : ℕ) :
    hereditaryBaseOrdinal b n < Ordinal.epsilon 0 :=
  HereditaryBaseExpr.evalOrdinal_lt_epsilon0 (toHereditaryBase b n)

/-- Every hereditary base-`b` ordinal lies strictly below some finite `ω`-exponential tower
height. -/
theorem hereditaryBaseOrdinal_lt_omega0_tower (b n : ℕ) :
    ∃ k : ℕ, hereditaryBaseOrdinal b n < (fun a : Ordinal.{0} ↦ Ordinal.omega0 ^ a)^[k] 0 :=
  Ordinal.lt_epsilon_zero.mp (hereditaryBaseOrdinal_lt_epsilon0 b n)

/-- **Base-Change Ordinal Invariance**: bumping base `b ↦ b + 1` preserves the associated
Cantor Normal Form ordinal. -/
theorem hereditaryBaseOrdinal_hereditaryBaseBump {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    hereditaryBaseOrdinal (b + 1) (hereditaryBaseBump b n) = hereditaryBaseOrdinal b n := by
  have hcan : (toHereditaryBase b n).IsCanonical (b + 1) :=
    HereditaryBaseExpr.isCanonical_mono (Nat.le_succ b) (isCanonical_toHereditaryBase b n)
  rw [hereditaryBaseOrdinal, hereditaryBaseBump,
    toHereditaryBase_evalNat (by omega : 2 ≤ b + 1) hcan]
  rfl

/-- Strict monotonicity of `Goodstein.hereditaryBaseOrdinal b` on `ℕ` for `2 ≤ b`. -/
theorem hereditaryBaseOrdinal_strictMono {b : ℕ} (hb : 2 ≤ b) :
    StrictMono (hereditaryBaseOrdinal b) := by
  intro m n hmn
  have hm : (toHereditaryBase b m).IsCanonical b := isCanonical_toHereditaryBase b m
  have hn : (toHereditaryBase b n).IsCanonical b := isCanonical_toHereditaryBase b n
  rw [hereditaryBaseOrdinal, hereditaryBaseOrdinal,
    HereditaryBaseExpr.evalOrdinal_lt_iff_evalNat_lt hb hm hn]
  simpa [evalNat_toHereditaryBase hb] using hmn

/-- Monotonicity of `Goodstein.hereditaryBaseOrdinal b` on `ℕ` for `2 ≤ b`. -/
theorem hereditaryBaseOrdinal_mono {b : ℕ} (hb : 2 ≤ b) :
    Monotone (hereditaryBaseOrdinal b) :=
  (hereditaryBaseOrdinal_strictMono hb).monotone

/-- `Goodstein.hereditaryBaseOrdinal b n = 0` if and only if `n = 0` (when `2 ≤ b`). -/
theorem hereditaryBaseOrdinal_eq_zero_iff {b : ℕ} (hb : 2 ≤ b) {n : ℕ} :
    hereditaryBaseOrdinal b n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn0
    have hlt : hereditaryBaseOrdinal b 0 < hereditaryBaseOrdinal b n :=
      hereditaryBaseOrdinal_strictMono hb (Nat.pos_of_ne_zero hn0)
    simp [h] at hlt
  · rintro rfl; simp

/-- `0 < Goodstein.hereditaryBaseOrdinal b n` if and only if `0 < n` (when `2 ≤ b`). -/
theorem hereditaryBaseOrdinal_pos_iff {b : ℕ} (hb : 2 ≤ b) {n : ℕ} :
    0 < hereditaryBaseOrdinal b n ↔ 0 < n := by
  rw [pos_iff_ne_zero, pos_iff_ne_zero, ne_eq, ne_eq, hereditaryBaseOrdinal_eq_zero_iff hb]

/-- Strict monotonicity of `Goodstein.hereditaryBaseBump b` on `ℕ` for `2 ≤ b`. -/
theorem hereditaryBaseBump_strictMono {b : ℕ} (hb : 2 ≤ b) :
    StrictMono (hereditaryBaseBump b) := by
  intro m n hmn
  have hord : hereditaryBaseOrdinal (b + 1) (hereditaryBaseBump b m) <
      hereditaryBaseOrdinal (b + 1) (hereditaryBaseBump b n) := by
    rw [hereditaryBaseOrdinal_hereditaryBaseBump hb m,
      hereditaryBaseOrdinal_hereditaryBaseBump hb n]
    exact hereditaryBaseOrdinal_strictMono hb hmn
  by_contra hle
  exact hord.not_ge (hereditaryBaseOrdinal_mono (by omega) (not_lt.mp hle))

/-- Bumping base `b ↦ b + 1` never decreases `n`. -/
theorem le_hereditaryBaseBump {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    n ≤ hereditaryBaseBump b n :=
  (hereditaryBaseBump_strictMono hb).id_le n

/-- Compatibility with Mathlib's `Ordinal.CNF Ordinal.omega0`. -/
theorem hereditaryBaseOrdinal_cnf_eq {b : ℕ} (n : ℕ) :
    Ordinal.CNF Ordinal.omega0 (hereditaryBaseOrdinal b n) =
      (toHereditaryBase b n).toCNFList :=
  HereditaryBaseExpr.cnf_evalOrdinal_eq_toCNFList (isCanonical_toHereditaryBase b n)

/-- Reconstructing `Goodstein.hereditaryBaseOrdinal b n` by folding its Mathlib
`Ordinal.CNF`. -/
theorem hereditaryBaseOrdinal_cnf_foldr (b n : ℕ) :
    (Ordinal.CNF Ordinal.omega0 (hereditaryBaseOrdinal b n)).foldr
      (fun p r ↦ Ordinal.omega0 ^ p.1 * p.2 + r) 0 = hereditaryBaseOrdinal b n :=
  Ordinal.CNF.foldr Ordinal.omega0 (hereditaryBaseOrdinal b n)

/-- Leading `Ordinal.CNF.coeff` of `Goodstein.hereditaryBaseOrdinal b n` for `0 < n` and
`2 ≤ b`. -/
theorem hereditaryBaseOrdinal_cnf_coeff_leading {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    Ordinal.CNF.coeff Ordinal.omega0 (hereditaryBaseOrdinal b n)
      (hereditaryBaseOrdinal b (Nat.log b n)) =
      ((n / b ^ Nat.log b n : ℕ) : Ordinal.{0}) := by
  apply Ordinal.CNF.coeff_of_mem_CNF
  rw [hereditaryBaseOrdinal_cnf_eq n, toHereditaryBase_pos hb hn,
    HereditaryBaseExpr.toCNFList_term]
  exact List.mem_cons_self

/-- **Hereditary Base-Change Strict Ordinal Descent**: subtracting `1` after bumping base
`b ↦ b + 1` strictly lowers the hereditary base ordinal whenever `2 ≤ b` and `0 < n`. -/
theorem strictOrdinalDescent {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    hereditaryBaseOrdinal (b + 1) (hereditaryBaseBump b n - 1) <
      hereditaryBaseOrdinal b n := by
  have hpos : 0 < hereditaryBaseBump b n := hereditaryBaseBump_pos_of_pos hb hn
  have hlt : hereditaryBaseBump b n - 1 < hereditaryBaseBump b n := Nat.sub_lt hpos Nat.one_pos
  calc hereditaryBaseOrdinal (b + 1) (hereditaryBaseBump b n - 1)
      < hereditaryBaseOrdinal (b + 1) (hereditaryBaseBump b n) :=
        hereditaryBaseOrdinal_strictMono (by omega) hlt
    _ = hereditaryBaseOrdinal b n :=
        hereditaryBaseOrdinal_hereditaryBaseBump hb n

/-- One Goodstein step at base `b`: if `n = 0`, return `0`; otherwise bump hereditary base `b`
to `b + 1` and subtract `1`. -/
@[expose] def step (b n : ℕ) : ℕ :=
  if n = 0 then 0 else hereditaryBaseBump b n - 1

/-- Unfolding lemma for `Goodstein.step`. -/
theorem step_def (b n : ℕ) :
    step b n = if n = 0 then 0 else hereditaryBaseBump b n - 1 :=
  rfl

/-- `Goodstein.step b 0 = 0`. -/
@[simp] theorem step_zero (b : ℕ) : step b 0 = 0 :=
  rfl

/-- For `0 < n`, `Goodstein.step b n = hereditaryBaseBump b n - 1`. -/
theorem step_of_pos {b n : ℕ} (hn : 0 < n) :
    step b n = hereditaryBaseBump b n - 1 := by
  simp [step, hn.ne']

/-- Strict ordinal descent for `Goodstein.step` whenever `2 ≤ b` and `0 < n`. -/
theorem step_strictOrdinalDescent {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    hereditaryBaseOrdinal (b + 1) (step b n) < hereditaryBaseOrdinal b n := by
  rw [step_of_pos hn]
  exact strictOrdinalDescent hb hn

/-- The Goodstein sequence starting at `m : ℕ`: `Goodstein.sequence m 0 = m` and
`Goodstein.sequence m (k + 1) = Goodstein.step (k + 2) (Goodstein.sequence m k)`. -/
def sequence (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => step (k + 2) (sequence m k)

/-- Initial value of `Goodstein.sequence`. -/
@[simp] theorem sequence_zero (m : ℕ) : sequence m 0 = m := by
  rw [sequence]

/-- Step recurrence of `Goodstein.sequence`. -/
@[simp] theorem sequence_succ (m k : ℕ) :
    sequence m (k + 1) = step (k + 2) (sequence m k) := by
  rw [sequence]

/-- Once a Goodstein sequence reaches `0`, it remains `0` for all subsequent indices. -/
theorem sequence_eq_zero_of_eq_zero {m k : ℕ} (hk : sequence m k = 0) :
    ∀ j, k ≤ j → sequence m j = 0 := by
  intro j hkj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero => simpa using hk
  | succ d ih =>
      rw [← Nat.add_assoc, sequence_succ, ih (Nat.le_add_right k d), step_zero]

/-- At every nonzero step `k`, the hereditary base-`(k + 2)` ordinal of
`Goodstein.sequence m k` strictly decreases. -/
theorem sequence_ordinal_descent {m k : ℕ} (hk : sequence m k ≠ 0) :
    hereditaryBaseOrdinal (k + 3) (sequence m (k + 1)) <
      hereditaryBaseOrdinal (k + 2) (sequence m k) := by
  rw [sequence_succ]
  exact step_strictOrdinalDescent (by omega) (Nat.pos_of_ne_zero hk)

private theorem no_infinite_decreasing_ordinal_seq
    (f : ℕ → Ordinal.{0}) (hdec : ∀ k : ℕ, f (k + 1) < f k) : False := by
  have h : ∀ o : Ordinal.{0}, ∀ g : ℕ → Ordinal.{0},
      g 0 = o → (∀ k : ℕ, g (k + 1) < g k) → False := by
    intro o
    refine wellFounded_lt.induction
      (C := fun o ↦ ∀ g : ℕ → Ordinal.{0}, g 0 = o → (∀ k : ℕ, g (k + 1) < g k) → False)
      o (fun o ih g hg0 hgdec ↦ ?_)
    exact ih (g 1) (by simpa [hg0] using hgdec 0) (fun k ↦ g (k + 1)) rfl
      (fun k ↦ hgdec (k + 1))
  exact h (f 0) f rfl hdec

/-- **Goodstein's Theorem** (Kirby--Paris / Gentzen $\varepsilon_0$ descent): for every starting
number `m : ℕ`, the Goodstein sequence `Goodstein.sequence m` eventually reaches `0`. -/
theorem terminates_at_zero (m : ℕ) :
    ∃ k : ℕ, sequence m k = 0 := by
  by_contra hne
  push Not at hne
  let f : ℕ → Ordinal.{0} := fun k ↦ hereditaryBaseOrdinal (k + 2) (sequence m k)
  exact no_infinite_decreasing_ordinal_seq f (fun k ↦ sequence_ordinal_descent (hne k))

/-- Concrete non-vacuity witness: `Goodstein.sequence 0` terminates at index `0`. -/
theorem sequence_witness_0 : sequence 0 0 = 0 := by
  simp [sequence_zero]

/-- Concrete non-vacuity witness: `Goodstein.sequence 1` terminates at index `1`. -/
theorem sequence_witness_1 : sequence 1 1 = 0 := by
  simp [sequence_succ, step_of_pos, hereditaryBaseBump_of_lt]

/-- Concrete non-vacuity witness: `Goodstein.sequence 2` terminates at index `3`
(`2 ↦ 2 ↦ 1 ↦ 0`). -/
theorem sequence_witness_2 :
    sequence 2 1 = 2 ∧
      sequence 2 2 = 1 ∧
      sequence 2 3 = 0 := by
  have h1 : sequence 2 1 = 2 := by
    rw [sequence_succ, sequence_zero, step_of_pos (by omega), hereditaryBaseBump_self (by omega)]
  have h2 : sequence 2 2 = 1 := by
    rw [sequence_succ, h1, step_of_pos (by omega), hereditaryBaseBump_of_lt (by omega) (by omega)]
  have h3 : sequence 2 3 = 0 := by
    rw [sequence_succ, h2, step_of_pos (by omega), hereditaryBaseBump_of_lt (by omega) (by omega)]
  exact ⟨h1, h2, h3⟩

/-- Concrete non-vacuity witness: `Goodstein.sequence 3` terminates at index `5`
(`3 ↦ 3 ↦ 3 ↦ 2 ↦ 1 ↦ 0`). -/
theorem sequence_witness_3 :
    sequence 3 1 = 3 ∧
      sequence 3 2 = 3 ∧
      sequence 3 3 = 2 ∧
      sequence 3 4 = 1 ∧
      sequence 3 5 = 0 := by
  have hbump23 : hereditaryBaseBump 2 3 = 4 := by
    have hlog23 : Nat.log 2 3 = 1 := by decide
    rw [hereditaryBaseBump_pos (by omega) (by omega), hlog23]
    simp [hereditaryBaseBump_of_lt]
  have h1 : sequence 3 1 = 3 := by
    rw [sequence_succ, sequence_zero, step_of_pos (by omega), hbump23]
  have h2 : sequence 3 2 = 3 := by
    rw [sequence_succ, h1, step_of_pos (by omega), hereditaryBaseBump_self (by omega)]
  have h3 : sequence 3 3 = 2 := by
    rw [sequence_succ, h2, step_of_pos (by omega), hereditaryBaseBump_of_lt (by omega) (by omega)]
  have h4 : sequence 3 4 = 1 := by
    rw [sequence_succ, h3, step_of_pos (by omega), hereditaryBaseBump_of_lt (by omega) (by omega)]
  have h5 : sequence 3 5 = 0 := by
    rw [sequence_succ, h4, step_of_pos (by omega), hereditaryBaseBump_of_lt (by omega) (by omega)]
  exact ⟨h1, h2, h3, h4, h5⟩

end Goodstein
