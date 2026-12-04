/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.ContinuousAssociateArith

import Mathlib.Tactic.FinCases

/-!
# Combinatory Completeness and Search Helpers for $\mathsf{ECF}(\mathcal{S})$

This module proves combinatory completeness (`PaperLib.TypeStructure.ecf_hasCombinators`) for
Kohlenbach's continuous associate model `PaperLib.TypeStructure.ecf hRCA` over any `ExpArith` model
$(M_0, \mathcal{S})$ of $\mathsf{RCA}_0$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.TypeStructure.pairBound`, `PaperLib.TypeStructure.pairBoundTerm`: polynomial upper
  bound for Cantor pairing and its $\mathcal{L}_2^{\mathrm{exp}}$-term constructor.
- `PaperLib.TypeStructure.withUnpair`: $\Sigma^0_0$ bounded unpairing formula combinator.
- `PaperLib.TypeStructure.minBelowSearch`, `PaperLib.TypeStructure.minBelowSearchFormula`:
  $\Sigma^0_0$-definable bounded minimal search.
- `PaperLib.TypeStructure.RelPrefCode`, `PaperLib.TypeStructure.isRelPrefCodeFormula`:
  bounded-witness relational minimal-bitwidth prefix-code predicate and formula.
- `PaperLib.TypeStructure.combKAssoc`, `PaperLib.TypeStructure.combSAssoc`: explicit uniform
  continuous associators realizing the $\mathsf{K}$ and $\mathsf{S}$ combinators at all simple
  types.

## Main results

- `PaperLib.TypeStructure.mPair_le_pairBound`, `PaperLib.TypeStructure.prefCode_le_pairBound`:
  explicit polynomial bounds for pairing and prefix codes.
- `PaperLib.TypeStructure.holds_withUnpair_iff`,
  `PaperLib.TypeStructure.isCodedFun_minBelowSearch_mUnpair1`,
  `PaperLib.TypeStructure.relPrefCode_iff_isPrefCode`,
  `PaperLib.TypeStructure.assocRel_of_pc_ext`: $\Sigma^0_0$ unpairing, coded bounded search,
  relational prefix equivalence, and extensional arrow-to-base verification.
- `PaperLib.TypeStructure.isCodedFun_combKAssoc`, `PaperLib.TypeStructure.assocRel_combKAssoc`,
  `PaperLib.TypeStructure.isCodedFun_combSAssoc`, `PaperLib.TypeStructure.assocRel_combSAssoc`,
  `PaperLib.TypeStructure.ecf_hasCombinators`: codedness, self-relatedness, and combinatory
  completeness (`HasCombinators`) of `ecf hRCA`.

## References

* U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer, 2008, Ch. 3 & Ch. 10,
  doi:10.1007/978-3-540-77533-1, ISBN 978-3-540-77532-4.
* D. Normann, *Recursion on the Countable Functionals*, Lecture Notes in Mathematics 811,
  Springer-Verlag, 1980, doi:10.1007/bfb0098600.

## Tags

reverse mathematics, continuous associates, combinatory completeness, higher-order arithmetic
-/

public section

open TypeStructure
open ExpArith

namespace PaperLib.TypeStructure

open scoped SimpleType
open PaperLib.ExpArith hiding mem_funGraph_mPair_iff
open L2Formula (bdExLe bdExLt bdAllLe bdAllLt holds_bdExLe holds_bdExLt holds_bdAllLe
  holds_bdAllLt holds_and holds_or holds_not holds_imp holds_eq holds_lt holds_le holds_renameVars)
open L2Term (eval_add eval_mul eval_one eval_zero eval_exp2 eval_lift)

private theorem snoc_mk_lt {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {i : ℕ} {h : i < m + 1}
    (hi : i < m) : Fin.snoc (α := fun _ ↦ α) v x ⟨i, h⟩ = v ⟨i, hi⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ α) x v ⟨i, hi⟩

private theorem snoc_mk_last {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {h : m < m + 1} :
    Fin.snoc (α := fun _ ↦ α) v x ⟨m, h⟩ = x :=
  Fin.snoc_last (α := fun _ ↦ α) x v


section FormulaAndSearchHelpers

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

private def fv {n : ℕ} (i : ℕ) (h : i < n := by omega) : L2Term n := .var ⟨i, h⟩

private theorem eval_fv {n : ℕ} (i : ℕ) (h : i < n) (v : Fin n → M₀) :
    (fv i h).eval v = v ⟨i, h⟩ := rfl

private theorem eval_vec1 {n : ℕ} (t : L2Term n) (v : Fin n → M₀) :
    (fun i : Fin 1 ↦ (![t] i).eval v) = ![t.eval v] := by
  ext i; fin_cases i; rfl

private theorem eval_vec2 {n : ℕ} (t₁ t₂ : L2Term n) (v : Fin n → M₀) :
    (fun i : Fin 2 ↦ (![t₁, t₂] i).eval v) = ![t₁.eval v, t₂.eval v] := by
  ext i; fin_cases i <;> rfl

private def map₂ {n : ℕ} (a b : ℕ) (ha : a < n := by omega) (hb : b < n := by omega) :
    Fin 2 → Fin n := ![⟨a, ha⟩, ⟨b, hb⟩]

private def map₃ {n : ℕ} (a b c : ℕ) (ha : a < n := by omega) (hb : b < n := by omega)
    (hc : c < n := by omega) : Fin 3 → Fin n := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]

private def map₄ {n : ℕ} (a b c d : ℕ) (ha : a < n := by omega) (hb : b < n := by omega)
    (hc : c < n := by omega) (hd : d < n := by omega) : Fin 4 → Fin n :=
  ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]

private def map₅ {n : ℕ} (a b c d e : ℕ) (ha : a < n := by omega) (hb : b < n := by omega)
    (hc : c < n := by omega) (hd : d < n := by omega) (he : e < n := by omega) : Fin 5 → Fin n :=
  ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩]

private def map₆ {n : ℕ} (a b c d e f : ℕ) (ha : a < n := by omega) (hb : b < n := by omega)
    (hc : c < n := by omega) (hd : d < n := by omega) (he : e < n := by omega)
    (hf : f < n := by omega) : Fin 6 → Fin n :=
  ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩]

private theorem comp_map₂ {α : Type*} {n : ℕ} (v : Fin n → α) (a b : ℕ) (ha : a < n) (hb : b < n) :
    v ∘ map₂ a b ha hb = ![v ⟨a, ha⟩, v ⟨b, hb⟩] := by ext i; fin_cases i <;> rfl

private theorem comp_map₃ {α : Type*} {n : ℕ} (v : Fin n → α) (a b c : ℕ) (ha : a < n) (hb : b < n)
    (hc : c < n) : v ∘ map₃ a b c ha hb hc = ![v ⟨a, ha⟩, v ⟨b, hb⟩, v ⟨c, hc⟩] := by
  ext i; fin_cases i <;> rfl

private theorem comp_map₄ {α : Type*} {n : ℕ} (v : Fin n → α) (a b c d : ℕ) (ha : a < n)
    (hb : b < n) (hc : c < n) (hd : d < n) : v ∘ map₄ a b c d ha hb hc hd =
      ![v ⟨a, ha⟩, v ⟨b, hb⟩, v ⟨c, hc⟩, v ⟨d, hd⟩] := by ext i; fin_cases i <;> rfl

private theorem comp_map₅ {α : Type*} {n : ℕ} (v : Fin n → α) (a b c d e : ℕ) (ha : a < n)
    (hb : b < n) (hc : c < n) (hd : d < n) (he : e < n) : v ∘ map₅ a b c d e ha hb hc hd he =
      ![v ⟨a, ha⟩, v ⟨b, hb⟩, v ⟨c, hc⟩, v ⟨d, hd⟩, v ⟨e, he⟩] := by ext i; fin_cases i <;> rfl

private theorem comp_map₆ {α : Type*} {n : ℕ} (v : Fin n → α) (a b c d e f : ℕ) (ha : a < n)
    (hb : b < n) (hc : c < n) (hd : d < n) (he : e < n) (hf : f < n) :
    v ∘ map₆ a b c d e f ha hb hc hd he hf = ![v ⟨a, ha⟩, v ⟨b, hb⟩, v ⟨c, hc⟩, v ⟨d, hd⟩,
      v ⟨e, he⟩, v ⟨f, hf⟩] := by ext i; fin_cases i <;> rfl

private theorem vec1_eq_snoc {α : Type*} (a : α) :
    ![a] = Fin.snoc Fin.elim0 a := by ext i; fin_cases i; rfl

private theorem vec2_eq_snoc {α : Type*} (a b : α) :
    ![a, b] = Fin.snoc (Fin.snoc Fin.elim0 a) b := by ext i; fin_cases i <;> rfl

private theorem vec3_eq_snoc {α : Type*} (a b c : α) :
    ![a, b, c] = Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c := by ext i; fin_cases i <;> rfl

private theorem vec4_eq_snoc {α : Type*} (a b c d : α) : ![a, b, c, d] =
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d := by ext i; fin_cases i <;> rfl

private theorem vec5_eq_snoc {α : Type*} (a b c d e : α) : ![a, b, c, d, e] = Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e := by
  ext i; fin_cases i <;> rfl

private theorem vec6_eq_snoc {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] = Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e) f := by
  ext i; fin_cases i <;> rfl

omit [ExpArith M₀] in
private theorem streamRep_base_eq (x₀ : ObjRep M₀ .base) (x : M₀) (hx : (x₀ : M₀) = x) :
    streamRep (σ := .base) x₀ = fun _ ↦ x := funext fun _ ↦ hx

/-- Mapping a zero-set-parameter `L2Formula` to one set parameter preserves `Holds`. -/
theorem holds_mapParams0 {m : ℕ} (φ : L2Formula m 0) (v : Fin m → M₀)
    (S : Fin 1 → Set M₀) : (φ.mapParams Fin.elim0).Holds v S ↔ φ.Holds v Fin.elim0 := by
  rw [L2Formula.holds_mapParams]
  exact φ.holds_congr (fun _ ↦ rfl) (fun j ↦ Fin.elim0 j)

/-- Every successor `x + 1` in an `ExpArith` model is strictly positive. -/
theorem zero_lt_add_one (x : M₀) : 0 < x + 1 :=
  lt_of_le_of_lt zero_le (ExpArith.lt_add_one x)

/-- Polynomial upper bound `(x + y) * (x + y + 1) + y` on the Cantor pairing `mPair x y`. -/
@[expose] def pairBound (x y : M₀) : M₀ := (x + y) * (x + y + 1) + y

/-- Unfolding lemma for `pairBound`. -/
theorem pairBound_def (x y : M₀) : pairBound x y = (x + y) * (x + y + 1) + y := rfl

/-- $\mathcal{L}_2$ term computing `pairBound (tx.eval v) (ty.eval v)`. -/
@[expose] def pairBoundTerm {m : ℕ} (tx ty : L2Term m) : L2Term m :=
  .add (.mul (.add tx ty) (.add (.add tx ty) .one)) ty

/-- Unfolding lemma for `pairBoundTerm`. -/
theorem pairBoundTerm_def {m : ℕ} (tx ty : L2Term m) :
    pairBoundTerm tx ty = .add (.mul (.add tx ty) (.add (.add tx ty) .one)) ty := rfl

/-- Evaluation of `pairBoundTerm tx ty` equals `pairBound` of the term evaluations. -/
@[simp] theorem eval_pairBoundTerm {m : ℕ} (tx ty : L2Term m) (v : Fin m → M₀) :
    (pairBoundTerm tx ty).eval v = pairBound (tx.eval v) (ty.eval v) := rfl

/-- In any model of $\mathsf{I}\Sigma^0_0$, `mPair x y ≤ pairBound x y`. -/
theorem mPair_le_pairBound (hI0 : ModelsISigma 0 M₀ 𝒮) (x y : M₀) :
    mPair x y ≤ pairBound x y := by
  rw [mPair_def, pairBound]; exact add_le_add (divM_le hI0 ExpArith.two_pos) le_rfl

/-- Monotonicity of `pairBound` in both arguments. -/
theorem pairBound_mono {x₁ x₂ y₁ y₂ : M₀} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    pairBound x₁ y₁ ≤ pairBound x₂ y₂ :=
  add_le_add (mul_le_mul' (add_le_add hx hy) (add_le_add (add_le_add hx hy) le_rfl)) hy

/-- The first projection `mUnpair1 p` is bounded above by `p`. -/
theorem mUnpair1_le_self (hI0 : ModelsISigma 0 M₀ 𝒮) (p : M₀) : mUnpair1 p ≤ p :=
  (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 p)

/-- The second projection `mUnpair2 p` is bounded above by `p`. -/
theorem mUnpair2_le_self (hI0 : ModelsISigma 0 M₀ 𝒮) (p : M₀) : mUnpair2 p ≤ p :=
  (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 p)

/-- Any entry `prefAt u i` of a coded prefix sequence is bounded above by `u`. -/
theorem prefAt_le_self (hI0 : ModelsISigma 0 M₀ 𝒮) (u i : M₀) : prefAt u i ≤ u :=
  le_trans (seqAt_le (hI0 := hI0) _ _ _) (mUnpair2_le_self hI0 u)

/-- Recovering the prefix length `L` from `packCall L us` via `mUnpair1`. -/
theorem mUnpair1_packCall (hI0 : ModelsISigma 0 M₀ 𝒮) {r : ℕ} (L : M₀) (us : Fin r → M₀) :
    mUnpair1 (packCall L us) = L := by
  rw [packCall_def, mUnpair1_mPair hI0]

/-- Unpairing a unary call packet `packCall L ![u]` recovers `L` and `u`. -/
theorem packCall1_unpair (hI0 : ModelsISigma 0 M₀ 𝒮) (L u : M₀) :
    mUnpair1 (packCall L ![u]) = L ∧ mUnpair1 (mUnpair2 (packCall L ![u])) = u := by
  rw [packCall_def, show (![u] : Fin 1 → M₀) = Fin.cons u Fin.elim0 from by ext i; fin_cases i; rfl,
    tupleCode_cons, mUnpair1_mPair hI0, mUnpair2_mPair hI0, mUnpair1_mPair hI0]; exact ⟨rfl, rfl⟩

/-- Iterated `pairBound` upper bound for a unary call packet `packCall L ![u]`. -/
theorem packCall1_le_pairBound (hI0 : ModelsISigma 0 M₀ 𝒮) (L u : M₀) :
    packCall L ![u] ≤ pairBound L (pairBound u 0) := by
  rw [packCall_def, show (![u] : Fin 1 → M₀) = Fin.cons u Fin.elim0 from by ext i; fin_cases i; rfl,
    tupleCode_cons, tupleCode_zero]
  exact le_trans (mPair_le_pairBound hI0 _ _) (pairBound_mono le_rfl (mPair_le_pairBound hI0 _ _))

/-- Iterated `pairBound` upper bound for a binary call packet `packCall L ![u₁, u₂]`. -/
theorem packCall2_le_pairBound (hI0 : ModelsISigma 0 M₀ 𝒮) (L u₁ u₂ : M₀) :
    packCall L ![u₁, u₂] ≤ pairBound L (pairBound u₁ (pairBound u₂ 0)) := by
  rw [packCall_def, show (![u₁, u₂] : Fin 2 → M₀) = Fin.cons u₁ (Fin.cons u₂ Fin.elim0) from by
    ext i; fin_cases i <;> rfl, tupleCode_cons, tupleCode_cons, tupleCode_zero]
  exact le_trans (mPair_le_pairBound hI0 _ _) (pairBound_mono le_rfl
    (le_trans (mPair_le_pairBound hI0 _ _) (pairBound_mono le_rfl (mPair_le_pairBound hI0 _ _))))

/-- Explicit bounds on the components and pair code of `prefCode a L` given an entry bound
`∀ i < L, a i < exp2 K_B`. -/
theorem prefCode_le_pairBound (hRCA : ModelsRCA0 M₀ 𝒮) {a : M₀ → M₀}
    (ha : IsCodedFun M₀ 𝒮 a) {L K_B : M₀} (hK : ∀ i < L, a i < exp2 K_B) :
    mUnpair1 (prefCode a L) ≤ K_B ∧ mUnpair2 (prefCode a L) < exp2 (K_B * L) ∧
      prefCode a L ≤ pairBound K_B (exp2 (K_B * L)) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; have hspec := prefCode_spec hRCA ha L
  have hm1 : mUnpair1 (prefCode a L) ≤ K_B := not_lt.mp fun hlt ↦ hspec.2.2 K_B hlt hK
  have hm2 := lt_of_lt_of_le hspec.1 (exp2_mono (mul_le_mul_of_nonneg_right hm1 zero_le))
  refine ⟨hm1, hm2, ?_⟩; rw [← mPair_mUnpair hI0 (prefCode a L)]
  exact le_trans (mPair_le_pairBound hI0 _ _) (pairBound_mono hm1 (le_of_lt hm2))

/-- Bounded $\Sigma^0_0$ unpairing combinator binding `mUnpair1 (tp.eval v)` and
`mUnpair2 (tp.eval v)` as the last two first-order variables in `φ`. -/
@[expose] def withUnpair {m k : ℕ} (tp : L2Term m) (φ : L2Formula (m + 2) k) : L2Formula m k :=
  bdExLe tp (bdExLe tp.lift
    (.and (mPairEqFormula (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩) tp.lift.lift) φ))

/-- `withUnpair tp φ` is $\Sigma^0_0$ whenever `φ` is $\Sigma^0_0$. -/
theorem isSigma0_withUnpair {m k : ℕ} (tp : L2Term m) {φ : L2Formula (m + 2) k}
    (h : φ.IsSigma0) : (withUnpair tp φ).IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _) h))

/-- Semantic equivalence for `withUnpair tp φ` in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem holds_withUnpair_iff (hI0 : ModelsISigma 0 M₀ 𝒮) {m k : ℕ} (tp : L2Term m)
    (φ : L2Formula (m + 2) k) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (withUnpair tp φ).Holds v S ↔
      φ.Holds (Fin.snoc (Fin.snoc v (mUnpair1 (tp.eval v))) (mUnpair2 (tp.eval v))) S := by
  simp only [withUnpair, holds_bdExLe, holds_and, holds_mPairEqFormula_iff hI0, eval_lift,
    L2Term.eval_var]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine ⟨fun ⟨x, _, y, _, hmp, hφ⟩ ↦ ?_, fun hφ ↦ ⟨mUnpair1 (tp.eval v),
    mUnpair1_le_self hI0 _, mUnpair2 (tp.eval v), mUnpair2_le_self hI0 _, mPair_mUnpair hI0 _, hφ⟩⟩
  rw [show mUnpair1 (tp.eval v) = x by rw [← hmp, mUnpair1_mPair hI0],
    show mUnpair2 (tp.eval v) = y by rw [← hmp, mUnpair2_mPair hI0]]; exact hφ

/-- Value of `val q` at the least witness `q < B` satisfying `Cond q`, or `0` if none exists. -/
@[expose] noncomputable def minBelowSearch (Cond : M₀ → Prop) (B : M₀) (val : M₀ → M₀) : M₀ := by
  classical exact if h : ∃ q < B, Cond q ∧ ∀ q' < q, ¬ Cond q' then val (Classical.choose h) else 0

/-- Unfolding lemma for `minBelowSearch`. -/
theorem minBelowSearch_def (Cond : M₀ → Prop) (B : M₀) (val : M₀ → M₀) :
    minBelowSearch Cond B val = (by
      classical
      exact if h : ∃ q < B, Cond q ∧ ∀ q' < q, ¬ Cond q' then val (Classical.choose h) else 0) :=
  rfl

/-- If `q < B` is the least element satisfying `Cond`, then `minBelowSearch Cond B val = val q`. -/
theorem minBelowSearch_eq_val {Cond : M₀ → Prop} {B : M₀} {val : M₀ → M₀} {q : M₀}
    (hqB : q < B) (hq : Cond q) (hmin : ∀ q' < q, ¬ Cond q') :
    minBelowSearch Cond B val = val q := by
  classical have hex : ∃ q₀ < B, Cond q₀ ∧ ∀ q' < q₀, ¬ Cond q' := ⟨q, hqB, hq, hmin⟩
  rw [minBelowSearch, dite_eq_left hex]; obtain ⟨_, hq₀, hmin₀⟩ := Classical.choose_spec hex
  rcases lt_trichotomy (Classical.choose hex) q with h | heq | h
  · exact absurd hq₀ (hmin _ h)
  · rw [heq]
  · exact absurd hq (hmin₀ _ h)

/-- If no `q < B` satisfies `Cond q`, then `minBelowSearch Cond B val = 0`. -/
theorem minBelowSearch_eq_zero_of_not_exists {Cond : M₀ → Prop} {B : M₀}
    {val : M₀ → M₀} (hno : ¬ ∃ q < B, Cond q) : minBelowSearch Cond B val = 0 := by
  classical rw [minBelowSearch, dite_eq_right (fun ⟨q, hqB, hq, _⟩ ↦ hno ⟨q, hqB, hq⟩)]

/-- Positivity of `minBelowSearch Cond B val` yields the least witness `q < B`. -/
theorem minBelowSearch_pos_spec {Cond : M₀ → Prop} {B : M₀} {val : M₀ → M₀}
    (hpos : 0 < minBelowSearch Cond B val) :
    ∃ q < B, Cond q ∧ (∀ q' < q, ¬ Cond q') ∧ minBelowSearch Cond B val = val q := by
  classical by_cases hex : ∃ q < B, Cond q ∧ ∀ q' < q, ¬ Cond q'
  · obtain ⟨hqB, hq, hmin⟩ := Classical.choose_spec hex
    exact ⟨Classical.choose hex, hqB, hq, hmin, minBelowSearch_eq_val hqB hq hmin⟩
  · rw [minBelowSearch, dite_eq_right hex] at hpos; exact absurd hpos (lt_irrefl 0)

/-- Any bounded witness for a $\Sigma^0_0$-definable predicate `Cond` in $\mathsf{I}\Sigma^0_0$
produces a least bounded witness. -/
theorem minBelowSearch_exists_least (hI0 : ModelsISigma 0 M₀ 𝒮) {m k : ℕ}
    (condF : L2Formula (m + 1) k) (hcond : condF.IsSigma0) (v : Fin m → M₀) (S : Fin k → Set M₀)
    (hS : ∀ j, S j ∈ 𝒮) {Cond : M₀ → Prop} (hiff : ∀ q, condF.Holds (Fin.snoc v q) S ↔ Cond q)
    {B : M₀} (hex : ∃ q < B, Cond q) : ∃ q < B, Cond q ∧ ∀ q' < q, ¬ Cond q' := by
  obtain ⟨q₀, hq₀B, hq₀⟩ := hex
  obtain ⟨q, hq, hmin⟩ := exists_least_sigma0 hI0 condF hcond v S hS ⟨q₀, (hiff q₀).mpr hq₀⟩
  exact ⟨q, lt_of_le_of_lt (not_lt.mp fun hlt ↦ hmin q₀ hlt ((hiff q₀).mpr hq₀)) hq₀B,
    (hiff q).mp hq, fun q' hq' ↦ (hiff q').not.mp (hmin q' hq')⟩

/-- Existence of a witness below `B` for a $\Sigma^0_0$ predicate with positive `val` implies
positivity of `minBelowSearch Cond B val`. -/
theorem minBelowSearch_pos_of_exists (hI0 : ModelsISigma 0 M₀ 𝒮) {m k : ℕ}
    (condF : L2Formula (m + 1) k) (hcond : condF.IsSigma0) (v : Fin m → M₀) (S : Fin k → Set M₀)
    (hS : ∀ j, S j ∈ 𝒮) {Cond : M₀ → Prop} (hiff : ∀ q, condF.Holds (Fin.snoc v q) S ↔ Cond q)
    {B : M₀} {val : M₀ → M₀} (hex : ∃ q < B, Cond q) (hpos : ∀ q, Cond q → 0 < val q) :
    0 < minBelowSearch Cond B val := by
  obtain ⟨q, hqB, hq, hmin⟩ := minBelowSearch_exists_least hI0 condF hcond v S hS hiff hex
  rw [minBelowSearch_eq_val hqB hq hmin]; exact hpos q hq

/-- $\Sigma^0_0$ graph formula for `y = minBelowSearch Cond (tb.eval v) val` from $\Sigma^0_0$
representations of `Cond` and `val`. -/
@[expose] def minBelowSearchFormula {m k : ℕ} (tb : L2Term m) (condF : L2Formula (m + 1) k)
    (valF : L2Formula (m + 2) k) : L2Formula (m + 1) k :=
  let m1 : Fin (m + 1) → Fin (m + 2) := Fin.lastCases (Fin.last (m + 1)) (·.castSucc.castSucc)
  let m2 : Fin (m + 1) → Fin (m + 3) :=
    Fin.lastCases (Fin.last (m + 2)) (·.castSucc.castSucc.castSucc)
  let mv : Fin (m + 2) → Fin (m + 2) :=
    Fin.lastCases (Fin.last m).castSucc (Fin.lastCases (Fin.last (m + 1)) (·.castSucc.castSucc))
  .or (bdExLt tb.lift (.and (condF.renameVars m1)
    (.and (bdAllLt (.var ⟨m + 1, by omega⟩) (condF.renameVars m2).not) (valF.renameVars mv))))
    (.and (bdExLt tb.lift (condF.renameVars m1)).not (.eq (.var ⟨m, by omega⟩) .zero))

/-- `minBelowSearchFormula tb condF valF` is $\Sigma^0_0$ whenever `condF` and `valF` are. -/
theorem isSigma0_minBelowSearchFormula {m k : ℕ} (tb : L2Term m)
    {condF : L2Formula (m + 1) k} (hcond : condF.IsSigma0) {valF : L2Formula (m + 2) k}
    (hval : valF.IsSigma0) : (minBelowSearchFormula tb condF valF).IsSigma0 :=
  .or (.bdExLt _ (.and (hcond.renameVars _) (.and (.bdAllLt _ (hcond.renameVars _).not)
    (hval.renameVars _)))) (.and (.not (.bdExLt _ (hcond.renameVars _))) (.eq _ _))

/-- Graph characterization of `minBelowSearchFormula` in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem holds_minBelowSearchFormula_iff (hI0 : ModelsISigma 0 M₀ 𝒮) {m k : ℕ}
    (tb : L2Term m) (condF : L2Formula (m + 1) k) (hcond : condF.IsSigma0)
    (valF : L2Formula (m + 2) k) (v : Fin m → M₀) (S : Fin k → Set M₀) (hS : ∀ j, S j ∈ 𝒮)
    {Cond : M₀ → Prop} (hcond_iff : ∀ q, condF.Holds (Fin.snoc v q) S ↔ Cond q)
    {val : M₀ → M₀} (hval_iff : ∀ q y, valF.Holds (Fin.snoc (Fin.snoc v q) y) S ↔ val q = y)
    (y : M₀) : (minBelowSearchFormula tb condF valF).Holds (Fin.snoc v y) S ↔
      minBelowSearch Cond (tb.eval v) val = y := by
  have hv1 (q : M₀) : (Fin.snoc (Fin.snoc v y) q ∘ Fin.lastCases (Fin.last (m + 1))
      (fun j : Fin m ↦ j.castSucc.castSucc)) = Fin.snoc v q := by
    ext i; cases i using Fin.lastCases <;> simp
  have hv2 (q q' : M₀) : (Fin.snoc (Fin.snoc (Fin.snoc v y) q) q' ∘ Fin.lastCases (Fin.last (m + 2))
      (fun j : Fin m ↦ j.castSucc.castSucc.castSucc)) = Fin.snoc v q' := by
    ext i; cases i using Fin.lastCases <;> simp
  have hv3 (q : M₀) : (Fin.snoc (Fin.snoc v y) q ∘ Fin.lastCases (Fin.last m).castSucc
      (Fin.lastCases (Fin.last (m + 1)) (fun j : Fin m ↦ j.castSucc.castSucc))) =
      Fin.snoc (Fin.snoc v q) y := by
    ext i; cases i using Fin.lastCases with
    | last => simp | cast i => cases i using Fin.lastCases <;> simp
  simp only [minBelowSearchFormula, holds_or, holds_and, holds_bdExLt, holds_bdAllLt, holds_not,
    holds_eq, holds_renameVars, eval_lift, eval_zero, L2Term.eval_var, hv1, hv2, hv3, hcond_iff,
    hval_iff]
  simp (discharger := omega) only [snoc_mk_last]; constructor
  · rintro (⟨q, hqB, hq, hmin, hvy⟩ | ⟨hno, hy0⟩)
    · rw [minBelowSearch_eq_val hqB hq hmin, hvy]
    · rw [minBelowSearch_eq_zero_of_not_exists hno, hy0]
  · intro hy; by_cases hex : ∃ q < tb.eval v, Cond q
    · obtain ⟨q, hqB, hq, hmin⟩ := minBelowSearch_exists_least hI0 condF hcond v S hS hcond_iff hex
      rw [minBelowSearch_eq_val hqB hq hmin] at hy; exact Or.inl ⟨q, hqB, hq, hmin, hy⟩
    · rw [minBelowSearch_eq_zero_of_not_exists hex] at hy; exact Or.inr ⟨hex, hy.symm⟩

/-- Every `minBelowSearch` with bound `mUnpair1 p` and $\Sigma^0_0$ condition/value formulas is
coded in `𝒮`. -/
theorem isCodedFun_minBelowSearch_mUnpair1 (hRCA : ModelsRCA0 M₀ 𝒮) {k : ℕ}
    (condF : L2Formula 2 k) (hcond : condF.IsSigma0) (valF : L2Formula 3 k) (hval : valF.IsSigma0)
    (S : Fin k → Set M₀) (hS : ∀ j, S j ∈ 𝒮) (Cond : M₀ → M₀ → Prop)
    (hcond_iff : ∀ p q, condF.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) q) S ↔ Cond p q)
    (val : M₀ → M₀ → M₀) (hval_iff : ∀ p q y, valF.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) q |>
      fun w ↦ Fin.snoc w y) S ↔ val p q = y) :
    IsCodedFun M₀ 𝒮 (fun p ↦ minBelowSearch (Cond p) (mUnpair1 p) (val p)) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; let cF : L2Formula 2 k := .and (bdExLe (fv 0)
    (.and (mUnpair1EqFormula (fv 0) (fv 2)) (.lt (fv 1) (fv 2)))) condF
  have hcF : cF.IsSigma0 := .and (.bdExLe _ (.and (isSigma0_mUnpair1EqFormula _ _) (.lt _ _))) hcond
  have hsub : IsCodedFun M₀ 𝒮 (fun p ↦ minBelowSearch (fun q ↦ q < mUnpair1 p ∧ Cond p q)
      ((fv 0).eval ![p]) (val p)) := by
    refine hRCA.1.isCodedFun_of_isSigma0 (minBelowSearchFormula (fv 0) cF valF)
      (isSigma0_minBelowSearchFormula (fv 0) hcF hval) Fin.elim0 S hS _ fun p y ↦ ?_
    simpa only [vec1_eq_snoc] using holds_minBelowSearchFormula_iff hI0 (fv 0) cF hcF valF
      (Fin.snoc Fin.elim0 p) S hS (fun q ↦ by
        simp only [cF, holds_and, holds_bdExLe, holds_mUnpair1EqFormula_iff hI0, holds_lt, eval_fv,
          hcond_iff]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
        exact and_congr_left fun _ ↦ ⟨fun ⟨_, _, rfl, hlt⟩ ↦ hlt,
          fun hlt ↦ ⟨mUnpair1 p, mUnpair1_le_self hI0 p, rfl, hlt⟩⟩) (hval_iff p) y
  have heq : (fun p ↦ minBelowSearch (Cond p) (mUnpair1 p) (val p)) =
      fun p ↦ minBelowSearch (fun q ↦ q < mUnpair1 p ∧ Cond p q) ((fv 0).eval ![p]) (val p) := by
    funext p; by_cases hex : ∃ q < mUnpair1 p, Cond p q
    · obtain ⟨q, hqL, hq, hmin⟩ :=
        minBelowSearch_exists_least hI0 condF hcond (Fin.snoc Fin.elim0 p) S hS (hcond_iff p) hex
      exact (minBelowSearch_eq_val hqL hq hmin).trans (minBelowSearch_eq_val
        (Cond := fun q ↦ q < mUnpair1 p ∧ Cond p q) (lt_of_lt_of_le hqL (mUnpair1_le_self hI0 p))
        ⟨hqL, hq⟩ (fun q' hq' ⟨_, hc⟩ ↦ hmin q' hq' hc)).symm
    · exact (minBelowSearch_eq_zero_of_not_exists hex).trans
        (minBelowSearch_eq_zero_of_not_exists (Cond := fun q ↦ q < mUnpair1 p ∧ Cond p q)
          (B := (fv 0).eval ![p]) fun ⟨q, _, hqL, hc⟩ ↦ hex ⟨q, hqL, hc⟩).symm
  rw [heq]; exact hsub

private def truncTupleEqFormula : ℕ → L2Formula 3 0
  | 0 => .eq (fv 2) .zero
  | r + 1 => withUnpair (fv 0) (withUnpair (fv 2) (.and (prefTruncEqFormula (fv 3) (fv 1) (fv 5))
      ((truncTupleEqFormula r).renameVars (map₃ 4 1 6))))

private theorem isSigma0_truncTupleEqFormula : ∀ r, (truncTupleEqFormula r).IsSigma0
  | 0 => .eq _ _
  | r + 1 => isSigma0_withUnpair _ (isSigma0_withUnpair _ (.and (isSigma0_prefTruncEqFormula _ _ _)
      ((isSigma0_truncTupleEqFormula r).renameVars _)))

private theorem holds_truncTupleEqFormula_iff (hI0 : ModelsISigma 0 M₀ 𝒮) :
    ∀ (r : ℕ) (ts L₁ c : M₀), (truncTupleEqFormula r).Holds ![ts, L₁, c] Fin.elim0 ↔
      c = tupleCode (fun i : Fin r ↦ prefTrunc (decodeTuple r ts i) L₁)
  | 0, ts, L₁, c => by
    rw [vec3_eq_snoc]; simp only [truncTupleEqFormula, holds_eq, eval_zero, eval_fv, snoc_mk_last,
      tupleCode_zero]
  | r + 1, ts, L₁, c => by
    rw [vec3_eq_snoc ts L₁ c]; simp only [truncTupleEqFormula, holds_withUnpair_iff hI0, eval_fv,
      holds_and, holds_prefTruncEqFormula_iff hI0, holds_renameVars, comp_map₃,
      holds_truncTupleEqFormula_iff hI0 r]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    have hcons : tupleCode (fun i : Fin (r + 1) ↦ prefTrunc (decodeTuple (r + 1) ts i) L₁) =
        mPair (prefTrunc (mUnpair1 ts) L₁)
          (tupleCode (fun i : Fin r ↦ prefTrunc (decodeTuple r (mUnpair2 ts) i) L₁)) := by
      have hfn : (fun i : Fin (r + 1) ↦ prefTrunc (decodeTuple (r + 1) ts i) L₁) =
          Fin.cons (prefTrunc (mUnpair1 ts) L₁)
            (fun i : Fin r ↦ prefTrunc (decodeTuple r (mUnpair2 ts) i) L₁) := by
        ext i; cases i using Fin.cases <;> simp [decodeTuple_succ]
      rw [hfn, tupleCode_cons]
    rw [hcons]; refine ⟨fun ⟨h1, h2⟩ ↦ by rw [← mPair_mUnpair hI0 c, h1, h2], fun heq ↦ ?_⟩
    have h := mPair_injective hI0 ((mPair_mUnpair hI0 c).trans heq); exact ⟨h.1.symm, h.2⟩

private noncomputable def appRepArg (uz i : M₀) : M₀ :=
  mPair (mUnpair1 i) (mPair (prefTrunc uz (mUnpair1 i)) (mUnpair2 i))

private def appRepArgEqFormula : L2Formula 3 0 :=
  withUnpair (fv 1) (withUnpair (fv 2) (withUnpair (fv 6) (.and (.eq (fv 3) (fv 5))
    (.and (.eq (fv 4) (fv 8)) (prefTruncEqFormula (fv 0) (fv 3) (fv 7))))))

private theorem isSigma0_appRepArgEqFormula : appRepArgEqFormula.IsSigma0 :=
  isSigma0_withUnpair _ (isSigma0_withUnpair _ (isSigma0_withUnpair _
    (.and (.eq _ _) (.and (.eq _ _) (isSigma0_prefTruncEqFormula _ _ _)))))

private theorem holds_appRepArgEqFormula_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (uz i a : M₀) :
    appRepArgEqFormula.Holds ![uz, i, a] Fin.elim0 ↔ appRepArg uz i = a := by
  rw [vec3_eq_snoc uz i a]; simp only [appRepArgEqFormula, holds_withUnpair_iff hI0, eval_fv,
    holds_and, holds_eq, holds_prefTruncEqFormula_iff hI0]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]; dsimp only [appRepArg]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ha ↦ ?_⟩
  · rw [← mPair_mUnpair hI0 a, ← mPair_mUnpair hI0 (mUnpair2 a), ← h1, ← h3, ← h2]
  · have h₁ := mPair_injective hI0 (ha.trans (mPair_mUnpair hI0 a).symm)
    have h₂ := mPair_injective hI0 (h₁.2.trans (mPair_mUnpair hI0 (mUnpair2 a)).symm)
    exact ⟨h₁.1, h₂.2, h₂.1⟩

/-- Bounded-witness relational characterization of `IsPrefCode` for a functional relation `R`
bounded by `bd` on `[0, L)`. -/
@[expose] def RelPrefCode (bd : M₀) (R : M₀ → M₀ → Prop) (L u : M₀) : Prop :=
  mUnpair2 u < exp2 (mUnpair1 u * L) ∧ (∀ i < L, ∃ y ≤ bd, R i y ∧ seqAt (mUnpair1 u)
    (mUnpair2 u) i = y) ∧ ∀ K' < mUnpair1 u, ¬ ∀ i < L, ∃ y ≤ bd, R i y ∧ y < exp2 K'

/-- Unfolding lemma for `RelPrefCode`. -/
theorem relPrefCode_def (bd : M₀) (R : M₀ → M₀ → Prop) (L u : M₀) :
    RelPrefCode bd R L u = (mUnpair2 u < exp2 (mUnpair1 u * L) ∧ (∀ i < L, ∃ y ≤ bd, R i y ∧
      seqAt (mUnpair1 u) (mUnpair2 u) i = y) ∧
        ∀ K' < mUnpair1 u, ¬ ∀ i < L, ∃ y ≤ bd, R i y ∧ y < exp2 K') := rfl

/-- Congruence for `RelPrefCode` under bounded equivalence of the step relation. -/
theorem relPrefCode_congr {bd L u : M₀} {R₁ R₂ : M₀ → M₀ → Prop}
    (hR : ∀ i < L, ∀ y ≤ bd, R₁ i y ↔ R₂ i y) : RelPrefCode bd R₁ L u ↔ RelPrefCode bd R₂ L u :=
  and_congr Iff.rfl (and_congr (forall_congr' fun i ↦ imp_congr_right fun hi ↦
    exists_congr fun y ↦ and_congr_right fun hy ↦ and_congr_left fun _ ↦ hR i hi y hy)
    (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ not_congr (forall_congr' fun i ↦
      imp_congr_right fun hi ↦ exists_congr fun y ↦ and_congr_right fun hy ↦
        and_congr_left fun _ ↦ hR i hi y hy)))

/-- When `R` uniquely graphs `a` below `bd` on `[0, L)`, `RelPrefCode bd R L u` is equivalent to
`IsPrefCode a L u`. -/
theorem relPrefCode_iff_isPrefCode {bd L u : M₀} {R : M₀ → M₀ → Prop} {a : M₀ → M₀}
    (hex : ∀ i < L, ∃ y ≤ bd, R i y) (huniq : ∀ i < L, ∀ y : M₀, R i y → y = a i) :
    RelPrefCode bd R L u ↔ IsPrefCode a L u := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i hi ↦ ?_, fun K' hK' hall ↦ h3 K' hK' fun i hi ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i hi ↦ ?_, fun K' hK' hall ↦ h3 K' hK' fun i hi ↦ ?_⟩⟩
  · obtain ⟨y, _, hry, hs⟩ := h2 i hi; exact hs.trans (huniq i hi y hry)
  · obtain ⟨y, hyb, hry⟩ := hex i hi; exact ⟨y, hyb, hry, (huniq i hi y hry).symm ▸ hall i hi⟩
  · obtain ⟨y, hyb, hry⟩ := hex i hi; exact ⟨y, hyb, hry, (h2 i hi).trans (huniq i hi y hry).symm⟩
  · obtain ⟨y, _, hry, hlt⟩ := hall i hi; exact huniq i hi y hry ▸ hlt

/-- $\Sigma^0_0$ formula expressing `RelPrefCode (tb.eval v) R (tL.eval v) (tu.eval v)` from a
$\Sigma^0_0$ step formula `stepF`. -/
@[expose] def isRelPrefCodeFormula {m k : ℕ} (tb : L2Term m) (stepF : L2Formula (m + 2) k)
    (tL tu : L2Term m) : L2Formula m k :=
  let tK : L2Term (m + 2) := .var ⟨m, by omega⟩
  let tc : L2Term (m + 2) := .var ⟨m + 1, by omega⟩
  let ms : Fin (m + 2) → Fin (m + 4) := Fin.lastCases (Fin.last (m + 3))
    (Fin.lastCases (Fin.last (m + 2)).castSucc (·.castSucc.castSucc.castSucc.castSucc))
  let mm : Fin (m + 2) → Fin (m + 5) := Fin.lastCases (Fin.last (m + 4))
    (Fin.lastCases (Fin.last (m + 3)).castSucc (·.castSucc.castSucc.castSucc.castSucc.castSucc))
  let hSeq := bdAllLt tL.lift.lift (bdExLe tb.lift.lift.lift (.and
    (stepF.renameVars ms)
    (seqAtEqFormula tK.lift.lift tc.lift.lift
      (.var ⟨m + 2, by omega⟩) (.var ⟨m + 3, by omega⟩))))
  let hMin := bdAllLt tK (.not (bdAllLt tL.lift.lift.lift (bdExLe tb.lift.lift.lift.lift
    (.and (stepF.renameVars mm)
      (.lt (.var ⟨m + 4, by omega⟩) (.exp2 (.var ⟨m + 2, by omega⟩)))))))
  withUnpair tu (.and (.lt tc (.exp2 (.mul tK tL.lift.lift))) (.and hSeq hMin))

/-- `isRelPrefCodeFormula tb stepF tL tu` is $\Sigma^0_0$ whenever `stepF` is $\Sigma^0_0$. -/
theorem isSigma0_isRelPrefCodeFormula {m k : ℕ} (tb : L2Term m)
    {stepF : L2Formula (m + 2) k} (hstep : stepF.IsSigma0) (tL tu : L2Term m) :
    (isRelPrefCodeFormula tb stepF tL tu).IsSigma0 :=
  isSigma0_withUnpair _ (.and (.lt _ _) (.and (.bdAllLt _ (.bdExLe _ (.and (hstep.renameVars _)
    (isSigma0_seqAtEqFormula _ _ _ _)))) (.bdAllLt _ (.not (.bdAllLt _ (.bdExLe _
      (.and (hstep.renameVars _) (.lt _ _))))))))

/-- Semantic equivalence for `isRelPrefCodeFormula` in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem holds_isRelPrefCodeFormula_iff (hI0 : ModelsISigma 0 M₀ 𝒮) {m k : ℕ}
    (tb tL tu : L2Term m) (stepF : L2Formula (m + 2) k) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (isRelPrefCodeFormula tb stepF tL tu).Holds v S ↔ RelPrefCode (tb.eval v)
      (fun i y ↦ stepF.Holds (Fin.snoc (Fin.snoc v i) y) S) (tL.eval v) (tu.eval v) := by
  have hm1 (K c i y : M₀) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v K) c) i) y ∘
      Fin.lastCases (Fin.last (m + 3)) (Fin.lastCases (Fin.last (m + 2)).castSucc
        fun j : Fin m ↦ j.castSucc.castSucc.castSucc.castSucc)) = Fin.snoc (Fin.snoc v i) y := by
    ext a; cases a using Fin.lastCases with
    | last => simp | cast a => cases a using Fin.lastCases <;> simp
  have hm2 (K c K' i y : M₀) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v K) c) K') i) y ∘
      Fin.lastCases (Fin.last (m + 4)) (Fin.lastCases (Fin.last (m + 3)).castSucc
        fun j : Fin m ↦ j.castSucc.castSucc.castSucc.castSucc.castSucc)) =
      Fin.snoc (Fin.snoc v i) y := by
    ext a; cases a using Fin.lastCases with
    | last => simp | cast a => cases a using Fin.lastCases <;> simp
  simp only [isRelPrefCodeFormula, RelPrefCode, holds_withUnpair_iff hI0, holds_and, holds_lt,
    holds_bdAllLt, holds_bdExLe, holds_not, holds_renameVars, holds_seqAtEqFormula_iff hI0,
    L2Term.eval_var, eval_exp2, eval_mul, eval_lift, hm1, hm2]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]

/-- A coded function `F` yielding unique positive values across `AssocRel`-equivalent arrow
inputs is self-related at `(σ₁ ⇒ σ₂) ⇒ .base`. -/
theorem assocRel_of_pc_ext (hRCA : ModelsRCA0 M₀ 𝒮) {σ₁ σ₂ : SimpleType} {F : M₀ → M₀}
    (hcod : IsCodedFun M₀ 𝒮 F)
    (hex : ∀ {α : M₀ → M₀}, AssocRel hRCA (σ₁ ⇒ σ₂) α α → ∃ L, 0 < F (packCall L ![prefCode α L]))
    (hext : ∀ {α₁ α₂ : M₀ → M₀}, AssocRel hRCA (σ₁ ⇒ σ₂) α₁ α₁ → AssocRel hRCA (σ₁ ⇒ σ₂) α₂ α₂ →
      AssocRel hRCA (σ₁ ⇒ σ₂) α₁ α₂ → ∀ L₁ L₂, 0 < F (packCall L₁ ![prefCode α₁ L₁]) →
        0 < F (packCall L₂ ![prefCode α₂ L₂]) →
        F (packCall L₁ ![prefCode α₁ L₁]) = F (packCall L₂ ![prefCode α₂ L₂])) :
    AssocRel hRCA ((σ₁ ⇒ σ₂) ⇒ .base) F F := by
  refine ⟨hcod, hcod, fun α₁ α₂ hα ↦ ?_⟩
  have h₁ := hα.trans hα.symm; have h₂ := hα.symm.trans hα
  have hu1 : HasUniqueAssocVal F α₁ := ⟨hex h₁, hext h₁ h₁ h₁⟩
  have hu2 : HasUniqueAssocVal F α₂ := ⟨hex h₂, hext h₂ h₂ h₂⟩
  obtain ⟨L₁, hL₁⟩ := hu1.1; obtain ⟨L₂, hL₂⟩ := hu2.1
  have he₁ := evalAssocBase_eq_of_pos hu1 hL₁; have he₂ := evalAssocBase_eq_of_pos hu2 hL₂
  rw [streamRep_arrow, streamRep_arrow]; exact ⟨hu1, hu2, add_right_cancel' (c := 1)
    (he₁.trans ((hext h₁ h₂ hα L₁ L₂ hL₁ hL₂).trans he₂.symm))⟩

end FormulaAndSearchHelpers

section Combinators

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

private theorem tupleCode_prefCodeTuple_cons {σ τ : SimpleType} (x : ObjRep M₀ σ)
    (xs : ArgTuple M₀ τ) (L : M₀) :
    tupleCode (prefCodeTuple (σ := σ ⇒ τ) (x, xs) L) =
      mPair (prefCode (streamRep x) L) (tupleCode (prefCodeTuple xs L)) :=
  tupleCode_cons (prefCode (streamRep x) L) (prefCodeTuple xs L)

private theorem prefTrunc_prefCodeTuple (hRCA : ModelsRCA0 M₀ 𝒮) :
    ∀ {σ : SimpleType} {xs : ArgTuple M₀ σ}, ArgRel hRCA xs xs →
      ∀ {L L₁ : M₀}, L₁ ≤ L → (fun i ↦ prefTrunc (prefCodeTuple xs L i) L₁) = prefCodeTuple xs L₁
  | .base, _, _, _, _, _ => funext fun i ↦ Fin.elim0 i
  | _ ⇒ _, (_, _), ⟨hx, hxs⟩, L, L₁, hL => funext fun i ↦ by
    cases i using Fin.cases with
    | zero => exact prefTrunc_prefCode hRCA hx.isCodedFun_stream hL
    | succ j => exact congrFun (prefTrunc_prefCodeTuple hRCA hxs hL) j

private theorem penultApp_rel_of_argRel {hRCA : ModelsRCA0 M₀ 𝒮} :
    ∀ {σ τ : SimpleType} {f₁ f₂ : ObjRep M₀ (σ ⇒ τ)} {xs₁ xs₂ : ArgTuple M₀ (σ ⇒ τ)},
      AssocRel hRCA (σ ⇒ τ) f₁ f₂ → ArgRel hRCA xs₁ xs₂ →
      HasUniqueAssocVal (penultApp f₁ xs₁).1 (penultApp f₁ xs₁).2 ∧
      HasUniqueAssocVal (penultApp f₂ xs₂).1 (penultApp f₂ xs₂).2 ∧
      evalAssocBase (penultApp f₁ xs₁).1 (penultApp f₁ xs₁).2 =
        evalAssocBase (penultApp f₂ xs₂).1 (penultApp f₂ xs₂).2
  | _, .base, _, _, (_, _), (_, _), hf, ⟨hx, _⟩ => hf.2.2 _ _ hx
  | _, .arrow τ₁ τ₂, _, _, (_, _), (_, _), hf, ⟨hx, hxs⟩ =>
    penultApp_rel_of_argRel (σ := τ₁) (τ := τ₂) (hf.2.2 _ _ hx) hxs

private theorem argTuple_self_left {hRCA : ModelsRCA0 M₀ 𝒮} :
    ∀ {σ : SimpleType} {xs₁ xs₂ : ArgTuple M₀ σ}, ArgRel hRCA xs₁ xs₂ → ArgRel hRCA xs₁ xs₁
  | .base, _, _, _ => trivial
  | _ ⇒ _, (_, _), (_, _), ⟨hx, hxs⟩ => ⟨hx.trans hx.symm, argTuple_self_left hxs⟩

private theorem argTuple_self_right {hRCA : ModelsRCA0 M₀ 𝒮} :
    ∀ {σ : SimpleType} {xs₁ xs₂ : ArgTuple M₀ σ}, ArgRel hRCA xs₁ xs₂ → ArgRel hRCA xs₂ xs₂
  | .base, _, _, _ => trivial
  | _ ⇒ _, (_, _), (_, _), ⟨hx, hxs⟩ => ⟨hx.symm.trans hx, argTuple_self_right hxs⟩

private theorem hasUniqueAssocVal_eval_of_const {f g : M₀ → M₀} {L v : M₀}
    (hpos : 0 < f (packCall L ![prefCode g L])) (hconst : ∀ a,
      0 < f (packCall a ![prefCode g a]) → f (packCall a ![prefCode g a]) = v + 1) :
    HasUniqueAssocVal f g ∧ evalAssocBase f g = v :=
  have hu : HasUniqueAssocVal f g :=
    ⟨⟨L, hpos⟩, fun a b ha hb ↦ (hconst a ha).trans (hconst b hb).symm⟩
  ⟨hu, add_right_cancel' ((evalAssocBase_eq_of_pos hu hpos).trans (hconst L hpos))⟩

private def combKCond (m : ℕ) (p q : M₀) : Prop :=
  q = packCall (mUnpair1 q) (fun i : Fin m ↦
    prefTrunc (decodeTuple m (mUnpair2 (mUnpair2 (mUnpair2 p))) i) (mUnpair1 q)) ∧
    0 < prefAt (mUnpair1 (mUnpair2 p)) q

end Combinators

/-- Uniform continuous associator realizing the $\mathsf{K}$ combinator at type
`σ ⇒ τ ⇒ σ` in `ecf hRCA`. -/
noncomputable def combKAssoc (M₀ : Type) [ExpArith M₀] :
    (σ τ : SimpleType) → ObjRep M₀ (σ ⇒ τ ⇒ σ)
  | .base, _, p => by
    classical exact if mUnpair1 p = 0 then 0 else prefAt (mUnpair1 (mUnpair2 p)) 0 + 1
  | .arrow σ₁ σ₂, _, p => minBelowSearch (combKCond (arity (σ₁ ⇒ σ₂)) p) (mUnpair1 p)
      (fun q ↦ prefAt (mUnpair1 (mUnpair2 p)) q)

section CombinatorsK

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

private theorem combKAssoc_base_def (τ : SimpleType) (p : M₀) :
    (combKAssoc M₀ .base τ : M₀ → M₀) p = (by
      classical exact if mUnpair1 p = 0 then 0 else prefAt (mUnpair1 (mUnpair2 p)) 0 + 1) := rfl

private theorem combKAssoc_arrow_def (σ₁ σ₂ τ : SimpleType) (p : M₀) :
    (combKAssoc M₀ (σ₁ ⇒ σ₂) τ : M₀ → M₀) p = minBelowSearch (combKCond (arity (σ₁ ⇒ σ₂)) p)
      (mUnpair1 p) (fun q ↦ prefAt (mUnpair1 (mUnpair2 p)) q) := rfl

private def combKCondF (m : ℕ) : L2Formula 2 0 :=
  withUnpair (fv 0) (withUnpair (fv 3) (withUnpair (fv 5) (withUnpair (fv 1)
    (.and ((truncTupleEqFormula m).renameVars (map₃ 7 8 9)) (bdExLe (fv 4)
      (.and (prefAtEqFormula (fv 4) (fv 1) (fv 10)) (.lt .zero (fv 10))))))))

private theorem isSigma0_combKCondF (m : ℕ) : (combKCondF m).IsSigma0 :=
  isSigma0_withUnpair _ (isSigma0_withUnpair _ (isSigma0_withUnpair _ (isSigma0_withUnpair _
    (.and ((isSigma0_truncTupleEqFormula m).renameVars _)
      (.bdExLe _ (.and (isSigma0_prefAtEqFormula _ _ _) (.lt _ _)))))))

private theorem holds_combKCondF_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (m : ℕ) (p q : M₀) :
    (combKCondF m).Holds (Fin.snoc (Fin.snoc Fin.elim0 p) q) Fin.elim0 ↔ combKCond m p q := by
  simp only [combKCondF, combKCond, holds_withUnpair_iff hI0, holds_and, holds_renameVars,
    holds_bdExLe, holds_prefAtEqFormula_iff hI0, holds_lt, eval_zero, eval_fv, comp_map₃,
    holds_truncTupleEqFormula_iff hI0 m]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  exact and_congr ⟨fun h ↦ by rw [packCall_def, ← h, mPair_mUnpair hI0 q],
      fun h ↦ (mPair_injective hI0 ((mPair_mUnpair hI0 q).trans (h.trans (packCall_def _ _)))).2⟩
    ⟨fun ⟨_, _, rfl, hp⟩ ↦ hp, fun hp ↦ ⟨_, prefAt_le_self hI0 _ q, rfl, hp⟩⟩

private def combKValF : L2Formula 3 0 :=
  bdExLe (fv 0) (bdExLe (fv 3) (.and (mUnpair2EqFormula (fv 0) (fv 3))
    (.and (mUnpair1EqFormula (fv 3) (fv 4)) (prefAtEqFormula (fv 4) (fv 1) (fv 2)))))

private theorem isSigma0_combKValF : combKValF.IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (isSigma0_mUnpair2EqFormula _ _)
    (.and (isSigma0_mUnpair1EqFormula _ _) (isSigma0_prefAtEqFormula _ _ _))))

private theorem holds_combKValF_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (p q y : M₀) :
    combKValF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) q) y) Fin.elim0 ↔
      prefAt (mUnpair1 (mUnpair2 p)) q = y := by
  simp only [combKValF, holds_bdExLe, holds_and, holds_mUnpair2EqFormula_iff hI0,
    holds_mUnpair1EqFormula_iff hI0, holds_prefAtEqFormula_iff hI0, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  exact ⟨fun ⟨_, _, _, _, rfl, rfl, h⟩ ↦ h, fun h ↦ ⟨mUnpair2 p, mUnpair2_le_self hI0 p,
    mUnpair1 (mUnpair2 p), mUnpair1_le_self hI0 _, rfl, rfl, h⟩⟩

/-- `combKAssoc M₀ σ τ` is coded in $\mathcal{S}$ for all simple types $\sigma, \tau$. -/
theorem isCodedFun_combKAssoc (hRCA : ModelsRCA0 M₀ 𝒮) (σ τ : SimpleType) :
    IsCodedFun M₀ 𝒮 (combKAssoc M₀ σ τ) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; cases σ with
  | base =>
    let φ : L2Formula 2 0 := .or (.and (mUnpair1EqFormula (fv 0) .zero) (.eq (fv 1) .zero))
      (.and (mUnpair1EqFormula (fv 0) .zero).not (withUnpair (fv 0) (withUnpair (fv 3) (bdExLe
        (fv 4) (.and (prefAtEqFormula (fv 4) .zero (fv 6)) (.eq (fv 1) (.add (fv 6) .one)))))))
    refine hRCA.1.isCodedFun_of_isSigma0 φ (.or (.and (isSigma0_mUnpair1EqFormula _ _) (.eq _ _))
      (.and (isSigma0_mUnpair1EqFormula _ _).not (isSigma0_withUnpair _ (isSigma0_withUnpair _
        (.bdExLe _ (.and (isSigma0_prefAtEqFormula _ _ _) (.eq _ _))))))) Fin.elim0 Fin.elim0
      (fun j ↦ Fin.elim0 j) (combKAssoc M₀ .base τ) fun p y ↦ ?_
    simp only [φ, holds_or, holds_and, holds_not, holds_mUnpair1EqFormula_iff hI0, holds_eq,
      holds_withUnpair_iff hI0, holds_bdExLe, holds_prefAtEqFormula_iff hI0, eval_fv, eval_zero,
      eval_add, eval_one]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    classical rw [combKAssoc_base_def]; constructor
    · rintro (⟨h0, rfl⟩ | ⟨hne, _, _, rfl, rfl⟩) <;> simp [*]
    · intro hy; split_ifs at hy with h0
      · exact Or.inl ⟨h0, hy.symm⟩
      · exact Or.inr ⟨h0, _, prefAt_le_self hI0 _ _, rfl, hy.symm⟩
  | arrow σ₁ σ₂ =>
    exact isCodedFun_minBelowSearch_mUnpair1 hRCA (combKCondF (arity (σ₁ ⇒ σ₂)))
      (isSigma0_combKCondF _) combKValF isSigma0_combKValF Fin.elim0 (fun j ↦ Fin.elim0 j)
      (combKCond (arity (σ₁ ⇒ σ₂))) (holds_combKCondF_iff hI0 _)
      (fun p q ↦ prefAt (mUnpair1 (mUnpair2 p)) q) (holds_combKValF_iff hI0)

private theorem combKAssoc_base_eval (hRCA : ModelsRCA0 M₀ 𝒮) (τ : SimpleType)
    (x : ObjRep M₀ .base) (y : ObjRep M₀ τ) :
    let pen := penultApp (combKAssoc M₀ .base τ) (x, (y, PUnit.unit))
    HasUniqueAssocVal pen.1 pen.2 ∧ evalAssocBase pen.1 pen.2 = x := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; let k := combKAssoc M₀ .base τ; let xv : M₀ := x
  let tup : ArgTuple M₀ (.base ⇒ τ ⇒ .base) := (x, (y, PUnit.unit)); let pen := penultApp k tup
  have hbase : ∀ {L : M₀}, 0 < L → pen.1 (packCall L ![prefCode pen.2 L]) = xv + 1 := by
    intro L hL; erw [penultApp_packCall hI0]; change (combKAssoc M₀ .base τ : M₀ → M₀)
      (packCall L (Fin.cons (prefCode (streamRep (σ := .base) x) L)
        (Fin.cons (prefCode (streamRep y) L) Fin.elim0))) = xv + 1
    rw [combKAssoc_base_def, packCall_def, tupleCode_cons, mUnpair1_mPair hI0]
    classical rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hL)), mUnpair2_mPair hI0,
      mUnpair1_mPair hI0, streamRep_base_eq x xv rfl,
      prefAt_prefCode hRCA (isCodedFun_const hRCA.1 xv) hL]
  refine hasUniqueAssocVal_eval_of_const
      ((hbase zero_lt_one).symm ▸ zero_lt_add_one _) fun L hL ↦ ?_
  by_cases h0 : L = 0
  · erw [penultApp_packCall hI0, combKAssoc_base_def, mUnpair1_packCall hI0] at hL
    classical simp [h0] at hL
  · exact hbase (lt_of_le_of_ne zero_le (Ne.symm h0))

private theorem combKAssoc_arrow_eval (hRCA : ModelsRCA0 M₀ 𝒮) {σ₁ σ₂ : SimpleType}
    (τ : SimpleType) {x : ObjRep M₀ (σ₁ ⇒ σ₂)} (hx : AssocRel hRCA (σ₁ ⇒ σ₂) x x)
    (y : ObjRep M₀ τ) {zs : ArgTuple M₀ (σ₁ ⇒ σ₂)} (hzs : ArgRel hRCA zs zs) :
    let pen := penultApp (combKAssoc M₀ (σ₁ ⇒ σ₂) τ) (x, (y, zs))
    HasUniqueAssocVal pen.1 pen.2 ∧ evalAssocBase pen.1 pen.2 = appArgs x zs := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; let k := combKAssoc M₀ (σ₁ ⇒ σ₂) τ
  let tup : ArgTuple M₀ ((σ₁ ⇒ σ₂) ⇒ τ ⇒ σ₁ ⇒ σ₂) := (x, (y, zs)); let pen := penultApp k tup
  let m := arity (σ₁ ⇒ σ₂); let xf : M₀ → M₀ := streamRep (σ := σ₁ ⇒ σ₂) x
  have hux := penultApp_rel_of_argRel hx hzs; have hval_x := (appArgs_eq_evalAssocBase x zs).symm
  have hunpack (L : M₀) : mUnpair1 (packCall L (prefCodeTuple tup L)) = L ∧
      mUnpair1 (mUnpair2 (packCall L (prefCodeTuple tup L))) = prefCode xf L ∧
      mUnpair2 (mUnpair2 (mUnpair2 (packCall L (prefCodeTuple tup L)))) =
        tupleCode (prefCodeTuple zs L) := by
    let yzs : ArgTuple M₀ (τ ⇒ σ₁ ⇒ σ₂) := (y, zs); dsimp only [tup]
    rw [packCall_def, tupleCode_prefCodeTuple_cons x yzs L, tupleCode_prefCodeTuple_cons y zs L]
    simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0, xf, streamRep_arrow]
    exact ⟨trivial, trivial, trivial⟩
  have hpos_eq : ∀ L, 0 < pen.1 (packCall L ![prefCode pen.2 L]) →
      pen.1 (packCall L ![prefCode pen.2 L]) = appArgs x zs + 1 := by
    intro L hL
    dsimp only [pen, k] at hL ⊢
    erw [penultApp_packCall hI0] at hL ⊢
    erw [combKAssoc_arrow_def] at hL ⊢
    obtain ⟨q, hqL, hcond, _, hval⟩ := minBelowSearch_pos_spec hL
    obtain ⟨hL_eq, hux_eq, hts_eq⟩ := hunpack L; rw [hL_eq] at hqL
    dsimp only [combKCond] at hcond; rw [hux_eq, hts_eq, decodeTuple_tupleCode hI0,
      prefTrunc_prefCodeTuple hRCA hzs
        (le_of_lt (lt_of_le_of_lt (mUnpair1_le_self hI0 q) hqL))] at hcond
    rw [hux_eq] at hval hL ⊢
    rw [hval, prefAt_prefCode hRCA hx.isCodedFun_stream hqL, hcond.1, streamRep_arrow] at hL ⊢
    erw [← penultApp_packCall hI0 x zs (mUnpair1 q)] at hL ⊢
    exact (evalAssocBase_eq_of_pos hux.1 hL).symm.trans (congrArg (· + 1) hval_x)
  obtain ⟨L₁, hL₁⟩ := hux.1.1; rw [penultApp_packCall hI0 x zs L₁] at hL₁
  let q₀ := packCall L₁ (prefCodeTuple zs L₁); let L := q₀ + 1; have hq₀L := ExpArith.lt_add_one q₀
  have hcond_q₀ : combKCond m (packCall L (prefCodeTuple tup L)) q₀ := by
    obtain ⟨_, hux_eq, hts_eq⟩ := hunpack L; change (q₀ = packCall (mUnpair1 q₀) _) ∧ _
    rw [hux_eq, hts_eq, decodeTuple_tupleCode hI0]; dsimp only [q₀]
    rw [mUnpair1_packCall hI0, prefTrunc_prefCodeTuple hRCA hzs
      (le_of_lt (lt_of_le_of_lt (le_packCall_left hI0 L₁ _) hq₀L)),
      prefAt_prefCode hRCA hx.isCodedFun_stream hq₀L]; exact ⟨rfl, hL₁⟩
  have hpos_L : 0 < pen.1 (packCall L ![prefCode pen.2 L]) := by
    dsimp only [pen, k]
    erw [penultApp_packCall hI0, combKAssoc_arrow_def]
    exact minBelowSearch_pos_of_exists hI0 (combKCondF m) (isSigma0_combKCondF m)
      (Fin.snoc Fin.elim0 (packCall L (prefCodeTuple tup L))) Fin.elim0 (fun j ↦ Fin.elim0 j)
      (holds_combKCondF_iff hI0 m _) ⟨q₀, by rw [(hunpack L).1]; exact hq₀L, hcond_q₀⟩ fun _ h ↦ h.2
  exact hasUniqueAssocVal_eval_of_const hpos_L hpos_eq

/-- `combKAssoc M₀ σ τ` is self-related at type `σ ⇒ τ ⇒ σ`. -/
theorem assocRel_combKAssoc (hRCA : ModelsRCA0 M₀ 𝒮) (σ τ : SimpleType) :
    AssocRel hRCA (σ ⇒ τ ⇒ σ) (combKAssoc M₀ σ τ) (combKAssoc M₀ σ τ) := by
  have hcod := isCodedFun_combKAssoc hRCA σ τ; cases σ with
  | base =>
    refine assocRel_of_penultApp (f₁ := combKAssoc M₀ .base τ) (f₂ := combKAssoc M₀ .base τ)
      hcod hcod fun ⟨x₁, y₁, ⟨⟩⟩ ⟨x₂, y₂, ⟨⟩⟩ ⟨hx, _, _⟩ ↦ ?_
    obtain ⟨hu1, he1⟩ := combKAssoc_base_eval hRCA τ x₁ y₁
    obtain ⟨hu2, he2⟩ := combKAssoc_base_eval hRCA τ x₂ y₂
    exact ⟨hu1, hu2, he1.trans ((hx : (x₁ : M₀) = x₂).trans he2.symm)⟩
  | arrow σ₁ σ₂ =>
    refine assocRel_of_penultApp (f₁ := combKAssoc M₀ (σ₁ ⇒ σ₂) τ)
      (f₂ := combKAssoc M₀ (σ₁ ⇒ σ₂) τ) hcod hcod fun ⟨x₁, y₁, zs₁⟩ ⟨x₂, y₂, zs₂⟩ ⟨hx, _, hzs⟩ ↦ ?_
    obtain ⟨hu1, he1⟩ := combKAssoc_arrow_eval hRCA τ (hx.trans hx.symm) y₁ (argTuple_self_left hzs)
    obtain ⟨hu2, he2⟩ := combKAssoc_arrow_eval hRCA τ
      (hx.symm.trans hx) y₂ (argTuple_self_right hzs)
    have hax : appArgs x₁ zs₁ = appArgs x₂ zs₂ := by
      rw [appArgs_eq_evalAssocBase, appArgs_eq_evalAssocBase]
      exact (penultApp_rel_of_argRel hx hzs).2.2
    exact ⟨hu1, hu2, he1.trans (hax.trans he2.symm)⟩

private def packCallSFormula (m : ℕ) : L2Formula 4 0 :=
  withUnpair (fv 3) (withUnpair (fv 5) (withUnpair (fv 7) (.and (prefTruncEqFormula (fv 0) (fv 4)
    (fv 6)) (.and (.eq (fv 1) (fv 8)) ((truncTupleEqFormula m).renameVars (map₃ 2 4 9))))))

private theorem isSigma0_packCallSFormula (m : ℕ) : (packCallSFormula m).IsSigma0 :=
  isSigma0_withUnpair _ (isSigma0_withUnpair _ (isSigma0_withUnpair _
    (.and (isSigma0_prefTruncEqFormula _ _ _)
      (.and (.eq _ _) ((isSigma0_truncTupleEqFormula m).renameVars _)))))

private theorem holds_packCallSFormula_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (m : ℕ)
    (uz uyz tsws q : M₀) :
    (packCallSFormula m).Holds ![uz, uyz, tsws, q] Fin.elim0 ↔
      q = packCall (mUnpair1 q) (Fin.cons (prefTrunc uz (mUnpair1 q))
        (Fin.cons uyz (fun i : Fin m ↦ prefTrunc (decodeTuple m tsws i) (mUnpair1 q)))) := by
  rw [vec4_eq_snoc uz uyz tsws q]; simp only [packCallSFormula, holds_withUnpair_iff hI0, eval_fv,
    holds_and, holds_prefTruncEqFormula_iff hI0, holds_eq, holds_renameVars, comp_map₃,
    holds_truncTupleEqFormula_iff hI0 m]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun hq ↦ ?_⟩
  · rw [packCall_def, tupleCode_cons, tupleCode_cons, h1, h2, ← h3, mPair_mUnpair hI0
      (mUnpair2 (mUnpair2 q)), mPair_mUnpair hI0 (mUnpair2 q), mPair_mUnpair hI0 q]
  · have hq' : q = mPair (mUnpair1 q) (mPair (prefTrunc uz (mUnpair1 q)) (mPair uyz (tupleCode
        fun i : Fin m ↦ prefTrunc (decodeTuple m tsws i) (mUnpair1 q)))) := by
      simpa only [packCall_def, tupleCode_cons] using hq
    have h₁ := mPair_injective hI0 ((mPair_mUnpair hI0 q).trans hq')
    have h₂ := mPair_injective hI0 ((mPair_mUnpair hI0 (mUnpair2 q)).trans h₁.2)
    have h₃ := mPair_injective hI0 ((mPair_mUnpair hI0 (mUnpair2 (mUnpair2 q))).trans h₂.2)
    exact ⟨h₂.1.symm, h₃.1.symm, h₃.2⟩

private def yzReady : SimpleType → M₀ → M₀ → M₀ → M₀ → M₀ → Prop
  | .base, L, uy, uz, L₁, uyz => ∃ qy < L, ∃ valy ≤ uy, uyz ≤ pairBound uy (exp2 (uy * L₁)) ∧
      qy = packCall (mUnpair1 qy) ![prefTrunc uz (mUnpair1 qy)] ∧
      prefAt uy qy = valy + 1 ∧ IsPrefCode (fun _ ↦ valy) L₁ uyz
  | .arrow _ _, L, uy, uz, L₁, uyz => uyz ≤ pairBound uy (exp2 (uy * L₁)) ∧
      RelPrefCode uy (fun i y ↦ appRepArg uz i < L ∧ prefAt uy (appRepArg uz i) = y) L₁ uyz

private def combSCond (τ : SimpleType) (m : ℕ) (p q : M₀) : Prop :=
  let L := mUnpair1 p; let ts := mUnpair2 p; let ux := mUnpair1 ts; let uy := mUnpair1 (mUnpair2 ts)
  let uz := mUnpair1 (mUnpair2 (mUnpair2 ts)); let tsws := mUnpair2 (mUnpair2 (mUnpair2 ts))
  ∃ uyz ≤ pairBound uy (exp2 (uy * mUnpair1 q)), yzReady τ L uy uz (mUnpair1 q) uyz ∧
    q = packCall (mUnpair1 q) (Fin.cons (prefTrunc uz (mUnpair1 q))
      (Fin.cons uyz (fun i : Fin m ↦ prefTrunc (decodeTuple m tsws i) (mUnpair1 q)))) ∧
    0 < prefAt ux q

private def yzFormula : SimpleType → L2Formula 5 0
  | .base => bdExLt (fv 0) (bdExLe (fv 1) (bdExLe (fv 5) (bdExLe (fv 5) (.and
    (.le (fv 4) (pairBoundTerm (fv 1) (.exp2 (.mul (fv 1) (fv 3)))))
    (.and (mUnpair1EqFormula (fv 5) (fv 7)) (.and (prefTruncEqFormula (fv 2) (fv 7) (fv 8))
      (.and (packCallEqFormula (fv 7) ![fv 8] (fv 5)) (.and (prefAtEqFormula (fv 1) (fv 5)
        (.add (fv 6) .one)) (isConstPrefCodeFormula (fv 6) (fv 3) (fv 4))))))))))
  | .arrow _ _ =>
    let stepF : L2Formula 7 0 := bdExLt (fv 0)
      (.and (appRepArgEqFormula.renameVars (map₃ 2 5 7)) (prefAtEqFormula (fv 1) (fv 7) (fv 6)))
    .and (.le (fv 4) (pairBoundTerm (fv 1) (.exp2 (.mul (fv 1) (fv 3)))))
      (isRelPrefCodeFormula (fv 1) stepF (fv 3) (fv 4))

private theorem isSigma0_yzFormula : ∀ τ : SimpleType, (yzFormula τ).IsSigma0
  | .base => .bdExLt _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (.le _ _)
      (.and (isSigma0_mUnpair1EqFormula _ _) (.and (isSigma0_prefTruncEqFormula _ _ _)
        (.and (isSigma0_packCallEqFormula _ _ _) (.and (isSigma0_prefAtEqFormula _ _ _)
          (isSigma0_isConstPrefCodeFormula _ _ _)))))))))
  | .arrow _ _ => .and (.le _ _) (isSigma0_isRelPrefCodeFormula _ (.bdExLt _
      (.and (isSigma0_appRepArgEqFormula.renameVars _) (isSigma0_prefAtEqFormula _ _ _))) _ _)

private theorem holds_yzFormula_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (τ : SimpleType)
    (L uy uz L₁ uyz : M₀) :
    (yzFormula τ).Holds ![L, uy, uz, L₁, uyz] Fin.elim0 ↔ yzReady τ L uy uz L₁ uyz := by
  rw [vec5_eq_snoc L uy uz L₁ uyz]; cases τ with
  | base =>
    simp only [yzFormula, yzReady, holds_bdExLt, holds_bdExLe, holds_and, holds_le,
      holds_mUnpair1EqFormula_iff hI0, holds_prefTruncEqFormula_iff hI0,
      holds_packCallEqFormula_iff hI0, holds_prefAtEqFormula_iff hI0,
      holds_isConstPrefCodeFormula_iff hI0, eval_pairBoundTerm, eval_exp2, eval_mul, eval_add,
      eval_one, eval_vec1, eval_fv]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine ⟨fun ⟨qy, hqL, valy, hval, _, _, _, _, huyz, rfl, rfl, hqy, hpy, hp⟩ ↦
        ⟨qy, hqL, valy, hval, huyz, hqy.symm, hpy, hp⟩,
      fun ⟨qy, hqL, valy, hval, huyz, hqy, hpy, hp⟩ ↦ ⟨qy, hqL, valy, hval, mUnpair1 qy,
        mUnpair1_le_self hI0 qy, prefTrunc uz (mUnpair1 qy), le_trans (arg_le_packCall hI0
          (mUnpair1 qy) ![prefTrunc uz (mUnpair1 qy)] 0) hqy.symm.le,
        huyz, rfl, rfl, hqy.symm, hpy, hp⟩⟩
  | arrow _ _ =>
    simp only [yzFormula, yzReady, holds_and, holds_le, holds_isRelPrefCodeFormula_iff hI0,
      eval_pairBoundTerm, eval_exp2, eval_mul, eval_fv, holds_bdExLt, holds_renameVars, comp_map₃,
      holds_appRepArgEqFormula_iff hI0, holds_prefAtEqFormula_iff hI0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    exact and_congr Iff.rfl (relPrefCode_congr fun i _ y _ ↦
      ⟨fun ⟨_, haL, ha, hy⟩ ↦ ⟨ha ▸ haL, ha ▸ hy⟩, fun ⟨hl, hy⟩ ↦ ⟨_, hl, rfl, hy⟩⟩)

private def combSCondInnerF (τ : SimpleType) (m : ℕ) : L2Formula 6 0 :=
  bdExLe (fv 5) (bdExLe (pairBoundTerm (fv 2) (.exp2 (.mul (fv 2) (fv 6))))
    (.and (mUnpair1EqFormula (fv 5) (fv 6)) (.and ((yzFormula τ).renameVars (map₅ 0 2 3 6 7))
      (.and ((packCallSFormula m).renameVars (map₄ 3 7 4 5)) (bdExLe (fv 1)
        (.and (prefAtEqFormula (fv 1) (fv 5) (fv 8)) (.lt .zero (fv 8))))))))

private theorem isSigma0_combSCondInnerF (τ : SimpleType) (m : ℕ) :
    (combSCondInnerF τ m).IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (isSigma0_mUnpair1EqFormula _ _)
    (.and ((isSigma0_yzFormula τ).renameVars _) (.and ((isSigma0_packCallSFormula m).renameVars _)
      (.bdExLe _ (.and (isSigma0_prefAtEqFormula _ _ _) (.lt _ _)))))))

private def combSCondF (τ : SimpleType) (m : ℕ) : L2Formula 2 0 :=
  withUnpair (fv 0) (withUnpair (fv 3) (withUnpair (fv 5) (withUnpair (fv 7)
    ((combSCondInnerF τ m).renameVars (map₆ 2 4 6 8 9 1)))))

private theorem isSigma0_combSCondF (τ : SimpleType) (m : ℕ) : (combSCondF τ m).IsSigma0 :=
  isSigma0_withUnpair _ (isSigma0_withUnpair _ (isSigma0_withUnpair _ (isSigma0_withUnpair _
    ((isSigma0_combSCondInnerF τ m).renameVars _))))

private theorem holds_combSCondF_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (τ : SimpleType) (m : ℕ)
    (p q : M₀) :
    (combSCondF τ m).Holds (Fin.snoc (Fin.snoc Fin.elim0 p) q) Fin.elim0 ↔ combSCond τ m p q := by
  have hinner (L ux uy uz tsws q' : M₀) :
      (combSCondInnerF τ m).Holds ![L, ux, uy, uz, tsws, q'] Fin.elim0 ↔
        ∃ uyz ≤ pairBound uy (exp2 (uy * mUnpair1 q')), yzReady τ L uy uz (mUnpair1 q') uyz ∧
          q' = packCall (mUnpair1 q') (Fin.cons (prefTrunc uz (mUnpair1 q'))
            (Fin.cons uyz (fun i : Fin m ↦ prefTrunc (decodeTuple m tsws i) (mUnpair1 q')))) ∧
          0 < prefAt ux q' := by
    rw [vec6_eq_snoc L ux uy uz tsws q']; simp only [combSCondInnerF, holds_bdExLe, holds_and,
      holds_mUnpair1EqFormula_iff hI0, holds_renameVars, holds_prefAtEqFormula_iff hI0, holds_lt,
      eval_pairBoundTerm, eval_exp2, eval_mul, eval_zero, eval_fv, comp_map₅, comp_map₄,
      holds_yzFormula_iff hI0 τ, holds_packCallSFormula_iff hI0 m]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    exact ⟨fun ⟨_, _, uyz, huyz, rfl, hyz, hpack, _, _, rfl, hpos⟩ ↦ ⟨uyz, huyz, hyz, hpack, hpos⟩,
      fun ⟨uyz, huyz, hyz, hpack, hpos⟩ ↦ ⟨mUnpair1 q', mUnpair1_le_self hI0 q', uyz, huyz, rfl,
        hyz, hpack, prefAt ux q', prefAt_le_self hI0 ux q', rfl, hpos⟩⟩
  simp only [combSCondF, holds_withUnpair_iff hI0, holds_renameVars, eval_fv, comp_map₆]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  exact hinner _ _ _ _ _ _

end CombinatorsK

/-- Uniform continuous associator realizing the $\mathsf{S}$ combinator at type
`(σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ` in `ecf hRCA`. -/
noncomputable def combSAssoc (M₀ : Type) [ExpArith M₀] (σ τ ρ : SimpleType) :
    ObjRep M₀ ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) :=
  fun p ↦ minBelowSearch (combSCond τ (arity ρ) p) (mUnpair1 p)
    (fun q ↦ prefAt (mUnpair1 (mUnpair2 p)) q)

section CombinatorsS

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

private theorem combSAssoc_def (σ τ ρ : SimpleType) (p : M₀) :
    (combSAssoc M₀ σ τ ρ : M₀ → M₀) p = minBelowSearch (combSCond τ (arity ρ) p) (mUnpair1 p)
      (fun q ↦ prefAt (mUnpair1 (mUnpair2 p)) q) := rfl

/-- `combSAssoc M₀ σ τ ρ` is coded in $\mathcal{S}$ for all simple types $\sigma, \tau, \rho$. -/
theorem isCodedFun_combSAssoc (hRCA : ModelsRCA0 M₀ 𝒮) (σ τ ρ : SimpleType) :
    IsCodedFun M₀ 𝒮 (combSAssoc M₀ σ τ ρ) :=
  isCodedFun_minBelowSearch_mUnpair1 hRCA (combSCondF τ (arity ρ)) (isSigma0_combSCondF τ (arity ρ))
    combKValF isSigma0_combKValF Fin.elim0 (fun j ↦ Fin.elim0 j) (combSCond τ (arity ρ))
    (holds_combSCondF_iff hRCA.1.1 τ _) (fun p q ↦ prefAt (mUnpair1 (mUnpair2 p)) q)
    (holds_combKValF_iff hRCA.1.1)

private theorem yzReady_sound (hRCA : ModelsRCA0 M₀ 𝒮) {σ τ : SimpleType}
    {y : ObjRep M₀ (σ ⇒ τ)} (hy : AssocRel hRCA (σ ⇒ τ) y y) {z : ObjRep M₀ σ}
    (hz : AssocRel hRCA σ z z) {L L₁ uyz : M₀} (hL₁ : L₁ ≤ L)
    (hready : yzReady τ L (prefCode (y : M₀ → M₀) L) (prefCode (streamRep z) L) L₁ uyz) :
    uyz = prefCode (streamRep (appRep (τ := τ) y z)) L₁ := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; cases τ with
  | base =>
    obtain ⟨qy, hqyL, valy, _, _, hqy, hpy_eq, hpref⟩ := hready
    have hy_rel : HasUniqueAssocVal (y : M₀ → M₀) (streamRep z) := (hy.2.2 z z hz).1
    have hqy' : qy = packCall (mUnpair1 qy) ![prefCode (streamRep z) (mUnpair1 qy)] := by
      nth_rw 1 [hqy]; rw [prefTrunc_prefCode hRCA hz.isCodedFun_stream
        (le_of_lt (lt_of_le_of_lt (mUnpair1_le_self hI0 qy) hqyL))]
    have hpy := prefAt_prefCode hRCA hy.isCodedFun.1 hqyL
    have hev := evalAssocBase_eq_of_pos hy_rel (by
      rw [← hqy', ← hpy, hpy_eq]; exact zero_lt_add_one _)
    rw [← hqy'] at hev
    rw [show valy = evalAssocBase (y : M₀ → M₀) (streamRep z) from
      add_right_cancel' (hpy_eq.symm.trans (hpy.trans hev.symm))] at hpref
    exact (prefCode_eq_of_isPrefCode hI0 hpref).symm
  | arrow τ₁ τ₂ =>
    obtain ⟨_, hrel⟩ := hready
    have hall_a : ∀ i < L₁, appRepArg (prefCode (streamRep z) L) i < L := fun i hi ↦
      let ⟨_, _, ⟨hl, _⟩, _⟩ := hrel.2.1 i hi; hl
    have hagree : ∀ i < L₁, prefAt (prefCode (y : M₀ → M₀) L)
        (appRepArg (prefCode (streamRep z) L) i) = (appRep (τ := τ₁ ⇒ τ₂) y z : M₀ → M₀) i :=
      fun i hi ↦ by
        rw [prefAt_prefCode hRCA hy.isCodedFun.1 (hall_a i hi)]; dsimp only [appRepArg]
        rw [prefTrunc_prefCode hRCA hz.isCodedFun_stream
          (le_trans (le_trans (mUnpair1_le_self hI0 i) hi.le) hL₁)]; rfl
    have hpref_yz := (relPrefCode_iff_isPrefCode (fun i hi ↦ ⟨prefAt (prefCode (y : M₀ → M₀) L)
        (appRepArg (prefCode (streamRep z) L) i), prefAt_le_self hI0 _ _, hall_a i hi, rfl⟩)
      (fun i _ _ ⟨_, heq⟩ ↦ heq.symm)).mp hrel
    exact (prefCode_eq_of_isPrefCode hI0 ⟨hpref_yz.1, fun i hi ↦ (hpref_yz.2.1 i hi).trans
      (hagree i hi), fun K' hK' hall' ↦ hpref_yz.2.2 K' hK' fun i hi ↦
        lt_of_eq_of_lt (hagree i hi) (hall' i hi)⟩).symm

private theorem yzReady_exists (hRCA : ModelsRCA0 M₀ 𝒮) {σ τ : SimpleType}
    {y : ObjRep M₀ (σ ⇒ τ)} (hy : AssocRel hRCA (σ ⇒ τ) y y) {z : ObjRep M₀ σ}
    (hz : AssocRel hRCA σ z z) (L₁ : M₀) : ∃ B : M₀, ∀ L : M₀, B ≤ L → L₁ ≤ L →
      yzReady τ L (prefCode (y : M₀ → M₀) L) (prefCode (streamRep z) L) L₁
        (prefCode (streamRep (appRep (τ := τ) y z)) L₁) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; cases τ with
  | base =>
    have hy_rel : HasUniqueAssocVal (y : M₀ → M₀) (streamRep z) := (hy.2.2 z z hz).1
    obtain ⟨L₂, hL₂⟩ := hy_rel.1; let qy₀ := packCall L₂ ![prefCode (streamRep z) L₂]
    let yz : M₀ := appRep (τ := .base) y z; refine ⟨qy₀ + 1, fun L hBL _ ↦ ?_⟩
    have hqy₀L := lt_of_lt_of_le (ExpArith.lt_add_one qy₀) hBL
    have hL₂_le := le_of_lt (lt_of_le_of_lt (le_packCall_left hI0 L₂ _) hqy₀L)
    have hpy : prefAt (prefCode (y : M₀ → M₀) L) qy₀ = yz + 1 := by
      rw [prefAt_prefCode hRCA hy.isCodedFun.1 hqy₀L]
      exact (evalAssocBase_eq_of_pos hy_rel hL₂).symm
    have hyz_lt : ∀ _ : M₀, yz < exp2 (prefCode (y : M₀ → M₀) L) := fun _ ↦ lt_trans
      (hpy ▸ ExpArith.lt_add_one yz) (lt_of_lt_of_le (prefAt_lt hI0 _ qy₀)
        (exp2_mono (mUnpair1_le_self hI0 _)))
    exact ⟨qy₀, hqy₀L, yz, le_trans le_self_add (hpy ▸ prefAt_le_self hI0 _ qy₀),
      (prefCode_le_pairBound hRCA (isCodedFun_const hRCA.1 yz) (fun i _ ↦ hyz_lt i)).2.2, by
        dsimp only [qy₀]
        rw [mUnpair1_packCall hI0, prefTrunc_prefCode hRCA hz.isCodedFun_stream hL₂_le],
      hpy, prefCode_spec hRCA (isCodedFun_const hRCA.1 yz) L₁⟩
  | arrow τ₁ τ₂ =>
    let argF : L2Formula 2 1 := withUnpair (fv 0) (withUnpair (fv 1) (withUnpair (fv 5)
      (.and (.eq (fv 2) (fv 4)) (.and (.eq (fv 3) (fv 7)) (isPrefCodeFormula 0 (fv 2) (fv 6))))))
    let Sz : Fin 1 → Set M₀ := ![funGraph (streamRep z)]
    have harg_iff : ∀ i a : M₀, argF.Holds (Fin.snoc (Fin.snoc Fin.elim0 i) a) Sz ↔
        mPair (mUnpair1 i) (mPair (prefCode (streamRep z) (mUnpair1 i)) (mUnpair2 i)) = a := by
      intro i a; simp only [argF, holds_withUnpair_iff hI0, eval_fv, holds_and, holds_eq,
        holds_isPrefCodeFormula_iff hI0 0 _ _ _ Sz rfl]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      refine ⟨fun ⟨h1, h2, hpr⟩ ↦ ?_, fun ha ↦ ?_⟩
      · rw [← mPair_mUnpair hI0 a, ← mPair_mUnpair hI0 (mUnpair2 a),
          prefCode_eq_of_isPrefCode hI0 hpr, h1, h2]
      · have h₁ := mPair_injective hI0 (ha.trans (mPair_mUnpair hI0 a).symm)
        have h₂ := mPair_injective hI0 (h₁.2.trans (mPair_mUnpair hI0 (mUnpair2 a)).symm)
        exact ⟨h₁.1, h₂.2, h₂.1 ▸ prefCode_spec hRCA hz.isCodedFun_stream _⟩
    obtain ⟨B, hB⟩ := ModelsISigma.modelsBSigma_one hI0 hRCA.2 argF (L2Formula.IsSigma.of_isSigma0
      (isSigma0_withUnpair _ (isSigma0_withUnpair _ (isSigma0_withUnpair _ (.and (.eq _ _)
        (.and (.eq _ _) (isSigma0_isPrefCodeFormula _ _ _))))))) Fin.elim0 Sz
      (fun j ↦ by fin_cases j; exact hz.isCodedFun_stream) L₁ fun i _ ↦ ⟨_, (harg_iff i _).mpr rfl⟩
    let yzf : M₀ → M₀ := appRep (τ := τ₁ ⇒ τ₂) y z
    have hyzf_cod := (hy.appRep hz).isCodedFun.1; refine ⟨B, fun L hBL hL₁ ↦ ?_⟩
    have hall_a : ∀ i < L₁, appRepArg (prefCode (streamRep z) L) i < L := fun i hi ↦ by
      obtain ⟨a, haB, ha⟩ := hB i hi; dsimp only [appRepArg]
      rw [prefTrunc_prefCode hRCA hz.isCodedFun_stream
        (le_trans (mUnpair1_le_self hI0 i) (le_trans hi.le hL₁)), (harg_iff i a).mp ha]
      exact lt_of_lt_of_le haB hBL
    have hagree : ∀ i < L₁, prefAt (prefCode (y : M₀ → M₀) L)
        (appRepArg (prefCode (streamRep z) L) i) = yzf i := fun i hi ↦ by
      rw [prefAt_prefCode hRCA hy.isCodedFun.1 (hall_a i hi)]; dsimp only [appRepArg]
      rw [prefTrunc_prefCode hRCA hz.isCodedFun_stream
        (le_trans (mUnpair1_le_self hI0 i) (le_trans hi.le hL₁))]; rfl
    have hyz_lt : ∀ i < L₁, yzf i < exp2 (prefCode (y : M₀ → M₀) L) := fun i hi ↦
      hagree i hi ▸ lt_of_lt_of_le (prefAt_lt hI0 _ _) (exp2_mono (mUnpair1_le_self hI0 _))
    exact ⟨(prefCode_le_pairBound hRCA hyzf_cod hyz_lt).2.2, (relPrefCode_iff_isPrefCode
      (fun i hi ↦ ⟨yzf i, hagree i hi ▸ prefAt_le_self hI0 _ _, hall_a i hi, hagree i hi⟩)
      (fun i hi _ hy ↦ hy.2.symm.trans (hagree i hi))).mpr (prefCode_spec hRCA hyzf_cod L₁)⟩

private theorem combSAssoc_eval_aux (hRCA : ModelsRCA0 M₀ 𝒮) {σ τ ρ : SimpleType}
    {x : ObjRep M₀ (σ ⇒ τ ⇒ ρ)} (hx : AssocRel hRCA (σ ⇒ τ ⇒ ρ) x x)
    {y : ObjRep M₀ (σ ⇒ τ)} (hy : AssocRel hRCA (σ ⇒ τ) y y) {z : ObjRep M₀ σ}
    (hz : AssocRel hRCA σ z z) {ws : ArgTuple M₀ ρ} (hws : ArgRel hRCA ws ws) :
    let pen := penultApp (combSAssoc M₀ σ τ ρ) (x, (y, (z, ws)))
    HasUniqueAssocVal pen.1 pen.2 ∧
      evalAssocBase pen.1 pen.2 = appArgs x (z, (appRep (y : M₀ → M₀) z, ws)) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; let s := combSAssoc M₀ σ τ ρ
  let tup : ArgTuple M₀ ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) := (x, (y, (z, ws)))
  let pen := penultApp s tup
  let yz : ObjRep M₀ τ := appRep (y : M₀ → M₀) z; let xt : ArgTuple M₀ (σ ⇒ τ ⇒ ρ) := (z, (yz, ws))
  have hxt_rel : ArgRel hRCA (σ := σ ⇒ τ ⇒ ρ) xt xt := ⟨hz, hy.appRep hz, hws⟩
  have hux := penultApp_rel_of_argRel hx hxt_rel
  have hval_x := (appArgs_eq_evalAssocBase x xt).symm
  have hunpack (L : M₀) : mUnpair1 (packCall L (prefCodeTuple tup L)) = L ∧
      mUnpair1 (mUnpair2 (packCall L (prefCodeTuple tup L))) = prefCode (x : M₀ → M₀) L ∧
      mUnpair1 (mUnpair2 (mUnpair2 (packCall L (prefCodeTuple tup L)))) = prefCode (y : M₀ → M₀) L ∧
      mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 (packCall L (prefCodeTuple tup L))))) =
        prefCode (streamRep z) L ∧
      mUnpair2 (mUnpair2 (mUnpair2 (mUnpair2 (packCall L (prefCodeTuple tup L))))) =
        tupleCode (prefCodeTuple ws L) := by
    let yzws : ArgTuple M₀ ((σ ⇒ τ) ⇒ σ ⇒ ρ) := (y, (z, ws))
    let zws : ArgTuple M₀ (σ ⇒ ρ) := (z, ws); dsimp only [tup]
    rw [packCall_def, tupleCode_prefCodeTuple_cons x yzws L, tupleCode_prefCodeTuple_cons y zws L,
      tupleCode_prefCodeTuple_cons z ws L]; simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0,
      streamRep_arrow]; exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  have hpos_eq : ∀ L, 0 < pen.1 (packCall L ![prefCode pen.2 L]) →
      pen.1 (packCall L ![prefCode pen.2 L]) = appArgs x xt + 1 := by
    intro L hL; erw [penultApp_packCall hI0] at hL ⊢; dsimp only [s] at hL ⊢
    erw [combSAssoc_def] at hL ⊢
    obtain ⟨q, hqL, hcond, _, hval⟩ := minBelowSearch_pos_spec hL
    obtain ⟨hL_eq, hux_eq, huy_eq, huz_eq, hts_eq⟩ := hunpack L; rw [hL_eq] at hqL
    dsimp only [combSCond] at hcond; rw [hL_eq, hux_eq, huy_eq, huz_eq, hts_eq] at hcond
    rw [hux_eq] at hval ⊢; obtain ⟨uyz, _, hready, hq_eq, hpos⟩ := hcond
    have hL₁_le := le_of_lt (lt_of_le_of_lt (mUnpair1_le_self hI0 q) hqL)
    have hq' : q = packCall (mUnpair1 q) (prefCodeTuple xt (mUnpair1 q)) := by
      nth_rw 1 [hq_eq]; rw [prefTrunc_prefCode hRCA hz.isCodedFun_stream hL₁_le,
        yzReady_sound hRCA hy hz hL₁_le hready, decodeTuple_tupleCode hI0,
        prefTrunc_prefCodeTuple hRCA hws hL₁_le]; rfl
    rw [hval]; rw [prefAt_prefCode hRCA hx.isCodedFun.1 hqL] at hpos ⊢; rw [hq'] at hpos ⊢
    erw [← penultApp_packCall hI0 x xt (mUnpair1 q)] at hpos ⊢
    exact (evalAssocBase_eq_of_pos hux.1 hpos).symm.trans (congrArg (· + 1) hval_x)
  obtain ⟨L₁, hL₁⟩ := hux.1.1; rw [penultApp_packCall hI0 x xt L₁] at hL₁
  obtain ⟨B, hB⟩ := yzReady_exists hRCA hy hz L₁; let q₀ := packCall L₁ (prefCodeTuple xt L₁)
  let L := q₀ + B + 1; have hq₀L : q₀ < L := lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)
  have hL₁_le := le_of_lt (lt_of_le_of_lt (le_packCall_left hI0 L₁ _) hq₀L)
  have hready := hB L (le_of_lt (lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _))) hL₁_le
  have huyz_bd : prefCode (streamRep yz) L₁ ≤
      pairBound (prefCode (y : M₀ → M₀) L) (exp2 (prefCode (y : M₀ → M₀) L * L₁)) := by
    cases τ with
    | base => obtain ⟨_, _, _, _, hbd, _⟩ := hready; exact hbd
    | arrow _ _ => exact hready.1
  have hcond_q₀ : combSCond τ (arity ρ) (packCall L (prefCodeTuple tup L)) q₀ := by
    obtain ⟨hL_eq, hux_eq, huy_eq, huz_eq, hts_eq⟩ := hunpack L
    dsimp only [combSCond]; rw [hL_eq, hux_eq, huy_eq, huz_eq, hts_eq]
    have hLq₀ : mUnpair1 q₀ = L₁ := mUnpair1_packCall hI0 L₁ _
    refine ⟨prefCode (streamRep yz) L₁, hLq₀ ▸ huyz_bd, hLq₀ ▸ hready, ?_,
      by rwa [prefAt_prefCode hRCA hx.isCodedFun.1 hq₀L]⟩
    rw [hLq₀, prefTrunc_prefCode hRCA hz.isCodedFun_stream hL₁_le, decodeTuple_tupleCode hI0,
      prefTrunc_prefCodeTuple hRCA hws hL₁_le]; rfl
  have hpos_L : 0 < pen.1 (packCall L ![prefCode pen.2 L]) := by
    erw [penultApp_packCall hI0]; dsimp only [s]; erw [combSAssoc_def]
    exact minBelowSearch_pos_of_exists hI0 (combSCondF τ (arity ρ))
      (isSigma0_combSCondF τ (arity ρ)) (Fin.snoc Fin.elim0 (packCall L (prefCodeTuple tup L)))
      Fin.elim0 (fun j ↦ Fin.elim0 j) (holds_combSCondF_iff hI0 τ (arity ρ) _)
      ⟨q₀, by rw [(hunpack L).1]; exact hq₀L, hcond_q₀⟩ fun _ h ↦ h.choose_spec.2.2.2
  exact hasUniqueAssocVal_eval_of_const hpos_L hpos_eq

/-- `combSAssoc M₀ σ τ ρ` is self-related at type `(σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ`. -/
theorem assocRel_combSAssoc (hRCA : ModelsRCA0 M₀ 𝒮) (σ τ ρ : SimpleType) :
    AssocRel hRCA ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) (combSAssoc M₀ σ τ ρ) (combSAssoc M₀ σ τ ρ) := by
  have hcod := isCodedFun_combSAssoc hRCA σ τ ρ
  refine assocRel_of_penultApp (f₁ := combSAssoc M₀ σ τ ρ) (f₂ := combSAssoc M₀ σ τ ρ)
    hcod hcod fun ⟨x₁, y₁, z₁, ws₁⟩ ⟨x₂, y₂, z₂, ws₂⟩ ⟨hx, hy, hz, hws⟩ ↦ ?_
  obtain ⟨hu1, he1⟩ := combSAssoc_eval_aux hRCA (hx.trans hx.symm) (hy.trans hy.symm)
    (hz.trans hz.symm) (argTuple_self_left hws)
  obtain ⟨hu2, he2⟩ := combSAssoc_eval_aux hRCA (hx.symm.trans hx) (hy.symm.trans hy)
    (hz.symm.trans hz) (argTuple_self_right hws)
  have hxt : ArgRel hRCA (σ := σ ⇒ τ ⇒ ρ) (z₁, (appRep (y₁ : M₀ → M₀) z₁, ws₁))
      (z₂, (appRep (y₂ : M₀ → M₀) z₂, ws₂)) := ⟨hz, hy.appRep hz, hws⟩
  have hax : appArgs x₁ (z₁, (appRep (y₁ : M₀ → M₀) z₁, ws₁)) =
      appArgs x₂ (z₂, (appRep (y₂ : M₀ → M₀) z₂, ws₂)) :=
    (appArgs_eq_evalAssocBase x₁ _).trans ((penultApp_rel_of_argRel hx hxt).2.2.trans
      (appArgs_eq_evalAssocBase x₂ _).symm)
  exact ⟨hu1, hu2, he1.trans (hax.trans he2.symm)⟩

end CombinatorsS

/-- Kohlenbach's continuous associate model `ecf hRCA` is combinatorially complete
(`HasCombinators`) over any model of $\mathsf{RCA}_0$. -/
theorem ecf_hasCombinators {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮) :
    (ecf hRCA).HasCombinators := by
  refine ⟨fun σ τ ↦ ⟨⟦⟨combKAssoc M₀ σ τ, assocRel_combKAssoc hRCA σ τ⟩⟧, fun x y ↦ ?_⟩,
    fun σ τ ρ ↦ ⟨⟦⟨combSAssoc M₀ σ τ ρ, assocRel_combSAssoc hRCA σ τ ρ⟩⟧, fun x y z ↦ ?_⟩⟩
  · induction x using Quotient.ind with | _ x₀ => induction y using Quotient.ind with | _ y₀ =>
    rcases x₀ with ⟨xRep, hx⟩; rcases y₀ with ⟨yRep, hy⟩; cases σ with
    | base =>
      apply (ecf hRCA).toNat_inj.mp; rw [ecf_app_mk, ecf_app_mk]
      exact (combKAssoc_base_eval hRCA τ xRep yRep).2
    | arrow σ₁ σ₂ =>
      refine ecf_ext_appArgs hRCA fun ws hws ↦ ?_
      rw [ecf_app_mk, ecf_app_mk, ecfAppArgs_mk hRCA _ _ ws hws, ecfAppArgs_mk hRCA xRep hx ws hws]
      erw [appArgs_eq_evalAssocBase (combKAssoc M₀ (σ₁ ⇒ σ₂) τ) (xRep, (yRep, ws))]
      exact (combKAssoc_arrow_eval hRCA τ hx yRep hws).2
  · induction x using Quotient.ind with | _ x₀ => induction y using Quotient.ind with | _ y₀ =>
    induction z using Quotient.ind with | _ z₀ =>
      rcases x₀ with ⟨xRep, hx⟩; rcases y₀ with ⟨yRep, hy⟩; rcases z₀ with ⟨zRep, hz⟩
      refine ecf_ext_appArgs hRCA fun ws hws ↦ ?_
      rw [ecf_app_mk, ecf_app_mk, ecf_app_mk, ecfAppArgs_mk hRCA _ _ ws hws,
        ecf_app_mk, ecf_app_mk, ecf_app_mk, ecfAppArgs_mk hRCA _ _ ws hws]
      erw [appArgs_eq_evalAssocBase (combSAssoc M₀ σ τ ρ) (xRep, (yRep, (zRep, ws)))]
      exact (combSAssoc_eval_aux hRCA hx hy hz hws).2

end PaperLib.TypeStructure
