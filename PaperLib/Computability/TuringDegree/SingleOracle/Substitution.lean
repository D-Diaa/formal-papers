module

public import TauCeti.Computability.SingleOracle.Padding
public import TauCeti.Computability.SingleOracle.Recursion

/-!
# Syntactic Tree Metrics, Query-Free Programs, and Oracle Substitution

This module develops syntactic complexity metrics, primitive-recursive structural recursion,
query-free program semantics, and syntactic oracle substitution on single-oracle partial recursive
codes (`TauCeti.Oracle.Single.Code`):

- Syntactic node count (`PaperLib.Oracle.Single.Code.size`), syntactic `.oracle` leaf multiplicity
  (`PaperLib.Oracle.Single.Code.oracleCount`), the syntactic query-free predicate
  (`PaperLib.Oracle.Single.Code.IsQueryFree`) with decidability instance, and partial projection to
  ordinary Mathlib partial recursive codes (`PaperLib.Oracle.Single.Code.toPartrecCode?`).
- Uniform primitive-recursive structural recursion (`PaperLib.Oracle.Single.Code.primrec_recOn`),
  derived from strong recursion on Gödel numbers and primitive-recursive case analysis, together
  with primitive recursiveness of `size`, `oracleCount`, `toPartrecCode?`, and `IsQueryFree`.
- Oracle-independent evaluation, partial recursiveness, zero bounded-run use, and stage-use
  vanishing for query-free programs, alongside explicit non-vacuity and dead-oracle separation
  witnesses (`PaperLib.Oracle.Single.Code.deadOracleCode`) distinguishing syntactic
  `.oracle`-freedom from semantic zero query use.
- Syntactic oracle substitution (`PaperLib.Oracle.Single.Code.substOracle`), its monoid laws with
  identity `oracle`, multiplicative action on `oracleCount`, primitive recursiveness, unconditional
  partial-oracle semantic adequacy (`eval O (substOracle c d) = eval (eval O d) c`), compatibility
  with `curry` and `pad`, and finitary bounded-run use transfer
  (`PaperLib.Oracle.Single.Code.exists_evaln_substOracle_of_evaln`).

## Main definitions

- `PaperLib.Oracle.Single.Code.size`, `PaperLib.Oracle.Single.Code.oracleCount`,
  `PaperLib.Oracle.Single.Code.IsQueryFree`, `PaperLib.Oracle.Single.Code.toPartrecCode?`:
  syntactic tree size, `.oracle` leaf count, decidable query-free predicate, and partial retraction
  onto `Nat.Partrec.Code`.
- `PaperLib.Oracle.Single.Code.deadOracleCode`: dead-branch separation witness containing `.oracle`
  while having semantic use `0`.
- `PaperLib.Oracle.Single.Code.substOracle`: syntactic oracle substitution replacing every `.oracle`
  leaf in `c` with program `d`.

## Main results

- `PaperLib.Oracle.Single.Code.primrec_recOn`, `PaperLib.Oracle.Single.Code.primrec_size`,
  `PaperLib.Oracle.Single.Code.primrec_oracleCount`,
  `PaperLib.Oracle.Single.Code.primrec_toPartrecCode?`,
  `PaperLib.Oracle.Single.Code.primrecPred_isQueryFree`: primitive-recursive structural recursor on
  `Code` and primitive recursiveness of syntactic metrics and query-free recognition.
- `PaperLib.Oracle.Single.Code.eval_eq_of_toPartrecCode?_eq_some`,
  `PaperLib.Oracle.Single.Code.IsQueryFree.exists_partrecCode`,
  `PaperLib.Oracle.Single.Code.IsQueryFree.eval_eq`,
  `PaperLib.Oracle.Single.Code.IsQueryFree.partrec_eval`,
  `PaperLib.Oracle.Single.Code.IsQueryFree.use_eq_zero_of_evaln`,
  `PaperLib.Oracle.Single.Code.IsQueryFree.stageUse_eq_zero`,
  `PaperLib.Oracle.Single.Code.IsQueryFree.evaln_congr`: query-free semantics, zero-use persistence,
  and syntactic-versus-semantic query-freedom separation.
- `PaperLib.Oracle.Single.Code.substOracle_oracle_right`,
  `PaperLib.Oracle.Single.Code.substOracle_assoc`,
  `PaperLib.Oracle.Single.Code.oracleCount_substOracle`,
  `PaperLib.Oracle.Single.Code.isQueryFree_substOracle_iff`,
  `PaperLib.Oracle.Single.Code.primrec₂_substOracle`,
  `PaperLib.Oracle.Single.Code.eval_substOracle`,
  `PaperLib.Oracle.Single.Code.eval_substOracle_curry`,
  `PaperLib.Oracle.Single.Code.eval_substOracle_pad`,
  `PaperLib.Oracle.Single.Code.exists_evaln_substOracle_of_evaln`: monoid and multiplicity laws,
  unconditional partial-oracle adequacy, parameter/padding commutation, and bounded-run use
  transfer.

## References

- [A. M. Turing, *Systems of Logic Based on Ordinals*][turing_1939] (Proc. London Math. Soc., 1939,
  DOI: 10.1112/plms/s2-45.1.161).
- [S. C. Kleene, *Recursive Predicates and Quantifiers*][kleene_1943] (Trans. Amer. Math. Soc.,
  1943, DOI: 10.1090/s0002-9947-1943-0007371-8).
- [S. C. Kleene and E. L. Post, *The Upper Semi-Lattice of Degrees of Recursive
  Unsolvability*][kleene_post_1954] (Ann. of Math., 1954, DOI: 10.2307/1969708).
- [R. I. Soare, *Recursively Enumerable Sets and Degrees*][soare1987] (Springer-Verlag, 1987,
  DOI: 10.1007/978-3-662-02460-7).
- [P. Odifreddi, *Classical Recursion Theory*][odifreddi1989] (Elsevier, 1989,
  ISBN: 9780444872951).
- [R. I. Soare, *Turing Computability: Theory and Applications*][soare_2016] (Springer-Verlag,
  2016, DOI: 10.1007/978-3-642-31933-4).
-/

public section

namespace PaperLib.Oracle.Single.Code

open TauCeti.Oracle.Single TauCeti.Oracle.Single.Code

/-! ### Syntactic tree metrics and query-free programs -/

section Metrics

/-- Syntactic node count of a single-oracle program tree: `1` on basic instructions (`zero`,
`succ`, `left`, `right`, `oracle`), `1 + size cf + size cg` on binary combinators (`pair`, `comp`,
`prec`), and `1 + size cf` on unbounded search (`rfind'`). -/
def size (c : Code) : ℕ :=
  match c with
  | zero | succ | left | right | oracle => 1
  | pair cf cg | comp cf cg | prec cf cg => 1 + size cf + size cg
  | rfind' cf => 1 + size cf

/-- Structural recursion characterization of `PaperLib.Oracle.Single.Code.size`. -/
theorem size_def (c : Code) :
    size c = Code.recOn c 1 1 1 1 1
      (fun _ _ hf hg ↦ 1 + hf + hg)
      (fun _ _ hf hg ↦ 1 + hf + hg)
      (fun _ _ hf hg ↦ 1 + hf + hg)
      (fun _ hf ↦ 1 + hf) := by
  induction c <;> simp_all [size]

/-- The syntactic size of `zero` is `1`. -/
@[simp, grind =] theorem size_zero : size zero = 1 := (rfl)

/-- The syntactic size of `succ` is `1`. -/
@[simp, grind =] theorem size_succ : size succ = 1 := (rfl)

/-- The syntactic size of `left` is `1`. -/
@[simp, grind =] theorem size_left : size left = 1 := (rfl)

/-- The syntactic size of `right` is `1`. -/
@[simp, grind =] theorem size_right : size right = 1 := (rfl)

/-- The syntactic size of `oracle` is `1`. -/
@[simp, grind =] theorem size_oracle : size oracle = 1 := (rfl)

/-- The syntactic size of `pair cf cg` is `1 + size cf + size cg`. -/
@[simp, grind =] theorem size_pair (cf cg : Code) :
    size (pair cf cg) = 1 + size cf + size cg := (rfl)

/-- The syntactic size of `comp cf cg` is `1 + size cf + size cg`. -/
@[simp, grind =] theorem size_comp (cf cg : Code) :
    size (comp cf cg) = 1 + size cf + size cg := (rfl)

/-- The syntactic size of `prec cf cg` is `1 + size cf + size cg`. -/
@[simp, grind =] theorem size_prec (cf cg : Code) :
    size (prec cf cg) = 1 + size cf + size cg := (rfl)

/-- The syntactic size of `rfind' cf` is `1 + size cf`. -/
@[simp, grind =] theorem size_rfind' (cf : Code) : size (rfind' cf) = 1 + size cf := (rfl)

/-- Every single-oracle program has strictly positive syntactic tree size. -/
theorem size_pos (c : Code) : 0 < size c := by
  cases c <;>
    simp only [size_zero, size_succ, size_left, size_right, size_oracle, size_pair, size_comp,
      size_prec, size_rfind'] <;>
    omega

/-- The syntactic tree size of any program is nonzero. -/
theorem size_ne_zero (c : Code) : size c ≠ 0 :=
  (size_pos c).ne'

/-- Left subprogram size bound for `pair`. -/
theorem lt_size_pair_left (cf cg : Code) : size cf < size (pair cf cg) := by
  simp only [size_pair]; omega

/-- Right subprogram size bound for `pair`. -/
theorem lt_size_pair_right (cf cg : Code) : size cg < size (pair cf cg) := by
  simp only [size_pair]; omega

/-- Left subprogram size bound for `comp`. -/
theorem lt_size_comp_left (cf cg : Code) : size cf < size (comp cf cg) := by
  simp only [size_comp]; omega

/-- Right subprogram size bound for `comp`. -/
theorem lt_size_comp_right (cf cg : Code) : size cg < size (comp cf cg) := by
  simp only [size_comp]; omega

/-- Base subprogram size bound for `prec`. -/
theorem lt_size_prec_left (cf cg : Code) : size cf < size (prec cf cg) := by
  simp only [size_prec]; omega

/-- Step subprogram size bound for `prec`. -/
theorem lt_size_prec_right (cf cg : Code) : size cg < size (prec cf cg) := by
  simp only [size_prec]; omega

/-- Body subprogram size bound for `rfind'`. -/
theorem lt_size_rfind' (cf : Code) : size cf < size (rfind' cf) := by
  simp only [size_rfind']; omega

/-- Number of syntactic `.oracle` leaf occurrences in a single-oracle program tree. -/
def oracleCount (c : Code) : ℕ :=
  match c with
  | zero | succ | left | right => 0
  | oracle => 1
  | pair cf cg | comp cf cg | prec cf cg => oracleCount cf + oracleCount cg
  | rfind' cf => oracleCount cf

/-- Structural recursion characterization of `PaperLib.Oracle.Single.Code.oracleCount`. -/
theorem oracleCount_def (c : Code) :
    oracleCount c = Code.recOn c 0 0 0 0 1
      (fun _ _ hf hg ↦ hf + hg)
      (fun _ _ hf hg ↦ hf + hg)
      (fun _ _ hf hg ↦ hf + hg)
      (fun _ hf ↦ hf) := by
  induction c <;> simp_all [oracleCount]

/-- The oracle leaf count of `zero` is `0`. -/
@[simp, grind =] theorem oracleCount_zero : oracleCount zero = 0 := (rfl)

/-- The oracle leaf count of `succ` is `0`. -/
@[simp, grind =] theorem oracleCount_succ : oracleCount succ = 0 := (rfl)

/-- The oracle leaf count of `left` is `0`. -/
@[simp, grind =] theorem oracleCount_left : oracleCount left = 0 := (rfl)

/-- The oracle leaf count of `right` is `0`. -/
@[simp, grind =] theorem oracleCount_right : oracleCount right = 0 := (rfl)

/-- The oracle leaf count of `oracle` is `1`. -/
@[simp, grind =] theorem oracleCount_oracle : oracleCount oracle = 1 := (rfl)

/-- The oracle leaf count of `pair cf cg` is `oracleCount cf + oracleCount cg`. -/
@[simp, grind =] theorem oracleCount_pair (cf cg : Code) :
    oracleCount (pair cf cg) = oracleCount cf + oracleCount cg := (rfl)

/-- The oracle leaf count of `comp cf cg` is `oracleCount cf + oracleCount cg`. -/
@[simp, grind =] theorem oracleCount_comp (cf cg : Code) :
    oracleCount (comp cf cg) = oracleCount cf + oracleCount cg := (rfl)

/-- The oracle leaf count of `prec cf cg` is `oracleCount cf + oracleCount cg`. -/
@[simp, grind =] theorem oracleCount_prec (cf cg : Code) :
    oracleCount (prec cf cg) = oracleCount cf + oracleCount cg := (rfl)

/-- The oracle leaf count of `rfind' cf` is `oracleCount cf`. -/
@[simp, grind =] theorem oracleCount_rfind' (cf : Code) :
    oracleCount (rfind' cf) = oracleCount cf := (rfl)

/-- The number of `.oracle` leaves in any program is bounded above by its syntactic node count. -/
theorem oracleCount_le_size (c : Code) : oracleCount c ≤ size c := by
  induction c <;>
    simp only [oracleCount_zero, oracleCount_succ, oracleCount_left, oracleCount_right,
      oracleCount_oracle, oracleCount_pair, oracleCount_comp, oracleCount_prec,
      oracleCount_rfind', size_zero, size_succ, size_left, size_right, size_oracle, size_pair,
      size_comp, size_prec, size_rfind'] <;>
    omega

/-- Syntactic query-freedom of a single-oracle program: no `.oracle` instruction occurs anywhere
in its syntax tree. -/
def IsQueryFree (c : Code) : Prop :=
  match c with
  | zero | succ | left | right => True
  | oracle => False
  | pair cf cg | comp cf cg | prec cf cg => IsQueryFree cf ∧ IsQueryFree cg
  | rfind' cf => IsQueryFree cf

/-- Structural recursion characterization of `PaperLib.Oracle.Single.Code.IsQueryFree`. -/
theorem isQueryFree_def (c : Code) :
    IsQueryFree c ↔ Code.recOn c True True True True False
      (fun _ _ hf hg ↦ hf ∧ hg)
      (fun _ _ hf hg ↦ hf ∧ hg)
      (fun _ _ hf hg ↦ hf ∧ hg)
      (fun _ hf ↦ hf) := by
  induction c <;> simp_all [IsQueryFree]

/-- `zero` is syntactically query-free. -/
@[simp, grind .] theorem isQueryFree_zero : IsQueryFree zero := trivial

/-- `succ` is syntactically query-free. -/
@[simp, grind .] theorem isQueryFree_succ : IsQueryFree succ := trivial

/-- `left` is syntactically query-free. -/
@[simp, grind .] theorem isQueryFree_left : IsQueryFree left := trivial

/-- `right` is syntactically query-free. -/
@[simp, grind .] theorem isQueryFree_right : IsQueryFree right := trivial

/-- `oracle` is not syntactically query-free. -/
@[simp, grind .] theorem not_isQueryFree_oracle : ¬ IsQueryFree oracle := not_false

/-- `pair cf cg` is syntactically query-free iff both `cf` and `cg` are query-free. -/
@[simp, grind =] theorem isQueryFree_pair {cf cg : Code} :
    IsQueryFree (pair cf cg) ↔ IsQueryFree cf ∧ IsQueryFree cg := Iff.rfl

/-- `comp cf cg` is syntactically query-free iff both `cf` and `cg` are query-free. -/
@[simp, grind =] theorem isQueryFree_comp {cf cg : Code} :
    IsQueryFree (comp cf cg) ↔ IsQueryFree cf ∧ IsQueryFree cg := Iff.rfl

/-- `prec cf cg` is syntactically query-free iff both `cf` and `cg` are query-free. -/
@[simp, grind =] theorem isQueryFree_prec {cf cg : Code} :
    IsQueryFree (prec cf cg) ↔ IsQueryFree cf ∧ IsQueryFree cg := Iff.rfl

/-- `rfind' cf` is syntactically query-free iff `cf` is query-free. -/
@[simp, grind =] theorem isQueryFree_rfind' {cf : Code} :
    IsQueryFree (rfind' cf) ↔ IsQueryFree cf := Iff.rfl

/-- A single-oracle program is syntactically query-free if and only if its `.oracle` leaf count is
zero. -/
theorem isQueryFree_iff_oracleCount_eq_zero {c : Code} :
    IsQueryFree c ↔ oracleCount c = 0 := by
  induction c <;> simp_all

/-- Structural decidability of `PaperLib.Oracle.Single.Code.IsQueryFree`. -/
instance instDecidablePredIsQueryFree : DecidablePred IsQueryFree :=
  fun c ↦ decidable_of_iff (oracleCount c = 0) isQueryFree_iff_oracleCount_eq_zero.symm

/-- Partial projection from single-oracle programs to ordinary partial recursive codes
(`Nat.Partrec.Code`), returning `none` if and only if `.oracle` occurs in the syntax tree. -/
def toPartrecCode? (c : Code) : Option Nat.Partrec.Code :=
  match c with
  | zero => some .zero
  | succ => some .succ
  | left => some .left
  | right => some .right
  | oracle => none
  | pair cf cg => (toPartrecCode? cf).bind fun pf ↦ (toPartrecCode? cg).map fun pg ↦ .pair pf pg
  | comp cf cg => (toPartrecCode? cf).bind fun pf ↦ (toPartrecCode? cg).map fun pg ↦ .comp pf pg
  | prec cf cg => (toPartrecCode? cf).bind fun pf ↦ (toPartrecCode? cg).map fun pg ↦ .prec pf pg
  | rfind' cf => (toPartrecCode? cf).map .rfind'

/-- Structural recursion characterization of `PaperLib.Oracle.Single.Code.toPartrecCode?`. -/
theorem toPartrecCode?_def (c : Code) :
    toPartrecCode? c = Code.recOn c
      (some .zero) (some .succ) (some .left) (some .right) none
      (fun _ _ hf hg ↦ hf.bind fun pf ↦ hg.map fun pg ↦ .pair pf pg)
      (fun _ _ hf hg ↦ hf.bind fun pf ↦ hg.map fun pg ↦ .comp pf pg)
      (fun _ _ hf hg ↦ hf.bind fun pf ↦ hg.map fun pg ↦ .prec pf pg)
      (fun _ hf ↦ hf.map .rfind') := by
  induction c <;> simp_all [toPartrecCode?]

/-- Projection of `zero` yields `some Nat.Partrec.Code.zero`. -/
@[simp, grind =] theorem toPartrecCode?_zero : toPartrecCode? zero = some .zero := (rfl)

/-- Projection of `succ` yields `some Nat.Partrec.Code.succ`. -/
@[simp, grind =] theorem toPartrecCode?_succ : toPartrecCode? succ = some .succ := (rfl)

/-- Projection of `left` yields `some Nat.Partrec.Code.left`. -/
@[simp, grind =] theorem toPartrecCode?_left : toPartrecCode? left = some .left := (rfl)

/-- Projection of `right` yields `some Nat.Partrec.Code.right`. -/
@[simp, grind =] theorem toPartrecCode?_right : toPartrecCode? right = some .right := (rfl)

/-- Projection of `oracle` fails and returns `none`. -/
@[simp, grind =] theorem toPartrecCode?_oracle : toPartrecCode? oracle = none := (rfl)

/-- Projection of `pair cf cg` lifts `Nat.Partrec.Code.pair` across the projections of `cf` and
`cg`. -/
@[simp, grind =] theorem toPartrecCode?_pair (cf cg : Code) :
    toPartrecCode? (pair cf cg) =
      (toPartrecCode? cf).bind fun pf ↦ (toPartrecCode? cg).map fun pg ↦ .pair pf pg := (rfl)

/-- Projection of `comp cf cg` lifts `Nat.Partrec.Code.comp` across the projections of `cf` and
`cg`. -/
@[simp, grind =] theorem toPartrecCode?_comp (cf cg : Code) :
    toPartrecCode? (comp cf cg) =
      (toPartrecCode? cf).bind fun pf ↦ (toPartrecCode? cg).map fun pg ↦ .comp pf pg := (rfl)

/-- Projection of `prec cf cg` lifts `Nat.Partrec.Code.prec` across the projections of `cf` and
`cg`. -/
@[simp, grind =] theorem toPartrecCode?_prec (cf cg : Code) :
    toPartrecCode? (prec cf cg) =
      (toPartrecCode? cf).bind fun pf ↦ (toPartrecCode? cg).map fun pg ↦ .prec pf pg := (rfl)

/-- Projection of `rfind' cf` maps `Nat.Partrec.Code.rfind'` over the projection of `cf`. -/
@[simp, grind =] theorem toPartrecCode?_rfind' (cf : Code) :
    toPartrecCode? (rfind' cf) = (toPartrecCode? cf).map .rfind' := (rfl)

/-- Projection to `Nat.Partrec.Code` succeeds if and only if the program is syntactically
query-free. -/
theorem isSome_toPartrecCode?_iff {c : Code} :
    (toPartrecCode? c).isSome = true ↔ IsQueryFree c := by
  induction c <;> simp_all [Option.isSome_iff_exists, Option.bind_eq_some_iff]

/-- Projection to `Nat.Partrec.Code` returns `none` if and only if the program contains at least
one syntactic `.oracle` leaf. -/
theorem eq_none_toPartrecCode?_iff {c : Code} :
    toPartrecCode? c = none ↔ ¬ IsQueryFree c := by
  rw [← Option.not_isSome_iff_eq_none, isSome_toPartrecCode?_iff]

end Metrics

/-! ### Primitive-recursive structural recursion -/

section PrimrecRec

open Encodable Denumerable

private theorem primrec_recOn_step₂ {α σ : Type*} [Primcodable α] [Primcodable σ]
    {op : α → Code → Code → σ → σ → σ}
    (hop : Primrec fun x : α × Code × Code × σ × σ ↦ op x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    Primrec₂ fun (p : α × List σ) (cs : Code × Code) ↦
      p.2[encode cs.1]?.bind fun sf ↦ p.2[encode cs.2]?.map fun sg ↦ op p.1 cs.1 cs.2 sf sg := by
  dsimp only [Primrec₂]
  have hIH : Primrec fun x : (α × List σ) × Code × Code ↦ x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hcf : Primrec fun x : (α × List σ) × Code × Code ↦ x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hcg : Primrec fun x : (α × List σ) × Code × Code ↦ x.2.2 :=
    Primrec.snd.comp Primrec.snd
  refine Primrec.option_bind (Primrec.list_getElem?.comp hIH (Primrec.encode.comp hcf)) <| .mk <|
    Primrec.option_map
      (Primrec.list_getElem?.comp (hIH.comp Primrec.fst)
        (Primrec.encode.comp (hcg.comp Primrec.fst))) <| .mk <|
    hop.comp <| (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair <|
      (hcf.comp (Primrec.fst.comp Primrec.fst)).pair <|
      (hcg.comp (Primrec.fst.comp Primrec.fst)).pair <|
      (Primrec.snd.comp Primrec.fst).pair Primrec.snd

private theorem recOn_table_lookup₂ {α σ : Type*} (F : α → Code → σ) (a : α) (n : ℕ)
    {cf cg : Code} (hlf : encode cf < n) (hlg : encode cg < n) (op : Code → Code → σ → σ → σ) :
    ((List.range n).map fun m ↦ F a (ofNat Code m))[encode cf]?.bind
      (fun sf ↦ ((List.range n).map fun m ↦ F a (ofNat Code m))[encode cg]?.map
        fun sg ↦ op cf cg sf sg) = some (op cf cg (F a cf) (F a cg)) := by
  simp [hlf, hlg]

/-- Structural recursion on single-oracle programs `Code` is primitive recursive uniformly in a
parameter `a : α`. -/
theorem primrec_recOn {α σ : Type*} [Primcodable α] [Primcodable σ] {c : α → Code}
    (hc : Primrec c) {z s l r o : α → σ} (hz : Primrec z) (hs : Primrec s) (hl : Primrec l)
    (hr : Primrec r) (ho : Primrec o)
    {pr : α → Code → Code → σ → σ → σ}
    (hpr : Primrec fun a : α × Code × Code × σ × σ ↦ pr a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {co : α → Code → Code → σ → σ → σ}
    (hco : Primrec fun a : α × Code × Code × σ × σ ↦ co a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {pc : α → Code → Code → σ → σ → σ}
    (hpc : Primrec fun a : α × Code × Code × σ × σ ↦ pc a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {rf : α → Code → σ → σ}
    (hrf : Primrec fun a : α × Code × σ ↦ rf a.1 a.2.1 a.2.2) :
    Primrec fun a ↦
      Code.recOn (motive := fun _ ↦ σ) (c a) (z a) (s a) (l a) (r a) (o a)
        (pr a) (co a) (pc a) (rf a) := by
  let F (a : α) (d : Code) : σ :=
    Code.recOn (motive := fun _ ↦ σ) d (z a) (s a) (l a) (r a) (o a) (pr a) (co a) (pc a) (rf a)
  let G (a : α) (IH : List σ) : Option σ :=
    Code.casesOn (motive := fun _ ↦ Option σ) (ofNat Code IH.length)
      (some (z a)) (some (s a)) (some (l a)) (some (r a)) (some (o a))
      (fun cf cg ↦ IH[encode cf]?.bind fun sf ↦ IH[encode cg]?.map fun sg ↦ pr a cf cg sf sg)
      (fun cf cg ↦ IH[encode cf]?.bind fun sf ↦ IH[encode cg]?.map fun sg ↦ co a cf cg sf sg)
      (fun cf cg ↦ IH[encode cf]?.bind fun sf ↦ IH[encode cg]?.map fun sg ↦ pc a cf cg sf sg)
      (fun cf ↦ IH[encode cf]?.map fun sf ↦ rf a cf sf)
  have hG : Primrec₂ G := .mk <|
    primrec_casesOn ((Primrec.ofNat Code).comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.option_some.comp (hz.comp Primrec.fst))
      (Primrec.option_some.comp (hs.comp Primrec.fst))
      (Primrec.option_some.comp (hl.comp Primrec.fst))
      (Primrec.option_some.comp (hr.comp Primrec.fst))
      (Primrec.option_some.comp (ho.comp Primrec.fst))
      (primrec_recOn_step₂ hpr) (primrec_recOn_step₂ hco) (primrec_recOn_step₂ hpc)
      (.mk <| Primrec.option_map
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)) <| .mk <|
        hrf.comp <| (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair <|
          (Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  have hrec : Primrec₂ fun a n ↦ F a (ofNat Code n) :=
    Primrec.nat_strong_rec (fun a n ↦ F a (ofNat Code n)) hG fun a n ↦ by
      dsimp only [G]
      rw [List.length_map, List.length_range]
      cases hd : ofNat Code n with
      | zero | succ | left | right | oracle => rfl
      | pair cf cg =>
        have hn : encode (pair cf cg) = n := hd ▸ encode_ofNat n
        exact recOn_table_lookup₂ F a n (hn ▸ (encode_lt_pair cf cg).1)
          (hn ▸ (encode_lt_pair cf cg).2) (pr a)
      | comp cf cg =>
        have hn : encode (comp cf cg) = n := hd ▸ encode_ofNat n
        exact recOn_table_lookup₂ F a n (hn ▸ (encode_lt_comp cf cg).1)
          (hn ▸ (encode_lt_comp cf cg).2) (co a)
      | prec cf cg =>
        have hn : encode (prec cf cg) = n := hd ▸ encode_ofNat n
        exact recOn_table_lookup₂ F a n (hn ▸ (encode_lt_prec cf cg).1)
          (hn ▸ (encode_lt_prec cf cg).2) (pc a)
      | rfind' cf =>
        have hn : encode (rfind' cf) = n := hd ▸ encode_ofNat n
        have hlf : encode cf < n := hn ▸ encode_lt_rfind' cf
        simp [hlf, F]
  exact (hrec.comp Primrec.id (Primrec.encode.comp hc)).of_eq fun a ↦ by simp [F]

private theorem primrec_recOn_tail₂ {α σ : Type*} [Primcodable α] [Primcodable σ] {f : σ → σ → σ}
    (hf : Primrec₂ f) :
    Primrec fun a : α × Code × Code × σ × σ ↦ f a.2.2.2.1 a.2.2.2.2 :=
  hf.comp (Primrec.fst.comp <| Primrec.snd.comp <| Primrec.snd.comp Primrec.snd)
    (Primrec.snd.comp <| Primrec.snd.comp <| Primrec.snd.comp Primrec.snd)

/-- Syntactic tree size `PaperLib.Oracle.Single.Code.size` is primitive recursive. -/
theorem primrec_size : Primrec size := by
  have hbin : Primrec₂ fun m n : ℕ ↦ 1 + m + n :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) Primrec.fst) Primrec.snd
  refine (primrec_recOn (c := id) Primrec.id
    (Primrec.const 1) (Primrec.const 1) (Primrec.const 1) (Primrec.const 1) (Primrec.const 1)
    (pr := fun _ _ _ hf hg ↦ 1 + hf + hg) (primrec_recOn_tail₂ hbin)
    (co := fun _ _ _ hf hg ↦ 1 + hf + hg) (primrec_recOn_tail₂ hbin)
    (pc := fun _ _ _ hf hg ↦ 1 + hf + hg) (primrec_recOn_tail₂ hbin)
    (rf := fun _ _ hf ↦ 1 + hf)
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd))).of_eq fun c ↦ by
      induction c <;> simp_all

/-- Oracle leaf multiplicity `PaperLib.Oracle.Single.Code.oracleCount` is primitive recursive. -/
theorem primrec_oracleCount : Primrec oracleCount :=
  (primrec_recOn (c := id) Primrec.id
    (Primrec.const 0) (Primrec.const 0) (Primrec.const 0) (Primrec.const 0) (Primrec.const 1)
    (pr := fun _ _ _ hf hg ↦ hf + hg) (primrec_recOn_tail₂ Primrec.nat_add)
    (co := fun _ _ _ hf hg ↦ hf + hg) (primrec_recOn_tail₂ Primrec.nat_add)
    (pc := fun _ _ _ hf hg ↦ hf + hg) (primrec_recOn_tail₂ Primrec.nat_add)
    (rf := fun _ _ hf ↦ hf) (Primrec.snd.comp Primrec.snd)).of_eq fun c ↦ by
      induction c <;> simp_all

private theorem primrec₂_optionLift₂ {f : Nat.Partrec.Code → Nat.Partrec.Code → Nat.Partrec.Code}
    (hf : Primrec₂ f) :
    Primrec₂ fun (x y : Option Nat.Partrec.Code) ↦ x.bind fun pf ↦ y.map fun pg ↦ f pf pg :=
  .mk <| Primrec.option_bind Primrec.fst <| .mk <|
    Primrec.option_map (Primrec.snd.comp Primrec.fst) <| .mk <|
      hf.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

/-- Partial projection `PaperLib.Oracle.Single.Code.toPartrecCode?` onto ordinary partial recursive
codes is primitive recursive. -/
theorem primrec_toPartrecCode? : Primrec toPartrecCode? :=
  (primrec_recOn (c := id) Primrec.id
    (Primrec.const (some .zero))
    (Primrec.const (some .succ))
    (Primrec.const (some .left))
    (Primrec.const (some .right))
    (Primrec.const none)
    (pr := fun _ _ _ hf hg ↦ hf.bind fun pf ↦ hg.map fun pg ↦ .pair pf pg)
    (primrec_recOn_tail₂ (primrec₂_optionLift₂ Nat.Partrec.Code.primrec₂_pair))
    (co := fun _ _ _ hf hg ↦ hf.bind fun pf ↦ hg.map fun pg ↦ .comp pf pg)
    (primrec_recOn_tail₂ (primrec₂_optionLift₂ Nat.Partrec.Code.primrec₂_comp))
    (pc := fun _ _ _ hf hg ↦ hf.bind fun pf ↦ hg.map fun pg ↦ .prec pf pg)
    (primrec_recOn_tail₂ (primrec₂_optionLift₂ Nat.Partrec.Code.primrec₂_prec))
    (rf := fun _ _ hf ↦ hf.map .rfind')
    (Primrec.option_map (Primrec.snd.comp Primrec.snd)
      (Nat.Partrec.Code.primrec_rfind'.comp Primrec.snd).to₂)).of_eq fun c ↦ by
    induction c <;> simp_all

/-- Syntactic query-freedom `PaperLib.Oracle.Single.Code.IsQueryFree` is a primitive-recursive
predicate on `Code`. -/
theorem primrecPred_isQueryFree : PrimrecPred IsQueryFree :=
  (Primrec.eq.comp primrec_oracleCount (Primrec.const 0)).of_eq fun _ ↦
    isQueryFree_iff_oracleCount_eq_zero.symm

end PrimrecRec

/-! ### Query-free semantics, zero bounded-run use, and dead-branch separation -/

section QueryFreeSemantics

/-- Whenever `toPartrecCode? c = some p`, the single-oracle program `c` computes `p.eval`
relative to every partial oracle `O`. -/
theorem eval_eq_of_toPartrecCode?_eq_some {c : Code} {p : Nat.Partrec.Code}
    (h : toPartrecCode? c = some p) (O : ℕ →. ℕ) :
    eval O c = p.eval := by
  induction c generalizing p with
  | zero =>
    obtain rfl : .zero = p := by simpa using h
    exact funext eval_zero
  | succ =>
    obtain rfl : .succ = p := by simpa using h
    exact funext eval_succ
  | left =>
    obtain rfl : .left = p := by simpa using h
    exact funext eval_left
  | right =>
    obtain rfl : .right = p := by simpa using h
    exact funext eval_right
  | oracle => simp at h
  | pair cf cg ihf ihg =>
    obtain ⟨pf, hpf, pg, hpg, rfl⟩ : ∃ pf, toPartrecCode? cf = some pf ∧
        ∃ pg, toPartrecCode? cg = some pg ∧ .pair pf pg = p := by
      simpa [Option.bind_eq_some_iff] using h
    exact funext fun n ↦ by simp [Nat.Partrec.Code.eval, ihf hpf, ihg hpg]
  | comp cf cg ihf ihg =>
    obtain ⟨pf, hpf, pg, hpg, rfl⟩ : ∃ pf, toPartrecCode? cf = some pf ∧
        ∃ pg, toPartrecCode? cg = some pg ∧ .comp pf pg = p := by
      simpa [Option.bind_eq_some_iff] using h
    exact funext fun n ↦ by simp [Nat.Partrec.Code.eval, ihf hpf, ihg hpg]
  | prec cf cg ihf ihg =>
    obtain ⟨pf, hpf, pg, hpg, rfl⟩ : ∃ pf, toPartrecCode? cf = some pf ∧
        ∃ pg, toPartrecCode? cg = some pg ∧ .prec pf pg = p := by
      simpa [Option.bind_eq_some_iff] using h
    refine funext fun n ↦ ?_
    rw [← Nat.pair_unpair n]
    generalize n.unpair.1 = a, n.unpair.2 = m
    induction m with
    | zero => simp [Nat.Partrec.Code.eval, ihf hpf]
    | succ m ihm =>
      have hrhs : (Nat.Partrec.Code.prec pf pg).eval (Nat.pair a (m + 1)) =
          (Nat.Partrec.Code.prec pf pg).eval (Nat.pair a m) >>=
            fun i ↦ pg.eval (Nat.pair a (Nat.pair m i)) := by
        simp [Nat.Partrec.Code.eval, Nat.unpaired]
      rw [eval_prec_succ, hrhs, ihm, ihg hpg]
  | rfind' cf ihf =>
    obtain ⟨pf, hpf, rfl⟩ : ∃ pf, toPartrecCode? cf = some pf ∧ .rfind' pf = p := by
      simpa using h
    refine funext fun n ↦ ?_
    rw [← Nat.pair_unpair n, eval_rfind', ihf hpf]
    simp [Nat.Partrec.Code.eval, Nat.unpaired]

/-- Every syntactically query-free single-oracle program projects to an ordinary code
`p : Nat.Partrec.Code` whose evaluation agrees with `eval O c` for every partial oracle `O`. -/
theorem IsQueryFree.exists_partrecCode {c : Code} (hc : IsQueryFree c) :
    ∃ p : Nat.Partrec.Code, toPartrecCode? c = some p ∧ ∀ O, eval O c = p.eval := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (isSome_toPartrecCode?_iff.2 hc)
  exact ⟨p, hp, eval_eq_of_toPartrecCode?_eq_some hp⟩

/-- Syntactically query-free programs compute the same partial function relative to any two partial
oracles. -/
theorem IsQueryFree.eval_eq {c : Code} (hc : IsQueryFree c) (O₁ O₂ : ℕ →. ℕ) :
    eval O₁ c = eval O₂ c := by
  obtain ⟨p, -, hp⟩ := hc.exists_partrecCode
  rw [hp O₁, hp O₂]

/-- Relative to any partial oracle `O`, a syntactically query-free program computes a partial
recursive function. -/
theorem IsQueryFree.partrec_eval {c : Code} (hc : IsQueryFree c) (O : ℕ →. ℕ) :
    Nat.Partrec (eval O c) := by
  obtain ⟨p, -, hp⟩ := hc.exists_partrecCode
  rw [hp O]
  exact Nat.Partrec.Code.exists_code.2 ⟨p, rfl⟩

/-- Every successful bounded evaluation run of a syntactically query-free program has query use
`0`. -/
theorem IsQueryFree.use_eq_zero_of_evaln {c : Code} (hc : IsQueryFree c) {σ : ℕ → Option ℕ}
    {k n : ℕ} {d : Halt} (h : evaln σ k c n = some d) :
    d.use = 0 := by
  induction k generalizing c n d with
  | zero => simp at h
  | succ k ihk =>
    induction c generalizing n d with
    | zero => obtain ⟨-, rfl⟩ := evaln_succ_zero_eq_some.1 h; rfl
    | succ => obtain ⟨-, rfl⟩ := evaln_succ_succ_eq_some.1 h; rfl
    | left => obtain ⟨-, rfl⟩ := evaln_succ_left_eq_some.1 h; rfl
    | right => obtain ⟨-, rfl⟩ := evaln_succ_right_eq_some.1 h; rfl
    | oracle => exact False.elim (not_isQueryFree_oracle hc)
    | pair cf cg ihf ihg =>
      obtain ⟨-, df, dg, hdf, hdg, rfl⟩ := evaln_succ_pair_eq_some.1 h
      simp [ihf hc.1 hdf, ihg hc.2 hdg]
    | comp cf cg ihf ihg =>
      obtain ⟨-, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 h
      simp [ihg hc.2 hdg, ihf hc.1 hdf]
    | prec cf cg ihf ihg =>
      rw [← Nat.pair_unpair n] at h
      generalize n.unpair.1 = a, n.unpair.2 = m at h
      cases m with
      | zero => exact ihf hc.1 (evaln_succ_prec_zero_eq_some.1 h).2
      | succ y =>
        obtain ⟨-, di, d', hdi, hd', rfl⟩ := evaln_succ_prec_succ_eq_some.1 h
        simp [ihk hc hdi, ihg hc.2 hd']
    | rfind' cf ihf =>
      rw [← Nat.pair_unpair n] at h
      obtain ⟨-, dx, hdx, ⟨-, rfl⟩ | ⟨-, d', hd', rfl⟩⟩ := evaln_succ_rfind'_eq_some.1 h
      · exact ihf hc (d := dx) hdx
      · simp [ihf hc (d := dx) hdx, ihk hc hd']

/-- The stage use of a syntactically query-free program is identically `0` at every fuel, input,
and oracle-answer table. -/
theorem IsQueryFree.stageUse_eq_zero {c : Code} (hc : IsQueryFree c) (σ : ℕ → Option ℕ)
    (k n : ℕ) :
    stageUse σ k c n = 0 := by
  cases h : evaln σ k c n with
  | none => exact stageUse_eq_zero_of_evaln_eq_none h
  | some d => exact (stageUse_eq_of_evaln_eq_some h).trans (hc.use_eq_zero_of_evaln h)

/-- Bounded evaluation of a syntactically query-free program is independent of the supplied
oracle-answer table, preserving failure as well as halting output and use. -/
theorem IsQueryFree.evaln_congr {c : Code} (hc : IsQueryFree c) (σ τ : ℕ → Option ℕ) (k n : ℕ) :
    evaln σ k c n = evaln τ k c n := by
  refine Option.ext fun d ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact evaln_eq_some_of_use_eq_zero τ h (hc.use_eq_zero_of_evaln h)
  · exact evaln_eq_some_of_use_eq_zero σ h (hc.use_eq_zero_of_evaln h)

/-- Positive non-vacuity witness for `PaperLib.Oracle.Single.Code.IsQueryFree` on the nontrivial
carrier `Code`. -/
theorem exists_isQueryFree : ∃ c : Code, IsQueryFree c :=
  ⟨zero, isQueryFree_zero⟩

/-- Negative non-vacuity witness for `PaperLib.Oracle.Single.Code.IsQueryFree` on the nontrivial
carrier `Code`. -/
theorem exists_not_isQueryFree : ∃ c : Code, ¬ IsQueryFree c :=
  ⟨oracle, not_isQueryFree_oracle⟩

/-- Active nonzero-use witness: running `oracle` at fuel `1` on input `0` against constant `0`
answers halts with output `0` and strictly positive query use `1`. -/
theorem evaln_oracle_one_zero :
    evaln (fun _ ↦ some 0) 1 oracle 0 = some ⟨0, 1⟩ :=
  evaln_succ_oracle_eq_some.2 ⟨le_rfl, 0, rfl, rfl⟩

/-- Dead-branch separation witness: a program containing `.oracle` in the unreachable step branch
of primitive recursion evaluated at recursion depth `0`. -/
def deadOracleCode : Code :=
  comp (prec zero oracle) (pair zero zero)

/-- Definitional expansion of `PaperLib.Oracle.Single.Code.deadOracleCode`. -/
theorem deadOracleCode_def : deadOracleCode = comp (prec zero oracle) (pair zero zero) := (rfl)

/-- `deadOracleCode` is not syntactically query-free because `.oracle` occurs in its step
subprogram. -/
@[simp, grind .]
theorem not_isQueryFree_deadOracleCode : ¬ IsQueryFree deadOracleCode := by
  simp [deadOracleCode]

/-- `deadOracleCode` computes the constant zero function on every input relative to every partial
oracle `O`, including nowhere-defined oracles. -/
@[simp]
theorem eval_deadOracleCode (O : ℕ →. ℕ) (x : ℕ) :
    eval O deadOracleCode x = Part.some 0 := by
  rw [deadOracleCode_def, eval_comp]
  exact Part.bind_eq_some_iff.2 ⟨Nat.pair 0 0, by simp [Seq.seq], by simp⟩

/-- Every successful bounded evaluation run of `deadOracleCode` has query use `0`, demonstrating
that semantic zero use strictly generalizes syntactic query-freedom `IsQueryFree`. -/
theorem use_eq_zero_of_evaln_deadOracleCode {σ : ℕ → Option ℕ} {k n : ℕ} {d : Halt}
    (h : evaln σ k deadOracleCode n = some d) :
    d.use = 0 := by
  cases k with
  | zero => simp at h
  | succ k =>
    rw [deadOracleCode_def] at h
    obtain ⟨-, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 h
    obtain ⟨-, df₁, df₂, hdf₁, hdf₂, rfl⟩ := evaln_succ_pair_eq_some.1 hdg
    obtain ⟨-, rfl⟩ := evaln_succ_zero_eq_some.1 hdf₁
    obtain ⟨-, rfl⟩ := evaln_succ_zero_eq_some.1 hdf₂
    obtain ⟨-, hdf0⟩ := evaln_succ_prec_zero_eq_some.1 hdf
    obtain ⟨-, rfl⟩ := evaln_succ_zero_eq_some.1 hdf0
    rfl

/-- The stage use of `deadOracleCode` vanishes at every fuel, input, and oracle-answer table. -/
theorem stageUse_deadOracleCode_eq_zero (σ : ℕ → Option ℕ) (k n : ℕ) :
    stageUse σ k deadOracleCode n = 0 := by
  cases h : evaln σ k deadOracleCode n with
  | none => exact stageUse_eq_zero_of_evaln_eq_none h
  | some d => exact (stageUse_eq_of_evaln_eq_some h).trans (use_eq_zero_of_evaln_deadOracleCode h)

end QueryFreeSemantics

/-! ### Syntactic oracle substitution -/

section SubstOracle

/-- Syntactic oracle substitution: `substOracle c d` replaces every `.oracle` leaf in `c` with the
program `d`, leaving all other basic instructions and combinator structure intact. -/
def substOracle (c d : Code) : Code :=
  match c with
  | zero => zero
  | succ => succ
  | left => left
  | right => right
  | oracle => d
  | pair cf cg => pair (substOracle cf d) (substOracle cg d)
  | comp cf cg => comp (substOracle cf d) (substOracle cg d)
  | prec cf cg => prec (substOracle cf d) (substOracle cg d)
  | rfind' cf => rfind' (substOracle cf d)

/-- Structural recursion characterization of `PaperLib.Oracle.Single.Code.substOracle`. -/
theorem substOracle_def (c d : Code) :
    substOracle c d = Code.recOn c zero succ left right d
      (fun _ _ hf hg ↦ pair hf hg)
      (fun _ _ hf hg ↦ comp hf hg)
      (fun _ _ hf hg ↦ prec hf hg)
      (fun _ hf ↦ rfind' hf) := by
  induction c <;> simp_all [substOracle]

/-- Substituting into `zero` leaves `zero` unchanged. -/
@[simp, grind =] theorem substOracle_zero (d : Code) : substOracle zero d = zero := (rfl)

/-- Substituting into `succ` leaves `succ` unchanged. -/
@[simp, grind =] theorem substOracle_succ (d : Code) : substOracle succ d = succ := (rfl)

/-- Substituting into `left` leaves `left` unchanged. -/
@[simp, grind =] theorem substOracle_left (d : Code) : substOracle left d = left := (rfl)

/-- Substituting into `right` leaves `right` unchanged. -/
@[simp, grind =] theorem substOracle_right (d : Code) : substOracle right d = right := (rfl)

/-- Substituting `d` into `oracle` produces `d`. -/
@[simp, grind =] theorem substOracle_oracle (d : Code) : substOracle oracle d = d := (rfl)

/-- Substitution distributes over `pair`. -/
@[simp, grind =] theorem substOracle_pair (cf cg d : Code) :
    substOracle (pair cf cg) d = pair (substOracle cf d) (substOracle cg d) := (rfl)

/-- Substitution distributes over `comp`. -/
@[simp, grind =] theorem substOracle_comp (cf cg d : Code) :
    substOracle (comp cf cg) d = comp (substOracle cf d) (substOracle cg d) := (rfl)

/-- Substitution distributes over `prec`. -/
@[simp, grind =] theorem substOracle_prec (cf cg d : Code) :
    substOracle (prec cf cg) d = prec (substOracle cf d) (substOracle cg d) := (rfl)

/-- Substitution distributes over `rfind'`. -/
@[simp, grind =] theorem substOracle_rfind' (cf d : Code) :
    substOracle (rfind' cf) d = rfind' (substOracle cf d) := (rfl)

/-- Right identity law for syntactic oracle substitution: replacing `.oracle` with `oracle` leaves
every program unchanged. -/
@[simp, grind =]
theorem substOracle_oracle_right (c : Code) : substOracle c oracle = c := by
  induction c <;> simp_all

/-- Associativity of syntactic oracle substitution, making `(Code, substOracle, oracle)` a
syntactic monoid. -/
theorem substOracle_assoc (c d e : Code) :
    substOracle (substOracle c d) e = substOracle c (substOracle d e) := by
  induction c <;> simp_all

/-- Oracle substitution acts multiplicatively on `.oracle` leaf counts. -/
@[simp, grind =]
theorem oracleCount_substOracle (c d : Code) :
    oracleCount (substOracle c d) = oracleCount c * oracleCount d := by
  induction c <;> simp_all [Nat.add_mul]

/-- Exact additive tree-size balance under syntactic oracle substitution, replacing each of the
`oracleCount c` `.oracle` leaves of size `1` by a copy of `d` of size `size d`. -/
theorem size_substOracle_add_oracleCount (c d : Code) :
    size (substOracle c d) + oracleCount c = size c + oracleCount c * size d := by
  induction c with
  | zero | succ | left | right => simp
  | oracle =>
    simp only [substOracle_oracle, oracleCount_oracle, size_oracle, one_mul]
    omega
  | pair cf cg ihf ihg =>
    simp only [substOracle_pair, size_pair, oracleCount_pair, Nat.add_mul]
    omega
  | comp cf cg ihf ihg =>
    simp only [substOracle_comp, size_comp, oracleCount_comp, Nat.add_mul]
    omega
  | prec cf cg ihf ihg =>
    simp only [substOracle_prec, size_prec, oracleCount_prec, Nat.add_mul]
    omega
  | rfind' cf ihf =>
    simp only [substOracle_rfind', size_rfind', oracleCount_rfind']
    omega

/-- Syntactic oracle substitution never decreases program tree size. -/
theorem le_size_substOracle (c d : Code) : size c ≤ size (substOracle c d) := by
  have hbal := size_substOracle_add_oracleCount c d
  have hmul : oracleCount c * 1 ≤ oracleCount c * size d :=
    Nat.mul_le_mul_left (oracleCount c) (size_pos d)
  omega

/-- Substituting any oracle implementation into a syntactically query-free program leaves that
program syntactically unchanged. -/
theorem IsQueryFree.substOracle_eq_left {c : Code} (hc : IsQueryFree c) (d : Code) :
    substOracle c d = c := by
  induction c <;> simp_all

/-- A substituted program `substOracle c d` is syntactically query-free if and only if either `c`
or `d` is syntactically query-free. -/
@[simp, grind =]
theorem isQueryFree_substOracle_iff {c d : Code} :
    IsQueryFree (substOracle c d) ↔ IsQueryFree c ∨ IsQueryFree d := by
  simp only [isQueryFree_iff_oracleCount_eq_zero, oracleCount_substOracle, mul_eq_zero]

/-- Syntactic oracle substitution `PaperLib.Oracle.Single.Code.substOracle` is primitive recursive
in both programs. -/
theorem primrec₂_substOracle : Primrec₂ substOracle :=
  .mk <| (primrec_recOn (c := Prod.fst) Primrec.fst
    (Primrec.const zero)
    (Primrec.const succ)
    (Primrec.const left)
    (Primrec.const right)
    Primrec.snd
    (pr := fun _ _ _ ↦ pair) (primrec_recOn_tail₂ primrec₂_pair)
    (co := fun _ _ _ ↦ comp) (primrec_recOn_tail₂ primrec₂_comp)
    (pc := fun _ _ _ ↦ prec) (primrec_recOn_tail₂ primrec₂_prec)
    (rf := fun _ _ ↦ rfind')
    (primrec_rfind'.comp (Primrec.snd.comp Primrec.snd))).of_eq fun ⟨c, d⟩ ↦ by
      induction c <;> simp_all

/-- **Unconditional semantic adequacy of oracle substitution.** For every partial oracle
`O : ℕ →. ℕ` and every pair of programs `c, d : Code`, evaluating `substOracle c d` relative to `O`
computes the exact partial function obtained by evaluating `c` relative to the partial oracle
`eval O d`. -/
@[simp]
theorem eval_substOracle (O : ℕ →. ℕ) (c d : Code) :
    eval O (substOracle c d) = eval (eval O d) c := by
  induction c with
  | zero | succ | left | right | oracle =>
    exact funext fun n ↦ by simp
  | pair cf cg ihf ihg =>
    exact funext fun n ↦ by simp [ihf, ihg]
  | comp cf cg ihf ihg =>
    exact funext fun n ↦ by simp [ihf, ihg]
  | prec cf cg ihf ihg =>
    rw [substOracle_prec]
    refine funext fun n ↦ ?_
    rw [← Nat.pair_unpair n]
    generalize n.unpair.1 = a, n.unpair.2 = m
    induction m with
    | zero => simp [ihf]
    | succ m ihm => rw [eval_prec_succ, eval_prec_succ, ihm, ihg]
  | rfind' cf ihf =>
    rw [substOracle_rfind']
    refine funext fun n ↦ ?_
    rw [← Nat.pair_unpair n, eval_rfind', eval_rfind', ihf]

/-- Semantic commutation of syntactic oracle substitution with parameter specialization `curry` for
every partial oracle `O`. -/
theorem eval_substOracle_curry (O : ℕ →. ℕ) (c d : Code) (a x : ℕ) :
    eval O (substOracle (curry c a) d) x = eval O (curry (substOracle c d) a) x := by
  rw [eval_substOracle, eval_curry, eval_curry, eval_substOracle]

/-- Semantic commutation of syntactic oracle substitution with injective program padding `pad` for
every partial oracle `O`. -/
theorem eval_substOracle_pad (O : ℕ →. ℕ) (c d : Code) (n x : ℕ) :
    eval O (substOracle (pad c n) d) x = eval O (pad (substOracle c d) n) x := by
  rw [eval_substOracle, eval_pad, eval_pad, eval_substOracle]

/-- **Bounded-run use transfer under oracle substitution.** If a run of `c` on `x` against answers
`τ` halts with record `r`, and every answer `τ z = some y` below `r.use` is computed by a halting
run of `d` on `z` against answers `σ` with use at most `B`, then `substOracle c d` halts on `x`
against `σ` at some fuel with the same output `r.output` and use at most `B`. -/
theorem exists_evaln_substOracle_of_evaln {σ τ : ℕ → Option ℕ} {k x B : ℕ} {c d : Code}
    {r : Halt} (hr : evaln τ k c x = some r)
    (hd : ∀ z < r.use, ∀ y, τ z = some y →
      ∃ kz rz, evaln σ kz d z = some rz ∧ rz.output = y ∧ rz.use ≤ B) :
    ∃ k' r', evaln σ k' (substOracle c d) x = some r' ∧ r'.output = r.output ∧ r'.use ≤ B := by
  induction k generalizing c x r with
  | zero => simp at hr
  | succ k ihk =>
    induction c generalizing x r with
    | zero =>
      obtain ⟨-, rfl⟩ := evaln_succ_zero_eq_some.1 hr
      exact ⟨x + 1, ⟨0, 0⟩, evaln_succ_zero_eq_some.2 ⟨le_rfl, rfl⟩, rfl, Nat.zero_le B⟩
    | succ =>
      obtain ⟨-, rfl⟩ := evaln_succ_succ_eq_some.1 hr
      exact ⟨x + 1, ⟨x + 1, 0⟩, evaln_succ_succ_eq_some.2 ⟨le_rfl, rfl⟩, rfl, Nat.zero_le B⟩
    | left =>
      obtain ⟨-, rfl⟩ := evaln_succ_left_eq_some.1 hr
      exact ⟨x + 1, ⟨x.unpair.1, 0⟩, evaln_succ_left_eq_some.2 ⟨le_rfl, rfl⟩, rfl, Nat.zero_le B⟩
    | right =>
      obtain ⟨-, rfl⟩ := evaln_succ_right_eq_some.1 hr
      exact ⟨x + 1, ⟨x.unpair.2, 0⟩, evaln_succ_right_eq_some.2 ⟨le_rfl, rfl⟩, rfl, Nat.zero_le B⟩
    | oracle =>
      obtain ⟨-, y, hy, rfl⟩ := evaln_succ_oracle_eq_some.1 hr
      exact hd x (Nat.lt_succ_self x) y hy
    | pair cf cg ihf ihg =>
      obtain ⟨-, df, dg, hdf, hdg, rfl⟩ := evaln_succ_pair_eq_some.1 hr
      obtain ⟨kf, rf, hrf, houtf, husef⟩ :=
        ihf hdf fun z hz ↦ hd z (lt_of_lt_of_le hz (le_max_left _ _))
      obtain ⟨kg, rg, hrg, houtg, huseg⟩ :=
        ihg hdg fun z hz ↦ hd z (lt_of_lt_of_le hz (le_max_right _ _))
      refine ⟨max x (max kf kg) + 1, ⟨Nat.pair rf.output rg.output, max rf.use rg.use⟩,
        evaln_succ_pair_eq_some.2 ⟨le_max_left _ _, rf, rg,
          evaln_mono (by omega) hrf, evaln_mono (by omega) hrg, rfl⟩,
        by simp [houtf, houtg], max_le husef huseg⟩
    | comp cf cg ihf ihg =>
      obtain ⟨-, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 hr
      obtain ⟨kg, rg, hrg, houtg, huseg⟩ :=
        ihg hdg fun z hz ↦ hd z (lt_of_lt_of_le hz (le_max_left _ _))
      obtain ⟨kf, rf, hrf, houtf, husef⟩ :=
        ihf hdf fun z hz ↦ hd z (lt_of_lt_of_le hz (le_max_right _ _))
      refine ⟨max x (max kg kf) + 1, ⟨rf.output, max rg.use rf.use⟩,
        evaln_succ_comp_eq_some.2 ⟨le_max_left _ _, rg, rf,
          evaln_mono (by omega) hrg, houtg.symm ▸ evaln_mono (by omega) hrf, rfl⟩,
        houtf, max_le huseg husef⟩
    | prec cf cg ihf ihg =>
      rw [← Nat.pair_unpair x] at hr ⊢
      generalize x.unpair.1 = a, x.unpair.2 = m at hr ⊢
      cases m with
      | zero =>
        obtain ⟨-, hdf⟩ := evaln_succ_prec_zero_eq_some.1 hr
        obtain ⟨kf, rf, hrf, houtf, husef⟩ := ihf hdf hd
        exact ⟨max (Nat.pair a 0) kf + 1, rf,
          evaln_succ_prec_zero_eq_some.2 ⟨le_max_left _ _, evaln_mono (by omega) hrf⟩,
          houtf, husef⟩
      | succ y =>
        obtain ⟨-, di, d', hdi, hd', rfl⟩ := evaln_succ_prec_succ_eq_some.1 hr
        obtain ⟨ki, ri, hri, houti, husei⟩ :=
          ihk hdi fun z hz ↦ hd z (lt_of_lt_of_le hz (le_max_left _ _))
        obtain ⟨kg, rg, hrg, houtg, huseg⟩ :=
          ihg hd' fun z hz ↦ hd z (lt_of_lt_of_le hz (le_max_right _ _))
        refine ⟨max (Nat.pair a (y + 1)) (max ki kg) + 1,
          ⟨rg.output, max ri.use rg.use⟩,
          evaln_succ_prec_succ_eq_some.2 ⟨le_max_left _ _, ri, rg,
            evaln_mono (by omega) hri, houti.symm ▸ evaln_mono (by omega) hrg, rfl⟩,
          houtg, max_le husei huseg⟩
    | rfind' cf ihf =>
      rw [← Nat.pair_unpair x] at hr ⊢
      obtain ⟨-, dx, hdx, ⟨hx0, rfl⟩ | ⟨hx0, d', hd', rfl⟩⟩ := evaln_succ_rfind'_eq_some.1 hr
      · obtain ⟨kx, rx, hrx, houtx, husex⟩ := ihf hdx hd
        exact ⟨max (Nat.pair x.unpair.1 x.unpair.2) kx + 1, ⟨x.unpair.2, rx.use⟩,
          evaln_succ_rfind'_eq_some.2 ⟨le_max_left _ _, rx, evaln_mono (by omega) hrx,
            Or.inl ⟨houtx.trans hx0, rfl⟩⟩, rfl, husex⟩
      · obtain ⟨kx, rx, hrx, houtx, husex⟩ :=
          ihf hdx fun z hz ↦ hd z (lt_of_lt_of_le hz (le_max_left _ _))
        obtain ⟨k', r', hr', houtr', huser'⟩ :=
          ihk hd' fun z hz ↦ hd z (lt_of_lt_of_le hz (le_max_right _ _))
        refine ⟨max (Nat.pair x.unpair.1 x.unpair.2) (max kx k') + 1,
          ⟨r'.output, max rx.use r'.use⟩,
          evaln_succ_rfind'_eq_some.2 ⟨le_max_left _ _, rx, evaln_mono (by omega) hrx,
            Or.inr ⟨houtx.symm ▸ hx0, r', evaln_mono (by omega) hr', rfl⟩⟩,
          houtr', max_le husex huser'⟩

/-- Specialization of bounded-run transfer to a syntactically query-free substituted program `d`:
every simulated query to `d` has use `0`, so the composite run `substOracle c d` halts with use
`0`. -/
theorem IsQueryFree.exists_evaln_substOracle_of_evaln {σ τ : ℕ → Option ℕ} {k x : ℕ} {c d : Code}
    {r : Halt} (hqf : IsQueryFree d) (hr : evaln τ k c x = some r)
    (hd : ∀ z < r.use, ∀ y, τ z = some y → ∃ kz rz, evaln σ kz d z = some rz ∧ rz.output = y) :
    ∃ k' r', evaln σ k' (substOracle c d) x = some r' ∧ r'.output = r.output ∧ r'.use = 0 := by
  obtain ⟨k', r', hr', hout, huse⟩ :=
    PaperLib.Oracle.Single.Code.exists_evaln_substOracle_of_evaln (B := 0) hr fun z hz y hy ↦ by
      obtain ⟨kz, rz, hrz, hy'⟩ := hd z hz y hy
      exact ⟨kz, rz, hrz, hy', Nat.le_zero.2 (hqf.use_eq_zero_of_evaln hrz)⟩
  exact ⟨k', r', hr', hout, Nat.le_zero.1 huse⟩

end SubstOracle

end PaperLib.Oracle.Single.Code
