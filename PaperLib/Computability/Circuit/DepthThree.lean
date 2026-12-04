module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Monotone.Defs
import CslibFrontier.Computability.Circuit.Boolean.AltFormula

/-!
# Depth-Three Formulas and Monotone Conjunctive Normal Forms

Textbook definitions and basic structural properties of conjunctive normal form (CNF) formulas,
monotone CNF formulas, and depth-three (`OR ∘ AND ∘ OR`) Boolean formulas on `n` variables, built
on top of `Cslib.BooleanFunction` and `Cslib.Logic.PL.CNF`.

A depth-three formula is represented as a list of CNF formulas evaluated disjunctively, and its
size is the sum of the clause counts of its constituent CNF formulas (equivalently, the number of
bottom-layer `OR` gates in the formula tree). All results in this module are proved under standard
Lean axioms.

## Main definitions

* `PaperLib.Circuit.IsMonotoneClause`: a clause containing only positive literals.
* `PaperLib.Circuit.IsMonotoneCNF`: a CNF formula whose clauses are all monotone.
* `PaperLib.Circuit.DepthThreeFormula`: a depth-three `OR ∘ AND ∘ OR` formula
  (`List (CNF (Fin n))`).
* `PaperLib.Circuit.DepthThreeFormula.eval`, `PaperLib.Circuit.DepthThreeFormula.size`,
  `PaperLib.Circuit.DepthThreeFormula.IsMonotone`: evaluation, size, and monotonicity of depth-three
  formulas.
* `PaperLib.Circuit.minCNFSize`, `PaperLib.Circuit.minMonotoneCNFSize`: minimum CNF and monotone CNF
  sizes computing a Boolean function.
* `PaperLib.Circuit.minDepthThreeSize`, `PaperLib.Circuit.minMonotoneDepthThreeSize`: minimum
  depth-three and monotone depth-three formula sizes computing a Boolean function.

## Main results

* `PaperLib.Circuit.exists_monotoneCNF_eval_eq_of_monotone`: Quine's theorem (1954): any CNF
  computing a monotone Boolean function can be turned into a monotone CNF of no larger size
  computing the same function.
* `PaperLib.Circuit.minMonotoneCNFSize_eq_minCNFSize`: for every monotone Boolean function, the
  minimum monotone CNF size equals the minimum CNF size.
* `PaperLib.Circuit.minDepthThreeSize_le_minMonotoneDepthThreeSize`: nonmonotone depth-three formula
  size is at most monotone depth-three formula size for monotone functions.
* `PaperLib.Circuit.minDepthThreeSize_pos_iff`,
  `PaperLib.Circuit.minMonotoneDepthThreeSize_pos_iff`: a Boolean function has positive depth-three
  formula size if and only if it is nonconstant.

## References

* W. V. Quine, "Two theorems about truth-functions", *Journal of Symbolic Logic* 19(2):142–143,
  1954, `doi:10.2307/2268870`.
* S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  `ISBN 978-3-642-24507-7`.
-/

public section

namespace PaperLib.Circuit

open Cslib Cslib.Logic.PL

variable {V : Type*}

/-- A propositional clause is *monotone* if every literal occurring in it is positive. -/
def IsMonotoneClause (c : Clause V) : Prop :=
  ∀ l ∈ c, l.2 = true

/-- A CNF formula is *monotone* if every clause occurring in it is monotone. -/
def IsMonotoneCNF (φ : CNF V) : Prop :=
  ∀ c ∈ φ, IsMonotoneClause c

/-- Characterization of monotone clauses by positivity of all literals. -/
theorem isMonotoneClause_iff {c : Clause V} :
    IsMonotoneClause c ↔ ∀ l ∈ c, l.2 = true :=
  Iff.rfl

/-- Characterization of monotone CNF formulas by monotonicity of all clauses. -/
theorem isMonotoneCNF_iff {φ : CNF V} :
    IsMonotoneCNF φ ↔ ∀ c ∈ φ, IsMonotoneClause c :=
  Iff.rfl

/-- The empty clause is monotone. -/
@[simp] theorem isMonotoneClause_nil : IsMonotoneClause ([] : Clause V) :=
  fun _ h => nomatch h

/-- Consing a literal onto a clause preserves monotonicity iff the literal is positive and the tail
is monotone. -/
theorem isMonotoneClause_cons {l : Literal V} {c : Clause V} :
    IsMonotoneClause (l :: c) ↔ l.2 = true ∧ IsMonotoneClause c := by
  simp only [isMonotoneClause_iff, List.mem_cons, forall_eq_or_imp]

/-- The empty CNF formula is monotone. -/
@[simp] theorem isMonotoneCNF_nil : IsMonotoneCNF ([] : CNF V) :=
  fun _ h => nomatch h

/-- Consing a clause onto a CNF preserves monotonicity iff both parts are monotone. -/
theorem isMonotoneCNF_cons {c : Clause V} {φ : CNF V} :
    IsMonotoneCNF (c :: φ) ↔ IsMonotoneClause c ∧ IsMonotoneCNF φ := by
  simp only [isMonotoneCNF_iff, List.mem_cons, forall_eq_or_imp]

/-- Appending two monotone CNFs produces a monotone CNF. -/
theorem isMonotoneCNF_append {φ ψ : CNF V} :
    IsMonotoneCNF (φ ++ ψ) ↔ IsMonotoneCNF φ ∧ IsMonotoneCNF ψ := by
  simp only [isMonotoneCNF_iff, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun ⟨h₁, h₂⟩ c hc => hc.elim (h₁ c) (h₂ c)⟩

/-- Relabeling variables preserves clause monotonicity. -/
theorem IsMonotoneClause.relabel {W : Type*} {c : Clause V} (hc : IsMonotoneClause c)
    (f : V → W) : IsMonotoneClause (c.relabel f) := by
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  exact hc l₀ hl₀

/-- Relabeling variables preserves CNF monotonicity. -/
theorem IsMonotoneCNF.relabel {W : Type*} {φ : CNF V} (hφ : IsMonotoneCNF φ) (f : V → W) :
    IsMonotoneCNF (φ.relabel f) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact (hφ c₀ hc₀).relabel f

/-- Every monotone clause defines a monotone Boolean function. -/
theorem IsMonotoneClause.monotone_eval {c : Clause V} (hc : IsMonotoneClause c) :
    Monotone (fun x : V → Bool ↦ c.eval x) := by
  intro x y hxy
  dsimp only
  cases h : c.eval x
  · exact Bool.false_le _
  · obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x c).mp h
    have hpos : l.2 = true := hc l hl
    have hly : y l.1 = true := le_antisymm (Bool.le_true _) ((hpos ▸ hlx) ▸ hxy l.1)
    rw [(Clause.eval_eq_true_iff y c).mpr ⟨l, hl, hly.trans hpos.symm⟩]

/-- Every monotone CNF formula defines a monotone Boolean function. -/
theorem IsMonotoneCNF.monotone_eval {φ : CNF V} (hφ : IsMonotoneCNF φ) :
    Monotone (fun x : V → Bool ↦ φ.eval x) := by
  intro x y hxy
  dsimp only
  cases h : φ.eval x
  · exact Bool.false_le _
  · rw [CNF.eval_eq_true_iff] at h
    have hy : φ.eval y = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      have hmono := (hφ c hc).monotone_eval hxy
      dsimp only at hmono
      rw [h c hc] at hmono
      exact le_antisymm (Bool.le_true _) hmono
    rw [hy]

/-- A depth-three (`OR ∘ AND ∘ OR`) Boolean formula on `n` variables, represented as a list of
CNF formulas evaluated disjunctively. -/
abbrev DepthThreeFormula (n : ℕ) : Type :=
  List (CNF (Fin n))

namespace DepthThreeFormula

variable {n : ℕ}

/-- Evaluate a depth-three `OR ∘ AND ∘ OR` formula on an input bit string. -/
def eval (F : DepthThreeFormula n) (x : BitString n) : Bool :=
  F.any fun φ ↦ φ.eval x

/-- The size of a depth-three formula, defined as the sum of the clause counts of its CNF
subformulas. -/
def size (F : DepthThreeFormula n) : ℕ :=
  (F.map List.length).sum

/-- A depth-three formula is *monotone* if every constituent CNF subformula is monotone. -/
def IsMonotone (F : DepthThreeFormula n) : Prop :=
  ∀ φ ∈ F, IsMonotoneCNF φ

/-- Evaluation of a depth-three formula equals disjunction over its CNF subformulas. -/
theorem eval_eq_any (F : DepthThreeFormula n) (x : BitString n) :
    eval F x = F.any (fun φ ↦ φ.eval x) := by
  simp [eval]

/-- The size of a depth-three formula equals the sum of the lengths of its CNF subformulas. -/
theorem size_eq_sum_map_length (F : DepthThreeFormula n) :
    size F = (F.map List.length).sum := by
  simp [size]

/-- Evaluation of the empty depth-three formula is `false`. -/
@[simp] theorem eval_nil (x : BitString n) : eval ([] : DepthThreeFormula n) x = false := by
  simp [eval]

/-- Evaluation of a cons depth-three formula is the disjunction of the head CNF and the tail. -/
@[simp] theorem eval_cons (φ : CNF (Fin n)) (F : DepthThreeFormula n) (x : BitString n) :
    eval (φ :: F) x = (φ.eval x || eval F x) := by
  simp [eval]

/-- Evaluation of an appended depth-three formula is the disjunction of the two evaluations. -/
@[simp] theorem eval_append (F G : DepthThreeFormula n) (x : BitString n) :
    eval (F ++ G) x = (eval F x || eval G x) := by
  simp [eval, List.any_append]

/-- A depth-three formula evaluates to `true` iff one of its CNF subformulas does. -/
theorem eval_eq_true_iff (F : DepthThreeFormula n) (x : BitString n) :
    eval F x = true ↔ ∃ φ ∈ F, φ.eval x = true := by
  simp [eval, List.any_eq_true]

/-- The size of the empty depth-three formula is `0`. -/
@[simp] theorem size_nil : size ([] : DepthThreeFormula n) = 0 := by
  simp [size]

/-- The size of `φ :: F` is `φ.length + size F`. -/
@[simp] theorem size_cons (φ : CNF (Fin n)) (F : DepthThreeFormula n) :
    size (φ :: F) = φ.length + size F := by
  simp [size]

/-- Size is additive under concatenation. -/
@[simp] theorem size_append (F G : DepthThreeFormula n) :
    size (F ++ G) = size F + size G := by
  simp only [size, List.map_append, List.sum_append]

/-- Characterization of monotone depth-three formulas. -/
theorem isMonotone_iff {F : DepthThreeFormula n} :
    IsMonotone F ↔ ∀ φ ∈ F, IsMonotoneCNF φ :=
  Iff.rfl

/-- The empty depth-three formula is monotone. -/
@[simp] theorem isMonotone_nil : IsMonotone ([] : DepthThreeFormula n) :=
  fun _ h => nomatch h

/-- Consing a CNF onto a depth-three formula preserves monotonicity iff both are monotone. -/
theorem isMonotone_cons {φ : CNF (Fin n)} {F : DepthThreeFormula n} :
    IsMonotone (φ :: F) ↔ IsMonotoneCNF φ ∧ IsMonotone F := by
  simp only [isMonotone_iff, List.mem_cons, forall_eq_or_imp]

/-- Every monotone depth-three formula evaluates to a monotone Boolean function. -/
theorem IsMonotone.monotone_eval {F : DepthThreeFormula n} (hF : IsMonotone F) :
    Monotone (eval F) := by
  intro x y hxy
  cases h : eval F x
  · exact Bool.false_le _
  · obtain ⟨φ, hφ, hφx⟩ := (eval_eq_true_iff F x).mp h
    have hφy := (hF φ hφ).monotone_eval hxy
    dsimp only at hφy
    rw [hφx] at hφy
    rw [(eval_eq_true_iff F y).mpr ⟨φ, hφ, le_antisymm (Bool.le_true _) hφy⟩]

end DepthThreeFormula

section ExactSizes

variable {n : ℕ}

/-- A clause is tautological if it contains some variable with both polarities. -/
private def isTautClause (c : Clause (Fin n)) : Bool :=
  c.any fun l ↦ c.any fun l' ↦ decide (l.1 = l'.1 ∧ l.2 ≠ l'.2)

private theorem isTautClause_eq_true_iff (c : Clause (Fin n)) :
    isTautClause c = true ↔ ∃ v : Fin n, (v, true) ∈ c ∧ (v, false) ∈ c := by
  simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, b⟩, hl, ⟨v', b'⟩, hl', rfl, hne⟩
    cases b <;> cases b'
    · exact (hne rfl).elim
    · exact ⟨v, hl', hl⟩
    · exact ⟨v, hl, hl'⟩
    · exact (hne rfl).elim
  · rintro ⟨v, ht, hf⟩
    exact ⟨(v, true), ht, (v, false), hf, rfl, Bool.noConfusion⟩

private theorem eval_eq_true_of_isTautClause {c : Clause (Fin n)} (ht : isTautClause c = true)
    (x : BitString n) : c.eval x = true := by
  obtain ⟨v, hpos, hneg⟩ := (isTautClause_eq_true_iff c).mp ht
  rw [Clause.eval_eq_true_iff]
  cases hx : x v
  · exact ⟨(v, false), hneg, hx⟩
  · exact ⟨(v, true), hpos, hx⟩

/-- Drop tautological clauses and delete negative literals from the remaining clauses. -/
private def quineMonotonize (φ : CNF (Fin n)) : CNF (Fin n) :=
  (φ.filter fun c ↦ !isTautClause c).map fun c ↦ c.filter fun l ↦ l.2

private theorem isMonotoneCNF_quineMonotonize (φ : CNF (Fin n)) :
    IsMonotoneCNF (quineMonotonize φ) := by
  intro c hc
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  intro l hl
  exact (List.mem_filter.mp hl).2

private theorem length_quineMonotonize_le (φ : CNF (Fin n)) :
    (quineMonotonize φ).length ≤ φ.length := by
  rw [quineMonotonize, List.length_map]
  exact List.length_filter_le _ _

/-- **Quine's Theorem** (Quine, 1954): any CNF formula computing a monotone Boolean function `f`
yields a monotone CNF formula of no larger size computing `f` exactly. -/
theorem exists_monotoneCNF_eval_eq_of_monotone {f : BooleanFunction n} (hf : Monotone f)
    {φ : CNF (Fin n)} (hφ : ∀ x, φ.eval x = f x) :
    ∃ ψ : CNF (Fin n), IsMonotoneCNF ψ ∧ ψ.length ≤ φ.length ∧ ∀ x, ψ.eval x = f x := by
  refine ⟨quineMonotonize φ, isMonotoneCNF_quineMonotonize φ, length_quineMonotonize_le φ,
    fun x ↦ Bool.eq_iff_iff.mpr ⟨?_, ?_⟩⟩
  · intro hψ
    rw [← hφ x, CNF.eval_eq_true_iff]
    intro c hc
    by_cases ht : isTautClause c = true
    · exact eval_eq_true_of_isTautClause ht x
    · have hc' : (c.filter fun l ↦ l.2) ∈ quineMonotonize φ :=
        List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [ht]⟩, rfl⟩
      have hev := (CNF.eval_eq_true_iff x _).mp hψ _ hc'
      obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x _).mp hev
      exact (Clause.eval_eq_true_iff x c).mpr ⟨l, (List.mem_filter.mp hl).1, hlx⟩
  · intro hfx
    rw [CNF.eval_eq_true_iff]
    intro c' hc'
    obtain ⟨c, hcfilt, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hc, hnotaut⟩ := List.mem_filter.mp hcfilt
    have hnotaut' : ¬∃ v : Fin n, (v, true) ∈ c ∧ (v, false) ∈ c := by
      rw [← isTautClause_eq_true_iff]
      simpa using hnotaut
    by_contra hfalse
    have hnoPos : ∀ v : Fin n, (v, true) ∈ c → x v = false := by
      intro v hv
      by_contra hxv
      have hxv' : x v = true := Bool.eq_true_of_not_eq_false hxv
      have hsat : Clause.eval x (c.filter fun l : Literal (Fin n) ↦ l.2) = true :=
        (Clause.eval_eq_true_iff x _).mpr
          ⟨(v, true), List.mem_filter.mpr ⟨hv, rfl⟩, hxv'⟩
      exact hfalse hsat
    let y : BitString n := fun v ↦ x v || decide ((v, false) ∈ c)
    have hxy : x ≤ y := fun v ↦ by
      cases hx : x v <;> simp [y, hx]
    have hfy : f y = true := le_antisymm (Bool.le_true _) (hfx ▸ hf hxy)
    have hcy : c.eval y = true := (CNF.eval_eq_true_iff y φ).mp (hφ y ▸ hfy) c hc
    obtain ⟨⟨v, b⟩, hvb, hyv⟩ := (Clause.eval_eq_true_iff y c).mp hcy
    cases b with
    | false =>
      have : y v = true := by simp [y, hvb]
      rw [this] at hyv
      exact Bool.noConfusion hyv
    | true =>
      have hxv : x v = false := hnoPos v hvb
      have hnf : (v, false) ∉ c := fun hneg ↦ hnotaut' ⟨v, hvb, hneg⟩
      have : y v = false := by simp [y, hxv, hnf]
      rw [this] at hyv
      exact Bool.noConfusion hyv

/-- Every Boolean function is computed by some CNF formula. -/
theorem exists_cnf_eval_eq (f : BooleanFunction n) :
    ∃ φ : CNF (Fin n), ∀ x, φ.eval x = f x :=
  ⟨Cslib.Circuits.Boolean.AltFormula.cnf f, fun x ↦
    (Cslib.Circuits.Boolean.AltFormula.eval_and_eq_cnf_eval _ x).symm.trans
      (Cslib.Circuits.Boolean.AltFormula.eval_cnf f x)⟩

/-- Every monotone Boolean function is computed by some monotone CNF formula. -/
theorem exists_monotoneCNF_eval_eq {f : BooleanFunction n} (hf : Monotone f) :
    ∃ φ : CNF (Fin n), IsMonotoneCNF φ ∧ ∀ x, φ.eval x = f x := by
  obtain ⟨φ, hφ⟩ := exists_cnf_eval_eq f
  obtain ⟨ψ, hmono, -, hψ⟩ := exists_monotoneCNF_eval_eq_of_monotone hf hφ
  exact ⟨ψ, hmono, hψ⟩

/-- Every Boolean function is computed by some depth-three formula. -/
theorem exists_depthThree_eval_eq (f : BooleanFunction n) :
    ∃ F : DepthThreeFormula n, ∀ x, F.eval x = f x := by
  obtain ⟨φ, hφ⟩ := exists_cnf_eval_eq f
  exact ⟨[φ], fun x ↦ by simp [DepthThreeFormula.eval, hφ x]⟩

/-- Every monotone Boolean function is computed by some monotone depth-three formula. -/
theorem exists_monotoneDepthThree_eval_eq {f : BooleanFunction n} (hf : Monotone f) :
    ∃ F : DepthThreeFormula n, F.IsMonotone ∧ ∀ x, F.eval x = f x := by
  obtain ⟨φ, hmono, hφ⟩ := exists_monotoneCNF_eval_eq hf
  exact ⟨[φ], DepthThreeFormula.isMonotone_cons.mpr ⟨hmono, DepthThreeFormula.isMonotone_nil⟩,
    fun x ↦ by simp [DepthThreeFormula.eval, hφ x]⟩

/-- Minimum clause count of a CNF formula computing `f`. -/
noncomputable def minCNFSize (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ φ : CNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length = s}

/-- Minimum clause count of a monotone CNF formula computing `f` (returns `0` if none exists). -/
noncomputable def minMonotoneCNFSize (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ φ : CNF (Fin n), IsMonotoneCNF φ ∧ (∀ x, φ.eval x = f x) ∧ φ.length = s}

/-- Minimum size of a depth-three `OR ∘ AND ∘ OR` formula computing `f`. -/
noncomputable def minDepthThreeSize (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ F : DepthThreeFormula n, (∀ x, F.eval x = f x) ∧ F.size = s}

/-- Minimum size of a monotone depth-three `OR ∘ AND ∘ OR` formula computing `f`. -/
noncomputable def minMonotoneDepthThreeSize (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ F : DepthThreeFormula n, F.IsMonotone ∧ (∀ x, F.eval x = f x) ∧ F.size = s}

/-- `minCNFSize f` is bounded above by the size of any CNF computing `f`. -/
theorem minCNFSize_le {f : BooleanFunction n} {φ : CNF (Fin n)} (hφ : ∀ x, φ.eval x = f x) :
    minCNFSize f ≤ φ.length :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-- There exists a CNF formula computing `f` of size `minCNFSize f`. -/
theorem exists_cnf_of_minCNFSize (f : BooleanFunction n) :
    ∃ φ : CNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length = minCNFSize f := by
  obtain ⟨φ₀, hφ₀⟩ := exists_cnf_eval_eq f
  exact Nat.sInf_mem (s := {s | ∃ φ : CNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length = s})
    ⟨φ₀.length, φ₀, hφ₀, rfl⟩

/-- `minMonotoneCNFSize f` is bounded above by the size of any monotone CNF computing `f`. -/
theorem minMonotoneCNFSize_le {f : BooleanFunction n} {φ : CNF (Fin n)} (hmono : IsMonotoneCNF φ)
    (hφ : ∀ x, φ.eval x = f x) : minMonotoneCNFSize f ≤ φ.length :=
  Nat.sInf_le ⟨φ, hmono, hφ, rfl⟩

/-- There exists a monotone CNF formula computing a monotone `f` of size `minMonotoneCNFSize f`. -/
theorem exists_monotoneCNF_of_minMonotoneCNFSize {f : BooleanFunction n} (hf : Monotone f) :
    ∃ φ : CNF (Fin n), IsMonotoneCNF φ ∧ (∀ x, φ.eval x = f x) ∧
      φ.length = minMonotoneCNFSize f := by
  obtain ⟨φ₀, hm₀, hφ₀⟩ := exists_monotoneCNF_eval_eq hf
  exact Nat.sInf_mem
    (s := {s | ∃ φ : CNF (Fin n), IsMonotoneCNF φ ∧ (∀ x, φ.eval x = f x) ∧ φ.length = s})
    ⟨φ₀.length, φ₀, hm₀, hφ₀, rfl⟩

/-- **Quine's Theorem** (size equality): for every monotone Boolean function `f`, the minimum size
of a monotone CNF computing `f` equals the minimum size of an unrestricted CNF computing `f`. -/
theorem minMonotoneCNFSize_eq_minCNFSize {f : BooleanFunction n} (hf : Monotone f) :
    minMonotoneCNFSize f = minCNFSize f := by
  apply le_antisymm
  · obtain ⟨φ, hφ, hlen⟩ := exists_cnf_of_minCNFSize f
    obtain ⟨ψ, hmono, hle, hψ⟩ := exists_monotoneCNF_eval_eq_of_monotone hf hφ
    exact (minMonotoneCNFSize_le hmono hψ).trans (hle.trans_eq hlen)
  · obtain ⟨φ, -, hφ, hlen⟩ := exists_monotoneCNF_of_minMonotoneCNFSize hf
    exact hlen ▸ minCNFSize_le hφ

/-- Characterization of `minDepthThreeSize` as an infimum over depth-three formulas. -/
theorem minDepthThreeSize_eq_sInf (f : BooleanFunction n) :
    minDepthThreeSize f =
      sInf {s : ℕ | ∃ F : DepthThreeFormula n, (∀ x, F.eval x = f x) ∧ F.size = s} := by
  simp [minDepthThreeSize]

/-- Characterization of `minMonotoneDepthThreeSize` as an infimum over monotone depth-three
formulas. -/
theorem minMonotoneDepthThreeSize_eq_sInf (f : BooleanFunction n) :
    minMonotoneDepthThreeSize f =
      sInf {s : ℕ | ∃ F : DepthThreeFormula n, F.IsMonotone ∧ (∀ x, F.eval x = f x) ∧
        F.size = s} := by
  simp [minMonotoneDepthThreeSize]

/-- `minDepthThreeSize f` is bounded above by the size of any depth-three formula computing `f`. -/
theorem minDepthThreeSize_le {f : BooleanFunction n} {F : DepthThreeFormula n}
    (hF : ∀ x, F.eval x = f x) : minDepthThreeSize f ≤ F.size :=
  Nat.sInf_le ⟨F, hF, rfl⟩

/-- There exists a depth-three formula computing `f` of size `minDepthThreeSize f`. -/
theorem exists_depthThree_of_minDepthThreeSize (f : BooleanFunction n) :
    ∃ F : DepthThreeFormula n, (∀ x, F.eval x = f x) ∧ F.size = minDepthThreeSize f := by
  obtain ⟨F₀, hF₀⟩ := exists_depthThree_eval_eq f
  exact Nat.sInf_mem
    (s := {s | ∃ F : DepthThreeFormula n, (∀ x, F.eval x = f x) ∧ F.size = s})
    ⟨F₀.size, F₀, hF₀, rfl⟩

/-- `minMonotoneDepthThreeSize f` is bounded above by the size of any monotone depth-three formula
computing `f`. -/
theorem minMonotoneDepthThreeSize_le {f : BooleanFunction n} {F : DepthThreeFormula n}
    (hmono : F.IsMonotone) (hF : ∀ x, F.eval x = f x) :
    minMonotoneDepthThreeSize f ≤ F.size :=
  Nat.sInf_le ⟨F, hmono, hF, rfl⟩

/-- There exists a monotone depth-three formula computing a monotone `f` of size
`minMonotoneDepthThreeSize f`. -/
theorem exists_monotoneDepthThree_of_minMonotoneDepthThreeSize {f : BooleanFunction n}
    (hf : Monotone f) :
    ∃ F : DepthThreeFormula n, F.IsMonotone ∧ (∀ x, F.eval x = f x) ∧
      F.size = minMonotoneDepthThreeSize f := by
  obtain ⟨F₀, hm₀, hF₀⟩ := exists_monotoneDepthThree_eval_eq hf
  exact Nat.sInf_mem
    (s := {s | ∃ F : DepthThreeFormula n, F.IsMonotone ∧ (∀ x, F.eval x = f x) ∧ F.size = s})
    ⟨F₀.size, F₀, hm₀, hF₀, rfl⟩

/-- Nonmonotone depth-three formula size never exceeds monotone depth-three formula size for
monotone functions. -/
theorem minDepthThreeSize_le_minMonotoneDepthThreeSize {f : BooleanFunction n} (hf : Monotone f) :
    minDepthThreeSize f ≤ minMonotoneDepthThreeSize f := by
  obtain ⟨F, -, hF, hsz⟩ := exists_monotoneDepthThree_of_minMonotoneDepthThreeSize hf
  exact hsz ▸ minDepthThreeSize_le hF

/-- A depth-three formula of size `0` computes a constant Boolean function. -/
theorem eq_const_of_size_eq_zero {F : DepthThreeFormula n} (hsz : F.size = 0) :
    (∀ x, F.eval x = false) ∨ (∀ x, F.eval x = true) := by
  by_cases hne : F = []
  · left; intro x; simp [hne]
  · right
    obtain ⟨φ, F', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hlen : φ.length = 0 := by
      simp only [DepthThreeFormula.size_cons, Nat.add_eq_zero_iff] at hsz
      exact hsz.1
    have hnil : φ = [] := List.eq_nil_of_length_eq_zero hlen
    intro x
    simp [DepthThreeFormula.eval_cons, hnil]

/-- A Boolean function has positive minimum depth-three formula size if and only if it is
nonconstant. -/
theorem minDepthThreeSize_pos_iff (f : BooleanFunction n) :
    0 < minDepthThreeSize f ↔ (∃ x, f x = true) ∧ (∃ y, f y = false) := by
  constructor
  · intro hpos
    constructor
    · by_contra hno
      push Not at hno
      have hzero : minDepthThreeSize f = 0 := Nat.eq_zero_of_le_zero <|
        minDepthThreeSize_le (F := []) fun x ↦ by
          simp [Bool.eq_false_iff.mpr (hno x)]
      omega
    · by_contra hno
      push Not at hno
      have hzero : minDepthThreeSize f = 0 := Nat.eq_zero_of_le_zero <|
        minDepthThreeSize_le (F := [[]]) fun x ↦ by
          simp [Bool.eq_true_of_not_eq_false (hno x)]
      omega
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨F, hF, hsz⟩ := exists_depthThree_of_minDepthThreeSize f
    by_contra hle
    have hF0 : F.size = 0 := by omega
    rcases eq_const_of_size_eq_zero hF0 with hfalse | htrue
    · exact Bool.noConfusion ((hfalse x).symm.trans ((hF x).trans hx))
    · exact Bool.noConfusion ((htrue y).symm.trans ((hF y).trans hy))

/-- A monotone Boolean function has positive minimum monotone depth-three formula size if and only
if it is nonconstant. -/
theorem minMonotoneDepthThreeSize_pos_iff {f : BooleanFunction n} (hf : Monotone f) :
    0 < minMonotoneDepthThreeSize f ↔ (∃ x, f x = true) ∧ (∃ y, f y = false) := by
  constructor
  · intro hpos
    constructor
    · by_contra hno
      push Not at hno
      have hzero : minMonotoneDepthThreeSize f = 0 := Nat.eq_zero_of_le_zero <|
        minMonotoneDepthThreeSize_le (F := []) DepthThreeFormula.isMonotone_nil fun x ↦ by
          simp [Bool.eq_false_iff.mpr (hno x)]
      omega
    · by_contra hno
      push Not at hno
      have hzero : minMonotoneDepthThreeSize f = 0 := Nat.eq_zero_of_le_zero <|
        minMonotoneDepthThreeSize_le (F := [[]])
          (DepthThreeFormula.isMonotone_cons.mpr ⟨isMonotoneCNF_nil,
            DepthThreeFormula.isMonotone_nil⟩)
          fun x ↦ by simp [Bool.eq_true_of_not_eq_false (hno x)]
      omega
  · intro hnc
    exact lt_of_lt_of_le ((minDepthThreeSize_pos_iff f).mpr hnc)
      (minDepthThreeSize_le_minMonotoneDepthThreeSize hf)

end ExactSizes

end PaperLib.Circuit
