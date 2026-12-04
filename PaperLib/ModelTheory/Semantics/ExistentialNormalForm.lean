module

public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import PaperLib.ModelTheory.Semantics.Preservation

/-!
# Existential Disjunctive Normal Form and Atomic Filtering in Direct Products

This module develops syntactic decidability of atomicity, atomic filtering of literal clauses,
iterated existential quantifier prefixes, universe-polymorphic nonemptiness-free disjunctive normal
forms for quantifier-free and existential bounded formulas, and asymmetric atomic-filtered
preservation in binary direct products over an arbitrary first-order language `L`:

1. **Decidable atomicity and atomic filtering** (`isAtomicBool`, `decidableIsAtomic`,
   `filterAtomic`): decidable predicate instance for `BoundedFormula.IsAtomic`, list filtering
   retaining precisely the atomic formulas in a clause, and preservation of `IsConjAtoms`,
   `IsPositiveExistential`, `IsPositive`, and satisfaction under `listInf ∘ filterAtomic`.
2. **Iterated existential quantifier prefix** (`exsK`): `k`-fold existential quantification from
   bound arity `n + k` to `n`, exact `Fin.append` satisfaction equivalence without `[Nonempty M]`,
   closure of `IsQF`, `IsExistential`, `IsPositiveExistential`, and `IsPositive`, and syntactic
   decomposition of every `IsExistential` formula into `exsK k ψ` for quantifier-free `ψ`.
3. **Universe-polymorphic, nonemptiness-free DNF and existential DNF** (`dnfAnd`,
   `qfToLiteralDNF`, `qfToNegLiteralDNF`): mutual syntactic literal-clause disjunctive normal form
   for quantifier-free formulas, commutation of `exsK` past finite clause disjunctions without
   assuming `[Nonempty M]`, and existential disjunctive normal form
   (`IsExistential.exists_literal_exDNF`, `IsExistential.exists_literal_exDNF_listSup`).
4. **Atomic-filtered direct product lemmas**: coordinatewise characterization of `exsK k` of a
   conjunction of atoms in `A × B`, and asymmetric lifting of literal conjunctions and their
   existential closures into `A × B` assuming only the atomic subclause in `A` and the full literal
   clause in `B`.
5. **Sharpness and separation witnesses on nontrivial rings**: concrete literal clause over
   `Language.ring` separating `filterAtomic` from the full clause on `ZMod 2`, `ℤ`, and
   `ZMod 2 × ℤ`, contrasting negated atoms (requiring only one factor) against atoms (requiring
   both factors).

## Main declarations

- `FirstOrder.Language.BoundedFormula.isAtomicBool`,
  `FirstOrder.Language.BoundedFormula.isAtomicBool_eq_true_iff`,
  `FirstOrder.Language.BoundedFormula.decidableIsAtomic`,
  `FirstOrder.Language.BoundedFormula.filterAtomic`,
  `FirstOrder.Language.BoundedFormula.mem_filterAtomic`,
  `FirstOrder.Language.BoundedFormula.isConjAtoms_listInf_filterAtomic`,
  `FirstOrder.Language.BoundedFormula.isPositiveExistential_listInf_filterAtomic`,
  `FirstOrder.Language.BoundedFormula.isPositive_listInf_filterAtomic`,
  `FirstOrder.Language.BoundedFormula.realize_listInf_filterAtomic_of_realize_listInf`.
- `FirstOrder.Language.BoundedFormula.exsK`,
  `FirstOrder.Language.BoundedFormula.realize_exsK`,
  `FirstOrder.Language.BoundedFormula.realize_exsK_zero`,
  `FirstOrder.Language.BoundedFormula.IsQF.exsK_isExistential`,
  `FirstOrder.Language.BoundedFormula.IsPositiveExistential.exsK`,
  `FirstOrder.Language.BoundedFormula.IsPositive.exsK`,
  `FirstOrder.Language.BoundedFormula.IsExistential.exists_exsK_isQF`.
- `FirstOrder.Language.BoundedFormula.dnfAnd`,
  `FirstOrder.Language.BoundedFormula.qfToLiteralDNF`,
  `FirstOrder.Language.BoundedFormula.qfToNegLiteralDNF`,
  `FirstOrder.Language.BoundedFormula.IsQF.isLiteral_of_mem_qfToLiteralDNF`,
  `FirstOrder.Language.BoundedFormula.IsQF.realize_iff_exists_mem_qfToLiteralDNF`,
  `FirstOrder.Language.BoundedFormula.IsQF.realize_qfToLiteralDNF`,
  `FirstOrder.Language.BoundedFormula.IsQF.exists_literal_dnf_realize`,
  `FirstOrder.Language.BoundedFormula.realize_exsK_listSup_map_listInf`,
  `FirstOrder.Language.BoundedFormula.IsExistential.exists_literal_exDNF`,
  `FirstOrder.Language.BoundedFormula.IsExistential.exists_literal_exDNF_listSup`.
- `FirstOrder.Language.BoundedFormula.IsConjAtoms.realize_exsK_prod_iff`,
  `FirstOrder.Language.BoundedFormula.realize_listInf_prod_of_filterAtomic_left`,
  `FirstOrder.Language.BoundedFormula.realize_exsK_listInf_prod_of_filterAtomic_left`,
  `FirstOrder.Language.BoundedFormula.realize_exsK_listInf_filterAtomic_prod_iff`.
-/

@[expose] public section

universe u v w w' u'

namespace FirstOrder.Language.BoundedFormula

/-! ### 1. Decidable Atomicity and Atomic Literal Filtering -/

section AtomicFiltering

variable {L : Language.{u, v}} {α : Type u'} {k : ℕ}

/-- Boolean decision procedure testing whether a bounded `L`-formula is syntactically atomic
(`equal` or `rel`). -/
def isAtomicBool : L.BoundedFormula α k → Bool
  | .equal _ _ => true
  | .rel _ _ => true
  | .falsum => false
  | .imp _ _ => false
  | .all _ => false

@[simp, grind =] lemma isAtomicBool_falsum :
    isAtomicBool (falsum : L.BoundedFormula α k) = false := rfl

@[simp, grind =] lemma isAtomicBool_bot :
    isAtomicBool (⊥ : L.BoundedFormula α k) = false := rfl

@[simp, grind =] lemma isAtomicBool_equal (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    isAtomicBool (t₁.bdEqual t₂) = true := rfl

@[simp, grind =] lemma isAtomicBool_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin k)) : isAtomicBool (R.boundedFormula ts) = true := rfl

@[simp, grind =] lemma isAtomicBool_imp (φ ψ : L.BoundedFormula α k) :
    isAtomicBool (φ.imp ψ) = false := rfl

@[simp, grind =] lemma isAtomicBool_all (φ : L.BoundedFormula α (k + 1)) :
    isAtomicBool φ.all = false := rfl

@[simp, grind =] lemma isAtomicBool_not (φ : L.BoundedFormula α k) :
    isAtomicBool (∼φ) = false := rfl

/-- `isAtomicBool φ = true` holds if and only if `φ` is syntactically atomic. -/
@[simp, grind =]
theorem isAtomicBool_eq_true_iff {φ : L.BoundedFormula α k} :
    isAtomicBool φ = true ↔ φ.IsAtomic := by
  cases φ with
  | equal t₁ t₂ => exact ⟨fun _ ↦ .equal t₁ t₂, fun _ ↦ rfl⟩
  | rel R ts => exact ⟨fun _ ↦ .rel R ts, fun _ ↦ rfl⟩
  | falsum | imp _ _ | all _ => exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩

/-- Syntactic atomicity of bounded `L`-formulas is decidable. -/
instance decidableIsAtomic : DecidablePred (IsAtomic (L := L) (α := α) (n := k)) :=
  fun φ ↦ decidable_of_iff (isAtomicBool φ = true) isAtomicBool_eq_true_iff

/-- Filters a list of bounded `L`-formulas to retain precisely its atomic members. -/
def filterAtomic (fs : List (L.BoundedFormula α k)) : List (L.BoundedFormula α k) :=
  fs.filter isAtomicBool

/-- Definitional unfolding of `filterAtomic`. -/
lemma filterAtomic_def (fs : List (L.BoundedFormula α k)) :
    filterAtomic fs = fs.filter isAtomicBool := rfl

@[simp, grind =] lemma filterAtomic_nil :
    filterAtomic ([] : List (L.BoundedFormula α k)) = [] := rfl

@[simp, grind =] lemma filterAtomic_cons (φ : L.BoundedFormula α k)
    (fs : List (L.BoundedFormula α k)) :
    filterAtomic (φ :: fs) = if φ.IsAtomic then φ :: filterAtomic fs else filterAtomic fs := by
  rw [filterAtomic, List.filter_cons]
  cases h : isAtomicBool φ with
  | true =>
    have ha : φ.IsAtomic := isAtomicBool_eq_true_iff.mp h
    simp [ha, filterAtomic]
  | false =>
    have hna : ¬ φ.IsAtomic := fun ha ↦ Bool.false_ne_true (h ▸ isAtomicBool_eq_true_iff.mpr ha)
    simp [hna, filterAtomic]

/-- A bounded formula belongs to `filterAtomic fs` iff it belongs to `fs` and is atomic. -/
@[simp, grind =]
theorem mem_filterAtomic {fs : List (L.BoundedFormula α k)} {ψ : L.BoundedFormula α k} :
    ψ ∈ filterAtomic fs ↔ ψ ∈ fs ∧ ψ.IsAtomic := by
  simp only [filterAtomic, List.mem_filter, isAtomicBool_eq_true_iff]

/-- Every member of `filterAtomic fs` is syntactically atomic. -/
theorem isAtomic_of_mem_filterAtomic {fs : List (L.BoundedFormula α k)}
    {ψ : L.BoundedFormula α k} (h : ψ ∈ filterAtomic fs) : ψ.IsAtomic :=
  (mem_filterAtomic.mp h).2

/-- The list conjunction of a list of atomic bounded formulas is a conjunction of atoms. -/
theorem isConjAtoms_listInf_of_isAtomic {fs : List (L.BoundedFormula α k)}
    (hfs : ∀ ψ ∈ fs, ψ.IsAtomic) : (listInf fs).IsConjAtoms := by
  induction fs with
  | nil => exact .top
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).isConjAtoms.inf
      (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem φ hψ))

/-- The list conjunction of `filterAtomic fs` is always a conjunction of atoms. -/
theorem isConjAtoms_listInf_filterAtomic (fs : List (L.BoundedFormula α k)) :
    (listInf (filterAtomic fs)).IsConjAtoms :=
  isConjAtoms_listInf_of_isAtomic fun _ ↦ isAtomic_of_mem_filterAtomic

/-- The list conjunction of `filterAtomic fs` is positive existential. -/
theorem isPositiveExistential_listInf_filterAtomic (fs : List (L.BoundedFormula α k)) :
    (listInf (filterAtomic fs)).IsPositiveExistential :=
  (isConjAtoms_listInf_filterAtomic fs).isPositiveExistential

/-- The list conjunction of `filterAtomic fs` is positive. -/
theorem isPositive_listInf_filterAtomic (fs : List (L.BoundedFormula α k)) :
    (listInf (filterAtomic fs)).IsPositive :=
  (isConjAtoms_listInf_filterAtomic fs).isPositive

/-- Realizing `listInf fs` implies realizing its atomic subconjunction
`listInf (filterAtomic fs)`. -/
theorem realize_listInf_filterAtomic_of_realize_listInf {M : Type w} [L.Structure M]
    {fs : List (L.BoundedFormula α k)} {v : α → M} {xs : Fin k → M}
    (h : (listInf fs).Realize v xs) : (listInf (filterAtomic fs)).Realize v xs :=
  (realize_listInf _ _ _).mpr fun ψ hψ ↦
    (realize_listInf _ _ _).mp h ψ (mem_filterAtomic.mp hψ).1

end AtomicFiltering

/-! ### 2. Iterated Existential Quantifier Prefix `exsK` -/

section IteratedExistential

variable {L : Language.{u, v}} {α : Type u'}

/-- Applies `k` existential quantifiers to a bounded `L`-formula of bound arity `n + k`, yielding
a bounded `L`-formula of bound arity `n`. -/
def exsK : ∀ {n : ℕ} (k : ℕ), L.BoundedFormula α (n + k) → L.BoundedFormula α n
  | _, 0, φ => φ
  | _, k + 1, φ => exsK k φ.ex

@[simp, grind =] lemma exsK_zero {n : ℕ} (φ : L.BoundedFormula α n) : exsK 0 φ = φ := rfl

@[simp, grind =] lemma exsK_succ {n k : ℕ} (φ : L.BoundedFormula α (n + (k + 1))) :
    exsK (k + 1) φ = exsK k φ.ex := rfl

private lemma snoc_append_eq_append_snoc {M : Type w} {n k : ℕ}
    (xs : Fin n → M) (ys : Fin k → M) (y : M) :
    Fin.snoc (Fin.append xs ys) y = Fin.append xs (Fin.snoc ys y) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    have hlast : (Fin.last (n.add k) : Fin (n.add k + 1)) = Fin.natAdd n (Fin.last k) := by
      ext; rfl
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · have hcast : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := by ext; rfl
      rw [hcast, Fin.append_left, Fin.append_left]
    · have hnat : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; rfl
      rw [hnat, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

/-- Realizing `exsK k φ` at `(v, xs)` holds iff there exists a witness tuple `ys : Fin k → M`
such that `φ` holds at `(v, Fin.append xs ys)`, without assuming `Nonempty M`. -/
@[simp, grind =]
theorem realize_exsK {M : Type w} [L.Structure M] {n k : ℕ}
    (φ : L.BoundedFormula α (n + k)) (v : α → M) (xs : Fin n → M) :
    (exsK k φ).Realize v xs ↔ ∃ ys : Fin k → M, φ.Realize v (Fin.append xs ys) := by
  induction k with
  | zero =>
    have happ : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := fun ys ↦ by
      ext i
      simpa using (Fin.append_left xs ys i)
    exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [happ]⟩, fun ⟨ys, h⟩ ↦ by rwa [happ] at h⟩
  | succ k ih =>
    rw [exsK_succ, ih]
    simp only [realize_ex]
    constructor
    · rintro ⟨ys, y, h⟩
      exact ⟨Fin.snoc ys y, by rwa [← snoc_append_eq_append_snoc]⟩
    · rintro ⟨zs, h⟩
      refine ⟨Fin.init zs, zs (Fin.last k), ?_⟩
      rwa [snoc_append_eq_append_snoc, Fin.snoc_init_self]

/-- Specialization of `realize_exsK` to bound arity `n = 0` and empty bound assignment `![]`. -/
theorem realize_exsK_zero {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula α (0 + k)) (v : α → M) :
    (exsK (n := 0) k φ).Realize v ![] ↔ ∃ ys : Fin (0 + k) → M, φ.Realize v ys := by
  rw [realize_exsK]
  constructor
  · rintro ⟨ys, h⟩
    exact ⟨Fin.append ![] ys, h⟩
  · rintro ⟨ys, h⟩
    refine ⟨fun j ↦ ys (Fin.natAdd 0 j), ?_⟩
    have happ : Fin.append (![] : Fin 0 → M) (fun j ↦ ys (Fin.natAdd 0 j)) = ys := by
      ext i
      have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add k) i) := by ext; simp
      rw [hi, Fin.append_right]
    rwa [happ]

/-- Iterated existential prefix `exsK k` preserves `IsExistential`. -/
theorem IsExistential.exsK {n k : ℕ} {φ : L.BoundedFormula α (n + k)}
    (hφ : φ.IsExistential) : (exsK k φ).IsExistential := by
  induction k with
  | zero => exact hφ
  | succ k ih => exact ih hφ.ex

/-- Applying `exsK k` to any quantifier-free bounded formula yields an existential formula. -/
theorem IsQF.exsK_isExistential {n k : ℕ} {φ : L.BoundedFormula α (n + k)}
    (hφ : φ.IsQF) : (exsK k φ).IsExistential :=
  hφ.isExistential.exsK

/-- Iterated existential prefix `exsK k` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.exsK {n k : ℕ} {φ : L.BoundedFormula α (n + k)}
    (hφ : φ.IsPositiveExistential) : (exsK k φ).IsPositiveExistential := by
  induction k with
  | zero => exact hφ
  | succ k ih => exact ih hφ.ex

/-- Iterated existential prefix `exsK k` preserves `IsPositive`. -/
theorem IsPositive.exsK {n k : ℕ} {φ : L.BoundedFormula α (n + k)}
    (hφ : φ.IsPositive) : (exsK k φ).IsPositive := by
  induction k with
  | zero => exact hφ
  | succ k ih => exact ih hφ.ex

private lemma add_one_add_eq (n k : ℕ) : (n + 1) + k = n + (k + 1) :=
  Nat.succ_add n k

private lemma ex_cast_eq {m₁ m₂ : ℕ} (h : m₁ = m₂) (ψ : L.BoundedFormula α (m₁ + 1)) :
    (congrArg (· + 1) h ▸ ψ).ex = h ▸ ψ.ex := by
  subst h; rfl

private lemma isQF_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) {ψ : L.BoundedFormula α m₁}
    (hψ : ψ.IsQF) : (h ▸ ψ).IsQF := by
  subst h; exact hψ

private lemma ex_exsK {n k : ℕ} (ψ : L.BoundedFormula α ((n + 1) + k)) :
    (exsK k ψ).ex = exsK (k + 1) (add_one_add_eq n k ▸ ψ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [exsK_succ, ih ψ.ex, exsK_succ]
    exact congrArg (exsK (k + 1)) (ex_cast_eq (add_one_add_eq n k) ψ).symm

/-- Every existential bounded `L`-formula equals `exsK k ψ` for some quantifier count `k` and
quantifier-free matrix `ψ`. -/
theorem IsExistential.exists_exsK_isQF {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) :
    ∃ (k : ℕ) (ψ : L.BoundedFormula α (n + k)), ψ.IsQF ∧ φ = BoundedFormula.exsK k ψ := by
  induction hφ with
  | of_isQF hQF => exact ⟨0, _, hQF, rfl⟩
  | @ex m θ _ ih =>
    obtain ⟨k, ψ, hψ, rfl⟩ := ih
    exact ⟨k + 1, add_one_add_eq m k ▸ ψ, isQF_cast (add_one_add_eq m k) hψ, ex_exsK ψ⟩

end IteratedExistential

/-! ### 3. Universe-Polymorphic, Nonemptiness-Free DNF and Existential DNF -/

section DisjunctiveNormalForm

variable {L : Language.{u, v}} {α : Type u'}

/-- Conjoins two disjunctive normal forms by taking all pairwise concatenations of clauses. -/
def dnfAnd {n : ℕ} (ds₁ ds₂ : List (List (L.BoundedFormula α n))) :
    List (List (L.BoundedFormula α n)) :=
  ds₁.flatMap fun c₁ ↦ ds₂.map fun c₂ ↦ c₁ ++ c₂

/-- Definitional unfolding of `dnfAnd`. -/
lemma dnfAnd_def {n : ℕ} (ds₁ ds₂ : List (List (L.BoundedFormula α n))) :
    dnfAnd ds₁ ds₂ = ds₁.flatMap fun c₁ ↦ ds₂.map fun c₂ ↦ c₁ ++ c₂ := rfl

/-- Membership in `dnfAnd ds₁ ds₂` characterizes pairwise clause concatenations. -/
@[simp, grind =]
theorem mem_dnfAnd {n : ℕ} {ds₁ ds₂ : List (List (L.BoundedFormula α n))}
    {c : List (L.BoundedFormula α n)} :
    c ∈ dnfAnd ds₁ ds₂ ↔ ∃ c₁ ∈ ds₁, ∃ c₂ ∈ ds₂, c₁ ++ c₂ = c := by
  simp only [dnfAnd, List.mem_flatMap, List.mem_map]

private lemma exists_mem_dnfAnd_realize {M : Type w} [L.Structure M] {n : ℕ}
    (ds₁ ds₂ : List (List (L.BoundedFormula α n))) (v : α → M) (xs : Fin n → M) :
    (∃ c ∈ dnfAnd ds₁ ds₂, (listInf c).Realize v xs) ↔
      (∃ c₁ ∈ ds₁, (listInf c₁).Realize v xs) ∧ (∃ c₂ ∈ ds₂, (listInf c₂).Realize v xs) := by
  constructor
  · rintro ⟨c, hc, hreal⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_dnfAnd.mp hc
    refine ⟨⟨c₁, hc₁, (realize_listInf _ _ _).mpr fun ψ hψ ↦ ?_⟩,
      ⟨c₂, hc₂, (realize_listInf _ _ _).mpr fun ψ hψ ↦ ?_⟩⟩
    · exact (realize_listInf _ _ _).mp hreal ψ (List.mem_append_left c₂ hψ)
    · exact (realize_listInf _ _ _).mp hreal ψ (List.mem_append_right c₁ hψ)
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, mem_dnfAnd.mpr ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
      (realize_listInf _ _ _).mpr fun ψ hψ ↦ ?_⟩
    rcases List.mem_append.mp hψ with hψ₁ | hψ₂
    · exact (realize_listInf _ _ _).mp h₁ ψ hψ₁
    · exact (realize_listInf _ _ _).mp h₂ ψ hψ₂

mutual
/-- Syntactic disjunctive normal form of a quantifier-free bounded `L`-formula as a list of
literal clauses. Returns `[]` on outer universal quantifiers. -/
def qfToLiteralDNF {n : ℕ} : L.BoundedFormula α n → List (List (L.BoundedFormula α n))
  | .falsum => []
  | .equal t₁ t₂ => [ [.equal t₁ t₂] ]
  | .rel R ts => [ [.rel R ts] ]
  | .imp φ ψ => qfToNegLiteralDNF φ ++ qfToLiteralDNF ψ
  | .all _ => []

/-- Syntactic disjunctive normal form of the negation `∼φ` of a quantifier-free bounded
`L`-formula as a list of literal clauses. Returns `[]` on outer universal quantifiers. -/
def qfToNegLiteralDNF {n : ℕ} : L.BoundedFormula α n → List (List (L.BoundedFormula α n))
  | .falsum => [ [] ]
  | .equal t₁ t₂ => [ [∼(.equal t₁ t₂)] ]
  | .rel R ts => [ [∼(.rel R ts)] ]
  | .imp φ ψ => dnfAnd (qfToLiteralDNF φ) (qfToNegLiteralDNF ψ)
  | .all _ => []
end

@[simp, grind =] lemma qfToLiteralDNF_bot {n : ℕ} :
    qfToLiteralDNF (⊥ : L.BoundedFormula α n) = [] := rfl

@[simp, grind =] lemma qfToLiteralDNF_bdEqual {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    qfToLiteralDNF (t₁.bdEqual t₂) = [ [t₁.bdEqual t₂] ] := rfl

@[simp, grind =] lemma qfToLiteralDNF_rel {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    qfToLiteralDNF (R.boundedFormula ts) = [ [R.boundedFormula ts] ] := rfl

@[simp, grind =] lemma qfToLiteralDNF_imp {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    qfToLiteralDNF (φ.imp ψ) = qfToNegLiteralDNF φ ++ qfToLiteralDNF ψ := rfl

@[simp, grind =] lemma qfToNegLiteralDNF_bot {n : ℕ} :
    qfToNegLiteralDNF (⊥ : L.BoundedFormula α n) = [ [] ] := rfl

@[simp, grind =] lemma qfToNegLiteralDNF_bdEqual {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    qfToNegLiteralDNF (t₁.bdEqual t₂) = [ [∼(t₁.bdEqual t₂)] ] := rfl

@[simp, grind =] lemma qfToNegLiteralDNF_rel {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    qfToNegLiteralDNF (R.boundedFormula ts) = [ [∼(R.boundedFormula ts)] ] := rfl

@[simp, grind =] lemma qfToNegLiteralDNF_imp {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    qfToNegLiteralDNF (φ.imp ψ) = dnfAnd (qfToLiteralDNF φ) (qfToNegLiteralDNF ψ) := rfl

private lemma isLiteral_qfToLiteralDNF_and_neg {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    (∀ c ∈ qfToLiteralDNF φ, ∀ ψ ∈ c, ψ.IsLiteral) ∧
      (∀ c ∈ qfToNegLiteralDNF φ, ∀ ψ ∈ c, ψ.IsLiteral) := by
  induction hφ with
  | falsum =>
    simp only [qfToLiteralDNF, qfToNegLiteralDNF, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, List.mem_singleton, forall_eq, and_self]
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      simp only [qfToLiteralDNF_bdEqual, qfToNegLiteralDNF_bdEqual, List.mem_singleton, forall_eq]
      exact ⟨(IsAtomic.equal t₁ t₂).isLiteral, (IsAtomic.equal t₁ t₂).isLiteral_not⟩
    | rel R ts =>
      simp only [qfToLiteralDNF_rel, qfToNegLiteralDNF_rel, List.mem_singleton, forall_eq]
      exact ⟨(IsAtomic.rel R ts).isLiteral, (IsAtomic.rel R ts).isLiteral_not⟩
  | imp _ _ ih₁ ih₂ =>
    refine ⟨fun c hc ψ hψ ↦ ?_, fun c hc ψ hψ ↦ ?_⟩
    · rcases List.mem_append.mp hc with hc₁ | hc₂
      · exact ih₁.2 c hc₁ ψ hψ
      · exact ih₂.1 c hc₂ ψ hψ
    · obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_dnfAnd.mp hc
      rcases List.mem_append.mp hψ with hψ₁ | hψ₂
      · exact ih₁.1 c₁ hc₁ ψ hψ₁
      · exact ih₂.2 c₂ hc₂ ψ hψ₂

/-- Every formula appearing in any clause of `qfToLiteralDNF φ` is a literal when `φ` is
quantifier-free. -/
theorem IsQF.isLiteral_of_mem_qfToLiteralDNF {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsQF) {c : List (L.BoundedFormula α n)} (hc : c ∈ qfToLiteralDNF φ)
    {ψ : L.BoundedFormula α n} (hψ : ψ ∈ c) : ψ.IsLiteral :=
  (isLiteral_qfToLiteralDNF_and_neg hφ).1 c hc ψ hψ

/-- Every formula appearing in any clause of `qfToNegLiteralDNF φ` is a literal when `φ` is
quantifier-free. -/
theorem IsQF.isLiteral_of_mem_qfToNegLiteralDNF {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsQF) {c : List (L.BoundedFormula α n)} (hc : c ∈ qfToNegLiteralDNF φ)
    {ψ : L.BoundedFormula α n} (hψ : ψ ∈ c) : ψ.IsLiteral :=
  (isLiteral_qfToLiteralDNF_and_neg hφ).2 c hc ψ hψ

private lemma realize_qfToLiteralDNF_and_neg {M : Type w} [L.Structure M] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (v : α → M) (xs : Fin n → M) :
    (φ.Realize v xs ↔ ∃ c ∈ qfToLiteralDNF φ, (listInf c).Realize v xs) ∧
      (¬ φ.Realize v xs ↔ ∃ c ∈ qfToNegLiteralDNF φ, (listInf c).Realize v xs) := by
  induction hφ with
  | falsum =>
    simp [BoundedFormula.Realize, qfToLiteralDNF, qfToNegLiteralDNF]
  | of_isAtomic ha =>
    cases ha <;> simp
  | imp _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [realize_imp, imp_iff_not_or, ih₁.2, ih₂.1, qfToLiteralDNF_imp, List.mem_append]
      exact ⟨fun h ↦ h.elim (fun ⟨c, hc, hr⟩ ↦ ⟨c, Or.inl hc, hr⟩)
          (fun ⟨c, hc, hr⟩ ↦ ⟨c, Or.inr hc, hr⟩),
        fun ⟨c, hc, hr⟩ ↦ hc.elim (fun h₁ ↦ Or.inl ⟨c, h₁, hr⟩) (fun h₂ ↦ Or.inr ⟨c, h₂, hr⟩)⟩
    · simp only [realize_imp, not_imp, ih₁.1, ih₂.2, qfToNegLiteralDNF_imp,
        exists_mem_dnfAnd_realize]

/-- Every quantifier-free bounded `L`-formula is equivalent in every `L`-structure (without
assuming `Nonempty M`) to the disjunction of the clause conjunctions of `qfToLiteralDNF φ`. -/
theorem IsQF.realize_iff_exists_mem_qfToLiteralDNF {M : Type w} [L.Structure M] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (v : α → M) (xs : Fin n → M) :
    φ.Realize v xs ↔ ∃ c ∈ qfToLiteralDNF φ, (BoundedFormula.listInf c).Realize v xs :=
  (realize_qfToLiteralDNF_and_neg hφ v xs).1

/-- Formula-level disjunctive normal form equivalence for quantifier-free bounded `L`-formulas,
holding in every `L`-structure `M` without assuming `Nonempty M`. -/
theorem IsQF.realize_qfToLiteralDNF {M : Type w} [L.Structure M] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (v : α → M) (xs : Fin n → M) :
    φ.Realize v xs ↔
      (BoundedFormula.listSup ((qfToLiteralDNF φ).map BoundedFormula.listInf)).Realize v xs := by
  rw [hφ.realize_iff_exists_mem_qfToLiteralDNF v xs, realize_listSup]
  simp only [List.mem_map, exists_exists_and_eq_and]

/-- Existential disjunctive normal form wrapper for quantifier-free bounded `L`-formulas,
producing literal clauses uniformly across all `L`-structures `M : Type w`. -/
theorem IsQF.exists_literal_dnf_realize {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    ∃ clauses : List (List (L.BoundedFormula α n)),
      (∀ c ∈ clauses, ∀ ψ ∈ c, ψ.IsLiteral) ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M),
        φ.Realize v xs ↔
          (BoundedFormula.listSup (clauses.map BoundedFormula.listInf)).Realize v xs :=
  ⟨qfToLiteralDNF φ, fun _ hc _ hψ ↦ hφ.isLiteral_of_mem_qfToLiteralDNF hc hψ,
    fun v xs ↦ hφ.realize_qfToLiteralDNF v xs⟩

/-- Iterated existential quantification `exsK k` commutes with finite list disjunctions in every
`L`-structure `M`, without assuming `Nonempty M`. -/
theorem realize_exsK_listSup {M : Type w} [L.Structure M] {n k : ℕ}
    (fs : List (L.BoundedFormula α (n + k))) (v : α → M) (xs : Fin n → M) :
    (exsK k (listSup fs)).Realize v xs ↔ ∃ φ ∈ fs, (exsK k φ).Realize v xs := by
  simp only [realize_exsK, realize_listSup]
  exact ⟨fun ⟨ys, φ, hφ, hr⟩ ↦ ⟨φ, hφ, ys, hr⟩, fun ⟨φ, hφ, ys, hr⟩ ↦ ⟨ys, φ, hφ, hr⟩⟩

/-- Iterated existential quantification `exsK k` distributes over a disjunctive normal form
`listSup (clauses.map listInf)` in every `L`-structure `M`, without assuming `Nonempty M`. -/
theorem realize_exsK_listSup_map_listInf {M : Type w} [L.Structure M] {n k : ℕ}
    (clauses : List (List (L.BoundedFormula α (n + k)))) (v : α → M) (xs : Fin n → M) :
    (exsK k (listSup (clauses.map listInf))).Realize v xs ↔
      ∃ c ∈ clauses, (exsK k (listInf c)).Realize v xs := by
  rw [realize_exsK_listSup]
  simp only [List.mem_map, exists_exists_and_eq_and]

/-- Formula-level distribution of `exsK k` over `listSup (clauses.map listInf)`, without assuming
`Nonempty M`. -/
theorem realize_exsK_listSup_map_listInf_iff_listSup {M : Type w} [L.Structure M] {n k : ℕ}
    (clauses : List (List (L.BoundedFormula α (n + k)))) (v : α → M) (xs : Fin n → M) :
    (exsK k (listSup (clauses.map listInf))).Realize v xs ↔
      (listSup (clauses.map fun c ↦ exsK k (listInf c))).Realize v xs := by
  rw [realize_exsK_listSup_map_listInf, realize_listSup]
  simp only [List.mem_map, exists_exists_and_eq_and]

/-- Existential disjunctive normal form (clause-membership form): every existential bounded
`L`-formula is equivalent uniformly across all `L`-structures `M : Type w` (without assuming
`Nonempty M`) to a finite disjunction of existential closures of literal conjunctions. -/
theorem IsExistential.exists_literal_exDNF {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) :
    ∃ (k : ℕ) (clauses : List (List (L.BoundedFormula α (n + k)))),
      (∀ c ∈ clauses, ∀ ψ ∈ c, ψ.IsLiteral) ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M),
        φ.Realize v xs ↔ ∃ c ∈ clauses, (BoundedFormula.exsK k (listInf c)).Realize v xs := by
  obtain ⟨k, ψ, hψ, rfl⟩ := hφ.exists_exsK_isQF
  refine ⟨k, qfToLiteralDNF ψ, fun _ hc _ hθ ↦ hψ.isLiteral_of_mem_qfToLiteralDNF hc hθ,
    fun {M} _ v xs ↦ ?_⟩
  rw [← realize_exsK_listSup_map_listInf]
  simp only [realize_exsK]
  exact exists_congr fun ys ↦ hψ.realize_qfToLiteralDNF v (Fin.append xs ys)

/-- Existential disjunctive normal form (`listSup` form): every existential bounded `L`-formula is
equivalent uniformly across all `L`-structures `M : Type w` (without assuming `Nonempty M`) to
`listSup (clauses.map fun c ↦ exsK k (listInf c))` for literal clauses `clauses`. -/
theorem IsExistential.exists_literal_exDNF_listSup {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) :
    ∃ (k : ℕ) (clauses : List (List (L.BoundedFormula α (n + k)))),
      (∀ c ∈ clauses, ∀ ψ ∈ c, ψ.IsLiteral) ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M),
        φ.Realize v xs ↔
          (listSup (clauses.map fun c ↦ BoundedFormula.exsK k (listInf c))).Realize v xs := by
  obtain ⟨k, clauses, hlit, hiff⟩ := hφ.exists_literal_exDNF.{u, v, w, u'}
  refine ⟨k, clauses, hlit, fun v xs ↦ ?_⟩
  rw [hiff v xs, realize_listSup]
  simp only [List.mem_map, exists_exists_and_eq_and]

end DisjunctiveNormalForm

/-! ### 4. Atomic-Filtered Direct Product Lemmas -/

section AtomicFilteredProducts

variable {L : Language.{u, v}} {α : Type u'}

private lemma comp_append {X Y : Type*} {n k : ℕ} (f : X → Y) (xs : Fin n → X) (ys : Fin k → X) :
    f ∘ Fin.append xs ys = Fin.append (f ∘ xs) (f ∘ ys) := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp [Function.comp_apply]
  · simp [Function.comp_apply]

private lemma append_prod {A : Type w} {B : Type w'} {n k : ℕ}
    (xsA : Fin n → A) (xsB : Fin n → B) (ysA : Fin k → A) (ysB : Fin k → B) :
    Fin.append (fun i ↦ (xsA i, xsB i)) (fun j ↦ (ysA j, ysB j)) =
      fun i ↦ (Fin.append xsA ysA i, Fin.append xsB ysB i) := by
  ext i <;> refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp

/-- An existentially quantified conjunction of atoms holds in a binary product `A × B` if and only
if it holds in both `A` and `B`. -/
theorem IsConjAtoms.realize_exsK_prod_iff {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {n k : ℕ} {φ : L.BoundedFormula α (n + k)}
    (hφ : φ.IsConjAtoms) (vA : α → A) (vB : α → B) (xsA : Fin n → A) (xsB : Fin n → B) :
    (exsK k φ).Realize (fun a ↦ (vA a, vB a)) (fun i ↦ (xsA i, xsB i)) ↔
      (exsK k φ).Realize vA xsA ∧ (exsK k φ).Realize vB xsB := by
  simp only [realize_exsK]
  constructor
  · rintro ⟨ys, h⟩
    obtain ⟨hA, hB⟩ := hφ.realize_prod_iff.mp h
    rw [comp_append] at hA hB
    exact ⟨⟨Prod.fst ∘ ys, hA⟩, ⟨Prod.snd ∘ ys, hB⟩⟩
  · rintro ⟨⟨ysA, hA⟩, ⟨ysB, hB⟩⟩
    refine ⟨fun j ↦ (ysA j, ysB j), hφ.realize_prod_iff.mpr ⟨?_, ?_⟩⟩
    · rw [comp_append]; exact hA
    · rw [comp_append]; exact hB

/-- Asymmetric direct-product lifting for a conjunction of literals: if the atomic subclause
`filterAtomic c` holds in `A` and the full literal clause `c` holds in `B`, then the full clause
`c` holds in `A × B`. -/
theorem realize_listInf_prod_of_filterAtomic_left {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {k : ℕ} {c : List (L.BoundedFormula α k)}
    (hc : ∀ ψ ∈ c, ψ.IsLiteral) {vA : α → A} {vB : α → B}
    {xsA : Fin k → A} {xsB : Fin k → B}
    (hA : (listInf (filterAtomic c)).Realize vA xsA)
    (hB : (listInf c).Realize vB xsB) :
    (listInf c).Realize (fun a ↦ (vA a, vB a)) (fun i ↦ (xsA i, xsB i)) := by
  refine (realize_listInf _ _ _).mpr fun ψ hψ ↦ ?_
  have hψB : ψ.Realize vB xsB := (realize_listInf _ _ _).mp hB ψ hψ
  rcases hc ψ hψ with ha | ⟨θ, hθ, rfl⟩
  · have hψA : ψ.Realize vA xsA :=
      (realize_listInf _ _ _).mp hA ψ (mem_filterAtomic.mpr ⟨hψ, ha⟩)
    exact (ha.realize_prod _ _).mpr ⟨hψA, hψB⟩
  · rw [realize_not] at hψB ⊢
    intro hθAB
    exact hψB ((hθ.realize_prod _ _).mp hθAB).2

/-- Asymmetric direct-product lifting across iterated existential quantification `exsK k`: if
`exsK k (listInf (filterAtomic c))` holds in `A` and `exsK k (listInf c)` holds in `B`, then
`exsK k (listInf c)` holds in `A × B`. -/
theorem realize_exsK_listInf_prod_of_filterAtomic_left {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {n k : ℕ} {c : List (L.BoundedFormula α (n + k))}
    (hc : ∀ ψ ∈ c, ψ.IsLiteral) {vA : α → A} {vB : α → B}
    {xsA : Fin n → A} {xsB : Fin n → B}
    (hA : (exsK k (listInf (filterAtomic c))).Realize vA xsA)
    (hB : (exsK k (listInf c)).Realize vB xsB) :
    (exsK k (listInf c)).Realize (fun a ↦ (vA a, vB a)) (fun i ↦ (xsA i, xsB i)) := by
  obtain ⟨ysA, hysA⟩ := (realize_exsK _ _ _).mp hA
  obtain ⟨ysB, hysB⟩ := (realize_exsK _ _ _).mp hB
  refine (realize_exsK _ _ _).mpr ⟨fun j ↦ (ysA j, ysB j), ?_⟩
  rw [append_prod]
  exact realize_listInf_prod_of_filterAtomic_left hc hysA hysB

/-- Coordinatewise characterization of `exsK k (listInf (filterAtomic c))` in a binary product
`A × B`. -/
theorem realize_exsK_listInf_filterAtomic_prod_iff {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {n k : ℕ} (c : List (L.BoundedFormula α (n + k)))
    (vA : α → A) (vB : α → B) (xsA : Fin n → A) (xsB : Fin n → B) :
    (exsK k (listInf (filterAtomic c))).Realize (fun a ↦ (vA a, vB a)) (fun i ↦ (xsA i, xsB i)) ↔
      (exsK k (listInf (filterAtomic c))).Realize vA xsA ∧
        (exsK k (listInf (filterAtomic c))).Realize vB xsB :=
  (isConjAtoms_listInf_filterAtomic c).realize_exsK_prod_iff vA vB xsA xsB

end AtomicFilteredProducts

/-! ### 5. Sharpness and Separation Witnesses on Nontrivial Rings -/

section SharpnessWitnesses

/-- Atomic ring formula `&0 =' 0` in two bound variables. -/
def ringEqZeroAtom : Language.ring.BoundedFormula Empty 2 := (&0).bdEqual 0

/-- Atomic ring formula `&0 =' &1` in two bound variables. -/
def ringEqAtom : Language.ring.BoundedFormula Empty 2 := (&0).bdEqual &1

/-- Concrete literal clause `[&0 =' 0, ∼(&0 =' &1)]` containing one atomic formula and one
negated atomic formula over `Language.ring`. -/
def ringSampleLiteralClause : List (Language.ring.BoundedFormula Empty 2) :=
  [ringEqZeroAtom, ∼ringEqAtom]

/-- Every formula in `ringSampleLiteralClause` is a literal. -/
theorem isLiteral_of_mem_ringSampleLiteralClause :
    ∀ ψ ∈ ringSampleLiteralClause, ψ.IsLiteral := by
  intro ψ hψ
  simp only [ringSampleLiteralClause, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl
  · exact (IsAtomic.equal _ _).isLiteral
  · exact (IsAtomic.equal _ _).isLiteral_not

/-- Filtering `ringSampleLiteralClause` to its atomic members strictly drops `∼ringEqAtom` and
leaves `[ringEqZeroAtom]`. -/
theorem filterAtomic_ringSampleLiteralClause :
    filterAtomic ringSampleLiteralClause = [ringEqZeroAtom] := rfl

/-- The negated atom `∼ringEqAtom` belongs to `ringSampleLiteralClause` but is dropped by
`filterAtomic`. -/
theorem not_mem_filterAtomic_ringSampleLiteralClause :
    (∼ringEqAtom) ∈ ringSampleLiteralClause ∧
      (∼ringEqAtom) ∉ filterAtomic ringSampleLiteralClause := by
  refine ⟨by simp [ringSampleLiteralClause], ?_⟩
  rw [filterAtomic_ringSampleLiteralClause]
  intro h
  simp only [List.mem_singleton] at h
  cases h

/-- In `ZMod 2` at `![0, 2]`, the atomic subclause `filterAtomic ringSampleLiteralClause` holds. -/
theorem realize_zmodTwo_filterAtomic_ringSampleLiteralClause :
    @BoundedFormula.Realize Language.ring (ZMod 2)
      (Ring.compatibleRingOfRing (ZMod 2)).toStructure Empty 2
      (listInf (filterAtomic ringSampleLiteralClause)) Empty.elim ![(0 : ZMod 2), 2] := by
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  rw [filterAtomic_ringSampleLiteralClause]
  simp [ringEqZeroAtom]

/-- In `ZMod 2` at `![0, 2]`, the full literal clause `ringSampleLiteralClause` fails because
`(0 : ZMod 2) = (2 : ZMod 2)`. -/
theorem not_realize_zmodTwo_ringSampleLiteralClause :
    ¬ @BoundedFormula.Realize Language.ring (ZMod 2)
        (Ring.compatibleRingOfRing (ZMod 2)).toStructure Empty 2
        (listInf ringSampleLiteralClause) Empty.elim ![(0 : ZMod 2), 2] := by
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  intro h
  have hneq := (realize_listInf _ _ _).mp h (∼ringEqAtom) (by simp [ringSampleLiteralClause])
  rw [ringEqAtom, realize_not, realize_bdEqual] at hneq
  exact hneq (by decide)

/-- In `ℤ` at `![0, 2]`, the full literal clause `ringSampleLiteralClause` holds. -/
theorem realize_int_ringSampleLiteralClause :
    @BoundedFormula.Realize Language.ring ℤ
      (Ring.compatibleRingOfRing ℤ).toStructure Empty 2
      (listInf ringSampleLiteralClause) Empty.elim ![(0 : ℤ), 2] := by
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  simp [ringSampleLiteralClause, ringEqZeroAtom, ringEqAtom]

/-- In the binary direct product `ZMod 2 × ℤ` at `![(0, 0), (2, 2)]`, the full literal clause
`ringSampleLiteralClause` holds even though its negated atom fails in `ZMod 2`. -/
theorem realize_prod_ringSampleLiteralClause :
    @BoundedFormula.Realize Language.ring (ZMod 2 × ℤ)
      (@prodStructure Language.ring (ZMod 2) ℤ
        (Ring.compatibleRingOfRing (ZMod 2)).toStructure
        (Ring.compatibleRingOfRing ℤ).toStructure)
      Empty 2 (listInf ringSampleLiteralClause)
      (fun a ↦ (Empty.elim a, Empty.elim a))
      (fun i ↦ (![(0 : ZMod 2), 2] i, ![(0 : ℤ), 2] i)) := by
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  exact realize_listInf_prod_of_filterAtomic_left isLiteral_of_mem_ringSampleLiteralClause
    realize_zmodTwo_filterAtomic_ringSampleLiteralClause realize_int_ringSampleLiteralClause

/-- In `ZMod 2` at `![0, 2]`, the atomic formula `ringEqAtom` (`&0 =' &1`) holds. -/
theorem realize_zmodTwo_ringEqAtom :
    @BoundedFormula.Realize Language.ring (ZMod 2)
      (Ring.compatibleRingOfRing (ZMod 2)).toStructure Empty 2
      ringEqAtom Empty.elim ![(0 : ZMod 2), 2] := by
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  rw [ringEqAtom, realize_bdEqual]
  decide

/-- In `ℤ` at `![0, 2]`, the atomic formula `ringEqAtom` (`&0 =' &1`) fails. -/
theorem not_realize_int_ringEqAtom :
    ¬ @BoundedFormula.Realize Language.ring ℤ
        (Ring.compatibleRingOfRing ℤ).toStructure Empty 2
        ringEqAtom Empty.elim ![(0 : ℤ), 2] := by
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  simp [ringEqAtom]

/-- In `ZMod 2 × ℤ` at `![(0, 0), (2, 2)]`, the atomic formula `ringEqAtom` fails because atomic
formulas require realization in both factors, unlike negated atoms. -/
theorem not_realize_prod_ringEqAtom :
    ¬ @BoundedFormula.Realize Language.ring (ZMod 2 × ℤ)
        (@prodStructure Language.ring (ZMod 2) ℤ
          (Ring.compatibleRingOfRing (ZMod 2)).toStructure
          (Ring.compatibleRingOfRing ℤ).toStructure)
        Empty 2 ringEqAtom
        (fun a ↦ (Empty.elim a, Empty.elim a))
        (fun i ↦ (![(0 : ZMod 2), 2] i, ![(0 : ℤ), 2] i)) := by
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  intro h
  exact not_realize_int_ringEqAtom (((IsAtomic.equal _ _).realize_prod _ _).mp h).2

/-- Bundled nontrivial separation witness on `ZMod 2` and `ℤ`: `filterAtomic` strictly drops the
negated atom `∼ringEqAtom`; the full literal clause holds in `ZMod 2 × ℤ` despite failing in
`ZMod 2`; and the atomic formula `ringEqAtom` fails in `ZMod 2 × ℤ` despite holding in `ZMod 2`. -/
theorem exists_nontrivial_atomic_filtering_product_separation :
    Nontrivial (ZMod 2) ∧ Nontrivial ℤ ∧
      (∼ringEqAtom) ∈ ringSampleLiteralClause ∧
      (∼ringEqAtom) ∉ filterAtomic ringSampleLiteralClause ∧
      ¬ @BoundedFormula.Realize Language.ring (ZMod 2)
          (Ring.compatibleRingOfRing (ZMod 2)).toStructure Empty 2
          (listInf ringSampleLiteralClause) Empty.elim ![(0 : ZMod 2), 2] ∧
      @BoundedFormula.Realize Language.ring (ZMod 2 × ℤ)
        (@prodStructure Language.ring (ZMod 2) ℤ
          (Ring.compatibleRingOfRing (ZMod 2)).toStructure
          (Ring.compatibleRingOfRing ℤ).toStructure)
        Empty 2 (listInf ringSampleLiteralClause)
        (fun a ↦ (Empty.elim a, Empty.elim a))
        (fun i ↦ (![(0 : ZMod 2), 2] i, ![(0 : ℤ), 2] i)) ∧
      @BoundedFormula.Realize Language.ring (ZMod 2)
        (Ring.compatibleRingOfRing (ZMod 2)).toStructure Empty 2
        ringEqAtom Empty.elim ![(0 : ZMod 2), 2] ∧
      ¬ @BoundedFormula.Realize Language.ring (ZMod 2 × ℤ)
          (@prodStructure Language.ring (ZMod 2) ℤ
            (Ring.compatibleRingOfRing (ZMod 2)).toStructure
            (Ring.compatibleRingOfRing ℤ).toStructure)
          Empty 2 ringEqAtom
          (fun a ↦ (Empty.elim a, Empty.elim a))
          (fun i ↦ (![(0 : ZMod 2), 2] i, ![(0 : ℤ), 2] i)) :=
  ⟨inferInstance, inferInstance, not_mem_filterAtomic_ringSampleLiteralClause.1,
    not_mem_filterAtomic_ringSampleLiteralClause.2, not_realize_zmodTwo_ringSampleLiteralClause,
    realize_prod_ringSampleLiteralClause, realize_zmodTwo_ringEqAtom, not_realize_prod_ringEqAtom⟩

end SharpnessWitnesses

end FirstOrder.Language.BoundedFormula
