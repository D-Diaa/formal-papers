module

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Combinatorics.Hypergraph.SpernerDuality

/-!
# Definite Horn Functions, Hypergraph Horn Functions, and Implicate Duality

This module develops definite Horn clauses and CNFs, intersection-closed true-set families, Horn
closure operators and forward chaining, prime Horn implicates and complete CNFs, Sperner duality
between minimal keys and maximal nontrivial true sets, circular CNFs, hypergraph Horn functions,
implicate sets, minimal hypergraph Horn majorants, implicate duality, and implicate cores on finite
ground sets `V`.

## Main declarations

- `BooleanFunction.trueFinset`, `BooleanFunction.evalHornClause`, `BooleanFunction.evalHornCNF`,
  `BooleanFunction.IsDefiniteHornCNF`, `BooleanFunction.IsDefiniteHorn`,
  `BooleanFunction.isDefiniteHorn_iff_inter_closed`: finite true-set families, Horn clauses and
  CNFs, definite Horn functions, and intersection-closure characterization.
- `BooleanFunction.hornClosure`, `BooleanFunction.forwardChainStep`,
  `BooleanFunction.forwardChainIter`, `BooleanFunction.forwardChain`,
  `BooleanFunction.forwardChain_eq_hornClosure`,
  `BooleanFunction.exists_chain_of_mem_forwardChain`: Horn closure operator, forward chaining, and
  step-by-step clause derivations.
- `BooleanFunction.IsHornImplicate`, `BooleanFunction.IsPrimeHornImplicate`,
  `BooleanFunction.primeImplicates`, `BooleanFunction.isHornImplicate_iff_mem_hornClosure_sdiff`,
  `BooleanFunction.evalHornCNF_primeImplicates_eq`: Horn implicates, prime implicates, and complete
  CNF representation.
- `BooleanFunction.IsKey`, `BooleanFunction.minKeys`, `BooleanFunction.maxNontrivialTrueSets`,
  `BooleanFunction.maxNontrivialTrueSets_eq_transversalDual_compl`,
  `BooleanFunction.minKeys_eq_compl_transversalDual`: minimal keys, maximal nontrivial true sets,
  and Sperner duality.
- `BooleanFunction.circularCNF`, `BooleanFunction.IsHypergraphHorn`,
  `BooleanFunction.IsImplicateSet`, `BooleanFunction.implicateSets`,
  `BooleanFunction.isHypergraphHorn_iff_forall_false`,
  `BooleanFunction.mem_trueFinset_iff_of_isHypergraphHorn`,
  `BooleanFunction.hypergraphHornMajorant`, `BooleanFunction.implicateDual`,
  `BooleanFunction.isHypergraphHorn_implicateDual`, `BooleanFunction.implicateCore`: circular CNFs,
  hypergraph Horn functions, implicate sets, minimal hypergraph Horn majorant, implicate duality,
  and implicate core.
-/

@[expose] public section

open Finset

namespace BooleanFunction

/-! ### 1. True-Set Finsets, Definite Horn Clauses, and Intersection-Closed Characterizations -/

section TrueFinset

variable {V : Type*} [Fintype V]

/-- The finite family $\mathcal{T}(f) := \{X \subseteq V \mid f(X) = \mathrm{true}\}$ of true sets
of a Boolean function $f : \mathrm{Finset}\,V \to \mathrm{Bool}$. -/
def trueFinset (f : Finset V → Bool) : Finset (Finset V) :=
  Finset.univ.filter (fun X ↦ f X = true)

lemma trueFinset_def (f : Finset V → Bool) :
    trueFinset f = Finset.univ.filter (fun X ↦ f X = true) := rfl

@[simp, grind =]
lemma mem_trueFinset_iff {f : Finset V → Bool} {X : Finset V} :
    X ∈ trueFinset f ↔ f X = true := by
  simp [trueFinset_def]

/-- Coercing `BooleanFunction.trueFinset` to `Set (Finset V)` recovers `BooleanFunction.trueSet`. -/
@[simp]
lemma coe_trueFinset_eq_trueSet (f : Finset V → Bool) :
    (trueFinset f : Set (Finset V)) = trueSet f := by
  ext X; simp

/-- Two Boolean functions on `Finset V` are equal iff their `trueFinset` families coincide. -/
lemma trueFinset_inj {f g : Finset V → Bool} :
    trueFinset f = trueFinset g ↔ f = g := by
  rw [← Finset.coe_inj, coe_trueFinset_eq_trueSet, coe_trueFinset_eq_trueSet, trueSet_inj]

/-- Pointwise dominance $f \le g$ holds iff `trueFinset f ⊆ trueFinset g`. -/
lemma le_iff_trueFinset_subset {f g : Finset V → Bool} :
    f ≤ g ↔ trueFinset f ⊆ trueFinset g := by
  rw [le_iff_trueSet_subset, ← coe_trueFinset_eq_trueSet, ← coe_trueFinset_eq_trueSet,
    Finset.coe_subset]

end TrueFinset

section DefiniteHornSyntax

variable {V : Type*}

/-- A Horn CNF $\Phi$ is *definite Horn* if $c.2 \notin c.1$ for every clause $c \in \Phi$. -/
def IsDefiniteHornCNF (Φ : Finset (Finset V × V)) : Prop :=
  ∀ c ∈ Φ, c.2 ∉ c.1

lemma isDefiniteHornCNF_def (Φ : Finset (Finset V × V)) :
    IsDefiniteHornCNF Φ = ∀ c ∈ Φ, c.2 ∉ c.1 := rfl

@[simp, grind =]
lemma isDefiniteHornCNF_iff {Φ : Finset (Finset V × V)} :
    IsDefiniteHornCNF Φ ↔ ∀ c ∈ Φ, c.2 ∉ c.1 := Iff.rfl

end DefiniteHornSyntax

section HornClauseEval

variable {V : Type*} [DecidableEq V]

/-- Evaluates a Horn implication clause $c = (B, v)$ (`B → v`) at $X \subseteq V$, returning `true`
iff $B \subseteq X \implies v \in X$. -/
def evalHornClause (c : Finset V × V) (X : Finset V) : Bool :=
  decide (c.1 ⊆ X → c.2 ∈ X)

lemma evalHornClause_def (c : Finset V × V) :
    evalHornClause c = fun X ↦ decide (c.1 ⊆ X → c.2 ∈ X) := rfl

lemma evalHornClause_apply (c : Finset V × V) (X : Finset V) :
    evalHornClause c X = decide (c.1 ⊆ X → c.2 ∈ X) := rfl

@[simp, grind =]
lemma evalHornClause_eq_true_iff {c : Finset V × V} {X : Finset V} :
    evalHornClause c X = true ↔ (c.1 ⊆ X → c.2 ∈ X) :=
  decide_eq_true_iff

@[simp, grind =]
lemma evalHornClause_eq_false_iff {c : Finset V × V} {X : Finset V} :
    evalHornClause c X = false ↔ c.1 ⊆ X ∧ c.2 ∉ X := by
  simp [evalHornClause_apply]

/-- Evaluates a finite Horn CNF $\Phi$ at $X \subseteq V$, returning `true` iff every clause
$c \in \Phi$ evaluates to `true` at $X$. -/
def evalHornCNF (Φ : Finset (Finset V × V)) (X : Finset V) : Bool :=
  decide (∀ c ∈ Φ, evalHornClause c X = true)

lemma evalHornCNF_def (Φ : Finset (Finset V × V)) :
    evalHornCNF Φ = fun X ↦ decide (∀ c ∈ Φ, evalHornClause c X = true) := rfl

lemma evalHornCNF_apply (Φ : Finset (Finset V × V)) (X : Finset V) :
    evalHornCNF Φ X = decide (∀ c ∈ Φ, evalHornClause c X = true) := rfl

@[simp, grind =]
lemma evalHornCNF_eq_true_iff {Φ : Finset (Finset V × V)} {X : Finset V} :
    evalHornCNF Φ X = true ↔ ∀ c ∈ Φ, c.1 ⊆ X → c.2 ∈ X := by
  simp [evalHornCNF_apply]

@[simp, grind =]
lemma evalHornCNF_eq_false_iff {Φ : Finset (Finset V × V)} {X : Finset V} :
    evalHornCNF Φ X = false ↔ ∃ c ∈ Φ, c.1 ⊆ X ∧ c.2 ∉ X := by
  simp [evalHornCNF_apply]

@[simp]
lemma evalHornCNF_empty : evalHornCNF (∅ : Finset (Finset V × V)) = fun _ ↦ true := by
  ext X; simp

/-- Evaluating $\Phi_1 \cup \Phi_2$ is the pointwise conjunction of evaluating $\Phi_1$ and
$\Phi_2$. -/
lemma evalHornCNF_union (Φ₁ Φ₂ : Finset (Finset V × V)) :
    evalHornCNF (Φ₁ ∪ Φ₂) = fun X ↦ evalHornCNF Φ₁ X && evalHornCNF Φ₂ X := by
  ext X; exact Bool.eq_iff_iff.mpr (by simp [or_imp, forall_and])

/-- `BooleanFunction.evalHornCNF` is antitone in the clause set $\Phi$. -/
lemma evalHornCNF_anti {Φ₁ Φ₂ : Finset (Finset V × V)} (hsub : Φ₁ ⊆ Φ₂) :
    evalHornCNF Φ₂ ≤ evalHornCNF Φ₁ := by
  rw [le_iff_trueSet_subset]
  intro X hX
  rw [mem_trueSet_iff, evalHornCNF_eq_true_iff] at hX ⊢
  exact fun c hc ↦ hX c (hsub hc)

/-- Bridge to `BooleanFunction.boolConj`: evaluating a Horn CNF $\Phi$ agrees with the finite
Boolean conjunction of its clause evaluations. -/
lemma evalHornCNF_eq_boolConj (Φ : Finset (Finset V × V)) :
    evalHornCNF Φ = boolConj (by classical exact Φ.image evalHornClause) := by
  classical
  ext X
  apply Bool.eq_iff_iff.mpr
  simp only [evalHornCNF_eq_true_iff, boolConj_eq_true_iff, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, evalHornClause_eq_true_iff]

/-- A Boolean function $h : \mathrm{Finset}\,V \to \mathrm{Bool}$ is *definite Horn* if it admits a
definite Horn CNF representation $h = \mathrm{evalHornCNF}\,\Phi$. -/
def IsDefiniteHorn (h : Finset V → Bool) : Prop :=
  ∃ Φ : Finset (Finset V × V), IsDefiniteHornCNF Φ ∧ h = evalHornCNF Φ

lemma isDefiniteHorn_def (h : Finset V → Bool) :
    IsDefiniteHorn h = ∃ Φ : Finset (Finset V × V), IsDefiniteHornCNF Φ ∧ h = evalHornCNF Φ := rfl

@[grind =]
lemma isDefiniteHorn_iff {h : Finset V → Bool} :
    IsDefiniteHorn h ↔ ∃ Φ : Finset (Finset V × V), IsDefiniteHornCNF Φ ∧ h = evalHornCNF Φ :=
  Iff.rfl

end HornClauseEval

section DefiniteHornInterClosed

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Finset.univ` belongs to `trueFinset (evalHornCNF Φ)` for every Horn CNF $\Phi$. -/
lemma univ_mem_trueFinset_evalHornCNF (Φ : Finset (Finset V × V)) :
    Finset.univ ∈ trueFinset (evalHornCNF Φ) := by
  simp

/-- `trueFinset (evalHornCNF Φ)` is closed under binary intersection for every Horn CNF $\Phi$. -/
lemma inter_mem_trueFinset_evalHornCNF {Φ : Finset (Finset V × V)} {A B : Finset V}
    (hA : A ∈ trueFinset (evalHornCNF Φ)) (hB : B ∈ trueFinset (evalHornCNF Φ)) :
    A ∩ B ∈ trueFinset (evalHornCNF Φ) := by
  rw [mem_trueFinset_iff, evalHornCNF_eq_true_iff] at hA hB ⊢
  exact fun c hc hsub ↦ Finset.mem_inter.mpr
    ⟨hA c hc (hsub.trans Finset.inter_subset_left),
      hB c hc (hsub.trans Finset.inter_subset_right)⟩

private lemma inf_mem_of_inter_closed {F S : Finset (Finset V)} (huniv : Finset.univ ∈ F)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) (hSF : S ⊆ F) :
    S.inf id ∈ F := by
  induction S using Finset.induction_on with
  | empty => simpa using huniv
  | insert A s _ ih =>
    rw [Finset.inf_insert, id_eq]
    exact hinter A (hSF (Finset.mem_insert_self A s)) (s.inf id)
      (ih fun B hB ↦ hSF (Finset.mem_insert_of_mem hB))

/-- **Intersection-closure characterization of definite Horn functions.** A Boolean function
$h : \mathrm{Finset}\,V \to \mathrm{Bool}$ is definite Horn if and only if $\mathcal{T}(h)$
contains `Finset.univ` and is closed under binary intersection. -/
theorem isDefiniteHorn_iff_inter_closed {h : Finset V → Bool} :
    IsDefiniteHorn h ↔
      Finset.univ ∈ trueFinset h ∧
        ∀ A ∈ trueFinset h, ∀ B ∈ trueFinset h, A ∩ B ∈ trueFinset h := by
  constructor
  · rintro ⟨Φ, _, rfl⟩
    exact ⟨univ_mem_trueFinset_evalHornCNF Φ,
      fun _ hA _ hB ↦ inter_mem_trueFinset_evalHornCNF hA hB⟩
  · rintro ⟨huniv, hinter⟩
    let Φ : Finset (Finset V × V) :=
      (Finset.univ ×ˢ Finset.univ).filter fun c ↦
        c.2 ∉ c.1 ∧ ∀ T ∈ trueFinset h, c.1 ⊆ T → c.2 ∈ T
    refine ⟨Φ, fun c hc ↦ (Finset.mem_filter.mp hc).2.1, ?_⟩
    rw [← trueFinset_inj]
    ext X
    rw [mem_trueFinset_iff, mem_trueFinset_iff, evalHornCNF_eq_true_iff]
    refine ⟨fun hX c hc ↦ (Finset.mem_filter.mp hc).2.2 X (mem_trueFinset_iff.mpr hX),
      fun hsat ↦ ?_⟩
    let S := (trueFinset h).filter (fun T ↦ X ⊆ T)
    have hY_mem : S.inf id ∈ trueFinset h :=
      inf_mem_of_inter_closed huniv hinter (Finset.filter_subset _ _)
    have hXY : X ⊆ S.inf id := Finset.le_inf fun T hT ↦ (Finset.mem_filter.mp hT).2
    have hYX : S.inf id ⊆ X := by
      intro v hv
      by_contra hvX
      have hc : (X, v) ∈ Φ := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hvX,
          fun T hT hXT ↦ (Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hT, hXT⟩)) hv⟩
      exact hvX (hsat (X, v) hc Subset.rfl)
    exact mem_trueFinset_iff.mp (Finset.Subset.antisymm hXY hYX ▸ hY_mem)

end DefiniteHornInterClosed

/-! ### 2. Closure Operator and Forward Chaining -/

section HornClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *Horn closure* $\mathbb{T}_h(X)$ of $X \subseteq V$ with respect to
$h : \mathrm{Finset}\,V \to \mathrm{Bool}$, defined as the intersection of all true sets of $h$
containing $X$. -/
def hornClosure (h : Finset V → Bool) (X : Finset V) : Finset V :=
  ((trueFinset h).filter (X ⊆ ·)).inf id

lemma hornClosure_def (h : Finset V → Bool) (X : Finset V) :
    hornClosure h X = ((trueFinset h).filter (X ⊆ ·)).inf id := rfl

/-- Extensive property: $X \subseteq \mathbb{T}_h(X)$ for every $h$ and $X$. -/
lemma subset_hornClosure (h : Finset V → Bool) (X : Finset V) :
    X ⊆ hornClosure h X :=
  Finset.le_inf fun _ hT ↦ (Finset.mem_filter.mp hT).2

/-- Minimality of `hornClosure`: every $T \in \mathcal{T}(h)$ with $X \subseteq T$ contains
$\mathbb{T}_h(X)$. -/
lemma hornClosure_minimal {h : Finset V → Bool} {X T : Finset V}
    (hT : T ∈ trueFinset h) (hXT : X ⊆ T) :
    hornClosure h X ⊆ T :=
  Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hT, hXT⟩)

/-- Monotonicity of `hornClosure`: if $X \subseteq Y$, then
$\mathbb{T}_h(X) \subseteq \mathbb{T}_h(Y)$. -/
lemma hornClosure_mono (h : Finset V → Bool) {X Y : Finset V} (hXY : X ⊆ Y) :
    hornClosure h X ⊆ hornClosure h Y :=
  Finset.inf_mono fun _ hT ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, hXY.trans (Finset.mem_filter.mp hT).2⟩

lemma hornClosure_mem_trueFinset_evalHornCNF (Φ : Finset (Finset V × V)) (X : Finset V) :
    hornClosure (evalHornCNF Φ) X ∈ trueFinset (evalHornCNF Φ) :=
  inf_mem_of_inter_closed (univ_mem_trueFinset_evalHornCNF Φ)
    (fun _ hA _ hB ↦ inter_mem_trueFinset_evalHornCNF hA hB) (Finset.filter_subset _ _)

/-- For a definite Horn function $h$, $\mathbb{T}_h(X)$ belongs to `trueFinset h`. -/
lemma hornClosure_mem_trueFinset {h : Finset V → Bool} (hh : IsDefiniteHorn h) (X : Finset V) :
    hornClosure h X ∈ trueFinset h := by
  obtain ⟨huniv, hinter⟩ := isDefiniteHorn_iff_inter_closed.mp hh
  exact inf_mem_of_inter_closed huniv hinter (Finset.filter_subset _ _)

/-- Idempotence of `BooleanFunction.hornClosure` for definite Horn functions. -/
@[simp]
lemma hornClosure_idem {h : Finset V → Bool} (hh : IsDefiniteHorn h) (X : Finset V) :
    hornClosure h (hornClosure h X) = hornClosure h X :=
  Finset.Subset.antisymm
    (hornClosure_minimal (hornClosure_mem_trueFinset hh X) Subset.rfl)
    (subset_hornClosure h (hornClosure h X))

/-- For a definite Horn function $h$, $\mathbb{T}_h(X) = X \iff X \in \mathcal{T}(h)$. -/
lemma hornClosure_eq_self_iff {h : Finset V → Bool} (hh : IsDefiniteHorn h) {X : Finset V} :
    hornClosure h X = X ↔ X ∈ trueFinset h :=
  ⟨fun hEq ↦ hEq ▸ hornClosure_mem_trueFinset hh X, fun hX ↦
    Finset.Subset.antisymm (hornClosure_minimal hX Subset.rfl) (subset_hornClosure h X)⟩

end HornClosure

section ForwardChainStep

variable {V : Type*} [DecidableEq V]

/-- One-step forward chaining operator $\mathbb{T}^1_\Phi(X)$ adding all clause heads $v$ whose
body $B$ is contained in $X$. -/
def forwardChainStep (Φ : Finset (Finset V × V)) (X : Finset V) : Finset V :=
  X ∪ (Φ.filter (fun c ↦ c.1 ⊆ X)).image Prod.snd

lemma forwardChainStep_def (Φ : Finset (Finset V × V)) (X : Finset V) :
    forwardChainStep Φ X = X ∪ (Φ.filter (fun c ↦ c.1 ⊆ X)).image Prod.snd := rfl

@[simp, grind =]
lemma mem_forwardChainStep_iff {Φ : Finset (Finset V × V)} {X : Finset V} {v : V} :
    v ∈ forwardChainStep Φ X ↔ v ∈ X ∨ ∃ B : Finset V, (B, v) ∈ Φ ∧ B ⊆ X := by
  simp only [forwardChainStep_def, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Prod.exists, exists_eq_right]

/-- $X \subseteq \mathbb{T}^1_\Phi(X)$ for every $\Phi$ and $X$. -/
lemma subset_forwardChainStep (Φ : Finset (Finset V × V)) (X : Finset V) :
    X ⊆ forwardChainStep Φ X :=
  Finset.subset_union_left

/-- `forwardChainStep Φ` is monotone in $X$. -/
lemma forwardChainStep_mono (Φ : Finset (Finset V × V)) {X Y : Finset V} (hXY : X ⊆ Y) :
    forwardChainStep Φ X ⊆ forwardChainStep Φ Y := by
  intro v hv
  rcases mem_forwardChainStep_iff.mp hv with hvX | ⟨B, hBΦ, hBX⟩
  · exact mem_forwardChainStep_iff.mpr (Or.inl (hXY hvX))
  · exact mem_forwardChainStep_iff.mpr (Or.inr ⟨B, hBΦ, hBX.trans hXY⟩)

/-- `forwardChainStep Φ X = X` iff `evalHornCNF Φ X = true`. -/
lemma forwardChainStep_eq_self_iff {Φ : Finset (Finset V × V)} {X : Finset V} :
    forwardChainStep Φ X = X ↔ evalHornCNF Φ X = true := by
  rw [evalHornCNF_eq_true_iff]
  refine ⟨fun hEq c hc hsub ↦ ?_,
    fun hsat ↦ Finset.Subset.antisymm ?_ (subset_forwardChainStep Φ X)⟩
  · exact hEq ▸ mem_forwardChainStep_iff.mpr (Or.inr ⟨c.1, by simpa using hc, hsub⟩)
  · intro v hv
    rcases mem_forwardChainStep_iff.mp hv with hvX | ⟨B, hBΦ, hBX⟩
    · exact hvX
    · exact hsat (B, v) hBΦ hBX

/-- $k$-step iterated forward chaining $\mathbb{T}^k_\Phi(X)$. -/
def forwardChainIter (Φ : Finset (Finset V × V)) (k : ℕ) (X : Finset V) : Finset V :=
  (forwardChainStep Φ)^[k] X

lemma forwardChainIter_def (Φ : Finset (Finset V × V)) (k : ℕ) (X : Finset V) :
    forwardChainIter Φ k X = (forwardChainStep Φ)^[k] X := rfl

lemma subset_forwardChainIter (Φ : Finset (Finset V × V)) (k : ℕ) (X : Finset V) :
    X ⊆ forwardChainIter Φ k X := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [forwardChainIter_def, Function.iterate_succ_apply']
    exact ih.trans (subset_forwardChainStep Φ _)

private lemma exists_list_between_step (Φ : Finset (Finset V × V)) (A : Finset V) :
    ∀ D ⊆ forwardChainStep Φ A \ A,
      ∃ L : List (Finset V × V),
        L.length = D.card ∧
        (L.map Prod.snd).Nodup ∧
        (∀ i : Fin L.length, L[i] ∈ Φ ∧
          (L[i]).1 ⊆ A ∪ ((L.take i).map Prod.snd).toFinset ∧
          (L[i]).2 ∉ A) ∧
        ((L.map Prod.snd).toFinset = D) := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨[], by simp, List.nodup_nil, fun i ↦ i.elim0, by simp⟩
  | insert w s hws ih =>
    intro hsub
    have hw : w ∈ forwardChainStep Φ A \ A := hsub (Finset.mem_insert_self w s)
    obtain ⟨L₀, hlen₀, hnd₀, hstep₀, hset₀⟩ :=
      ih fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
    rw [Finset.mem_sdiff] at hw
    rcases mem_forwardChainStep_iff.mp hw.1 with hwA | ⟨B, hBΦ, hBA⟩
    · exact absurd hwA hw.2
    · refine ⟨L₀ ++ [(B, w)], ?_, ?_, fun i ↦ ?_, ?_⟩
      · rw [List.length_append, List.length_singleton, hlen₀, Finset.card_insert_of_notMem hws]
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnd₀, List.nodup_singleton w, fun u hu₁ u' hu₂ hEq ↦ ?_⟩
        rw [List.mem_singleton] at hu₂
        subst hEq; subst hu₂
        exact hws (hset₀ ▸ List.mem_toFinset.mpr hu₁)
      · by_cases hi : i.val < L₀.length
        · let i₀ : Fin L₀.length := ⟨i.val, hi⟩
          have hget : (L₀ ++ [(B, w)])[i] = L₀[i₀] := List.getElem_append_left hi
          have htake : (L₀ ++ [(B, w)]).take i = L₀.take i₀ :=
            List.take_append_of_le_length hi.le
          rw [hget, htake]
          exact hstep₀ i₀
        · have hi_eq : i.val = L₀.length := by
            have hlt : i.val < L₀.length + 1 := by simpa using i.isLt
            omega
          have hget : (L₀ ++ [(B, w)])[i] = (B, w) := by
            change (L₀ ++ [(B, w)])[i.val] = (B, w)
            simp [hi_eq]
          rw [hget]
          exact ⟨hBΦ, hBA.trans Finset.subset_union_left, hw.2⟩
      · rw [List.map_append, List.map_singleton, List.toFinset_append, hset₀]
        ext u; simp

private lemma exists_list_of_iter (Φ : Finset (Finset V × V)) (k : ℕ) (X : Finset V) :
    let Y := forwardChainIter Φ k X
    ∃ L : List (Finset V × V),
      L.length = (Y \ X).card ∧
      (L.map Prod.snd).Nodup ∧
      (∀ i : Fin L.length, L[i] ∈ Φ ∧
        (L[i]).1 ⊆ X ∪ ((L.take i).map Prod.snd).toFinset ∧
        (L[i]).2 ∉ X) ∧
      ((L.map Prod.snd).toFinset = Y \ X) := by
  induction k with
  | zero =>
    dsimp only [forwardChainIter]
    exact ⟨[], by simp, List.nodup_nil, fun i ↦ i.elim0, by simp⟩
  | succ k ih =>
    let Y := forwardChainIter Φ k X
    let Z := forwardChainStep Φ Y
    have hZ_eq : forwardChainIter Φ (k + 1) X = Z := by
      rw [forwardChainIter_def, Function.iterate_succ_apply']; rfl
    obtain ⟨L₁, hlen₁, hnd₁, hstep₁, hset₁⟩ := ih
    obtain ⟨L₂, hlen₂, hnd₂, hstep₂, hset₂⟩ :=
      exists_list_between_step Φ Y (Z \ Y) Subset.rfl
    have hXY : X ⊆ Y := subset_forwardChainIter Φ k X
    have hYZ : Y ⊆ Z := subset_forwardChainStep Φ Y
    have hsdiff_disj : Disjoint (Y \ X) (Z \ Y) :=
      Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦
        (Finset.mem_sdiff.mp hu₂).2 (Finset.mem_sdiff.mp hu₁).1
    have hsdiff_union : (Y \ X) ∪ (Z \ Y) = Z \ X := by
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun ⟨huY, huX⟩ ↦ ⟨hYZ huY, huX⟩)
          (fun ⟨huZ, huY⟩ ↦ ⟨huZ, fun huX ↦ huY (hXY huX)⟩),
        fun ⟨huZ, huX⟩ ↦ if huY : u ∈ Y then Or.inl ⟨huY, huX⟩ else Or.inr ⟨huZ, huY⟩⟩
    rw [hZ_eq]
    refine ⟨L₁ ++ L₂, ?_, ?_, fun i ↦ ?_, ?_⟩
    · rw [List.length_append, hlen₁, hlen₂, ← hsdiff_union,
        Finset.card_union_of_disjoint hsdiff_disj]
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd₁, hnd₂, fun u hu₁ u' hu₂ hEq ↦ ?_⟩
      subst hEq
      exact Finset.disjoint_left.mp hsdiff_disj
        (hset₁ ▸ List.mem_toFinset.mpr hu₁) (hset₂ ▸ List.mem_toFinset.mpr hu₂)
    · by_cases hi : i.val < L₁.length
      · let i₁ : Fin L₁.length := ⟨i.val, hi⟩
        have hget : (L₁ ++ L₂)[i] = L₁[i₁] := List.getElem_append_left hi
        have htake : (L₁ ++ L₂).take i = L₁.take i₁ := List.take_append_of_le_length hi.le
        rw [hget, htake]
        exact hstep₁ i₁
      · have hle : L₁.length ≤ i.val := Nat.le_of_not_lt hi
        have hi₂_lt : i.val - L₁.length < L₂.length := by
          have hlt : i.val < L₁.length + L₂.length := by simpa using i.isLt
          omega
        let i₂ : Fin L₂.length := ⟨i.val - L₁.length, hi₂_lt⟩
        have hget : (L₁ ++ L₂)[i] = L₂[i₂] := List.getElem_append_right (i := i.val) hle
        have htake : (L₁ ++ L₂).take i = L₁ ++ L₂.take i₂ := by
          change (L₁ ++ L₂).take i.val = L₁ ++ L₂.take (i.val - L₁.length)
          rw [List.take_append, List.take_of_length_le hle]
        obtain ⟨hΦ₂, hsub₂, hnotY⟩ := hstep₂ i₂
        rw [hget, htake, List.map_append, List.toFinset_append, ← Finset.union_assoc, hset₁,
          Finset.union_sdiff_of_subset hXY]
        exact ⟨hΦ₂, hsub₂, fun hxX ↦ hnotY (hXY hxX)⟩
    · rw [List.map_append, List.toFinset_append, hset₁, hset₂, hsdiff_union]

end ForwardChainStep

section ForwardChainClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma forwardChainIter_le_of_mem_trueFinset {Φ : Finset (Finset V × V)} {X T : Finset V}
    (hT : T ∈ trueFinset (evalHornCNF Φ)) (hXT : X ⊆ T) (k : ℕ) :
    forwardChainIter Φ k X ⊆ T := by
  have hTfix : forwardChainStep Φ T = T :=
    forwardChainStep_eq_self_iff.mpr (mem_trueFinset_iff.mp hT)
  induction k with
  | zero => exact hXT
  | succ k ih =>
    rw [forwardChainIter_def, Function.iterate_succ_apply']
    exact (forwardChainStep_mono Φ ih).trans hTfix.le

/-- Full forward chaining operator $\mathbb{T}_\Phi(X) := \mathbb{T}^{|V|}_\Phi(X)$. -/
def forwardChain (Φ : Finset (Finset V × V)) (X : Finset V) : Finset V :=
  forwardChainIter Φ (Fintype.card V) X

lemma forwardChain_def (Φ : Finset (Finset V × V)) (X : Finset V) :
    forwardChain Φ X = forwardChainIter Φ (Fintype.card V) X := rfl

/-- $X \subseteq \mathbb{T}_\Phi(X)$ for every $\Phi$ and $X$. -/
lemma subset_forwardChain (Φ : Finset (Finset V × V)) (X : Finset V) :
    X ⊆ forwardChain Φ X :=
  subset_forwardChainIter Φ (Fintype.card V) X

private lemma iterate_eq_of_eq_at {α : Type*} {f : α → α} {x : α} {i : ℕ}
    (hfix : f (f^[i] x) = f^[i] x) : ∀ d : ℕ, f^[i + d] x = f^[i] x
  | 0 => rfl
  | d + 1 => by rw [Nat.add_succ, Function.iterate_succ_apply', iterate_eq_of_eq_at hfix d, hfix]

/-- `forwardChain Φ X` is a fixed point of `forwardChainStep Φ`. -/
@[simp]
lemma forwardChainStep_forwardChain_eq (Φ : Finset (Finset V × V)) (X : Finset V) :
    forwardChainStep Φ (forwardChain Φ X) = forwardChain Φ X := by
  rw [forwardChain_def, forwardChainIter_def]
  by_cases hex : ∃ i ≤ Fintype.card V,
      forwardChainStep Φ ((forwardChainStep Φ)^[i] X) = (forwardChainStep Φ)^[i] X
  · obtain ⟨i, hi, hfix⟩ := hex
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd, iterate_eq_of_eq_at hfix d, hfix]
  · push Not at hex
    have hcard_ge : ∀ k ≤ Fintype.card V + 1, k ≤ ((forwardChainStep Φ)^[k] X).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hssub : (forwardChainStep Φ)^[k] X ⊂
            forwardChainStep Φ ((forwardChainStep Φ)^[k] X) :=
          (subset_forwardChainStep Φ _).ssubset_of_ne (hex k (by omega)).symm
        have hlt : ((forwardChainStep Φ)^[k] X).card < ((forwardChainStep Φ)^[k + 1] X).card := by
          rw [Function.iterate_succ_apply']
          exact Finset.card_lt_card hssub
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
    have h1 := hcard_ge (Fintype.card V + 1) le_rfl
    have h2 : ((forwardChainStep Φ)^[Fintype.card V + 1] X).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega

/-- `forwardChain Φ X` belongs to `trueFinset (evalHornCNF Φ)`. -/
lemma forwardChain_mem_trueFinset (Φ : Finset (Finset V × V)) (X : Finset V) :
    forwardChain Φ X ∈ trueFinset (evalHornCNF Φ) :=
  mem_trueFinset_iff.mpr (forwardChainStep_eq_self_iff.mp (forwardChainStep_forwardChain_eq Φ X))

/-- **Forward chaining computes Horn closure.** For every Horn CNF $\Phi$ and subset
$X \subseteq V$, `forwardChain Φ X` coincides with `hornClosure (evalHornCNF Φ) X`. -/
theorem forwardChain_eq_hornClosure (Φ : Finset (Finset V × V)) (X : Finset V) :
    forwardChain Φ X = hornClosure (evalHornCNF Φ) X :=
  Finset.Subset.antisymm
    (Finset.le_inf fun _ hT ↦
      forwardChainIter_le_of_mem_trueFinset (Finset.mem_filter.mp hT).1
        (Finset.mem_filter.mp hT).2 (Fintype.card V))
    (hornClosure_minimal (forwardChain_mem_trueFinset Φ X) (subset_forwardChain Φ X))

/-- **Derivation sequence for forward chaining.** Setting $Y := \mathbb{T}_\Phi(X)$, there exist a
sequence of added vertices `seq : Fin (Y \ X).card → V` and witnessing clauses
`cls : Fin (Y \ X).card → Finset V × V` in $\Phi$ such that each step adds a fresh vertex derived
from the previously accumulated set and the final union equals $Y$. -/
theorem exists_chain_of_mem_forwardChain (Φ : Finset (Finset V × V)) (X : Finset V) :
    let Y := forwardChain Φ X
    ∃ (seq : Fin (Y \ X).card → V) (cls : Fin (Y \ X).card → Finset V × V),
      (∀ j : Fin (Y \ X).card, cls j ∈ Φ ∧ (cls j).2 = seq j ∧
        (cls j).1 ⊆ X ∪ (Finset.univ.filter (· < j)).image seq ∧
        seq j ∉ X ∪ (Finset.univ.filter (· < j)).image seq) ∧
      X ∪ Finset.univ.image seq = Y := by
  let Y := forwardChain Φ X
  obtain ⟨L, hlen, hnd, hstep, hset⟩ := exists_list_of_iter Φ (Fintype.card V) X
  change L.length = (Y \ X).card at hlen
  change (L.map Prod.snd).toFinset = Y \ X at hset
  let e : Fin (Y \ X).card ≃ Fin L.length := finCongr hlen.symm
  let seq : Fin (Y \ X).card → V := fun j ↦ (L[e j]).2
  let cls : Fin (Y \ X).card → Finset V × V := fun j ↦ L[e j]
  refine ⟨seq, cls, fun j ↦ ?_, ?_⟩
  · obtain ⟨hΦ, hsub, hnotX⟩ := hstep (e j)
    have hprefix :
        ((L.take (e j)).map Prod.snd).toFinset = (Finset.univ.filter (· < j)).image seq := by
      ext u
      simp only [List.mem_toFinset, List.mem_map, List.mem_take_iff_getElem, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hmin : min (e j).val L.length = (e j).val := Nat.min_eq_left (e j).isLt.le
      constructor
      · rintro ⟨c, ⟨k, hk, rfl⟩, rfl⟩
        rw [hmin] at hk
        let j' : Fin (Y \ X).card := ⟨k, by omega⟩
        exact ⟨j', hk, rfl⟩
      · rintro ⟨j', hj'lt, rfl⟩
        exact ⟨L[e j'], ⟨(e j').val, by rw [hmin]; exact hj'lt, rfl⟩, rfl⟩
    refine ⟨hΦ, rfl, hprefix ▸ hsub, fun hmem ↦ ?_⟩
    rcases Finset.mem_union.mp hmem with hX | himg
    · exact hnotX hX
    · obtain ⟨j', hj'lt, heq⟩ := Finset.mem_image.mp himg
      have hnd_get := List.nodup_iff_injective_getElem.mp hnd
      let p' : Fin (L.map Prod.snd).length := ⟨(e j').val, by simp⟩
      let p : Fin (L.map Prod.snd).length := ⟨(e j).val, by simp⟩
      have hmap_eq : (L.map Prod.snd)[p'] = (L.map Prod.snd)[p] := by
        simpa [p', p, seq] using heq
      have hp_eq : p' = p := hnd_get hmap_eq
      have hej_eq : (e j').val = (e j).val := by
        change p'.val = p.val
        exact Fin.val_eq_of_eq hp_eq
      have hj_eq : j' = j := e.injective (Fin.ext hej_eq)
      exact Nat.lt_irrefl _ (hj_eq ▸ (Finset.mem_filter.mp hj'lt).2)
  · have himg : Finset.univ.image seq = (L.map Prod.snd).toFinset := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_iff_getElem]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨(e j).val, by simp, by simp [seq]⟩
      · rintro ⟨k, hk, rfl⟩
        have hkL : k < L.length := by simpa using hk
        exact ⟨e.symm ⟨k, hkL⟩, by simp [seq]⟩
    rw [himg, hset, Finset.union_sdiff_of_subset (subset_forwardChain Φ X)]

end ForwardChainClosure

/-! ### 3. Horn Implicates, Prime Implicates, and Complete CNF -/

section ImplicatesBasic

variable {V : Type*} [DecidableEq V]

/-- A clause $c = (B, v)$ is a *Horn implicate* of $h : \mathrm{Finset}\,V \to \mathrm{Bool}$ if
$v \notin B$ and $h \le \mathrm{evalHornClause}\,c$. -/
def IsHornImplicate (h : Finset V → Bool) (c : Finset V × V) : Prop :=
  c.2 ∉ c.1 ∧ h ≤ evalHornClause c

lemma isHornImplicate_def (h : Finset V → Bool) (c : Finset V × V) :
    IsHornImplicate h c = (c.2 ∉ c.1 ∧ h ≤ evalHornClause c) := rfl

/-- A clause $c = (B, v)$ is a *prime Horn implicate* of $h$ if it is a Horn implicate of $h$ and
no strict subset $B' \subset B$ makes $(B', v)$ a Horn implicate of $h$. -/
def IsPrimeHornImplicate (h : Finset V → Bool) (c : Finset V × V) : Prop :=
  IsHornImplicate h c ∧ ∀ B' ⊂ c.1, ¬ IsHornImplicate h (B', c.2)

lemma isPrimeHornImplicate_def (h : Finset V → Bool) (c : Finset V × V) :
    IsPrimeHornImplicate h c =
      (IsHornImplicate h c ∧ ∀ B' ⊂ c.1, ¬ IsHornImplicate h (B', c.2)) := rfl

@[grind =]
lemma isPrimeHornImplicate_iff {h : Finset V → Bool} {c : Finset V × V} :
    IsPrimeHornImplicate h c ↔
      IsHornImplicate h c ∧ ∀ B' ⊂ c.1, ¬ IsHornImplicate h (B', c.2) := Iff.rfl

/-- Every Horn implicate $(B, v)$ of $h$ shrinks to a prime Horn implicate $(B', v)$ with
$B' \subseteq B$. -/
theorem exists_primeHornImplicate_subset {h : Finset V → Bool} {B : Finset V} {v : V}
    (him : IsHornImplicate h (B, v)) :
    ∃ B' ⊆ B, IsPrimeHornImplicate h (B', v) := by
  classical
  let S : Finset (Finset V) := B.powerset.filter (fun B' ↦ IsHornImplicate h (B', v))
  have hSne : S.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, him⟩⟩
  obtain ⟨B', hB'S, hB'min⟩ := S.exists_min_image Finset.card hSne
  rw [Finset.mem_filter, Finset.mem_powerset] at hB'S
  refine ⟨B', hB'S.1, hB'S.2, fun B'' hssub hB'' ↦ ?_⟩
  have hB''S : B'' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hssub.subset.trans hB'S.1), hB''⟩
  exact Nat.not_lt_of_ge (hB'min B'' hB''S) (Finset.card_lt_card hssub)

end ImplicatesBasic

section ImplicatesFintype

variable {V : Type*} [Fintype V] [DecidableEq V]

@[grind =]
lemma isHornImplicate_iff {h : Finset V → Bool} {c : Finset V × V} :
    IsHornImplicate h c ↔ c.2 ∉ c.1 ∧ ∀ T ∈ trueFinset h, c.1 ⊆ T → c.2 ∈ T := by
  rw [isHornImplicate_def, le_iff_trueFinset_subset]
  refine and_congr_right fun _ ↦ ⟨fun hsub T hT hcT ↦ ?_, fun hall T hT ↦ ?_⟩
  · exact evalHornClause_eq_true_iff.mp (mem_trueFinset_iff.mp (hsub hT)) hcT
  · exact mem_trueFinset_iff.mpr (evalHornClause_eq_true_iff.mpr (hall T hT))

/-- The finite set $\mathrm{PI}(h)$ of all prime Horn implicates of $h$. -/
noncomputable def primeImplicates (h : Finset V → Bool) : Finset (Finset V × V) := by
  classical exact (Finset.univ ×ˢ Finset.univ).filter (IsPrimeHornImplicate h)

lemma primeImplicates_def (h : Finset V → Bool) [DecidablePred (IsPrimeHornImplicate h)] :
    primeImplicates h = (Finset.univ ×ˢ Finset.univ).filter (IsPrimeHornImplicate h) := by
  ext c; simp [primeImplicates]

@[simp, grind =]
lemma mem_primeImplicates_iff {h : Finset V → Bool} {c : Finset V × V} :
    c ∈ primeImplicates h ↔ IsPrimeHornImplicate h c := by
  classical simp [primeImplicates]

/-- **Closure characterization of Horn implicates.** For a definite Horn function $h$, $(B, v)$ is
a Horn implicate of $h$ if and only if $v \in \mathbb{T}_h(B) \setminus B$. -/
theorem isHornImplicate_iff_mem_hornClosure_sdiff {h : Finset V → Bool} (hh : IsDefiniteHorn h)
    {B : Finset V} {v : V} :
    IsHornImplicate h (B, v) ↔ v ∈ hornClosure h B \ B := by
  rw [isHornImplicate_iff, Finset.mem_sdiff, and_comm]
  dsimp only
  refine and_congr_left fun _ ↦
    ⟨fun hall ↦ hall (hornClosure h B) (hornClosure_mem_trueFinset hh B) (subset_hornClosure h B),
      fun hv T hT hBT ↦ hornClosure_minimal hT hBT hv⟩

/-- For every Boolean function $h$, `primeImplicates h` is a definite Horn CNF. -/
theorem isDefiniteHornCNF_primeImplicates (h : Finset V → Bool) :
    IsDefiniteHornCNF (primeImplicates h) :=
  fun _ hc ↦ (mem_primeImplicates_iff.mp hc).1.1

/-- **Complete CNF representation.** Every definite Horn function $h$ is represented by its
complete CNF `primeImplicates h`: $\mathrm{evalHornCNF}(\mathrm{primeImplicates}\,h) = h$. -/
theorem evalHornCNF_primeImplicates_eq {h : Finset V → Bool} (hh : IsDefiniteHorn h) :
    evalHornCNF (primeImplicates h) = h := by
  rw [← trueFinset_inj]
  ext X
  rw [mem_trueFinset_iff, evalHornCNF_eq_true_iff]
  refine ⟨fun hsat ↦ ?_, fun hX c hc hsub ↦
    (isHornImplicate_iff.mp (mem_primeImplicates_iff.mp hc).1).2 X hX hsub⟩
  by_contra hnot
  have hX_notMem : X ∉ trueFinset h := hnot
  have hne : hornClosure h X ≠ X := fun hEq ↦ hX_notMem ((hornClosure_eq_self_iff hh).mp hEq)
  have hnot_sub : ¬ hornClosure h X ⊆ X := fun hsub ↦
    hne (Finset.Subset.antisymm hsub (subset_hornClosure h X))
  obtain ⟨v, hv_cl, hvX⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨B', hB'X, hprime⟩ := exists_primeHornImplicate_subset
    ((isHornImplicate_iff_mem_hornClosure_sdiff hh).mpr (Finset.mem_sdiff.mpr ⟨hv_cl, hvX⟩))
  exact hvX (hsat (B', v) (mem_primeImplicates_iff.mpr hprime) hB'X)

end ImplicatesFintype

/-! ### 4. Minimal Keys and Maximal Nontrivial True Sets -/

section KeysAndModels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset $K \subseteq V$ is a *key* of $h$ if its Horn closure equals `Finset.univ`. -/
def IsKey (h : Finset V → Bool) (K : Finset V) : Prop :=
  hornClosure h K = Finset.univ

lemma isKey_def (h : Finset V → Bool) (K : Finset V) :
    IsKey h K = (hornClosure h K = Finset.univ) := rfl

@[simp, grind =]
lemma isKey_iff {h : Finset V → Bool} {K : Finset V} :
    IsKey h K ↔ hornClosure h K = Finset.univ := Iff.rfl

/-- For a definite Horn function $h$, $K$ is a key iff `Finset.univ` is the unique true set of $h$
containing $K$. -/
lemma isKey_iff_forall_mem_trueFinset {h : Finset V → Bool} (hh : IsDefiniteHorn h)
    {K : Finset V} :
    IsKey h K ↔ ∀ T ∈ trueFinset h, K ⊆ T → T = Finset.univ := by
  rw [isKey_iff]
  exact ⟨fun hK T hT hKT ↦ Finset.eq_univ_of_forall fun v ↦
      hornClosure_minimal hT hKT (hK ▸ Finset.mem_univ v),
    fun hall ↦ hall (hornClosure h K) (hornClosure_mem_trueFinset hh K) (subset_hornClosure h K)⟩

/-- The finite family $\mathcal{K}(h)$ of inclusion-minimal keys of $h$. -/
noncomputable def minKeys (h : Finset V → Bool) : Finset (Finset V) := by
  classical exact Finset.univ.filter (fun K ↦ IsKey h K ∧ ∀ K' ⊂ K, ¬ IsKey h K')

lemma minKeys_def (h : Finset V → Bool)
    [DecidablePred (fun K : Finset V ↦ IsKey h K ∧ ∀ K' ⊂ K, ¬ IsKey h K')] :
    minKeys h = Finset.univ.filter (fun K ↦ IsKey h K ∧ ∀ K' ⊂ K, ¬ IsKey h K') := by
  ext K; simp [minKeys]

@[simp, grind =]
lemma mem_minKeys_iff {h : Finset V → Bool} {K : Finset V} :
    K ∈ minKeys h ↔ IsKey h K ∧ ∀ K' ⊂ K, ¬ IsKey h K' := by
  classical simp [minKeys]

/-- `BooleanFunction.minKeys` is a Sperner antichain under inclusion. -/
theorem isAntichain_minKeys (h : Finset V → Bool) :
    IsAntichain (· ⊆ ·) (minKeys h : Set (Finset V)) := by
  intro K₁ hK₁ K₂ hK₂ hne hsub
  rw [Finset.mem_coe, mem_minKeys_iff] at hK₁ hK₂
  exact hK₂.2 K₁ (hsub.ssubset_of_ne hne) hK₁.1

end KeysAndModels

section MaxModelsOnly

variable {V : Type*} [Fintype V]

/-- The finite family $\mathcal{M}(h)$ of inclusion-maximal proper (`≠ Finset.univ`) true sets of
$h$. -/
noncomputable def maxNontrivialTrueSets (h : Finset V → Bool) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun T ↦
    T ≠ Finset.univ ∧ h T = true ∧ ∀ T', T ⊂ T' → T' ≠ Finset.univ → h T' = false

lemma maxNontrivialTrueSets_def (h : Finset V → Bool)
    [DecidablePred (fun T : Finset V ↦
      T ≠ Finset.univ ∧ h T = true ∧ ∀ T', T ⊂ T' → T' ≠ Finset.univ → h T' = false)] :
    maxNontrivialTrueSets h = Finset.univ.filter fun T ↦
      T ≠ Finset.univ ∧ h T = true ∧ ∀ T', T ⊂ T' → T' ≠ Finset.univ → h T' = false := by
  ext T; simp [maxNontrivialTrueSets]

@[simp, grind =]
lemma mem_maxNontrivialTrueSets_iff {h : Finset V → Bool} {T : Finset V} :
    T ∈ maxNontrivialTrueSets h ↔
      T ≠ Finset.univ ∧ h T = true ∧ ∀ T', T ⊂ T' → T' ≠ Finset.univ → h T' = false := by
  classical simp [maxNontrivialTrueSets]

/-- `BooleanFunction.maxNontrivialTrueSets` is a Sperner antichain under inclusion. -/
theorem isAntichain_maxNontrivialTrueSets (h : Finset V → Bool) :
    IsAntichain (· ⊆ ·) (maxNontrivialTrueSets h : Set (Finset V)) := by
  intro T₁ hT₁ T₂ hT₂ hne hsub
  rw [Finset.mem_coe, mem_maxNontrivialTrueSets_iff] at hT₁ hT₂
  have hf := hT₁.2.2 T₂ (hsub.ssubset_of_ne hne) hT₂.1
  rw [hT₂.2.1] at hf
  exact Bool.noConfusion hf

private lemma exists_subset_maxNontrivialTrueSets {h : Finset V → Bool} {T : Finset V}
    (hTne : T ≠ Finset.univ) (hT : h T = true) :
    ∃ M ∈ maxNontrivialTrueSets h, T ⊆ M := by
  classical
  let S : Finset (Finset V) :=
    Finset.univ.filter (fun M ↦ T ⊆ M ∧ M ≠ Finset.univ ∧ h M = true)
  have hSne : S.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hTne, hT⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image Finset.card hSne
  rw [Finset.mem_filter] at hMS
  obtain ⟨-, hTM, hMne, hMtrue⟩ := hMS
  refine ⟨M, mem_maxNontrivialTrueSets_iff.mpr ⟨hMne, hMtrue, fun T' hssub hT'ne ↦ ?_⟩, hTM⟩
  cases hT' : h T'
  · rfl
  · have hT'S : T' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTM.trans hssub.subset, hT'ne, hT'⟩
    exact absurd (Finset.card_lt_card hssub) (Nat.not_lt_of_ge (hMmax T' hT'S))

end MaxModelsOnly

section KeyModelDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Key--model duality ($\mathcal{K}(h) = \mathcal{M}(h)^{cd}$).** For any definite Horn function
$h$, the minimal keys of $h$ coincide with the minimal transversals of the complement family of
`maxNontrivialTrueSets h`. -/
theorem minKeys_eq_compl_transversalDual {h : Finset V → Bool} (hh : IsDefiniteHorn h) :
    minKeys h = (maxNontrivialTrueSets h).complFamily.transversalDual := by
  have hkey_iff : ∀ X : Finset V, IsKey h X ↔ ∀ M ∈ maxNontrivialTrueSets h, ¬ X ⊆ M := by
    intro X
    rw [isKey_iff_forall_mem_trueFinset hh]
    refine ⟨fun hall M hM hXM ↦ ?_, fun hall T hT hXT ↦ ?_⟩
    · rw [mem_maxNontrivialTrueSets_iff] at hM
      exact hM.1 (hall M (mem_trueFinset_iff.mpr hM.2.1) hXM)
    · by_contra hTne
      obtain ⟨M, hM, hTM⟩ := exists_subset_maxNontrivialTrueSets hTne (mem_trueFinset_iff.mp hT)
      exact hall M hM (hXT.trans hTM)
  ext K
  rw [mem_minKeys_iff, mem_complFamily_transversalDual_iff, hkey_iff K]
  refine and_congr_right fun _ ↦ ?_
  simp only [hkey_iff, not_forall, not_not, exists_prop]

/-- **Key--model duality ($\mathcal{M}(h) = \mathcal{K}(h)^{dc}$).** For any definite Horn function
$h$, the maximal nontrivial true sets of $h$ coincide with the complements of minimal transversals
(maximal independent sets) of `minKeys h`. -/
theorem maxNontrivialTrueSets_eq_transversalDual_compl {h : Finset V → Bool}
    (hh : IsDefiniteHorn h) :
    maxNontrivialTrueSets h = (minKeys h).transversalDual.complFamily := by
  rw [minKeys_eq_compl_transversalDual hh,
    compl_transversalDual_transversalDual_compl_of_isAntichain
      (isAntichain_maxNontrivialTrueSets h)]

end KeyModelDuality

/-! ### 5. Circular CNFs, Hypergraph Horn Functions, Implicate Duality, and Implicate Core -/

section CircularCNF

variable {V : Type*} [DecidableEq V]

/-- The *circular CNF* $\Phi_{\mathcal{H}}$ associated to a finite hypergraph
$\mathcal{H} : \mathrm{Finset}(\mathrm{Finset}\,V)$, consisting of all clauses
$(E \setminus \{v\}, v)$ for $E \in \mathcal{H}$ and $v \in E$. -/
def circularCNF (H : Finset (Finset V)) : Finset (Finset V × V) :=
  H.biUnion fun E ↦ E.image fun v ↦ (E.erase v, v)

lemma circularCNF_def (H : Finset (Finset V)) :
    circularCNF H = H.biUnion fun E ↦ E.image fun v ↦ (E.erase v, v) := rfl

@[simp, grind =]
lemma mem_circularCNF_iff {H : Finset (Finset V)} {c : Finset V × V} :
    c ∈ circularCNF H ↔ ∃ E ∈ H, ∃ v ∈ E, (E.erase v, v) = c := by
  simp [circularCNF_def]

lemma circularCNF_union (H₁ H₂ : Finset (Finset V)) :
    circularCNF (H₁ ∪ H₂) = circularCNF H₁ ∪ circularCNF H₂ := by
  ext c; simp [or_and_right, exists_or]

lemma circularCNF_mono {H₁ H₂ : Finset (Finset V)} (hsub : H₁ ⊆ H₂) :
    circularCNF H₁ ⊆ circularCNF H₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hsub

/-- Every circular CNF `circularCNF H` is a definite Horn CNF. -/
theorem isDefiniteHornCNF_circularCNF (H : Finset (Finset V)) :
    IsDefiniteHornCNF (circularCNF H) := by
  intro c hc
  obtain ⟨E, _, v, _, rfl⟩ := mem_circularCNF_iff.mp hc
  exact Finset.notMem_erase v E

/-- Evaluating `circularCNF H` always yields a definite Horn function. -/
theorem isDefiniteHorn_evalHornCNF_circularCNF (H : Finset (Finset V)) :
    IsDefiniteHorn (evalHornCNF (circularCNF H)) :=
  ⟨circularCNF H, isDefiniteHornCNF_circularCNF H, rfl⟩

private lemma erase_subset_and_notMem_iff {E X : Finset V} {v : V} (hvE : v ∈ E) :
    E.erase v ⊆ X ∧ v ∉ X ↔ E \ X = {v} := by
  constructor
  · rintro ⟨hsub, hvX⟩
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨fun ⟨huE, huX⟩ ↦ ?_, fun huv ↦ huv ▸ ⟨hvE, hvX⟩⟩
    by_contra huv
    exact huX (hsub (Finset.mem_erase.mpr ⟨huv, huE⟩))
  · intro hEq
    have hv_mem : v ∈ E \ X := hEq ▸ Finset.mem_singleton_self v
    refine ⟨fun u hu ↦ ?_, (Finset.mem_sdiff.mp hv_mem).2⟩
    obtain ⟨hu_ne, huE⟩ := Finset.mem_erase.mp hu
    by_contra huX
    have hu_mem : u ∈ E \ X := Finset.mem_sdiff.mpr ⟨huE, huX⟩
    rw [hEq, Finset.mem_singleton] at hu_mem
    exact hu_ne hu_mem

/-- `evalHornCNF (circularCNF H)` evaluates to `true` at $X$ iff no hyperedge $E \in \mathcal{H}$
satisfies $|E \setminus X| = 1$. -/
theorem evalHornCNF_circularCNF_eq_true_iff {H : Finset (Finset V)} {X : Finset V} :
    evalHornCNF (circularCNF H) X = true ↔ ∀ E ∈ H, (E \ X).card ≠ 1 := by
  rw [evalHornCNF_eq_true_iff]
  constructor
  · intro hsat E hE hcard
    obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hcard
    have hvE : v ∈ E := (Finset.mem_sdiff.mp (hvEq ▸ Finset.mem_singleton_self v)).1
    obtain ⟨hsub, hvX⟩ := (erase_subset_and_notMem_iff hvE).mpr hvEq
    exact hvX (hsat (E.erase v, v) (mem_circularCNF_iff.mpr ⟨E, hE, v, hvE, rfl⟩) hsub)
  · intro hall c hc hsub
    obtain ⟨E, hE, v, hvE, rfl⟩ := mem_circularCNF_iff.mp hc
    by_contra hvX
    exact hall E hE
      (by rw [(erase_subset_and_notMem_iff hvE).mp ⟨hsub, hvX⟩, Finset.card_singleton])

theorem evalHornCNF_circularCNF_eq_false_iff {H : Finset (Finset V)} {X : Finset V} :
    evalHornCNF (circularCNF H) X = false ↔ ∃ E ∈ H, (E \ X).card = 1 := by
  rw [← Bool.not_eq_true, evalHornCNF_circularCNF_eq_true_iff]; push Not; rfl

/-- One-step forward chaining on `circularCNF H`: $v \in \mathbb{T}^1_{\Phi_{\mathcal{H}}}(X)$ iff
$v \in X$ or $E \setminus X = \{v\}$ for some $E \in \mathcal{H}$. -/
theorem mem_forwardChainStep_circularCNF_iff {H : Finset (Finset V)} {X : Finset V} {v : V} :
    v ∈ forwardChainStep (circularCNF H) X ↔ v ∈ X ∨ ∃ E ∈ H, E \ X = {v} := by
  rw [mem_forwardChainStep_iff]
  constructor
  · rintro (hvX | ⟨B, hB, hBX⟩)
    · exact Or.inl hvX
    · by_cases hvX : v ∈ X
      · exact Or.inl hvX
      · obtain ⟨E, hE, u, huE, heq⟩ := mem_circularCNF_iff.mp hB
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inr ⟨E, hE, (erase_subset_and_notMem_iff huE).mp ⟨hBX, hvX⟩⟩
  · rintro (hvX | ⟨E, hE, hEq⟩)
    · exact Or.inl hvX
    · have hvE : v ∈ E := (Finset.mem_sdiff.mp (hEq ▸ Finset.mem_singleton_self v)).1
      exact Or.inr ⟨E.erase v, mem_circularCNF_iff.mpr ⟨E, hE, v, hvE, rfl⟩,
        ((erase_subset_and_notMem_iff hvE).mpr hEq).1⟩

/-- A Boolean function $h : \mathrm{Finset}\,V \to \mathrm{Bool}$ is *hypergraph Horn* if it admits
a circular CNF representation $h = \mathrm{evalHornCNF}(\mathrm{circularCNF}\,H)$. -/
def IsHypergraphHorn (h : Finset V → Bool) : Prop :=
  ∃ H : Finset (Finset V), h = evalHornCNF (circularCNF H)

lemma isHypergraphHorn_def (h : Finset V → Bool) :
    IsHypergraphHorn h = ∃ H : Finset (Finset V), h = evalHornCNF (circularCNF H) := rfl

@[grind =]
lemma isHypergraphHorn_iff {h : Finset V → Bool} :
    IsHypergraphHorn h ↔ ∃ H : Finset (Finset V), h = evalHornCNF (circularCNF H) := Iff.rfl

/-- Every hypergraph Horn function is definite Horn. -/
theorem IsHypergraphHorn.isDefiniteHorn {h : Finset V → Bool} (hh : IsHypergraphHorn h) :
    IsDefiniteHorn h := by
  obtain ⟨H, rfl⟩ := hh
  exact isDefiniteHorn_evalHornCNF_circularCNF H

/-- A subset $I \subseteq V$ is an *implicate set* of $f : \mathrm{Finset}\,V \to \mathrm{Bool}$ if
$(I \setminus \{v\}, v)$ is a Horn implicate of $f$ for every $v \in I$. -/
def IsImplicateSet (f : Finset V → Bool) (I : Finset V) : Prop :=
  ∀ v ∈ I, IsHornImplicate f (I.erase v, v)

lemma isImplicateSet_def (f : Finset V → Bool) (I : Finset V) :
    IsImplicateSet f I = ∀ v ∈ I, IsHornImplicate f (I.erase v, v) := rfl

@[grind =]
lemma isImplicateSet_iff {f : Finset V → Bool} {I : Finset V} :
    IsImplicateSet f I ↔ ∀ v ∈ I, IsHornImplicate f (I.erase v, v) := Iff.rfl

end CircularCNF

section HypergraphHornFintype

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite family $\mathcal{I}(f)$ of all implicate sets of $f$. -/
noncomputable def implicateSets (f : Finset V → Bool) : Finset (Finset V) := by
  classical exact Finset.univ.filter (IsImplicateSet f)

lemma implicateSets_def (f : Finset V → Bool) [DecidablePred (IsImplicateSet f)] :
    implicateSets f = Finset.univ.filter (IsImplicateSet f) := by
  ext I; simp [implicateSets]

@[simp, grind =]
lemma mem_implicateSets_iff {f : Finset V → Bool} {I : Finset V} :
    I ∈ implicateSets f ↔ IsImplicateSet f I := by
  classical simp [implicateSets]

lemma implicateSets_anti {f g : Finset V → Bool} (hle : f ≤ g) :
    implicateSets g ⊆ implicateSets f := by
  intro I hI
  rw [mem_implicateSets_iff, isImplicateSet_iff] at hI ⊢
  exact fun v hv ↦ ⟨(hI v hv).1, hle.trans (hI v hv).2⟩

/-- The empty set belongs to `implicateSets f` for every Boolean function $f$. -/
theorem empty_mem_implicateSets (f : Finset V → Bool) : ∅ ∈ implicateSets f := by
  rw [mem_implicateSets_iff, isImplicateSet_iff]
  exact fun v hv ↦ False.elim (Finset.notMem_empty v hv)

/-- `implicateSets f` is closed under binary union. -/
theorem union_mem_implicateSets {f : Finset V → Bool} {I J : Finset V}
    (hI : I ∈ implicateSets f) (hJ : J ∈ implicateSets f) :
    I ∪ J ∈ implicateSets f := by
  rw [mem_implicateSets_iff, isImplicateSet_iff] at hI hJ ⊢
  intro v hv
  rw [isHornImplicate_iff]
  refine ⟨Finset.notMem_erase v _, fun T hT hsub ↦ ?_⟩
  rcases Finset.mem_union.mp hv with hvI | hvJ
  · refine (isHornImplicate_iff.mp (hI v hvI)).2 T hT fun x hx ↦ hsub ?_
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
      Finset.mem_union_left _ (Finset.mem_erase.mp hx).2⟩
  · refine (isHornImplicate_iff.mp (hJ v hvJ)).2 T hT fun x hx ↦ hsub ?_
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
      Finset.mem_union_right _ (Finset.mem_erase.mp hx).2⟩

/-- Every hyperedge of $H$ is an implicate set of `evalHornCNF (circularCNF H)`. -/
theorem subset_implicateSets_circularCNF (H : Finset (Finset V)) :
    H ⊆ implicateSets (evalHornCNF (circularCNF H)) := by
  intro E hE
  rw [mem_implicateSets_iff, isImplicateSet_iff]
  intro v hv
  rw [isHornImplicate_iff]
  refine ⟨Finset.notMem_erase v E, fun T hT hsub ↦ ?_⟩
  rw [mem_trueFinset_iff, evalHornCNF_eq_true_iff] at hT
  exact hT (E.erase v, v) (mem_circularCNF_iff.mpr ⟨E, hE, v, hv, rfl⟩) hsub

/-- For a definite Horn function $h$, $I \in \mathcal{I}(h)$ iff $v \in \mathbb{T}_h(I \setminus
\{v\})$ for every $v \in I$. -/
theorem mem_implicateSets_iff_forall_mem_hornClosure {h : Finset V → Bool}
    (hh : IsDefiniteHorn h) {I : Finset V} :
    I ∈ implicateSets h ↔ ∀ v ∈ I, v ∈ hornClosure h (I.erase v) := by
  rw [mem_implicateSets_iff, isImplicateSet_iff]
  refine forall₂_congr fun v _ ↦ ?_
  rw [isHornImplicate_iff_mem_hornClosure_sdiff hh, Finset.mem_sdiff,
    and_iff_left (Finset.notMem_erase v I)]

lemma card_sdiff_ne_one_of_mem_implicateSets {f : Finset V → Bool} {I T : Finset V}
    (hI : I ∈ implicateSets f) (hT : T ∈ trueFinset f) :
    (I \ T).card ≠ 1 := by
  intro hcard
  obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hcard
  have hvI : v ∈ I := (Finset.mem_sdiff.mp (hvEq ▸ Finset.mem_singleton_self v)).1
  obtain ⟨hsub, hvT⟩ := (erase_subset_and_notMem_iff hvI).mpr hvEq
  exact hvT ((isHornImplicate_iff.mp ((mem_implicateSets_iff.mp hI) v hvI)).2 T hT hsub)

/-- **Minimal hypergraph Horn majorant** $f^\circ := \mathrm{evalHornCNF}(\Phi_{\mathcal{I}(f)})$
of a Boolean function $f : \mathrm{Finset}\,V \to \mathrm{Bool}$. -/
noncomputable def hypergraphHornMajorant (f : Finset V → Bool) : Finset V → Bool :=
  evalHornCNF (circularCNF (implicateSets f))

lemma hypergraphHornMajorant_def (f : Finset V → Bool) :
    hypergraphHornMajorant f = evalHornCNF (circularCNF (implicateSets f)) := rfl

lemma hypergraphHornMajorant_apply (f : Finset V → Bool) (X : Finset V) :
    hypergraphHornMajorant f X = evalHornCNF (circularCNF (implicateSets f)) X := rfl

/-- `hypergraphHornMajorant f` is always hypergraph Horn. -/
theorem isHypergraphHorn_hypergraphHornMajorant (f : Finset V → Bool) :
    IsHypergraphHorn (hypergraphHornMajorant f) :=
  ⟨implicateSets f, rfl⟩

/-- `hypergraphHornMajorant f` dominates $f$: $f \le f^\circ$. -/
theorem le_hypergraphHornMajorant (f : Finset V → Bool) :
    f ≤ hypergraphHornMajorant f := by
  rw [le_iff_trueFinset_subset]
  intro T hT
  rw [mem_trueFinset_iff, hypergraphHornMajorant_apply, evalHornCNF_circularCNF_eq_true_iff]
  exact fun I hI ↦ card_sdiff_ne_one_of_mem_implicateSets hI hT

/-- **False-set characterization of hypergraph Horn functions.** Every Boolean function $h$ is
hypergraph Horn if and only if for every false set $F$ (`h F = false`) there exists an implicate set
$I \in \mathcal{I}(h)$ such that $|I \setminus F| = 1$. -/
theorem isHypergraphHorn_iff_forall_false {h : Finset V → Bool} :
    IsHypergraphHorn h ↔
      ∀ F : Finset V, h F = false → ∃ I ∈ implicateSets h, (I \ F).card = 1 := by
  constructor
  · rintro ⟨H, rfl⟩ F hF
    obtain ⟨E, hEH, hcard⟩ := evalHornCNF_circularCNF_eq_false_iff.mp hF
    exact ⟨E, subset_implicateSets_circularCNF H hEH, hcard⟩
  · intro hfalse
    refine ⟨implicateSets h, ?_⟩
    ext X
    cases hX : h X
    · obtain ⟨I, hI, hcard⟩ := hfalse X hX
      exact (evalHornCNF_circularCNF_eq_false_iff.mpr ⟨I, hI, hcard⟩).symm
    · exact (mem_trueFinset_iff.mp
        ((le_iff_trueFinset_subset.mp (le_hypergraphHornMajorant h))
          (mem_trueFinset_iff.mpr hX))).symm

/-- **True-set characterization of hypergraph Horn functions.** For any hypergraph Horn function
$h$, a subset $T \subseteq V$ belongs to `trueFinset h` iff $|I \setminus T| \ne 1$ for every
$I \in \mathcal{I}(h)$. -/
theorem mem_trueFinset_iff_of_isHypergraphHorn {h : Finset V → Bool} (hh : IsHypergraphHorn h)
    {T : Finset V} :
    T ∈ trueFinset h ↔ ∀ I ∈ implicateSets h, (I \ T).card ≠ 1 := by
  rw [mem_trueFinset_iff]
  refine ⟨fun hT I hI ↦ card_sdiff_ne_one_of_mem_implicateSets hI (mem_trueFinset_iff.mpr hT),
    fun hall ↦ ?_⟩
  cases hT : h T
  · obtain ⟨I, hI, hcard⟩ := isHypergraphHorn_iff_forall_false.mp hh T hT
    exact absurd hcard (hall I hI)
  · rfl

/-- Minimality of `hypergraphHornMajorant`: if $g$ is hypergraph Horn and $f \le g$, then
$f^\circ \le g$. -/
theorem hypergraphHornMajorant_minimal {f g : Finset V → Bool} (hg : IsHypergraphHorn g)
    (hle : f ≤ g) :
    hypergraphHornMajorant f ≤ g := by
  rw [le_iff_trueFinset_subset]
  intro T hT
  rw [mem_trueFinset_iff_of_isHypergraphHorn hg]
  rw [mem_trueFinset_iff, hypergraphHornMajorant_apply, evalHornCNF_circularCNF_eq_true_iff] at hT
  exact fun I hIg ↦ hT I (implicateSets_anti hle hIg)

/-- `hypergraphHornMajorant f` has the same implicate sets as $f$:
$\mathcal{I}(f^\circ) = \mathcal{I}(f)$. -/
@[simp]
theorem implicateSets_hypergraphHornMajorant (f : Finset V → Bool) :
    implicateSets (hypergraphHornMajorant f) = implicateSets f :=
  Finset.Subset.antisymm (implicateSets_anti (le_hypergraphHornMajorant f))
    (subset_implicateSets_circularCNF (implicateSets f))

/-- The *implicate dual* $f^i : \mathrm{Finset}\,V \to \mathrm{Bool}$ of $f$, whose true sets are
the complements of implicate sets of $f$: $\mathcal{T}(f^i) = \mathcal{I}(f)^c$. -/
noncomputable def implicateDual (f : Finset V → Bool) : Finset V → Bool :=
  fun T ↦ by classical exact decide (T ∈ (implicateSets f).complFamily)

lemma implicateDual_def (f : Finset V → Bool)
    [DecidablePred (· ∈ (implicateSets f).complFamily)] :
    implicateDual f = fun T ↦ decide (T ∈ (implicateSets f).complFamily) := by
  ext T; simp [implicateDual]

lemma implicateDual_apply (f : Finset V → Bool) (T : Finset V)
    [Decidable (T ∈ (implicateSets f).complFamily)] :
    implicateDual f T = decide (T ∈ (implicateSets f).complFamily) := by
  simp [implicateDual]

@[simp, grind =]
lemma implicateDual_eq_true_iff {f : Finset V → Bool} {T : Finset V} :
    implicateDual f T = true ↔ T ∈ (implicateSets f).complFamily := by
  classical simp [implicateDual]

@[simp, grind =]
lemma implicateDual_eq_false_iff {f : Finset V → Bool} {T : Finset V} :
    implicateDual f T = false ↔ T ∉ (implicateSets f).complFamily := by
  classical simp [implicateDual]

/-- The family of true sets of `implicateDual f` equals `(implicateSets f).complFamily`. -/
@[simp]
theorem trueFinset_implicateDual (f : Finset V → Bool) :
    trueFinset (implicateDual f) = (implicateSets f).complFamily := by
  ext T; simp

/-- For every Boolean function $f$, its implicate dual `implicateDual f` is definite Horn. -/
theorem isDefiniteHorn_implicateDual (f : Finset V → Bool) :
    IsDefiniteHorn (implicateDual f) := by
  rw [isDefiniteHorn_iff_inter_closed, trueFinset_implicateDual]
  refine ⟨?_, fun A hA B hB ↦ ?_⟩
  · rw [mem_complFamily_iff, Finset.compl_univ]
    exact empty_mem_implicateSets f
  · rw [mem_complFamily_iff] at hA hB ⊢
    rw [Finset.compl_inter]
    exact union_mem_implicateSets hA hB

/-- **Every implicate dual is hypergraph Horn.** For any Boolean function
$f : \mathrm{Finset}\,V \to \mathrm{Bool}$, `implicateDual f` is hypergraph Horn. -/
theorem isHypergraphHorn_implicateDual (f : Finset V → Bool) :
    IsHypergraphHorn (implicateDual f) := by
  rw [isHypergraphHorn_iff_forall_false]
  intro F hF
  rw [implicateDual_eq_false_iff, mem_complFamily_iff, mem_implicateSets_iff,
    isImplicateSet_iff] at hF
  push Not at hF
  obtain ⟨v, hvFc, hnot_imp⟩ := hF
  rw [isHornImplicate_iff] at hnot_imp
  push Not at hnot_imp
  obtain ⟨T, hTf, hsubT, hvT⟩ := hnot_imp (Finset.notMem_erase v Fᶜ)
  refine ⟨Tᶜ, ?_, ?_⟩
  · rw [mem_implicateSets_iff, isImplicateSet_iff]
    intro u huTc
    rw [isHornImplicate_iff]
    refine ⟨Finset.notMem_erase u Tᶜ, fun S hS hsubS ↦ ?_⟩
    by_contra huS
    rw [mem_trueFinset_iff, implicateDual_eq_true_iff, mem_complFamily_iff,
      mem_implicateSets_iff, isImplicateSet_iff] at hS
    have huSc : u ∈ Sᶜ := Finset.mem_compl.mpr huS
    have hSc_sub : Sᶜ.erase u ⊆ T := by
      intro x hx
      obtain ⟨hx_ne, hxSc⟩ := Finset.mem_erase.mp hx
      by_contra hxT
      exact (Finset.mem_compl.mp hxSc)
        (hsubS (Finset.mem_erase.mpr ⟨hx_ne, Finset.mem_compl.mpr hxT⟩))
    exact (Finset.mem_compl.mp huTc) ((isHornImplicate_iff.mp (hS u huSc)).2 T hTf hSc_sub)
  · have hEq : Tᶜ \ F = {v} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton]
      refine ⟨fun ⟨hxT, hxF⟩ ↦ ?_, fun hxv ↦ hxv ▸ ⟨hvT, Finset.mem_compl.mp hvFc⟩⟩
      by_contra hxv
      exact hxT (hsubT (Finset.mem_erase.mpr ⟨hxv, Finset.mem_compl.mpr hxF⟩))
    rw [hEq, Finset.card_singleton]

/-- Taking `implicateDual` is invariant under passing to `hypergraphHornMajorant`:
$(f^\circ)^i = f^i$. -/
@[simp]
theorem implicateDual_majorant_eq (f : Finset V → Bool) :
    implicateDual (hypergraphHornMajorant f) = implicateDual f := by
  rw [← trueFinset_inj, trueFinset_implicateDual, trueFinset_implicateDual,
    implicateSets_hypergraphHornMajorant]

/-- The *implicate core* $\mathbb{I}_{\mathcal{H}}(X)$ of $X \subseteq V$ with respect to a
hypergraph $\mathcal{H}$, defined as the union of all implicate sets of
`evalHornCNF (circularCNF H)` contained in $X$. -/
noncomputable def implicateCore (H : Finset (Finset V)) (X : Finset V) : Finset V :=
  ((implicateSets (evalHornCNF (circularCNF H))).filter (· ⊆ X)).sup id

lemma implicateCore_def (H : Finset (Finset V)) (X : Finset V) :
    implicateCore H X =
      ((implicateSets (evalHornCNF (circularCNF H))).filter (· ⊆ X)).sup id := rfl

/-- `implicateCore H X` is contained in $X$. -/
theorem implicateCore_subset (H : Finset (Finset V)) (X : Finset V) :
    implicateCore H X ⊆ X :=
  Finset.sup_le fun _ hI ↦ (Finset.mem_filter.mp hI).2

private lemma sup_mem_implicateSets {f : Finset V → Bool} {S : Finset (Finset V)}
    (hS : S ⊆ implicateSets f) :
    S.sup id ∈ implicateSets f := by
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_implicateSets f
  | insert I s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact union_mem_implicateSets (hS (Finset.mem_insert_self I s))
      (ih fun J hJ ↦ hS (Finset.mem_insert_of_mem hJ))

/-- `implicateCore H X` is an implicate set of `evalHornCNF (circularCNF H)`. -/
theorem implicateCore_mem_implicateSets (H : Finset (Finset V)) (X : Finset V) :
    implicateCore H X ∈ implicateSets (evalHornCNF (circularCNF H)) :=
  sup_mem_implicateSets (Finset.filter_subset _ _)

/-- Every implicate set $I \in \mathcal{I}(\mathrm{evalHornCNF}(\Phi_{\mathcal{H}}))$ with
$I \subseteq X$ is contained in `implicateCore H X`. -/
theorem subset_implicateCore_of_mem_implicateSets {H : Finset (Finset V)} {I X : Finset V}
    (hI : I ∈ implicateSets (evalHornCNF (circularCNF H))) (hIX : I ⊆ X) :
    I ⊆ implicateCore H X :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hI, hIX⟩)

/-- `implicateCore H X = X` iff $X \in \mathcal{I}(\mathrm{evalHornCNF}(\Phi_{\mathcal{H}}))$. -/
theorem implicateCore_eq_self_iff {H : Finset (Finset V)} {X : Finset V} :
    implicateCore H X = X ↔ X ∈ implicateSets (evalHornCNF (circularCNF H)) :=
  ⟨fun hEq ↦ hEq ▸ implicateCore_mem_implicateSets H X, fun hX ↦
    Finset.Subset.antisymm (implicateCore_subset H X)
      (subset_implicateCore_of_mem_implicateSets hX Subset.rfl)⟩

end HypergraphHornFintype

/-! ### 6. Non-Vacuity and Separation Witnesses on `Fin 3` -/

section Witnesses

/-- Concrete hypergraph Horn witness on `Fin 3` associated to the single $3$-edge `{{0, 1, 2}}`. -/
def hypergraphHornWitnessFinThree : Finset (Fin 3) → Bool :=
  evalHornCNF (circularCNF ({{0, 1, 2}} : Finset (Finset (Fin 3))))

/-- `hypergraphHornWitnessFinThree` is a hypergraph Horn function on `Fin 3`. -/
theorem isHypergraphHorn_hypergraphHornWitnessFinThree :
    IsHypergraphHorn hypergraphHornWitnessFinThree :=
  ⟨{{0, 1, 2}}, rfl⟩

/-- Non-vacuity witness on `Fin 3`: there exists a non-constant hypergraph Horn Boolean function. -/
theorem exists_nontrivial_isHypergraphHorn_fin_three :
    ∃ h : Finset (Fin 3) → Bool,
      IsHypergraphHorn h ∧ h ∅ = true ∧ h {0, 1} = false :=
  ⟨hypergraphHornWitnessFinThree, isHypergraphHorn_hypergraphHornWitnessFinThree,
    by decide, by decide⟩

/-- Concrete definite Horn function on `Fin 3` represented by the single implication `{0} → 1`. -/
def definiteNotHypergraphHornFinThree : Finset (Fin 3) → Bool :=
  evalHornCNF ({({0}, 1)} : Finset (Finset (Fin 3) × Fin 3))

/-- `definiteNotHypergraphHornFinThree` is definite Horn on `Fin 3`. -/
theorem isDefiniteHorn_definiteNotHypergraphHornFinThree :
    IsDefiniteHorn definiteNotHypergraphHornFinThree :=
  ⟨{({0}, 1)}, by rw [isDefiniteHornCNF_iff]; decide, rfl⟩

/-- `definiteNotHypergraphHornFinThree` is not hypergraph Horn on `Fin 3`. -/
theorem not_isHypergraphHorn_definiteNotHypergraphHornFinThree :
    ¬ IsHypergraphHorn definiteNotHypergraphHornFinThree := by
  intro hh
  have hfalse : definiteNotHypergraphHornFinThree {0} = false := by decide
  obtain ⟨I, hI, hcard⟩ := isHypergraphHorn_iff_forall_false.mp hh {0} hfalse
  obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hcard
  have hw_mem : w ∈ I \ {0} := hwEq ▸ Finset.mem_singleton_self w
  obtain ⟨hwI, hw0⟩ := Finset.mem_sdiff.mp hw_mem
  rw [Finset.mem_singleton] at hw0
  by_cases h0I : (0 : Fin 3) ∈ I
  · have hIsub : I.erase 0 ⊆ {w} := fun x hx ↦ by
      obtain ⟨hx0, hxI⟩ := Finset.mem_erase.mp hx
      exact hwEq ▸ Finset.mem_sdiff.mpr ⟨hxI, Finset.notMem_singleton.mpr hx0⟩
    have hw_true : {w} ∈ trueFinset definiteNotHypergraphHornFinThree := by
      rw [mem_trueFinset_iff, definiteNotHypergraphHornFinThree, evalHornCNF_eq_true_iff]
      intro c hc hsub
      rw [Finset.mem_singleton] at hc; subst hc
      exact absurd (Finset.mem_singleton.mp (hsub (Finset.mem_singleton_self 0))).symm hw0
    have h0_in_w :=
      (isHornImplicate_iff.mp ((mem_implicateSets_iff.mp hI) 0 h0I)).2 {w} hw_true hIsub
    exact hw0 (Finset.mem_singleton.mp h0_in_w).symm
  · have hIEq : I = {w} := by
      rw [← hwEq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun hx ↦ ⟨hx, fun hx0 ↦ h0I (hx0 ▸ hx)⟩, fun hx ↦ hx.1⟩
    have hemp_true : (∅ : Finset (Fin 3)) ∈ trueFinset definiteNotHypergraphHornFinThree := by
      rw [mem_trueFinset_iff]; decide
    have hw_empty := (isHornImplicate_iff.mp ((mem_implicateSets_iff.mp hI) w hwI)).2 ∅ hemp_true
      (by simp [hIEq])
    exact Finset.notMem_empty w hw_empty

/-- Separation witness on `Fin 3`: there exists a definite Horn Boolean function that is not
hypergraph Horn. -/
theorem exists_isDefiniteHorn_not_isHypergraphHorn_fin_three :
    ∃ h : Finset (Fin 3) → Bool, IsDefiniteHorn h ∧ ¬ IsHypergraphHorn h :=
  ⟨definiteNotHypergraphHornFinThree, isDefiniteHorn_definiteNotHypergraphHornFinThree,
    not_isHypergraphHorn_definiteNotHypergraphHornFinThree⟩

end Witnesses

end BooleanFunction
