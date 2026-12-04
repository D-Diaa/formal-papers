module

public import PaperLib.ModelTheory.FiniteModelTheory.FiniteVariable.PebbleGame
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Graph Extension Axioms, $(k+1)$-Pebble Equivalence, and Cardinality Sharpness

This module formalizes the $k$-extension axiom `PaperLib.SimpleGraph.extensionAxiomSentence k` in
`FO^{k+1}(Language.graph)` and its first-order sentence translation
`PaperLib.SimpleGraph.extensionAxiom k`, proves its semantic characterizations via injective
`Fin k ↪ V` tuples and `k`-element vertex subsets (and via `≤ k`-element subsets whenever
`(k : ENat) ≤ ENat.card V`), proves that any two graphs of cardinality at least `k` satisfying
`extensionAxiom k` are `(k + 1)`-pebble equivalent
(`PaperLib.SimpleGraph.pebbleEquiv_of_extensionAxiom`) and hence `FO^{k+1}`- and
`L_{∞ω}^{k+1}`-equivalent, gives a non-vacuous finite-cycle witness pair (`C₅` vs `C₆` at `k = 1`),
and proves sharpness of the cardinality hypothesis via `⊥` vs `⊤` on `Fin 2` at `k = 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.SimpleGraph.extensionAxiomSentence`, `PaperLib.SimpleGraph.extensionAxiom`: the
  `(k + 1)`-variable $k$-extension sentence and its `Language.graph.Sentence` translation.
- `PaperLib.SimpleGraph.realize_extensionAxiom_iff`,
  `PaperLib.SimpleGraph.realize_extensionAxiom_iff_finset`,
  `PaperLib.SimpleGraph.realize_extensionAxiom_iff_finset_le`: embedding and finite-subset
  characterizations of `extensionAxiom k`.
- `PaperLib.SimpleGraph.pebbleEquiv_of_extensionAxiom`,
  `PaperLib.SimpleGraph.finVarEquiv_of_extensionAxiom`,
  `PaperLib.SimpleGraph.not_finVarDistinguishable_of_extensionAxiom`,
  `PaperLib.SimpleGraph.finVarInfEquiv_of_extensionAxiom`: `(k + 1)`-pebble, `FO^{k+1}`, and
  `L_{∞ω}^{k+1}` equivalence from `extensionAxiom k` under `k ≤ ENat.card V₁` and
  `k ≤ ENat.card V₂`.
- `PaperLib.SimpleGraph.exists_extensionAxiom_pebbleEquiv_fin_five_fin_six`,
  `PaperLib.SimpleGraph.exists_extensionAxiom_distinguishable_of_card_lt`: non-vacuity (`C₅` vs `C₆`
  at `k = 1`) and cardinality sharpness (`⊥` vs `⊤` on `Fin 2` at `k = 3`).

## References

- R. Fagin (1976), *Probabilities on finite models*, Journal of Symbolic Logic **41**(1), 50–58,
  `doi:10.1017/s0022481200051756`.
- P. G. Kolaitis and M. Y. Vardi (1992), *Infinitary logics and 0–1 laws*, Information and
  Computation **98**(2), 258–294, `doi:10.1016/0890-5401(92)90021-7`.
- H.-D. Ebbinghaus and J. Flum (1995), *Finite Model Theory*, Springer,
  `doi:10.1007/3-540-28788-4`.
- L. Libkin (2004), *Elements of Finite Model Theory*, Springer,
  `doi:10.1007/978-3-662-07003-1`.
-/

public section

universe u v w w' o

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language

/-! ### Syntactic helpers and the $k$-extension axiom -/

section Syntax

private def listAll {L : Language.{u, v}} {k : ℕ} (l : List (Fin k))
    (φ : FinVarFormula L k) : FinVarFormula L k :=
  l.foldr FinVarFormula.all φ

private lemma mem_freeVars_listAll {L : Language.{u, v}} {k : ℕ} (l : List (Fin k))
    (φ : FinVarFormula L k) (i : Fin k) :
    i ∈ (listAll l φ).freeVars ↔ i ∈ φ.freeVars ∧ i ∉ l := by
  induction l with
  | nil => simp [listAll]
  | cons a l ih =>
    simp only [listAll, List.foldr_cons, FinVarFormula.freeVars_all, Finset.mem_erase,
      List.mem_cons, not_or] at ih ⊢
    rw [ih]
    tauto

private lemma realize_listAll {L : Language.{u, v}} {k : ℕ} {M : Type w} [L.Structure M]
    (l : List (Fin k)) (hl : l.Nodup) (φ : FinVarFormula L k) (v₀ : Fin k → M) :
    (listAll l φ).Realize v₀ ↔
      ∀ w : Fin k → M, (∀ i, i ∉ l → w i = v₀ i) → φ.Realize w := by
  induction l generalizing v₀ with
  | nil =>
    constructor
    · intro h w hw
      have hweq : w = v₀ := funext fun i ↦ hw i (by simp)
      rwa [hweq]
    · intro h
      exact h v₀ fun _ _ ↦ rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [listAll, List.foldr_cons, FinVarFormula.realize_all]
    have hih : ∀ x : M, (List.foldr FinVarFormula.all φ l).Realize (Function.update v₀ a x) ↔
        ∀ (w : Fin k → M), (∀ i ∉ l, w i = Function.update v₀ a x i) → φ.Realize w :=
      fun x ↦ ih hl.2 (Function.update v₀ a x)
    simp only [hih]
    constructor
    · intro h w hw
      refine h (w a) w fun i hi ↦ ?_
      by_cases hia : i = a
      · subst hia; simp
      · simp [hia, hw i (by simp [hia, hi])]
    · intro h x w hw
      refine h w fun i hi ↦ ?_
      have hia : i ≠ a := fun heq ↦ hi (heq ▸ List.mem_cons_self)
      have hil : i ∉ l := fun hmem ↦ hi (List.mem_cons_of_mem a hmem)
      simpa [hia] using hw i hil

private lemma realize_listInf_sentence {L : Language.{u, v}} {k : ℕ} {M : Type w} [L.Structure M]
    (l : List (FinVarFormula L k)) (hl : ∀ φ ∈ l, φ.freeVars = ∅)
    (hclosed : (FinVarFormula.listInf l).freeVars = ∅) :
    FinVarSentence.Realize ⟨FinVarFormula.listInf l, hclosed⟩ M ↔
      ∀ (φ : FinVarFormula L k) (hmem : φ ∈ l),
        FinVarSentence.Realize ⟨φ, hl φ hmem⟩ M := by
  induction l with
  | nil =>
    have htop : (⟨FinVarFormula.listInf [], hclosed⟩ : FinVarSentence L k) = ⊤ := rfl
    rw [htop, FinVarSentence.realize_top]
    simp
  | cons φ l ih =>
    have hφ : φ.freeVars = ∅ := hl φ List.mem_cons_self
    have hl' : ∀ ψ ∈ l, ψ.freeVars = ∅ := fun ψ hmem ↦ hl ψ (List.mem_cons_of_mem φ hmem)
    have hc' : (FinVarFormula.listInf l).freeVars = ∅ := by
      simp only [FinVarFormula.mem_freeVars_listInf, Finset.eq_empty_iff_forall_notMem] at hclosed ⊢
      exact fun i ⟨ψ, hψ, hi⟩ ↦ hclosed i ⟨ψ, List.mem_cons_of_mem φ hψ, hi⟩
    have heq : (⟨FinVarFormula.listInf (φ :: l), hclosed⟩ : FinVarSentence L k) =
        ⟨φ, hφ⟩ ⊓ ⟨FinVarFormula.listInf l, hc'⟩ := rfl
    rw [heq, FinVarSentence.realize_inf, ih hl' hc']
    constructor
    · rintro ⟨hhead, htail⟩ ψ hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hhead
      · exact htail ψ hmem'
    · intro h
      exact ⟨h φ List.mem_cons_self, fun ψ hmem ↦ h ψ (List.mem_cons_of_mem φ hmem)⟩

private lemma realize_iInf_sentence {L : Language.{u, v}} {k : ℕ} {M : Type w} [L.Structure M]
    {β : Type*} [Finite β] (f : β → FinVarFormula L k) (hf : ∀ b, (f b).freeVars = ∅)
    (hclosed : (FinVarFormula.iInf f).freeVars = ∅) :
    FinVarSentence.Realize ⟨FinVarFormula.iInf f, hclosed⟩ M ↔
      ∀ b : β, FinVarSentence.Realize ⟨f b, hf b⟩ M := by
  have hl : ∀ φ ∈ (@Finset.univ β (Fintype.ofFinite β)).toList.map f, φ.freeVars = ∅ := by
    rintro _ hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, _, rfl⟩
    exact hf b
  have hcon := realize_listInf_sentence (M := M)
    ((@Finset.univ β (Fintype.ofFinite β)).toList.map f) hl hclosed
  change FinVarSentence.Realize ⟨FinVarFormula.iInf f, hclosed⟩ M ↔ _ at hcon
  rw [hcon]
  constructor
  · intro h b
    have hmem : b ∈ (@Finset.univ β (Fintype.ofFinite β)).toList :=
      Finset.mem_toList.mpr (@Finset.mem_univ β (Fintype.ofFinite β) b)
    exact h (f b) (List.mem_map.mpr ⟨b, hmem, rfl⟩)
  · intro h ψ hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, _, rfl⟩
    exact h b

private noncomputable def extensionDistinctFormula (k : ℕ) :
    FinVarFormula Language.graph (k + 1) :=
  FinVarFormula.iInf fun p : Fin k × Fin k ↦
    if p.1 = p.2 then ⊤ else (FinVarFormula.equal (.var p.1.castSucc) (.var p.2.castSucc)).not

private noncomputable def extensionAdjFormula (k : ℕ) (A : Finset (Fin k)) :
    FinVarFormula Language.graph (k + 1) :=
  FinVarFormula.iInf fun j : Fin k ↦
    (FinVarFormula.equal (.var (Fin.last k)) (.var j.castSucc)).not ⊓
      if j ∈ A then FinVarFormula.rel Language.adj ![.var (Fin.last k), .var j.castSucc]
      else (FinVarFormula.rel Language.adj ![.var (Fin.last k), .var j.castSucc]).not

private noncomputable def extensionBodyFormula (k : ℕ) : FinVarFormula Language.graph (k + 1) :=
  (extensionDistinctFormula k).imp
    (FinVarFormula.iInf fun A : Finset (Fin k) ↦ (extensionAdjFormula k A).ex (Fin.last k))

private lemma extensionBodyFormula_freeVars_subset (k : ℕ) (i : Fin (k + 1)) :
    i ∈ (extensionBodyFormula k).freeVars → i ≠ Fin.last k := by
  intro hi
  simp only [extensionBodyFormula, FinVarFormula.freeVars_imp, Finset.mem_union] at hi
  rcases hi with hd | hadj
  · rw [extensionDistinctFormula, FinVarFormula.mem_freeVars_iInf] at hd
    rcases hd with ⟨⟨p₁, p₂⟩, hp⟩
    by_cases heq : p₁ = p₂
    · simp [heq] at hp
    · simp only [heq, ↓reduceIte, FinVarFormula.freeVars_not, FinVarFormula.freeVars_equal,
        Finset.mem_union, Term.varFinset, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact (Fin.castSucc_lt_last _).ne
  · rw [FinVarFormula.mem_freeVars_iInf] at hadj
    rcases hadj with ⟨A, hA⟩
    rw [FinVarFormula.freeVars_ex, Finset.mem_erase] at hA
    exact hA.1

/-- The `(k + 1)`-variable $k$-extension axiom `extensionAxiomSentence k` as a closed
`FinVarSentence Language.graph (k + 1)`. -/
noncomputable def extensionAxiomSentence (k : ℕ) : FinVarSentence Language.graph (k + 1) :=
  ⟨listAll ((List.finRange k).map Fin.castSucc) (extensionBodyFormula k), by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_freeVars_listAll] at hi
    have hne : i ≠ Fin.last k := extensionBodyFormula_freeVars_subset k i hi.1
    refine hi.2 (List.mem_map.mpr ?_)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨j, List.mem_finRange j, rfl⟩⟩

private lemma extensionAxiomSentence_def (k : ℕ) :
    (extensionAxiomSentence k).1 =
      listAll ((List.finRange k).map Fin.castSucc) (extensionBodyFormula k) := rfl

/-- The $k$-extension axiom as a first-order sentence in `Language.graph`. -/
noncomputable def extensionAxiom (k : ℕ) : Language.graph.Sentence :=
  (extensionAxiomSentence k).toSentence

/-- Definitional unfolding of `SimpleGraph.extensionAxiom`. -/
theorem extensionAxiom_def (k : ℕ) :
    extensionAxiom k = (extensionAxiomSentence k).toSentence := (rfl)

end Syntax

/-! ### Semantic characterizations of `extensionAxiom` -/

section Semantics

private lemma realize_extensionDistinctFormula {V : Type w} (G : SimpleGraph V) {k : ℕ}
    (v : Fin (k + 1) → V) :
    @FinVarFormula.Realize Language.graph (k + 1) V G.structure
      (extensionDistinctFormula k) v ↔ Function.Injective (v ∘ Fin.castSucc) := by
  let _ := G.structure
  rw [extensionDistinctFormula, FinVarFormula.realize_iInf]
  constructor
  · intro h i j hij
    by_contra hne
    have hp := h ⟨i, j⟩
    simp only [hne, ↓reduceIte, FinVarFormula.realize_not, FinVarFormula.realize_equal,
      Term.realize_var] at hp
    exact hp hij
  · intro hinj ⟨i, j⟩
    by_cases heq : i = j
    · simp [heq]
    · simp only [heq, ↓reduceIte, FinVarFormula.realize_not, FinVarFormula.realize_equal,
        Term.realize_var]
      exact fun h ↦ heq (hinj h)

private lemma realize_extensionAdjFormula {V : Type w} (G : SimpleGraph V) {k : ℕ}
    (A : Finset (Fin k)) (y : Fin k → V) (x : V) :
    @FinVarFormula.Realize Language.graph (k + 1) V G.structure
      (extensionAdjFormula k A) (Fin.snoc (α := fun _ ↦ V) y x) ↔
      (∀ i : Fin k, x ≠ y i) ∧ (∀ i ∈ A, G.Adj x (y i)) ∧ (∀ i ∉ A, ¬ G.Adj x (y i)) := by
  let _ := G.structure
  rw [extensionAdjFormula, FinVarFormula.realize_iInf]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i hiA ↦ ?_, fun i hiA ↦ ?_⟩
    · have hi := h i
      simp only [FinVarFormula.realize_inf, FinVarFormula.realize_not,
        FinVarFormula.realize_equal, Term.realize_var, Fin.snoc_last, Fin.snoc_castSucc] at hi
      exact hi.1
    · have hi := h i
      simp only [FinVarFormula.realize_inf, hiA, ↓reduceIte, FinVarFormula.realize_rel] at hi
      have hi2 := hi.2
      change G.Adj (Fin.snoc (α := fun _ ↦ V) y x (Fin.last k))
        (Fin.snoc (α := fun _ ↦ V) y x i.castSucc) at hi2
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using hi2
    · have hi := h i
      simp only [FinVarFormula.realize_inf, hiA, ↓reduceIte, FinVarFormula.realize_not,
        FinVarFormula.realize_rel] at hi
      have hi2 := hi.2
      change ¬ G.Adj (Fin.snoc (α := fun _ ↦ V) y x (Fin.last k))
        (Fin.snoc (α := fun _ ↦ V) y x i.castSucc) at hi2
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using hi2
  · rintro ⟨hne, hpos, hneg⟩ i
    simp only [FinVarFormula.realize_inf, FinVarFormula.realize_not, FinVarFormula.realize_equal,
      Term.realize_var, Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨hne i, ?_⟩
    by_cases hiA : i ∈ A
    · simp only [hiA, ↓reduceIte, FinVarFormula.realize_rel]
      change G.Adj (Fin.snoc (α := fun _ ↦ V) y x (Fin.last k))
        (Fin.snoc (α := fun _ ↦ V) y x i.castSucc)
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using hpos i hiA
    · simp only [hiA, ↓reduceIte, FinVarFormula.realize_not, FinVarFormula.realize_rel]
      change ¬ G.Adj (Fin.snoc (α := fun _ ↦ V) y x (Fin.last k))
        (Fin.snoc (α := fun _ ↦ V) y x i.castSucc)
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using hneg i hiA

private lemma realize_extensionAxiom_zero_isEmpty {V : Type w} (G : SimpleGraph V) [IsEmpty V] :
    ¬ @FirstOrder.Language.Sentence.Realize Language.graph V G.structure (extensionAxiom 0) := by
  let _ := G.structure
  rw [extensionAxiom_def]
  let d0 : FinVarSentence Language.graph 1 :=
    ⟨FinVarFormula.iInf fun p : Fin 0 × Fin 0 ↦
        if p.1 = p.2 then ⊤ else (FinVarFormula.equal (.var p.1.castSucc) (.var p.2.castSucc)).not,
      by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [FinVarFormula.mem_freeVars_iInf] at hi
        rcases hi with ⟨⟨p₁, _⟩, _⟩
        exact p₁.elim0⟩
  let c0 : FinVarSentence Language.graph 1 :=
    ⟨FinVarFormula.iInf fun A : Finset (Fin 0) ↦ (extensionAdjFormula 0 A).ex (Fin.last 0),
      by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [FinVarFormula.mem_freeVars_iInf] at hi
        rcases hi with ⟨A, hA⟩
        rw [FinVarFormula.freeVars_ex, Finset.mem_erase] at hA
        rcases hA with ⟨_, hmem⟩
        rw [extensionAdjFormula, FinVarFormula.mem_freeVars_iInf] at hmem
        rcases hmem with ⟨j, _⟩
        exact j.elim0⟩
  have hsent : extensionAxiomSentence 0 = FinVarSentence.imp d0 c0 := by
    apply Subtype.ext
    rfl
  change FinVarSentence.Realize (extensionAxiomSentence 0) V → False
  rw [hsent, FinVarSentence.realize_imp]
  intro himp
  have hd : FinVarSentence.Realize d0 V := by
    rw [realize_iInf_sentence _ fun ⟨p₁, _⟩ ↦ p₁.elim0]
    intro p
    exact p.1.elim0
  have hconc := himp hd
  rw [realize_iInf_sentence _ fun A ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [FinVarFormula.freeVars_ex, Finset.mem_erase] at hi
    rw [extensionAdjFormula, FinVarFormula.mem_freeVars_iInf] at hi
    rcases hi.2 with ⟨j, _⟩
    exact j.elim0] at hconc
  have h0 := hconc ∅
  have hclosed : ((extensionAdjFormula 0 ∅).not.all (Fin.last 0)).freeVars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [FinVarFormula.freeVars_all, Finset.mem_erase] at hi
    rw [FinVarFormula.freeVars_not, extensionAdjFormula, FinVarFormula.mem_freeVars_iInf] at hi
    rcases hi.2 with ⟨j, _⟩
    exact j.elim0
  have hex_eq : (⟨(extensionAdjFormula 0 ∅).ex (Fin.last 0), by
      rw [FinVarFormula.freeVars_ex]
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        rw [Finset.mem_erase, extensionAdjFormula, FinVarFormula.mem_freeVars_iInf] at hi
        rcases hi.2 with ⟨j, _⟩
        exact j.elim0⟩ : FinVarSentence Language.graph 1) =
      FinVarSentence.not ⟨(extensionAdjFormula 0 ∅).not.all (Fin.last 0), hclosed⟩ := rfl
  rw [hex_eq, FinVarSentence.realize_not] at h0
  refine h0 ?_
  rw [FinVarSentence.realize_def, Sentence.Realize, Formula.Realize, FinVarSentence.toSentence_def]
  dsimp only [FinVarFormula.toFormula_all, BoundedFormula.restrictFreeVar]
  rw [BoundedFormula.realize_all]
  exact fun x ↦ isEmptyElim x

/-- Semantic characterization of `SimpleGraph.extensionAxiom k`: `G` satisfies `extensionAxiom k`
if and only if every `k`-tuple of distinct vertices `y : Fin k ↪ V` admits a vertex `x` outside
the image realizing any prescribed adjacency pattern `A : Finset (Fin k)`. -/
theorem realize_extensionAxiom_iff {V : Type w} (G : SimpleGraph V) (k : ℕ) :
    @FirstOrder.Language.Sentence.Realize _ V G.structure (extensionAxiom k) ↔
      ∀ (y : Fin k ↪ V) (A : Finset (Fin k)),
        ∃ x : V, (∀ i, x ≠ y i) ∧ (∀ i ∈ A, G.Adj x (y i)) ∧ (∀ i ∉ A, ¬ G.Adj x (y i)) := by
  let _ := G.structure
  by_cases hV : Nonempty V
  · let x₀ := Classical.choice hV
    rw [extensionAxiom_def, ← FinVarSentence.realize_def,
      FinVarSentence.realize_iff_formula _ (fun _ ↦ x₀), extensionAxiomSentence_def]
    have hnodup : ((List.finRange k).map Fin.castSucc).Nodup :=
      (List.nodup_finRange k).map (Fin.castSucc_injective k)
    rw [realize_listAll _ hnodup]
    have hnotmem : ∀ i : Fin (k + 1),
        i ∉ (List.finRange k).map Fin.castSucc ↔ i = Fin.last k := by
      intro i
      rw [List.mem_map]
      constructor
      · intro h
        by_contra hne
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        exact h ⟨j, List.mem_finRange j, rfl⟩
      · rintro rfl ⟨j, _, hj⟩
        exact (Fin.castSucc_lt_last j).ne hj
    constructor
    · intro h y A
      have hbody := h (Fin.snoc (α := fun _ ↦ V) (y : Fin k → V) x₀) fun i hi ↦ by
        rw [(hnotmem i).mp hi]
        simp
      simp only [extensionBodyFormula, FinVarFormula.realize_imp,
        realize_extensionDistinctFormula, FinVarFormula.realize_iInf,
        FinVarFormula.realize_ex] at hbody
      have hinj : Function.Injective (Fin.snoc (α := fun _ ↦ V) (y : Fin k → V) x₀ ∘
          Fin.castSucc) := by
        simpa [Function.comp_def] using y.injective
      obtain ⟨x, hx⟩ := hbody hinj A
      have hupd : Function.update (Fin.snoc (α := fun _ ↦ V) (y : Fin k → V) x₀)
          (Fin.last k) x = Fin.snoc (α := fun _ ↦ V) (y : Fin k → V) x := by
        funext j
        refine Fin.lastCases (by simp) (fun i ↦ by
          simp [(Fin.castSucc_lt_last i).ne]) j
      rw [hupd, realize_extensionAdjFormula] at hx
      exact ⟨x, hx⟩
    · intro h w hw
      have hweq : w = Fin.snoc (α := fun _ ↦ V) (w ∘ Fin.castSucc) x₀ := by
        funext j
        refine Fin.lastCases ?_ (fun i ↦ by simp) j
        simpa using hw (Fin.last k) ((hnotmem (Fin.last k)).mpr rfl)
      rw [hweq]
      simp only [extensionBodyFormula, FinVarFormula.realize_imp,
        realize_extensionDistinctFormula, FinVarFormula.realize_iInf,
        FinVarFormula.realize_ex]
      intro hinj A
      have hinj' : Function.Injective (w ∘ Fin.castSucc) := by
        simpa [Function.comp_def] using hinj
      obtain ⟨x, hx⟩ := h ⟨w ∘ Fin.castSucc, hinj'⟩ A
      refine ⟨x, ?_⟩
      have hupd : Function.update (Fin.snoc (α := fun _ ↦ V) (w ∘ Fin.castSucc) x₀)
          (Fin.last k) x = Fin.snoc (α := fun _ ↦ V) (w ∘ Fin.castSucc) x := by
        funext j
        refine Fin.lastCases (by simp) (fun i ↦ by
          simp [(Fin.castSucc_lt_last i).ne]) j
      rw [hupd, realize_extensionAdjFormula]
      exact hx
  · have : IsEmpty V := not_nonempty_iff.mp hV
    cases k with
    | zero =>
      constructor
      · intro h
        exact False.elim (realize_extensionAxiom_zero_isEmpty G h)
      · intro h
        obtain ⟨x, _⟩ := h Function.Embedding.ofIsEmpty ∅
        exact isEmptyElim x
    | succ k' =>
      refine iff_of_true ?_ fun y ↦ isEmptyElim (y 0)
      have hcons : ((List.finRange (k' + 1)).map Fin.castSucc) =
          (0 : Fin (k' + 2)) :: ((List.finRange (k' + 1)).map Fin.castSucc).tail := by
        simp [List.finRange_succ]
      let f₀ : FinVarFormula Language.graph (k' + 2) :=
        listAll (((List.finRange (k' + 1)).map Fin.castSucc).tail) (extensionBodyFormula (k' + 1))
      have hhead : (extensionAxiomSentence (k' + 1)).1 = FinVarFormula.all 0 f₀ := by
        rw [extensionAxiomSentence_def, listAll, hcons, List.foldr_cons]
        rfl
      have hclosed : (FinVarFormula.all 0 f₀).freeVars = ∅ := by
        rw [← hhead]
        exact (extensionAxiomSentence (k' + 1)).2
      have hsent : extensionAxiomSentence (k' + 1) = ⟨FinVarFormula.all 0 f₀, hclosed⟩ :=
        Subtype.ext hhead
      rw [extensionAxiom_def, hsent, ← FinVarSentence.realize_def, FinVarSentence.realize_def,
        Sentence.Realize, Formula.Realize, FinVarSentence.toSentence_def]
      dsimp only [FinVarFormula.toFormula_all, BoundedFormula.restrictFreeVar]
      rw [BoundedFormula.realize_all]
      exact fun x ↦ isEmptyElim x

/-- Finite-subset characterization of `SimpleGraph.extensionAxiom k` (exact cardinality `k`). -/
theorem realize_extensionAxiom_iff_finset {V : Type w} (G : SimpleGraph V) (k : ℕ) :
    @FirstOrder.Language.Sentence.Realize _ V G.structure (extensionAxiom k) ↔
      ∀ (S : Finset V), S.card = k → ∀ A ⊆ S,
        ∃ x : V, x ∉ S ∧ (∀ u ∈ A, G.Adj x u) ∧ (∀ w ∈ S, w ∉ A → ¬ G.Adj x w) := by
  classical
  rw [realize_extensionAxiom_iff]
  constructor
  · intro h S hS A hAS
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
    let y : Fin k ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
    let A₀ : Finset (Fin k) := Finset.univ.filter fun i ↦ y i ∈ A
    obtain ⟨x, hxne, hpos, hneg⟩ := h y A₀
    refine ⟨x, ?_, ?_, ?_⟩
    · intro hxS
      have hyx : y (e.symm ⟨x, hxS⟩) = x := by simp [y, e]
      exact hxne (e.symm ⟨x, hxS⟩) hyx.symm
    · intro u huA
      have huS : u ∈ S := hAS huA
      have hyu : y (e.symm ⟨u, huS⟩) = u := by simp [y, e]
      have hiA₀ : e.symm ⟨u, huS⟩ ∈ A₀ := by simp [A₀, hyu, huA]
      simpa [hyu] using hpos _ hiA₀
    · intro w hwS hwA
      have hyw : y (e.symm ⟨w, hwS⟩) = w := by simp [y, e]
      have hiA₀ : e.symm ⟨w, hwS⟩ ∉ A₀ := by simp [A₀, hyw, hwA]
      simpa [hyw] using hneg _ hiA₀
  · intro h y A₀
    let S : Finset V := Finset.univ.image y
    let A : Finset V := A₀.image y
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ y.injective, Finset.card_fin]
    have hAS : A ⊆ S := Finset.image_subset_image (Finset.subset_univ A₀)
    obtain ⟨x, hxS, hpos, hneg⟩ := h S hS A hAS
    refine ⟨x, fun i hxi ↦ hxS ?_, fun i hiA₀ ↦ hpos (y i) ?_, fun i hiA₀ ↦ hneg (y i) ?_ ?_⟩
    · exact hxi ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
    · exact Finset.mem_image_of_mem y hiA₀
    · exact Finset.mem_image_of_mem y (Finset.mem_univ i)
    · intro hyiA
      rw [Finset.mem_image] at hyiA
      rcases hyiA with ⟨j, hjA₀, hjy⟩
      exact hiA₀ (y.injective hjy ▸ hjA₀)

private lemma exists_notMem_finset_of_card_lt {V : Type w} (S : Finset V) {k : ℕ}
    (hSk : S.card < k) (hk : (k : ENat) ≤ ENat.card V) : ∃ z : V, z ∉ S := by
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective (fun z : V ↦ (⟨z, hnone z⟩ : S)) :=
    fun _ _ h ↦ congrArg Subtype.val h
  have hle : ENat.card V ≤ ENat.card S := ENat.card_le_card_of_injective hinj
  have hcardS : ENat.card S = S.card := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
  rw [hcardS] at hle
  have hkS : k ≤ S.card := Nat.cast_le.mp (hk.trans hle)
  omega

private lemma exists_superset_card_eq {V : Type w} {k : ℕ}
    (hk : (k : ENat) ≤ ENat.card V) (d : ℕ) (S : Finset V) (hS : S.card + d = k) :
    ∃ S' : Finset V, S ⊆ S' ∧ S'.card = k := by
  classical
  induction d generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, by omega⟩
  | succ d ih =>
    have hlt : S.card < k := by omega
    obtain ⟨z, hz⟩ := exists_notMem_finset_of_card_lt S hlt hk
    obtain ⟨S', hSS', hcard⟩ := ih (insert z S) (by rw [Finset.card_insert_of_notMem hz]; omega)
    exact ⟨S', (Finset.subset_insert z S).trans hSS', hcard⟩

/-- Under the cardinality lower bound `(k : ENat) ≤ ENat.card V`, `G ⊨ extensionAxiom k` holds
if and only if every subset `S` of size `≤ k` realizes every adjacency pattern `A ⊆ S`. -/
theorem realize_extensionAxiom_iff_finset_le {V : Type w} (G : SimpleGraph V) {k : ℕ}
    (hk : (k : ENat) ≤ ENat.card V) :
    @FirstOrder.Language.Sentence.Realize _ V G.structure (extensionAxiom k) ↔
      ∀ (S : Finset V), S.card ≤ k → ∀ A ⊆ S,
        ∃ x : V, x ∉ S ∧ (∀ u ∈ A, G.Adj x u) ∧ (∀ w ∈ S, w ∉ A → ¬ G.Adj x w) := by
  classical
  rw [realize_extensionAxiom_iff_finset]
  constructor
  · intro h S hSk A hAS
    obtain ⟨S', hSS', hS'⟩ := exists_superset_card_eq hk (k - S.card) S (by omega)
    obtain ⟨x, hxS', hpos, hneg⟩ := h S' hS' A (hAS.trans hSS')
    exact ⟨x, fun hxS ↦ hxS' (hSS' hxS), hpos, fun w hwS hwA ↦ hneg w (hSS' hwS) hwA⟩
  · intro h S hS A hAS
    exact h S hS.le A hAS

end Semantics

/-! ### Extension axioms imply $(k+1)$-pebble equivalence -/

section PebbleEquivalence

private lemma card_biUnion_toFinset_le {V : Type w} [DecidableEq V] {k : ℕ}
    (t : Finset (Fin (k + 1))) (b : Fin (k + 1) → Option V) :
    (t.biUnion fun j ↦ (b j).toFinset).card ≤ t.card := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    have h1 : (b a).toFinset.card ≤ 1 := by cases b a <;> simp
    exact (Finset.card_union_le _ _).trans (by omega)

private lemma pebble_extension_step {V₁ : Type w} {V₂ : Type w'}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {k : ℕ}
    (hk₂ : (k : ENat) ≤ ENat.card V₂)
    (h₂ : @FirstOrder.Language.Sentence.Realize Language.graph V₂ G₂.structure (extensionAxiom k))
    {a : Fin (k + 1) → Option V₁} {b : Fin (k + 1) → Option V₂}
    (hab : @SamePebbleAtomicType Language.graph V₁ V₂ G₁.structure G₂.structure (k + 1) a b)
    (i : Fin (k + 1)) (x : V₁) :
    ∃ y : V₂, @SamePebbleAtomicType Language.graph V₁ V₂ G₁.structure G₂.structure (k + 1)
      (Function.update a i (some x)) (Function.update b i (some y)) := by
  classical
  let _ := G₁.structure
  let _ := G₂.structure
  by_cases hhit : ∃ j : Fin (k + 1), j ≠ i ∧ a j = some x
  · obtain ⟨j, hji, haj⟩ := hhit
    obtain ⟨y, hbj⟩ := Option.isSome_iff_exists.mp ((hab.isSome_iff j).mp (by simp [haj]))
    let shift : Fin (k + 1) → Fin (k + 1) := fun p ↦ if p = i then j else p
    have ha_shift : ∀ p, Function.update a i (some x) p = a (shift p) := fun p ↦ by
      by_cases hpi : p = i
      · subst hpi; simp [shift, haj]
      · simp [shift, hpi]
    have hb_shift : ∀ p, Function.update b i (some y) p = b (shift p) := fun p ↦ by
      by_cases hpi : p = i
      · subst hpi; simp [shift, hbj]
      · simp [shift, hpi]
    refine ⟨y, fun p ↦ ?_, fun p q m₁ m₂ n₁ n₂ ha₁ ha₂ hb₁ hb₂ ↦ ?_,
      fun R f ms ns ha hb ↦ ?_⟩
    · rw [ha_shift, hb_shift]
      exact hab.isSome_iff (shift p)
    · rw [ha_shift] at ha₁ ha₂
      rw [hb_shift] at hb₁ hb₂
      exact hab.eq_iff ha₁ ha₂ hb₁ hb₂
    · exact hab.rel_iff R (shift ∘ f)
        (fun r ↦ by simpa [ha_shift] using ha r)
        (fun r ↦ by simpa [hb_shift] using hb r)
  · push Not at hhit
    let S : Finset V₂ := (Finset.univ.erase i).biUnion fun j ↦ (b j).toFinset
    have hS_card : S.card ≤ k :=
      (card_biUnion_toFinset_le (Finset.univ.erase i) b).trans (by simp)
    let A : Finset V₂ := S.filter fun w ↦ ∃ j ≠ i, b j = some w ∧ ∃ m, a j = some m ∧ G₁.Adj x m
    have hAS : A ⊆ S := Finset.filter_subset _ _
    obtain ⟨y, hyS, hypos, hyneg⟩ :=
      (realize_extensionAxiom_iff_finset_le G₂ hk₂).mp h₂ S hS_card A hAS
    have hy_not_other : ∀ j ≠ i, b j ≠ some y := by
      intro j hji hbj
      exact hyS (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        by simp [hbj]⟩)
    have hadj_equiv : ∀ {j : Fin (k + 1)} {m : V₁} {n : V₂},
        j ≠ i → a j = some m → b j = some n → (G₁.Adj x m ↔ G₂.Adj y n) := by
      intro j m n hji haj hbj
      have hnS : n ∈ S := Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, by simp [hbj]⟩
      constructor
      · intro hadj
        exact hypos n (Finset.mem_filter.mpr ⟨hnS, j, hji, hbj, m, haj, hadj⟩)
      · intro hadj
        by_contra hnot
        refine hyneg n hnS ?_ hadj
        intro hnA
        rw [Finset.mem_filter] at hnA
        rcases hnA.2 with ⟨j', _, hbj', m', haj', hadj'⟩
        have hmm' : m = m' := (hab.eq_iff haj haj' hbj hbj').mpr rfl
        exact hnot (hmm' ▸ hadj')
    refine ⟨y, fun p ↦ ?_, fun p q m₁ m₂ n₁ n₂ ha₁ ha₂ hb₁ hb₂ ↦ ?_,
      fun R f ms ns ha hb ↦ ?_⟩
    · by_cases hpi : p = i
      · subst hpi; simp
      · simp [hpi, hab.isSome_iff p]
    · by_cases hpi : p = i <;> by_cases hqi : q = i
      · subst hpi hqi
        simp only [Function.update_self, Option.some.injEq] at ha₁ ha₂ hb₁ hb₂
        subst ha₁ ha₂ hb₁ hb₂
        simp
      · subst hpi
        simp only [Function.update_self, Function.update_of_ne hqi, Option.some.injEq]
          at ha₁ ha₂ hb₁ hb₂
        subst ha₁ hb₁
        exact iff_of_false (fun h ↦ hhit q hqi (ha₂ ▸ h ▸ rfl))
          (fun h ↦ hy_not_other q hqi (hb₂ ▸ h ▸ rfl))
      · subst hqi
        simp only [Function.update_self, Function.update_of_ne hpi, Option.some.injEq]
          at ha₁ ha₂ hb₁ hb₂
        subst ha₂ hb₂
        exact iff_of_false (fun h ↦ hhit p hpi (ha₁ ▸ h.symm ▸ rfl))
          (fun h ↦ hy_not_other p hpi (hb₁ ▸ h.symm ▸ rfl))
      · simp only [Function.update_of_ne hpi, Function.update_of_ne hqi] at ha₁ ha₂ hb₁ hb₂
        exact hab.eq_iff ha₁ ha₂ hb₁ hb₂
    · cases R with
      | adj =>
        change G₁.Adj (ms 0) (ms 1) ↔ G₂.Adj (ns 0) (ns 1)
        have ha0 := ha 0; have ha1 := ha 1; have hb0 := hb 0; have hb1 := hb 1
        by_cases hf0 : f 0 = i <;> by_cases hf1 : f 1 = i
        · simp only [hf0, hf1, Function.update_self, Option.some.injEq] at ha0 ha1 hb0 hb1
          rw [← ha0, ← ha1, ← hb0, ← hb1]
          simp
        · simp only [hf0, Function.update_self, Function.update_of_ne hf1,
            Option.some.injEq] at ha0 ha1 hb0 hb1
          subst ha0 hb0
          exact hadj_equiv hf1 ha1 hb1
        · simp only [hf1, Function.update_self, Function.update_of_ne hf0,
            Option.some.injEq] at ha0 ha1 hb0 hb1
          subst ha1 hb1
          rw [G₁.adj_comm, G₂.adj_comm]
          exact hadj_equiv hf0 ha0 hb0
        · simp only [Function.update_of_ne hf0, Function.update_of_ne hf1] at ha0 ha1 hb0 hb1
          exact hab.rel_iff Language.adj f
            (fun r ↦ match r with | 0 => ha0 | 1 => ha1)
            (fun r ↦ match r with | 0 => hb0 | 1 => hb1)

/-- **Extension-axiom theorem for $(k+1)$-pebble equivalence**: if two simple graphs on carriers
`V₁` and `V₂` both have cardinality at least `k` (`k ≤ ENat.card V₁`, `k ≤ ENat.card V₂`) and
both satisfy `extensionAxiom k`, then they are `(k + 1)`-pebble equivalent. -/
theorem pebbleEquiv_of_extensionAxiom {V₁ : Type w} {V₂ : Type w'}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {k : ℕ}
    (hk₁ : (k : ENat) ≤ ENat.card V₁) (hk₂ : (k : ENat) ≤ ENat.card V₂)
    (h₁ : @FirstOrder.Language.Sentence.Realize _ V₁ G₁.structure (extensionAxiom k))
    (h₂ : @FirstOrder.Language.Sentence.Realize _ V₂ G₂.structure (extensionAxiom k)) :
    @PebbleEquiv Language.graph (k + 1) V₁ V₂ G₁.structure G₂.structure := by
  let _ := G₁.structure
  let _ := G₂.structure
  refine ⟨@SamePebbleAtomicType Language.graph V₁ V₂ G₁.structure G₂.structure (k + 1),
    ⟨fun _ ↦ Iff.rfl, fun _ _ _ _ _ _ h ↦ by simp at h, fun R _ _ _ ha _ ↦ by
      cases R with | adj => simp at ha⟩,
    fun _ _ hab ↦ hab, ?_, ?_⟩
  · intro a b hab i x
    exact pebble_extension_step G₁ G₂ hk₂ h₂ hab i x
  · intro a b hab i y
    obtain ⟨x, hx⟩ := pebble_extension_step G₂ G₁ hk₁ h₁
      (@SamePebbleAtomicType.symm Language.graph V₁ V₂ G₁.structure G₂.structure (k + 1)
        a b hab) i y
    exact ⟨x, @SamePebbleAtomicType.symm Language.graph V₂ V₁ G₂.structure G₁.structure (k + 1)
      _ _ hx⟩

/-- Two simple graphs of cardinality at least `k` satisfying `extensionAxiom k` are
`L_{∞ω}^{k+1}`-equivalent over every branching carrier `ι`. -/
theorem finVarInfEquiv_of_extensionAxiom {V₁ : Type w} {V₂ : Type w'}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {k : ℕ}
    (hk₁ : (k : ENat) ≤ ENat.card V₁) (hk₂ : (k : ENat) ≤ ENat.card V₂)
    (h₁ : @FirstOrder.Language.Sentence.Realize _ V₁ G₁.structure (extensionAxiom k))
    (h₂ : @FirstOrder.Language.Sentence.Realize _ V₂ G₂.structure (extensionAxiom k))
    (ι : Type o) :
    @FinVarInfEquiv Language.graph ι (k + 1) V₁ V₂ G₁.structure G₂.structure :=
  @PebbleEquiv.finVarInfEquiv Language.graph _ V₁ V₂ G₁.structure G₂.structure (k + 1)
    (pebbleEquiv_of_extensionAxiom G₁ G₂ hk₁ hk₂ h₁ h₂) ι

/-- Two simple graphs of cardinality at least `k` satisfying `extensionAxiom k` are
`FO^{k+1}`-equivalent. -/
theorem finVarEquiv_of_extensionAxiom {V₁ : Type w} {V₂ : Type w'}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {k : ℕ}
    (hk₁ : (k : ENat) ≤ ENat.card V₁) (hk₂ : (k : ENat) ≤ ENat.card V₂)
    (h₁ : @FirstOrder.Language.Sentence.Realize _ V₁ G₁.structure (extensionAxiom k))
    (h₂ : @FirstOrder.Language.Sentence.Realize _ V₂ G₂.structure (extensionAxiom k)) :
    @FinVarEquiv Language.graph (k + 1) V₁ V₂ G₁.structure G₂.structure :=
  @PebbleEquiv.finVarEquiv Language.graph _ V₁ V₂ G₁.structure G₂.structure (k + 1)
    (pebbleEquiv_of_extensionAxiom G₁ G₂ hk₁ hk₂ h₁ h₂)

/-- Two simple graphs of cardinality at least `k` satisfying `extensionAxiom k` cannot be
distinguished by any `(k + 1)`-variable finitary first-order sentence. -/
theorem not_finVarDistinguishable_of_extensionAxiom {V₁ : Type w} {V₂ : Type w'}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {k : ℕ}
    (hk₁ : (k : ENat) ≤ ENat.card V₁) (hk₂ : (k : ENat) ≤ ENat.card V₂)
    (h₁ : @FirstOrder.Language.Sentence.Realize _ V₁ G₁.structure (extensionAxiom k))
    (h₂ : @FirstOrder.Language.Sentence.Realize _ V₂ G₂.structure (extensionAxiom k)) :
    ¬ @FinVarDistinguishable Language.graph (k + 1) V₁ V₂ G₁.structure G₂.structure :=
  (@not_finVarDistinguishable_iff_finVarEquiv Language.graph (k + 1) V₁ V₂
    G₁.structure G₂.structure).mpr (finVarEquiv_of_extensionAxiom G₁ G₂ hk₁ hk₂ h₁ h₂)

end PebbleEquivalence

/-! ### Non-vacuity (`C₅` vs `C₆` at `k = 1`) and cardinality sharpness (`k = 3` on `Fin 2`) -/

section Witnesses

/-- The cyclic graph on `Fin n` (for `n ≥ 1` via `[NeZero n]`) joining `i` to `i + 1`. -/
@[expose] def cycleModGraph (n : ℕ) [NeZero n] : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem cycleModGraph_adj {n : ℕ} [NeZero n] (i j : Fin n) :
    (cycleModGraph n).Adj i j ↔ i ≠ j ∧ (j = i + 1 ∨ i = j + 1) := Iff.rfl

private lemma cycleFive_models_extensionAxiom_one :
    @FirstOrder.Language.Sentence.Realize _ (Fin 5) (cycleModGraph 5).structure
      (extensionAxiom 1) := by
  rw [realize_extensionAxiom_iff]
  intro y A
  by_cases h0 : (0 : Fin 1) ∈ A
  · refine ⟨y 0 + 1, fun i ↦ ?_, fun i _ ↦ ?_, fun i hi ↦ absurd (by rwa [Fin.eq_zero i]) hi⟩
    · rw [Fin.eq_zero i]
      exact (by decide : ∀ v : Fin 5, v + 1 ≠ v) (y 0)
    · rw [Fin.eq_zero i, cycleModGraph_adj]
      exact ⟨(by decide : ∀ v : Fin 5, v + 1 ≠ v) (y 0), Or.inr rfl⟩
  · refine ⟨y 0 + 2, fun i ↦ ?_, fun i hi ↦ absurd (by rwa [Fin.eq_zero i] at hi) h0,
      fun i _ ↦ ?_⟩
    · rw [Fin.eq_zero i]
      exact (by decide : ∀ v : Fin 5, v + 2 ≠ v) (y 0)
    · rw [Fin.eq_zero i, cycleModGraph_adj]
      exact (by decide : ∀ v : Fin 5, ¬ (v + 2 ≠ v ∧ (v = v + 2 + 1 ∨ v + 2 = v + 1))) (y 0)

private lemma cycleSix_models_extensionAxiom_one :
    @FirstOrder.Language.Sentence.Realize _ (Fin 6) (cycleModGraph 6).structure
      (extensionAxiom 1) := by
  rw [realize_extensionAxiom_iff]
  intro y A
  by_cases h0 : (0 : Fin 1) ∈ A
  · refine ⟨y 0 + 1, fun i ↦ ?_, fun i _ ↦ ?_, fun i hi ↦ absurd (by rwa [Fin.eq_zero i]) hi⟩
    · rw [Fin.eq_zero i]
      exact (by decide : ∀ v : Fin 6, v + 1 ≠ v) (y 0)
    · rw [Fin.eq_zero i, cycleModGraph_adj]
      exact ⟨(by decide : ∀ v : Fin 6, v + 1 ≠ v) (y 0), Or.inr rfl⟩
  · refine ⟨y 0 + 2, fun i ↦ ?_, fun i hi ↦ absurd (by rwa [Fin.eq_zero i] at hi) h0,
      fun i _ ↦ ?_⟩
    · rw [Fin.eq_zero i]
      exact (by decide : ∀ v : Fin 6, v + 2 ≠ v) (y 0)
    · rw [Fin.eq_zero i, cycleModGraph_adj]
      exact (by decide : ∀ v : Fin 6, ¬ (v + 2 ≠ v ∧ (v = v + 2 + 1 ∨ v + 2 = v + 1))) (y 0)

/-- Non-vacuous finite witness pair for `pebbleEquiv_of_extensionAxiom`: the cycles `C₅` and
`C₆` both have cardinality `≥ 1` and satisfy `extensionAxiom 1`, hence are `2`-pebble, `FO^2`-,
and `L_{∞ω}^2`-equivalent despite having different vertex cardinalities. -/
theorem exists_extensionAxiom_pebbleEquiv_fin_five_fin_six :
    Nontrivial (Fin 5) ∧ Nontrivial (Fin 6) ∧
      (1 : ENat) ≤ ENat.card (Fin 5) ∧ (1 : ENat) ≤ ENat.card (Fin 6) ∧
      @FirstOrder.Language.Sentence.Realize _ (Fin 5) (cycleModGraph 5).structure
        (extensionAxiom 1) ∧
      @FirstOrder.Language.Sentence.Realize _ (Fin 6) (cycleModGraph 6).structure
        (extensionAxiom 1) ∧
      @PebbleEquiv Language.graph 2 (Fin 5) (Fin 6)
        (cycleModGraph 5).structure (cycleModGraph 6).structure ∧
      @FinVarEquiv Language.graph 2 (Fin 5) (Fin 6)
        (cycleModGraph 5).structure (cycleModGraph 6).structure ∧
      @FinVarInfEquiv Language.graph Empty 2 (Fin 5) (Fin 6)
        (cycleModGraph 5).structure (cycleModGraph 6).structure := by
  have hk5 : (1 : ENat) ≤ ENat.card (Fin 5) := by simp
  have hk6 : (1 : ENat) ≤ ENat.card (Fin 6) := by simp
  exact ⟨inferInstance, inferInstance, hk5, hk6,
    cycleFive_models_extensionAxiom_one, cycleSix_models_extensionAxiom_one,
    pebbleEquiv_of_extensionAxiom (cycleModGraph 5) (cycleModGraph 6) hk5 hk6
      cycleFive_models_extensionAxiom_one cycleSix_models_extensionAxiom_one,
    finVarEquiv_of_extensionAxiom (cycleModGraph 5) (cycleModGraph 6) hk5 hk6
      cycleFive_models_extensionAxiom_one cycleSix_models_extensionAxiom_one,
    finVarInfEquiv_of_extensionAxiom (cycleModGraph 5) (cycleModGraph 6) hk5 hk6
      cycleFive_models_extensionAxiom_one cycleSix_models_extensionAxiom_one Empty⟩

private lemma fin_two_models_extensionAxiom_of_three_le (G : SimpleGraph (Fin 2))
    {k : ℕ} (hk : 3 ≤ k) :
    @FirstOrder.Language.Sentence.Realize _ (Fin 2) G.structure (extensionAxiom k) := by
  rw [realize_extensionAxiom_iff]
  intro y
  have hle := Fintype.card_le_of_injective y y.injective
  simp only [Fintype.card_fin] at hle
  omega

/-- **Sharpness of the cardinality hypothesis in `pebbleEquiv_of_extensionAxiom`**: for `k = 3`,
the edgeless and complete graphs on `Fin 2` both have `ENat.card < 3` and both vacuously satisfy
`extensionAxiom 3`, yet are `FO^4`-distinguishable and not `4`-pebble equivalent. -/
theorem exists_extensionAxiom_distinguishable_of_card_lt :
    ∃ (V₁ V₂ : Type) (_ : Nontrivial V₁) (_ : Nontrivial V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      ENat.card V₁ < 3 ∧ ENat.card V₂ < 3 ∧
        @FirstOrder.Language.Sentence.Realize _ V₁ G₁.structure (extensionAxiom 3) ∧
        @FirstOrder.Language.Sentence.Realize _ V₂ G₂.structure (extensionAxiom 3) ∧
        @FinVarDistinguishable Language.graph 4 V₁ V₂ G₁.structure G₂.structure ∧
        ¬ @PebbleEquiv Language.graph 4 V₁ V₂ G₁.structure G₂.structure := by
  have hcard : ENat.card (Fin 2) < 3 := by
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  have hdist : @FinVarDistinguishable Language.graph 4 (Fin 2) (Fin 2)
      (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure :=
    (@FinVarDistinguishable.mono Language.graph (Fin 2) (Fin 2)
      (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure 2 4 (by decide)
      (@FinVarDistinguishable.symm Language.graph (Fin 2) (Fin 2)
        (⊤ : SimpleGraph (Fin 2)).structure (⊥ : SimpleGraph (Fin 2)).structure 2
        finVarDistinguishable_two_bot_top_fin_two))
  have hnotpeb : ¬ @PebbleEquiv Language.graph 4 (Fin 2) (Fin 2)
      (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure := by
    intro hpeb
    have hfin := @PebbleEquiv.finVarEquiv Language.graph _ (Fin 2) (Fin 2)
      (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure 4 hpeb
    exact (@not_finVarDistinguishable_iff_finVarEquiv Language.graph 4 (Fin 2) (Fin 2)
      (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure).mpr hfin hdist
  exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, ⊥, ⊤, hcard, hcard,
    fin_two_models_extensionAxiom_of_three_le ⊥ (le_refl 3),
    fin_two_models_extensionAxiom_of_three_le ⊤ (le_refl 3), hdist, hnotpeb⟩

end Witnesses

end PaperLib.SimpleGraph
