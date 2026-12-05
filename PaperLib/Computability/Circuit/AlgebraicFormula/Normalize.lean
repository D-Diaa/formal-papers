module

public import PaperLib.Computability.Circuit.AlgebraicFormula.ParseTree

/-!
# Algebraic Formula Normalization: Structural Fan-In Predicates and Root Scaling

This module develops structural fan-in and adjacency predicates together with root-scaling
transformations for algebraic formulas over a field `F`.

## Main definitions

- `PaperLib.AlgFormula.ParseTree.cast`: transport of a parse tree across a formula equality.
- `PaperLib.AlgFormula.HasMinFanIn`, `PaperLib.AlgFormula.HasExactFanIn`,
  `PaperLib.AlgFormula.NoAdjacentSums`: minimum/exact gate fan-in and alternating sum-product
  predicates.
- `PaperLib.AlgFormula.scaleGate`, `PaperLib.AlgFormula.scaleRoot`,
  `PaperLib.AlgFormula.scaleRootFanInTwo`: scalar absorption into root gates.

## Main results

- `PaperLib.AlgFormula.NoAdjacentSums.depth_le_two_mul_prodDepth_add_one`: sharp alternating depth
  bound `depth ≤ 2 * prodDepth + 1`.
- `PaperLib.AlgFormula.syntacticDegree_le_size`,
  `PaperLib.AlgFormula.HasMinFanIn.depth_add_one_le_size`: basic syntactic degree and depth-size
  inequalities.
- `PaperLib.AlgFormula.evalNC_scaleGate`, `PaperLib.AlgFormula.evalNC_scaleRoot`,
  `PaperLib.AlgFormula.evalNC_scaleRootFanInTwo`: evaluation and structural preservation for root
  scaling operators.

## References

- A. Shpilka and A. Yehudayoff, *Arithmetic Circuits: A survey of recent results and open
  questions*, Foundations and Trends in Theoretical Computer Science 5 (2010), 207–388,
  doi:10.1561/0400000039.
- R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity* (2021), GitHub
  survey.
-/

public section

namespace PaperLib

namespace AlgFormula

private lemma foldr_max_le_iff {α : Type*} (l : List α) (g : α → ℕ) (n : ℕ) :
    (l.map g).foldr max 0 ≤ n ↔ ∀ a ∈ l, g a ≤ n := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma le_foldr_max_of_mem {α : Type*} {l : List α} {g : α → ℕ} {a : α}
    (ha : a ∈ l) : g a ≤ (l.map g).foldr max 0 :=
  (foldr_max_le_iff l g _).mp le_rfl a ha

private lemma foldr_max_mono {α : Type*} (l : List α) (g h : α → ℕ)
    (hgh : ∀ a ∈ l, g a ≤ h a) :
    (l.map g).foldr max 0 ≤ (l.map h).foldr max 0 :=
  (foldr_max_le_iff l g _).mpr fun a ha ↦ (hgh a ha).trans (le_foldr_max_of_mem ha)

private lemma foldr_max_le_sum {α : Type*} (l : List α) (g : α → ℕ) :
    (l.map g).foldr max 0 ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, max_le_iff]
    exact ⟨Nat.le_add_right _ _, ih.trans (Nat.le_add_left _ _)⟩

private lemma max_add_le_sum {α : Type*} (l : List α) (g h : α → ℕ)
    (hgh : ∀ a ∈ l, g a ≤ h a) :
    (l.map g).foldr max 0 ≤ (l.map h).sum :=
  (foldr_max_mono l g h hgh).trans (foldr_max_le_sum l h)

/-- Transport a `ParseTree` across a formula equality without changing its word. -/
@[expose] def ParseTree.cast {F ι : Type*} {f g : AlgFormula F ι} (h : f = g)
    (t : ParseTree F ι f) : ParseTree F ι g := h ▸ t

@[simp] theorem ParseTree.word_cast {F ι : Type*} {f g : AlgFormula F ι} (h : f = g)
    (t : ParseTree F ι f) : (t.cast h).word = t.word := by
  subst h; rfl

@[simp] theorem ParseTree.cast_rfl {F ι : Type*} {f : AlgFormula F ι}
    (t : ParseTree F ι f) : t.cast rfl = t := rfl

section StructuralPredicates

variable {F ι : Type*}

/-- Every internal gate of `f` has fan-in at least `k`. -/
@[expose] def HasMinFanIn (k : ℕ) (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ match g with
    | .sum cs | .prod cs => k ≤ cs.length
    | _ => True

@[simp] theorem hasMinFanIn_constOne (k : ℕ) :
    (.constOne : AlgFormula F ι).HasMinFanIn k := by simp [HasMinFanIn]

@[simp] theorem hasMinFanIn_var (k : ℕ) (x : ι) :
    (.var x : AlgFormula F ι).HasMinFanIn k := by simp [HasMinFanIn]

/-- Characterization of `HasMinFanIn` on a `sum` gate. -/
theorem hasMinFanIn_sum_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).HasMinFanIn k ↔
      k ≤ cs.length ∧ ∀ cg ∈ cs, cg.2.HasMinFanIn k := by
  rw [HasMinFanIn, forallGates_sum_iff]
  rfl

/-- Characterization of `HasMinFanIn` on a `prod` gate. -/
theorem hasMinFanIn_prod_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).HasMinFanIn k ↔
      k ≤ cs.length ∧ ∀ cg ∈ cs, cg.2.HasMinFanIn k := by
  rw [HasMinFanIn, forallGates_prod_iff]
  rfl

/-- `HasMinFanIn` is inherited by arbitrary subformulas. -/
theorem HasMinFanIn.subformula {k : ℕ} {g f : AlgFormula F ι} (hf : f.HasMinFanIn k)
    (hsub : Subformula g f) : g.HasMinFanIn k := by
  rw [HasMinFanIn, forallGates_iff_forall_subformula] at hf ⊢
  exact fun g' hg' ↦ hf g' (hg'.trans hsub)

/-- `HasMinFanIn k` implies `HasMinProdFanIn k`. -/
theorem HasMinFanIn.hasMinProdFanIn {k : ℕ} {f : AlgFormula F ι} (hf : f.HasMinFanIn k) :
    f.HasMinProdFanIn k := by
  rw [HasMinFanIn, forallGates_iff_forall_subformula] at hf
  rw [hasMinProdFanIn_iff]
  intro g hsub
  have hg := hf g hsub
  cases g with
  | sum _ => trivial
  | constOne | var _ | prod _ => exact hg

/-- Every internal gate of `f` has fan-in exactly `k`. -/
@[expose] def HasExactFanIn (k : ℕ) (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ match g with
    | .sum cs | .prod cs => cs.length = k
    | _ => True

@[simp] theorem hasExactFanIn_constOne (k : ℕ) :
    (.constOne : AlgFormula F ι).HasExactFanIn k := by simp [HasExactFanIn]

@[simp] theorem hasExactFanIn_var (k : ℕ) (x : ι) :
    (.var x : AlgFormula F ι).HasExactFanIn k := by simp [HasExactFanIn]

/-- Characterization of `HasExactFanIn` on a `sum` gate. -/
theorem hasExactFanIn_sum_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).HasExactFanIn k ↔
      cs.length = k ∧ ∀ cg ∈ cs, cg.2.HasExactFanIn k := by
  rw [HasExactFanIn, forallGates_sum_iff]
  rfl

/-- Characterization of `HasExactFanIn` on a `prod` gate. -/
theorem hasExactFanIn_prod_iff (k : ℕ) (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).HasExactFanIn k ↔
      cs.length = k ∧ ∀ cg ∈ cs, cg.2.HasExactFanIn k := by
  rw [HasExactFanIn, forallGates_prod_iff]
  rfl

/-- `HasExactFanIn` is inherited by arbitrary subformulas. -/
theorem HasExactFanIn.subformula {k : ℕ} {g f : AlgFormula F ι} (hf : f.HasExactFanIn k)
    (hsub : Subformula g f) : g.HasExactFanIn k := by
  rw [HasExactFanIn, forallGates_iff_forall_subformula] at hf ⊢
  exact fun g' hg' ↦ hf g' (hg'.trans hsub)

/-- `HasExactFanIn k` implies `HasFanInLe k`. -/
theorem HasExactFanIn.hasFanInLe {k : ℕ} {f : AlgFormula F ι} (hf : f.HasExactFanIn k) :
    f.HasFanInLe k := by
  rw [HasExactFanIn, forallGates_iff_forall_subformula] at hf
  rw [hasFanInLe_iff]
  intro g hsub
  have hg := hf g hsub
  cases g with
  | constOne | var _ => simp
  | sum cs | prod cs => exact le_of_eq hg

/-- `HasExactFanIn k` implies `HasMinFanIn k`. -/
theorem HasExactFanIn.hasMinFanIn {k : ℕ} {f : AlgFormula F ι} (hf : f.HasExactFanIn k) :
    f.HasMinFanIn k := by
  rw [HasExactFanIn, forallGates_iff_forall_subformula] at hf
  rw [HasMinFanIn, forallGates_iff_forall_subformula]
  intro g hsub
  have hg := hf g hsub
  cases g <;> simp [hg]

/-- No `+`-gate in `f` has a `+`-gate as a direct child. -/
@[expose] def NoAdjacentSums (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ match g with
    | .sum cs => ∀ cg ∈ cs, match cg.2 with | .sum _ => False | _ => True
    | _ => True

@[simp] theorem noAdjacentSums_constOne :
    (.constOne : AlgFormula F ι).NoAdjacentSums := by simp [NoAdjacentSums]

@[simp] theorem noAdjacentSums_var (x : ι) :
    (.var x : AlgFormula F ι).NoAdjacentSums := by simp [NoAdjacentSums]

/-- Characterization of `NoAdjacentSums` on a `sum` gate. -/
theorem noAdjacentSums_sum_iff (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.sum cs).NoAdjacentSums ↔
      (∀ cg ∈ cs, match cg.2 with | .sum _ => False | _ => True) ∧
        ∀ cg ∈ cs, cg.2.NoAdjacentSums := by
  rw [NoAdjacentSums, forallGates_sum_iff]
  rfl

/-- Characterization of `NoAdjacentSums` on a `prod` gate. -/
theorem noAdjacentSums_prod_iff (cs : List (F × AlgFormula F ι)) :
    (AlgFormula.prod cs).NoAdjacentSums ↔ ∀ cg ∈ cs, cg.2.NoAdjacentSums := by
  rw [NoAdjacentSums, forallGates_prod_iff]
  exact and_iff_right trivial

/-- `NoAdjacentSums` is inherited by arbitrary subformulas. -/
theorem NoAdjacentSums.subformula {g f : AlgFormula F ι} (hf : f.NoAdjacentSums)
    (hsub : Subformula g f) : g.NoAdjacentSums := by
  rw [NoAdjacentSums, forallGates_iff_forall_subformula] at hf ⊢
  exact fun g' hg' ↦ hf g' (hg'.trans hsub)

private lemma depth_le_two_mul_prodDepth_aux (f : AlgFormula F ι) (hf : f.NoAdjacentSums) :
    f.depth ≤ 2 * f.prodDepth + 1 ∧
      ((∀ cs, f ≠ .sum cs) → f.depth ≤ 2 * f.prodDepth) := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    have hgate := (noAdjacentSums_sum_iff cs).mp hf
    have hchildren : ∀ cg ∈ cs, cg.2.depth ≤ 2 * cg.2.prodDepth := by
      intro cg hcg
      have h1 := hgate.1 cg hcg
      refine (ih cg hcg (hgate.2 cg hcg)).2 fun cs' hcs' ↦ ?_
      rw [hcs'] at h1
      exact h1
    have hmax : (cs.map fun cg ↦ cg.2.depth).foldr max 0 ≤
        2 * (cs.map fun cg ↦ cg.2.prodDepth).foldr max 0 := by
      refine (foldr_max_le_iff cs _ _).mpr fun cg hcg ↦ ?_
      exact (hchildren cg hcg).trans (Nat.mul_le_mul_left 2
        (le_foldr_max_of_mem (g := fun cg : F × AlgFormula F ι ↦ cg.2.prodDepth) hcg))
    simp only [depth_sum, prodDepth_sum]
    exact ⟨by omega, fun hne ↦ False.elim (hne cs rfl)⟩
  | prod cs ih =>
    have hgate := (noAdjacentSums_prod_iff cs).mp hf
    have hchildren : ∀ cg ∈ cs, cg.2.depth ≤ 2 * cg.2.prodDepth + 1 := fun cg hcg ↦
      (ih cg hcg (hgate cg hcg)).1
    have hmax : (cs.map fun cg ↦ cg.2.depth).foldr max 0 ≤
        2 * (cs.map fun cg ↦ cg.2.prodDepth).foldr max 0 + 1 := by
      refine (foldr_max_le_iff cs _ _).mpr fun cg hcg ↦ ?_
      have hle := le_foldr_max_of_mem (g := fun cg : F × AlgFormula F ι ↦ cg.2.prodDepth) hcg
      exact (hchildren cg hcg).trans (by omega)
    simp only [depth_prod, prodDepth_prod]
    refine ⟨by omega, fun _ ↦ by omega⟩

/-- Under `NoAdjacentSums`, the depth of `f` is at most `2 * f.prodDepth + 1`. -/
theorem NoAdjacentSums.depth_le_two_mul_prodDepth_add_one {f : AlgFormula F ι}
    (hf : f.NoAdjacentSums) : f.depth ≤ 2 * f.prodDepth + 1 :=
  (depth_le_two_mul_prodDepth_aux f hf).1

/-- Syntactic degree never exceeds formula leaf size. -/
theorem syntacticDegree_le_size (f : AlgFormula F ι) : f.syntacticDegree ≤ f.size := by
  induction f using AlgFormula.ind with
  | constOne => simp
  | var _ => simp
  | sum cs ih =>
    simp only [syntacticDegree_sum, size_sum]
    exact max_add_le_sum cs _ _ fun cg hcg ↦ ih cg hcg
  | prod cs ih =>
    simp only [syntacticDegree_prod, size_prod]
    induction cs with
    | nil => simp
    | cons hd tl ihtl =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (ih hd List.mem_cons_self)
        (ihtl fun cg hcg ↦ ih cg (List.mem_cons_of_mem hd hcg))

private lemma depth_add_one_le_size_children {cs : List (F × AlgFormula F ι)}
    (hlen : 2 ≤ cs.length) (hmem_sz : ∀ cg ∈ cs, cg.2.depth + 1 ≤ cg.2.size) :
    1 + (cs.map fun cg ↦ cg.2.depth).foldr max 0 + 1 ≤ (cs.map fun cg ↦ cg.2.size).sum := by
  rcases cs with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have ha := hmem_sz a List.mem_cons_self
    have hb := hmem_sz b (List.mem_cons_of_mem a List.mem_cons_self)
    have htl : (tl.map fun cg ↦ cg.2.depth).foldr max 0 ≤ (tl.map fun cg ↦ cg.2.size).sum :=
      max_add_le_sum tl _ _ fun cg hcg ↦
        (Nat.le_succ _).trans (hmem_sz cg (List.mem_cons_of_mem a (List.mem_cons_of_mem b hcg)))
    omega

/-- Any well-formed formula with every internal gate of fan-in at least `2` satisfies
`f.depth + 1 ≤ f.size`. -/
theorem HasMinFanIn.depth_add_one_le_size [Zero F] {f : AlgFormula F ι}
    (_hf : f.IsWellFormed) (hmin : f.HasMinFanIn 2) : f.depth + 1 ≤ f.size := by
  induction f using AlgFormula.ind with
  | constOne | var _ => simp
  | sum cs ih =>
    have hgate := (hasMinFanIn_sum_iff 2 cs).mp hmin
    simp only [depth_sum, size_sum]
    exact depth_add_one_le_size_children hgate.1 fun cg hcg ↦
      ih cg hcg (_hf.child hcg) (hgate.2 cg hcg)
  | prod cs ih =>
    have hgate := (hasMinFanIn_prod_iff 2 cs).mp hmin
    simp only [depth_prod, size_prod]
    exact depth_add_one_le_size_children hgate.1 fun cg hcg ↦
      ih cg hcg (_hf.child hcg) (hgate.2 cg hcg)

end StructuralPredicates

/-! ### Root Scaling Helpers -/

section Scaling

variable {F ι : Type*}

/-- Scales an internal gate in-place by multiplying outgoing edge weight `c` into its children,
leaving leaves unchanged. -/
@[expose] def scaleGate [Mul F] (c : F) : AlgFormula F ι → AlgFormula F ι
  | .constOne => .constOne
  | .var x => .var x
  | .sum cs => .sum (cs.map fun cg ↦ (c * cg.1, cg.2))
  | .prod [] => .prod []
  | .prod (hd :: tl) => .prod ((c * hd.1, hd.2) :: tl)

@[simp, grind =] theorem size_scaleGate [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleGate c f).size = f.size := by
  cases f with
  | constOne | var _ => rfl
  | sum cs => simp [scaleGate, List.map_map, Function.comp_def]
  | prod cs => cases cs <;> simp [scaleGate]

@[simp, grind =] theorem depth_scaleGate [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleGate c f).depth = f.depth := by
  cases f with
  | constOne | var _ => rfl
  | sum cs => simp [scaleGate, List.map_map, Function.comp_def]
  | prod cs => cases cs <;> simp [scaleGate]

@[simp, grind =] theorem prodDepth_scaleGate [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleGate c f).prodDepth = f.prodDepth := by
  cases f with
  | constOne | var _ => rfl
  | sum cs => simp [scaleGate, List.map_map, Function.comp_def]
  | prod cs => cases cs <;> simp [scaleGate]

@[simp, grind =] theorem sumDepth_scaleGate [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleGate c f).sumDepth = f.sumDepth := by
  cases f with
  | constOne | var _ => rfl
  | sum cs => simp [scaleGate, List.map_map, Function.comp_def]
  | prod cs => cases cs <;> simp [scaleGate]

@[simp, grind =] theorem syntacticDegree_scaleGate [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleGate c f).syntacticDegree = f.syntacticDegree := by
  cases f with
  | constOne | var _ => rfl
  | sum cs => simp [scaleGate, List.map_map, Function.comp_def]
  | prod cs => cases cs <;> simp [scaleGate]

/-- Evaluating `scaleGate c f` multiplies non-leaf formulas by `c` and leaves leaves unchanged. -/
theorem evalIn_scaleGate [CommSemiring F] {A : Type*} [Semiring A] [Algebra F A]
    (v : ι → A) (c : F) (f : AlgFormula F ι) (hnonempty_prod : ∀ cs, f = .prod cs → cs ≠ []) :
    (scaleGate c f).evalIn A v =
      if f.isLeaf then f.evalIn A v else c • f.evalIn A v := by
  cases f with
  | constOne | var _ => simp [scaleGate]
  | sum cs =>
    simp only [isLeaf_sum, Bool.false_eq_true, ↓reduceIte, scaleGate, evalIn_sum,
      List.map_map, Function.comp_def]
    clear hnonempty_prod
    induction cs with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [ih, mul_smul]
  | prod cs =>
    rcases cs with _ | ⟨hd, tl⟩
    · exact False.elim (hnonempty_prod [] rfl rfl)
    · simp only [isLeaf_prod, Bool.false_eq_true, ↓reduceIte, scaleGate, evalIn_prod,
        List.map_cons, List.prod_cons, ← mul_smul, smul_mul_assoc]

/-- Non-commutative evaluation of `scaleGate c f` equals `c • f.evalNC` for non-empty internal
gates. -/
theorem evalNC_scaleGate [CommSemiring F] (c : F) {f : AlgFormula F ι}
    (hf : f.isLeaf = false) (hne : f.children ≠ []) :
    (scaleGate c f).evalNC = c • f.evalNC := by
  rw [evalNC_eq_evalIn, evalIn_scaleGate _ c f (fun cs hcs ↦ by subst hcs; exact hne)]
  simp [hf, ← evalNC_eq_evalIn]

/-- `scaleGate` preserves `IsWellFormed` when `c ≠ 0`. -/
theorem IsWellFormed.scaleGate [Field F] {c : F} (hc : c ≠ 0) {f : AlgFormula F ι}
    (hf : f.IsWellFormed) : (scaleGate c f).IsWellFormed := by
  cases f with
  | constOne | var _ => trivial
  | sum cs =>
    refine ⟨by simpa [scaleGate] using hf.1, fun cg hcg ↦ ?_⟩
    rw [List.mem_map] at hcg
    obtain ⟨cg', hcg', rfl⟩ := hcg
    exact ⟨mul_ne_zero hc (hf.2 cg' hcg').1, (hf.2 cg' hcg').2⟩
  | prod cs =>
    rcases cs with _ | ⟨hd, tl⟩
    · exact False.elim (hf.1 rfl)
    · refine ⟨by simp, fun cg hcg ↦ ?_⟩
      rw [List.mem_cons] at hcg
      rcases hcg with rfl | htl
      · have hhd := hf.2 hd List.mem_cons_self
        exact ⟨mul_ne_zero hc hhd.1, hhd.2⟩
      · exact hf.2 cg (List.mem_cons_of_mem hd htl)

/-- `scaleGate` preserves structural fan-in, skewness, syntactic homogeneity, and sum adjacency. -/
theorem scaleGate_preserves_structural [Mul F] (c : F) (f : AlgFormula F ι) :
    (∀ k, f.HasFanInLe k → (scaleGate c f).HasFanInLe k) ∧
    (∀ k, f.HasMinFanIn k → (scaleGate c f).HasMinFanIn k) ∧
    (∀ k, f.HasExactFanIn k → (scaleGate c f).HasExactFanIn k) ∧
    (∀ k, f.HasMinProdFanIn k → (scaleGate c f).HasMinProdFanIn k) ∧
    (∀ k, f.HasExactProdFanIn k → (scaleGate c f).HasExactProdFanIn k) ∧
    (f.IsSkew → (scaleGate c f).IsSkew) ∧
    (f.IsSyntacticallyHomogeneous → (scaleGate c f).IsSyntacticallyHomogeneous) ∧
    (f.NoAdjacentSums → (scaleGate c f).NoAdjacentSums) := by
  cases f with
  | constOne | var _ => simp [scaleGate]
  | sum cs =>
    rw [scaleGate]
    refine ⟨fun k h ↦ ?_, fun k h ↦ ?_, fun k h ↦ ?_, fun k h ↦ ?_, fun k h ↦ ?_,
      fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hasFanInLe_sum_iff] at h ⊢
      exact ⟨by simpa using h.1, fun cg hcg ↦
        let ⟨cg', hcg', heq⟩ := List.mem_map.mp hcg; heq ▸ h.2 cg' hcg'⟩
    · rw [hasMinFanIn_sum_iff] at h ⊢
      exact ⟨by simpa using h.1, fun cg hcg ↦
        let ⟨cg', hcg', heq⟩ := List.mem_map.mp hcg; heq ▸ h.2 cg' hcg'⟩
    · rw [hasExactFanIn_sum_iff] at h ⊢
      exact ⟨by simpa using h.1, fun cg hcg ↦
        let ⟨cg', hcg', heq⟩ := List.mem_map.mp hcg; heq ▸ h.2 cg' hcg'⟩
    · rw [hasMinProdFanIn_sum_iff] at h ⊢
      exact fun cg hcg ↦ let ⟨cg', hcg', heq⟩ := List.mem_map.mp hcg; heq ▸ h cg' hcg'
    · rw [hasExactProdFanIn_sum_iff] at h ⊢
      exact fun cg hcg ↦ let ⟨cg', hcg', heq⟩ := List.mem_map.mp hcg; heq ▸ h cg' hcg'
    · rw [isSkew_sum_iff] at h ⊢
      exact fun cg hcg ↦ let ⟨cg', hcg', heq⟩ := List.mem_map.mp hcg; heq ▸ h cg' hcg'
    · rw [isSyntacticallyHomogeneous_sum_iff] at h ⊢
      refine ⟨fun cg hcg ↦ ?_, fun cg hcg ↦
        let ⟨cg', hcg', heq⟩ := List.mem_map.mp hcg; heq ▸ h.2 cg' hcg'⟩
      obtain ⟨cg', hcg', rfl⟩ := List.mem_map.mp hcg
      exact (h.1 cg' hcg').trans (by simp [syntacticDegree_sum, List.map_map, Function.comp_def])
    · rw [noAdjacentSums_sum_iff] at h ⊢
      refine ⟨fun cg hcg ↦ ?_, fun cg hcg ↦
        let ⟨cg', hcg', heq⟩ := List.mem_map.mp hcg; heq ▸ h.2 cg' hcg'⟩
      obtain ⟨cg', hcg', rfl⟩ := List.mem_map.mp hcg
      exact h.1 cg' hcg'
  | prod cs =>
    rcases cs with _ | ⟨hd, tl⟩
    · simp [scaleGate]
    · rw [scaleGate]
      refine ⟨fun k h ↦ ?_, fun k h ↦ ?_, fun k h ↦ ?_, fun k h ↦ ?_, fun k h ↦ ?_,
        fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [hasFanInLe_prod_iff] at h ⊢
        exact ⟨by simpa using h.1, fun cg hcg ↦ by
          rcases List.mem_cons.mp hcg with rfl | htl
          · exact h.2 hd List.mem_cons_self
          · exact h.2 cg (List.mem_cons_of_mem hd htl)⟩
      · rw [hasMinFanIn_prod_iff] at h ⊢
        exact ⟨by simpa using h.1, fun cg hcg ↦ by
          rcases List.mem_cons.mp hcg with rfl | htl
          · exact h.2 hd List.mem_cons_self
          · exact h.2 cg (List.mem_cons_of_mem hd htl)⟩
      · rw [hasExactFanIn_prod_iff] at h ⊢
        exact ⟨by simpa using h.1, fun cg hcg ↦ by
          rcases List.mem_cons.mp hcg with rfl | htl
          · exact h.2 hd List.mem_cons_self
          · exact h.2 cg (List.mem_cons_of_mem hd htl)⟩
      · rw [hasMinProdFanIn_prod_iff] at h ⊢
        exact ⟨by simpa using h.1, fun cg hcg ↦ by
          rcases List.mem_cons.mp hcg with rfl | htl
          · exact h.2 hd List.mem_cons_self
          · exact h.2 cg (List.mem_cons_of_mem hd htl)⟩
      · rw [hasExactProdFanIn_prod_iff] at h ⊢
        exact ⟨by simpa using h.1, fun cg hcg ↦ by
          rcases List.mem_cons.mp hcg with rfl | htl
          · exact h.2 hd List.mem_cons_self
          · exact h.2 cg (List.mem_cons_of_mem hd htl)⟩
      · rw [isSkew_prod_iff] at h ⊢
        refine ⟨?_, fun cg hcg ↦ by
          rcases List.mem_cons.mp hcg with rfl | htl
          · exact h.2 hd List.mem_cons_self
          · exact h.2 cg (List.mem_cons_of_mem hd htl)⟩
        have h1 := h.1
        simp only [List.filter_cons] at h1 ⊢
        cases hleaf : hd.2.isLeaf
        · simp only [hleaf, Bool.not_false, ↓reduceIte] at h1 ⊢
          exact h1
        · simp only [hleaf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          exact h1
      · rw [isSyntacticallyHomogeneous_prod_iff] at h ⊢
        exact fun cg hcg ↦ by
          rcases List.mem_cons.mp hcg with rfl | htl
          · exact h hd List.mem_cons_self
          · exact h cg (List.mem_cons_of_mem hd htl)
      · rw [noAdjacentSums_prod_iff] at h ⊢
        exact fun cg hcg ↦ by
          rcases List.mem_cons.mp hcg with rfl | htl
          · exact h hd List.mem_cons_self
          · exact h cg (List.mem_cons_of_mem hd htl)

/-- `scaleGate` maps every parse tree word back to a parse tree of `f` with the same word. -/
theorem parseTree_word_scaleGate [Mul F] (c : F) (f : AlgFormula F ι)
    (t : ParseTree F ι (scaleGate c f)) :
    ∃ t' : ParseTree F ι f, t'.word = t.word := by
  cases f with
  | constOne => exact ⟨t, rfl⟩
  | var _ => exact ⟨t, rfl⟩
  | sum cs =>
    have hcast : scaleGate c (.sum cs) = .sum (cs.map fun cg ↦ (c * cg.1, cg.2)) := rfl
    cases ht : t.cast hcast with
    | sum i t' =>
      have hi : i.1 < cs.length := by simpa using i.isLt
      let j : Fin cs.length := ⟨i.1, hi⟩
      have hchild : (cs.map fun cg ↦ (c * cg.1, cg.2))[i.1].2 = cs[j].2 := by simp [j]
      refine ⟨.sum j (t'.cast hchild), ?_⟩
      rw [ParseTree.word_sum, ParseTree.word_cast, ← ParseTree.word_sum i t', ← ht,
        ParseTree.word_cast]
  | prod cs =>
    rcases cs with _ | ⟨hd, tl⟩
    · exact ⟨t, rfl⟩
    · have hcast : scaleGate c (.prod (hd :: tl)) = .prod ((c * hd.1, hd.2) :: tl) := rfl
      cases ht : t.cast hcast with
      | prod ts =>
        let ts' : ∀ i : Fin (hd :: tl).length, ParseTree F ι (hd :: tl)[i].2 := fun i ↦
          (ts ⟨i.1, by simpa using i.isLt⟩).cast (by
            rcases i with ⟨_ | m, hm⟩ <;> rfl)
        refine ⟨.prod ts', ?_⟩
        calc
          (ParseTree.prod ts').word
            = (List.ofFn fun i : Fin (hd :: tl).length ↦ (ts' i).word).prod :=
              ParseTree.word_prod _
          _ = (List.ofFn fun i : Fin ((c * hd.1, hd.2) :: tl).length ↦ (ts i).word).prod := by
              congr 1
              refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
              simp [ts']
          _ = (ParseTree.prod ts).word := (ParseTree.word_prod _).symm
          _ = (t.cast hcast).word := by rw [ht]
          _ = t.word := ParseTree.word_cast _ _

/-- Scales a formula by `c : F` at the root without adding unnecessary gates for non-leaf roots. -/
noncomputable def scaleRoot [One F] [Mul F] (c : F) (f : AlgFormula F ι) : AlgFormula F ι :=
  if f.isLeaf then @ite _ (c = 1) (Classical.propDecidable _) f (.sum [(c, f)])
  else scaleGate c f

private theorem scaleRoot_eq [One F] [Mul F] (c : F) (f : AlgFormula F ι) :
    scaleRoot c f =
      if f.isLeaf then @ite _ (c = 1) (Classical.propDecidable _) f (.sum [(c, f)])
      else scaleGate c f := rfl

/-- Scaling a leaf formula by `1` leaves it unchanged. -/
@[simp] theorem scaleRoot_one_of_isLeaf [One F] [Mul F] {f : AlgFormula F ι}
    (hf : f.isLeaf = true) : scaleRoot (1 : F) f = f := by
  simp [scaleRoot_eq, hf]

/-- Scales a formula by `c : F` at the root while keeping exact fan-in `2` on any new `+`-gate. -/
noncomputable def scaleRootFanInTwo [One F] [Mul F] [Sub F] (c : F) (f : AlgFormula F ι) :
    AlgFormula F ι :=
  if f.isLeaf then @ite _ (c = 1) (Classical.propDecidable _) f (.sum [(1, f), (c - 1, f)])
  else scaleGate c f

private theorem scaleRootFanInTwo_eq [One F] [Mul F] [Sub F] (c : F) (f : AlgFormula F ι) :
    scaleRootFanInTwo c f =
      if f.isLeaf then @ite _ (c = 1) (Classical.propDecidable _) f (.sum [(1, f), (c - 1, f)])
      else scaleGate c f := rfl

/-- Scaling a leaf formula by `1` with `scaleRootFanInTwo` leaves it unchanged. -/
@[simp] theorem scaleRootFanInTwo_one_of_isLeaf [One F] [Mul F] [Sub F] {f : AlgFormula F ι}
    (hf : f.isLeaf = true) : scaleRootFanInTwo (1 : F) f = f := by
  simp [scaleRootFanInTwo_eq, hf]

/-- Non-commutative evaluation of `scaleRoot c f` equals `c • f.evalNC`. -/
theorem evalNC_scaleRoot [CommSemiring F] (c : F) {f : AlgFormula F ι}
    (hf : f.isLeaf = false → f.children ≠ []) :
    (scaleRoot c f).evalNC = c • f.evalNC := by
  classical
  rw [scaleRoot_eq]
  split_ifs with hleaf hc
  · subst hc; simp
  · simp
  · exact evalNC_scaleGate c (Bool.eq_false_iff.mpr hleaf) (hf (Bool.eq_false_iff.mpr hleaf))

/-- Non-commutative evaluation of `scaleRootFanInTwo c f` equals `c • f.evalNC`. -/
theorem evalNC_scaleRootFanInTwo [CommRing F] (c : F) {f : AlgFormula F ι}
    (hf : f.isLeaf = false → f.children ≠ []) :
    (scaleRootFanInTwo c f).evalNC = c • f.evalNC := by
  classical
  rw [scaleRootFanInTwo_eq]
  split_ifs with hleaf hc
  · subst hc; simp
  · simp only [evalNC_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ← add_smul, add_sub_cancel]
  · exact evalNC_scaleGate c (Bool.eq_false_iff.mpr hleaf) (hf (Bool.eq_false_iff.mpr hleaf))

/-- `scaleRoot` preserves `syntacticDegree`. -/
theorem syntacticDegree_scaleRoot [One F] [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleRoot c f).syntacticDegree = f.syntacticDegree := by
  classical
  rw [scaleRoot_eq]
  split_ifs <;> simp

/-- `scaleRootFanInTwo` preserves `syntacticDegree`. -/
theorem syntacticDegree_scaleRootFanInTwo [One F] [Mul F] [Sub F] (c : F) (f : AlgFormula F ι) :
    (scaleRootFanInTwo c f).syntacticDegree = f.syntacticDegree := by
  classical
  rw [scaleRootFanInTwo_eq]
  split_ifs <;> simp

/-- `scaleRoot` preserves `size`. -/
theorem size_scaleRoot [One F] [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleRoot c f).size = f.size := by
  classical
  rw [scaleRoot_eq]
  split_ifs <;> simp

/-- `scaleRootFanInTwo` at most doubles `size`. -/
theorem size_scaleRootFanInTwo [One F] [Mul F] [Sub F] (c : F) (f : AlgFormula F ι) :
    (scaleRootFanInTwo c f).size ≤ 2 * f.size := by
  classical
  rw [scaleRootFanInTwo_eq]
  split_ifs
  · omega
  · simp only [size_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
  · rw [size_scaleGate]; omega

/-- `scaleRootFanInTwo` preserves `size` for non-leaf formulas. -/
theorem size_scaleRootFanInTwo_of_not_isLeaf [One F] [Mul F] [Sub F] (c : F) {f : AlgFormula F ι}
    (hf : f.isLeaf = false) : (scaleRootFanInTwo c f).size = f.size := by
  classical
  rw [scaleRootFanInTwo_eq, hf]
  simp

/-- `scaleRoot` preserves `prodDepth`. -/
theorem prodDepth_scaleRoot [One F] [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleRoot c f).prodDepth = f.prodDepth := by
  classical
  rw [scaleRoot_eq]
  split_ifs <;> simp

/-- `scaleRootFanInTwo` preserves `prodDepth`. -/
theorem prodDepth_scaleRootFanInTwo [One F] [Mul F] [Sub F] (c : F) (f : AlgFormula F ι) :
    (scaleRootFanInTwo c f).prodDepth = f.prodDepth := by
  classical
  rw [scaleRootFanInTwo_eq]
  split_ifs <;> simp

/-- `scaleRoot` increases `depth` by at most `1`. -/
theorem depth_scaleRoot_le [One F] [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleRoot c f).depth ≤ f.depth + 1 := by
  classical
  rw [scaleRoot_eq]
  split_ifs
  · omega
  · simp; omega
  · rw [depth_scaleGate]; omega

/-- `scaleRoot` preserves `depth` on non-leaf formulas. -/
theorem depth_scaleRoot_of_not_isLeaf [One F] [Mul F] (c : F) {f : AlgFormula F ι}
    (hf : f.isLeaf = false) : (scaleRoot c f).depth = f.depth := by
  rw [scaleRoot_eq, hf]
  simp

/-- `scaleRoot` preserves `sumDepth` on non-leaf formulas. -/
theorem sumDepth_scaleRoot_of_not_isLeaf [One F] [Mul F] (c : F) {f : AlgFormula F ι}
    (hf : f.isLeaf = false) : (scaleRoot c f).sumDepth = f.sumDepth := by
  rw [scaleRoot_eq, hf]
  simp

/-- `scaleRoot` increases `sumDepth` by at most `1`. -/
theorem sumDepth_scaleRoot_le [One F] [Mul F] (c : F) (f : AlgFormula F ι) :
    (scaleRoot c f).sumDepth ≤ f.sumDepth + 1 := by
  classical
  rw [scaleRoot_eq]
  split_ifs
  · omega
  · simp; omega
  · rw [sumDepth_scaleGate]; omega

/-- `scaleRoot` preserves `HasFanInLe k` whenever `1 ≤ k`. -/
theorem HasFanInLe.scaleRoot [One F] [Mul F] {k : ℕ} (hk : 1 ≤ k) (c : F) {f : AlgFormula F ι}
    (hf : f.HasFanInLe k) : (scaleRoot c f).HasFanInLe k := by
  classical
  rw [scaleRoot_eq]
  split_ifs
  · exact hf
  · exact (hasFanInLe_sum_iff k [(c, f)]).mpr ⟨hk, by simpa using hf⟩
  · exact (scaleGate_preserves_structural c f).1 k hf

/-- `scaleRoot` preserves `HasMinProdFanIn k`. -/
theorem HasMinProdFanIn.scaleRoot [One F] [Mul F] {k : ℕ} (c : F) {f : AlgFormula F ι}
    (hf : f.HasMinProdFanIn k) : (scaleRoot c f).HasMinProdFanIn k := by
  classical
  rw [scaleRoot_eq]
  split_ifs
  · exact hf
  · exact (hasMinProdFanIn_sum_iff k [(c, f)]).mpr (by simpa using hf)
  · exact (scaleGate_preserves_structural c f).2.2.2.1 k hf

/-- `scaleRoot` preserves `HasExactProdFanIn k`. -/
theorem HasExactProdFanIn.scaleRoot [One F] [Mul F] {k : ℕ} (c : F) {f : AlgFormula F ι}
    (hf : f.HasExactProdFanIn k) : (scaleRoot c f).HasExactProdFanIn k := by
  classical
  rw [scaleRoot_eq]
  split_ifs
  · exact hf
  · exact (hasExactProdFanIn_sum_iff k [(c, f)]).mpr (by simpa using hf)
  · exact (scaleGate_preserves_structural c f).2.2.2.2.1 k hf

/-- `scaleRoot` preserves `HasMinFanIn k` on non-leaf formulas. -/
theorem HasMinFanIn.scaleRoot_of_not_isLeaf [One F] [Mul F] {k : ℕ} (c : F) {f : AlgFormula F ι}
    (hleaf : f.isLeaf = false) (hf : f.HasMinFanIn k) : (scaleRoot c f).HasMinFanIn k := by
  rw [scaleRoot_eq, hleaf]
  simpa using (scaleGate_preserves_structural c f).2.1 k hf

/-- `scaleRoot` preserves `IsWellFormed` when `c ≠ 0`. -/
theorem IsWellFormed.scaleRoot [Field F] {c : F} (hc : c ≠ 0) {f : AlgFormula F ι}
    (hf : f.IsWellFormed) : (scaleRoot c f).IsWellFormed := by
  classical
  rw [scaleRoot_eq]
  split_ifs with hleaf hc1
  · exact hf
  · refine ⟨List.cons_ne_nil _ _, fun cg hcg ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
    subst hcg
    cases f <;> simp_all
  · exact hf.scaleGate hc

/-- `scaleRoot` preserves `IsNonConstSubformula` and non-`constOne` when `c ≠ 0`. -/
theorem IsNonConstSubformula.scaleRoot [Field F] {c : F} (hc : c ≠ 0) {f : AlgFormula F ι}
    (hf : f.IsNonConstSubformula) (hne : f ≠ .constOne) :
    (scaleRoot c f).IsNonConstSubformula ∧ scaleRoot c f ≠ .constOne := by
  classical
  rw [scaleRoot_eq]
  split_ifs with hleaf hc1
  · exact ⟨hf, hne⟩
  · refine ⟨(isNonConstSubformula_sum_iff _).mpr ⟨by simp, ⟨(c, f), List.mem_cons_self, hne⟩,
      fun cg hcg ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
        subst hcg; exact ⟨hc, hf⟩⟩, fun h ↦ nomatch h⟩
  · cases f with
    | constOne | var _ => simp at hleaf
    | sum cs =>
      have hs := (isNonConstSubformula_sum_iff cs).mp hf
      obtain ⟨cg, hcg, hcg_ne⟩ := hs.2.1
      refine ⟨(isNonConstSubformula_sum_iff _).mpr ⟨by simpa [scaleGate] using hs.1,
        ⟨(c * cg.1, cg.2), List.mem_map.mpr ⟨cg, hcg, rfl⟩, hcg_ne⟩, fun x hx ↦ ?_⟩,
        fun h ↦ nomatch h⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨mul_ne_zero hc (hs.2.2 y hy).1, (hs.2.2 y hy).2⟩
    | prod cs =>
      have hp := (isNonConstSubformula_prod_iff cs).mp hf
      rcases cs with _ | ⟨hd, tl⟩
      · exact False.elim (hp.1 rfl)
      · refine ⟨(isNonConstSubformula_prod_iff _).mpr ⟨by simp, fun x hx ↦ ?_⟩,
          fun h ↦ nomatch h⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | htl
        · exact ⟨mul_ne_zero hc (hp.2 hd List.mem_cons_self).1, (hp.2 hd List.mem_cons_self).2⟩
        · exact hp.2 x (List.mem_cons_of_mem hd htl)

/-- `scaleRootFanInTwo` preserves `IsWellFormed` when `c ≠ 0`. -/
theorem IsWellFormed.scaleRootFanInTwo [Field F] {c : F} (hc : c ≠ 0) {f : AlgFormula F ι}
    (hf : f.IsWellFormed) : (scaleRootFanInTwo c f).IsWellFormed := by
  classical
  rw [scaleRootFanInTwo_eq]
  split_ifs with hleaf hc1
  · exact hf
  · refine ⟨List.cons_ne_nil _ _, fun cg hcg ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
    rcases hcg with rfl | rfl
    · exact ⟨one_ne_zero, by cases f <;> simp_all⟩
    · exact ⟨sub_ne_zero.mpr hc1, by cases f <;> simp_all⟩
  · exact hf.scaleGate hc

/-- `scaleRoot` preserves syntactic homogeneity. -/
theorem IsSyntacticallyHomogeneous.scaleRoot [One F] [Mul F] (c : F) {f : AlgFormula F ι}
    (hf : f.IsSyntacticallyHomogeneous) : (scaleRoot c f).IsSyntacticallyHomogeneous := by
  classical
  rw [scaleRoot_eq]
  split_ifs
  · exact hf
  · rw [isSyntacticallyHomogeneous_sum_iff]; cases ‹AlgFormula F ι› <;> simp_all
  · exact (scaleGate_preserves_structural c f).2.2.2.2.2.2.1 hf

/-- `scaleRootFanInTwo` preserves syntactic homogeneity. -/
theorem IsSyntacticallyHomogeneous.scaleRootFanInTwo [One F] [Mul F] [Sub F] (c : F)
    {f : AlgFormula F ι} (hf : f.IsSyntacticallyHomogeneous) :
    (scaleRootFanInTwo c f).IsSyntacticallyHomogeneous := by
  classical
  rw [scaleRootFanInTwo_eq]
  split_ifs
  · exact hf
  · rw [isSyntacticallyHomogeneous_sum_iff]; cases ‹AlgFormula F ι› <;> simp_all
  · exact (scaleGate_preserves_structural c f).2.2.2.2.2.2.1 hf

/-- `scaleRootFanInTwo` preserves exact fan-in `2`. -/
theorem HasExactFanIn.scaleRootFanInTwo [One F] [Mul F] [Sub F] (c : F) {f : AlgFormula F ι}
    (hf : f.HasExactFanIn 2) : (scaleRootFanInTwo c f).HasExactFanIn 2 := by
  classical
  rw [scaleRootFanInTwo_eq]
  split_ifs with hleaf hc1
  · exact hf
  · rw [hasExactFanIn_sum_iff]; simp [hf]
  · exact (scaleGate_preserves_structural c f).2.2.1 2 hf

/-- Every parse tree word of `scaleRoot c f` arises from a parse tree of `f`. -/
theorem parseTree_word_scaleRoot [One F] [Mul F] (c : F) (f : AlgFormula F ι)
    (t : ParseTree F ι (scaleRoot c f)) :
    ∃ t' : ParseTree F ι f, t'.word = t.word := by
  by_cases hleaf : f.isLeaf = true
  · by_cases hc : c = 1
    · have h : scaleRoot c f = f := by
        rw [scaleRoot_eq]
        classical
        split_ifs
        rfl
      exact ⟨t.cast h, by rw [ParseTree.word_cast]⟩
    · have h : scaleRoot c f = .sum [(c, f)] := by
        rw [scaleRoot_eq]
        classical
        split_ifs
        rfl
      cases ht : t.cast h with
      | sum i t' =>
        have h0 : ([(c, f)] : List (F × AlgFormula F ι))[i].2 = f := by
          fin_cases i; rfl
        refine ⟨t'.cast h0, ?_⟩
        rw [ParseTree.word_cast, ← ParseTree.word_sum i t', ← ht, ParseTree.word_cast]
  · have h : scaleRoot c f = scaleGate c f := by
      rw [scaleRoot_eq]
      split_ifs
      rfl
    obtain ⟨t', ht'⟩ := parseTree_word_scaleGate c f (t.cast h)
    exact ⟨t', ht'.trans (ParseTree.word_cast h t)⟩

/-- Every parse tree word of `scaleRootFanInTwo c f` arises from a parse tree of `f`. -/
theorem parseTree_word_scaleRootFanInTwo [One F] [Mul F] [Sub F] (c : F) (f : AlgFormula F ι)
    (t : ParseTree F ι (scaleRootFanInTwo c f)) :
    ∃ t' : ParseTree F ι f, t'.word = t.word := by
  by_cases hleaf : f.isLeaf = true
  · by_cases hc : c = 1
    · have h : scaleRootFanInTwo c f = f := by
        rw [scaleRootFanInTwo_eq]
        classical
        split_ifs
        rfl
      exact ⟨t.cast h, by rw [ParseTree.word_cast]⟩
    · have h : scaleRootFanInTwo c f = .sum [(1, f), (c - 1, f)] := by
        rw [scaleRootFanInTwo_eq]
        classical
        split_ifs
        rfl
      cases ht : t.cast h with
      | sum i t' =>
        have h0 : ([(1, f), (c - 1, f)] : List (F × AlgFormula F ι))[i].2 = f := by
          fin_cases i <;> rfl
        refine ⟨t'.cast h0, ?_⟩
        rw [ParseTree.word_cast, ← ParseTree.word_sum i t', ← ht, ParseTree.word_cast]
  · have h : scaleRootFanInTwo c f = scaleGate c f := by
      rw [scaleRootFanInTwo_eq]
      split_ifs
      rfl
    obtain ⟨t', ht'⟩ := parseTree_word_scaleGate c f (t.cast h)
    exact ⟨t', ht'.trans (ParseTree.word_cast h t)⟩

private lemma field_smul_ne_zero [Field F] {A : Type*} [Ring A] [Algebra F A]
    {c : F} (hc : c ≠ 0) {x : A} (hx : x ≠ 0) : c • x ≠ 0 := by
  intro h
  apply hx
  calc
    x = c⁻¹ • (c • x) := by rw [← mul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = 0 := by rw [h, smul_zero]

/-- `scaleGate` preserves non-vanishing of `φ (g.evalNC)` on all subformulas. -/
theorem eval_scaleGate_nonzero [Field F] {A : Type*} [Ring A] [Algebra F A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {c : F} (hc : c ≠ 0) {f : AlgFormula F ι}
    (hf_leaf : f.isLeaf = false) (hf_ne : f.children ≠ [])
    (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    ∀ g, Subformula g (scaleGate c f) → φ g.evalNC ≠ 0 := by
  intro g hg
  cases f with
  | constOne | var _ => simp at hf_leaf
  | sum cs =>
    cases hg with
    | refl =>
      rw [evalNC_scaleGate c hf_leaf hf_ne, map_smul]
      exact field_smul_ne_zero hc (hsub (.sum cs) (.refl _))
    | child_sum hmem hsub_g =>
      rw [List.mem_map] at hmem
      obtain ⟨cg, hcg, rfl⟩ := hmem
      exact hsub g (.child_sum hcg hsub_g)
  | prod cs =>
    rcases cs with _ | ⟨hd, tl⟩
    · exact False.elim (hf_ne rfl)
    · cases hg with
      | refl =>
        rw [evalNC_scaleGate c hf_leaf hf_ne, map_smul]
        exact field_smul_ne_zero hc (hsub (.prod (hd :: tl)) (.refl _))
      | child_prod hmem hsub_g =>
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · exact hsub g (.child_prod List.mem_cons_self hsub_g)
        · exact hsub g (.child_prod (List.mem_cons_of_mem hd htl) hsub_g)

/-- `scaleRoot` preserves non-vanishing of `φ (g.evalNC)` on all subformulas. -/
theorem eval_scaleRoot_nonzero [Field F] {A : Type*} [Ring A] [Algebra F A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {c : F} (hc : c ≠ 0) {f : AlgFormula F ι}
    (hne : f.isLeaf = false → f.children ≠ [])
    (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    ∀ g, Subformula g (scaleRoot c f) → φ g.evalNC ≠ 0 := by
  classical
  rw [scaleRoot_eq]
  split_ifs with hleaf hc1
  · exact hsub
  · intro g hg
    cases hg with
    | refl =>
      simp only [evalNC_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        map_smul]
      exact field_smul_ne_zero hc (hsub f (.refl _))
    | child_sum hmem hsub_g =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact hsub g hsub_g
  · exact eval_scaleGate_nonzero φ hc (Bool.eq_false_iff.mpr hleaf)
      (hne (Bool.eq_false_iff.mpr hleaf)) hsub

/-- `scaleRootFanInTwo` preserves non-vanishing of `φ (g.evalNC)` on all subformulas. -/
theorem eval_scaleRootFanInTwo_nonzero [Field F] {A : Type*} [Ring A] [Algebra F A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {c : F} (hc : c ≠ 0) {f : AlgFormula F ι}
    (hne : f.isLeaf = false → f.children ≠ [])
    (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    ∀ g, Subformula g (scaleRootFanInTwo c f) → φ g.evalNC ≠ 0 := by
  classical
  rw [scaleRootFanInTwo_eq]
  split_ifs with hleaf hc1
  · exact hsub
  · intro g hg
    cases hg with
    | refl =>
      simp only [evalNC_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        map_smul, ← add_smul, add_sub_cancel]
      exact field_smul_ne_zero hc (hsub f (.refl _))
    | child_sum hmem hsub_g =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact hsub g hsub_g
  · exact eval_scaleGate_nonzero φ hc (Bool.eq_false_iff.mpr hleaf)
      (hne (Bool.eq_false_iff.mpr hleaf)) hsub

end Scaling

end AlgFormula

end PaperLib
