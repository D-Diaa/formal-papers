module

public import PaperLib.Computability.Circuit.AlgebraicFormula.Normalize

/-!
# Adjacent Sum-Gate Collapse for Algebraic Formulas

This module defines `PaperLib.AlgFormula.collapseSums`, which flattens nested `+`-gates (`sum`
children feeding directly into parent `sum` gates) by multiplying parent-to-child edge weights into
the summands. For well-formed formulas over a field, the resulting formula satisfies
`PaperLib.AlgFormula.NoAdjacentSums`.

## Main definitions

- `PaperLib.AlgFormula.collapseSums`: adjacent sum-gate flattening pass.

## Main results

For a well-formed formula `f` over a field `F`:

- `PaperLib.AlgFormula.collapseSums_noAdjacentSums`,
  `PaperLib.AlgFormula.collapseSums_depth_le_two_mul_prodDepth_add_one`: adjacent-sum exclusion
  and alternating depth bound `depth ≤ 2 * prodDepth + 1`.
- `PaperLib.AlgFormula.collapseSums_evalNC`, `PaperLib.AlgFormula.collapseSums_evalComm`:
  evaluation preservation in `FreeAlgebra F ι` and `MvPolynomial ι F`.
- `PaperLib.AlgFormula.collapseSums_isWellFormed`, `PaperLib.AlgFormula.collapseSums_size_eq`,
  `PaperLib.AlgFormula.collapseSums_depth_le`, `PaperLib.AlgFormula.collapseSums_prodDepth_eq`,
  `PaperLib.AlgFormula.collapseSums_sumDepth_le`,
  `PaperLib.AlgFormula.collapseSums_syntacticDegree_eq`: well-formedness and complexity invariants.
- `PaperLib.AlgFormula.collapseSums_hasMinFanIn`,
  `PaperLib.AlgFormula.collapseSums_hasMinProdFanIn`,
  `PaperLib.AlgFormula.collapseSums_hasExactProdFanIn`, `PaperLib.AlgFormula.collapseSums_isSkew`:
  fan-in and skewness preservation.
- `PaperLib.AlgFormula.collapseSums_noZeroGateNC`,
  `PaperLib.AlgFormula.collapseSums_noZeroGateComm`,
  `PaperLib.AlgFormula.collapseSums_isSyntacticallyHomogeneous`,
  `PaperLib.AlgFormula.collapseSums_parseTree_word`,
  `PaperLib.AlgFormula.collapseSums_isMonotoneNC`,
  `PaperLib.AlgFormula.collapseSums_isMonotoneComm`: semantic class and parse-tree preservation.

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

section SumCollapse

variable {F ι : Type*}

private def expandSumChild [Mul F] (w : F) : AlgFormula F ι → List (F × AlgFormula F ι)
  | .sum sub => sub.map fun x ↦ (w * x.1, x.2)
  | g => [(w, g)]

private lemma expandSumChild_constOne [Mul F] (w : F) :
    expandSumChild w (.constOne : AlgFormula F ι) = [(w, .constOne)] := rfl

private lemma expandSumChild_var [Mul F] (w : F) (x : ι) :
    expandSumChild w (.var x : AlgFormula F ι) = [(w, .var x)] := rfl

private lemma expandSumChild_sum [Mul F] (w : F) (sub : List (F × AlgFormula F ι)) :
    expandSumChild w (.sum sub : AlgFormula F ι) = sub.map fun x ↦ (w * x.1, x.2) := rfl

private lemma expandSumChild_prod [Mul F] (w : F) (sub : List (F × AlgFormula F ι)) :
    expandSumChild w (.prod sub : AlgFormula F ι) = [(w, .prod sub)] := rfl

/-- Recursively flattens all `+`-gates feeding directly into parent `+`-gates, multiplying
incoming scalar weights into their summands so `NoAdjacentSums` holds everywhere. -/
def collapseSums [Mul F] : AlgFormula F ι → AlgFormula F ι
  | .constOne => .constOne
  | .var x => .var x
  | .sum cs =>
    let flat := (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      expandSumChild cg.1.1 (collapseSums cg.1.2)).flatten
    .sum flat
  | .prod cs =>
    .prod (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      (cg.1.1, collapseSums cg.1.2))
termination_by f => sizeOf f

private lemma attach_map_val_s {α β : Type*} (l : List α) (g : α → β) :
    (l.attach.map fun x ↦ g x.1) = l.map g := by
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

private def collapseSumsFlat [Mul F] (cs : List (F × AlgFormula F ι)) :
    List (F × AlgFormula F ι) :=
  (cs.map fun cg ↦ expandSumChild cg.1 (collapseSums cg.2)).flatten

private lemma collapseSumsFlat_eq [Mul F] (cs : List (F × AlgFormula F ι)) :
    collapseSumsFlat cs = (cs.map fun cg ↦ expandSumChild cg.1 (collapseSums cg.2)).flatten := rfl

private lemma collapseSums_sum [Mul F] (cs : List (F × AlgFormula F ι)) :
    collapseSums (.sum cs) = .sum (collapseSumsFlat cs) := by
  have hm : (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      expandSumChild cg.1.1 (collapseSums cg.1.2)) =
      cs.map fun cg ↦ expandSumChild cg.1 (collapseSums cg.2) :=
    attach_map_val_s cs fun cg ↦ expandSumChild cg.1 (collapseSums cg.2)
  rw [collapseSums]
  dsimp only
  rw [hm]
  rfl

private lemma collapseSums_prod [Mul F] (cs : List (F × AlgFormula F ι)) :
    collapseSums (.prod cs) = .prod (cs.map fun cg ↦ (cg.1, collapseSums cg.2)) := by
  have hm : (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      (cg.1.1, collapseSums cg.1.2)) =
      cs.map fun cg ↦ (cg.1, collapseSums cg.2) :=
    attach_map_val_s cs fun cg ↦ (cg.1, collapseSums cg.2)
  rw [collapseSums]
  dsimp only
  rw [hm]

@[simp] theorem collapseSums_constOne [Mul F] :
    (.constOne : AlgFormula F ι).collapseSums = .constOne := by rw [collapseSums]

@[simp] theorem collapseSums_var [Mul F] (x : ι) :
    (.var x : AlgFormula F ι).collapseSums = .var x := by rw [collapseSums]

private lemma foldr_max_le_iff_s {α : Type*} (l : List α) (g : α → ℕ) (n : ℕ) :
    (l.map g).foldr max 0 ≤ n ↔ ∀ a ∈ l, g a ≤ n := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma le_foldr_max_of_mem_s {α : Type*} {l : List α} {g : α → ℕ} {a : α}
    (ha : a ∈ l) : g a ≤ (l.map g).foldr max 0 :=
  (foldr_max_le_iff_s l g _).mp le_rfl a ha

private lemma foldr_max_mono_s {α : Type*} (l : List α) (g h : α → ℕ)
    (hgh : ∀ a ∈ l, g a ≤ h a) :
    (l.map g).foldr max 0 ≤ (l.map h).foldr max 0 :=
  (foldr_max_le_iff_s l g _).mpr fun a ha ↦ (hgh a ha).trans (le_foldr_max_of_mem_s ha)

private lemma expandSumChild_evalNC [CommSemiring F] (w : F) (g : AlgFormula F ι) :
    ((expandSumChild w g).map fun x ↦ x.1 • x.2.evalNC).sum = w • g.evalNC := by
  cases g with
  | constOne | var _ | prod _ =>
    simp [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod]
  | sum sub =>
    rw [expandSumChild_sum, evalNC_sum, List.map_map]
    induction sub with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [ih]
      simp only [Function.comp_def, mul_smul]

private lemma expandSumChild_size [Mul F] (w : F) (g : AlgFormula F ι) :
    ((expandSumChild w g).map fun x ↦ x.2.size).sum = g.size := by
  cases g with
  | constOne | var _ | prod _ =>
    simp [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod]
  | sum sub =>
    rw [expandSumChild_sum, size_sum, List.map_map]
    rfl

private lemma expandSumChild_syntacticDegree [Mul F] (w : F) (g : AlgFormula F ι) :
    ((expandSumChild w g).map fun x ↦ x.2.syntacticDegree).foldr max 0 = g.syntacticDegree := by
  cases g with
  | constOne | var _ | prod _ =>
    simp [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod]
  | sum sub =>
    rw [expandSumChild_sum, syntacticDegree_sum, List.map_map]
    rfl

private lemma expandSumChild_prodDepth [Mul F] (w : F) (g : AlgFormula F ι) :
    ((expandSumChild w g).map fun x ↦ x.2.prodDepth).foldr max 0 = g.prodDepth := by
  cases g with
  | constOne | var _ | prod _ =>
    simp [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod]
  | sum sub =>
    rw [expandSumChild_sum, prodDepth_sum, List.map_map]
    rfl

private lemma flatten_foldr_max {α : Type*} (ll : List (List α)) (g : α → ℕ) :
    (ll.flatten.map g).foldr max 0 =
      (ll.map fun l ↦ (l.map g).foldr max 0).foldr max 0 := by
  induction ll with
  | nil => simp
  | cons hd tl ih =>
    rw [List.flatten_cons, List.map_append, List.map_cons, List.foldr_cons, ← ih]
    clear ih
    induction hd with
    | nil => simp
    | cons a as iha =>
      rw [List.map_cons, List.cons_append, List.foldr_cons, List.foldr_cons, iha]
      exact (max_assoc _ _ _).symm

private lemma flatten_getElem_mem {α : Type*} :
    ∀ (ll : List (List α)) (k : ℕ) (hk : k < ll.flatten.length),
      ∃ (i : Fin ll.length) (j : Fin ll[i].length), ll.flatten[k] = ll[i][j]
  | [], k, hk => by simp at hk
  | hd :: tl, k, hk => by
    rw [List.flatten_cons] at hk
    by_cases hkhd : k < hd.length
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨k, hkhd⟩, ?_⟩
      simp [List.getElem_append_left hkhd]
    · have hktl : k - hd.length < tl.flatten.length := by
        rw [List.length_append] at hk; omega
      obtain ⟨i, j, hij⟩ := flatten_getElem_mem tl (k - hd.length) hktl
      refine ⟨⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩, j, ?_⟩
      have hge : hd.length ≤ k := Nat.le_of_not_lt hkhd
      simp [List.getElem_append_right hge, hij]

private lemma length_filter_map_eq {α β : Type*} (l : List α) (f : α → β)
    (p : α → Bool) (q : β → Bool) (hpq : ∀ a ∈ l, p a = q (f a)) :
    ((l.map f).filter q).length = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons, ← hpq hd List.mem_cons_self]
    cases p hd <;> simp [ih fun a ha ↦ hpq a (List.mem_cons_of_mem hd ha)]

private lemma collapseSums_spec [Field F] {A : Type*} [Ring A] [Algebra F A]
    (φ : FreeAlgebra F ι →ₐ[F] A) (f : AlgFormula F ι) (hwf : f.IsWellFormed) :
    let r := f.collapseSums
    r.IsWellFormed ∧
    (f.IsNonConstSubformula → r.IsNonConstSubformula) ∧
    (f ≠ .constOne → r ≠ .constOne) ∧
    (f.isLeaf = r.isLeaf) ∧
    r.NoAdjacentSums ∧
    r.evalNC = f.evalNC ∧
    r.size = f.size ∧
    r.depth ≤ f.depth ∧
    r.prodDepth = f.prodDepth ∧
    r.sumDepth ≤ f.sumDepth ∧
    r.syntacticDegree = f.syntacticDegree ∧
    (∀ k, f.HasMinFanIn k → r.HasMinFanIn k) ∧
    (∀ k, f.HasMinProdFanIn k → r.HasMinProdFanIn k) ∧
    (∀ k, f.HasExactProdFanIn k → r.HasExactProdFanIn k) ∧
    (f.IsSkew → r.IsSkew) ∧
    ((∀ g, Subformula g f → φ g.evalNC ≠ 0) → ∀ g, Subformula g r → φ g.evalNC ≠ 0) ∧
    (∀ t : ParseTree F ι r, ∃ t' : ParseTree F ι f, t'.word = t.word) ∧
    (f.IsSyntacticallyHomogeneous → r.IsSyntacticallyHomogeneous) := by
  induction f using AlgFormula.ind with
  | constOne =>
    rw [collapseSums_constOne]
    exact ⟨trivial, id, fun h ↦ False.elim (h rfl), rfl, noAdjacentSums_constOne, rfl, rfl,
      le_rfl, rfl, le_rfl, rfl, fun k _ ↦ hasMinFanIn_constOne k,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ ↦ isSkew_constOne, fun h ↦ h, fun t ↦ ⟨t, rfl⟩, id⟩
  | var x =>
    rw [collapseSums_var]
    exact ⟨trivial, id, id, rfl, noAdjacentSums_var x, rfl, rfl,
      le_rfl, rfl, le_rfl, rfl, fun k _ ↦ hasMinFanIn_var k x,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ ↦ isSkew_var x, fun h ↦ h, fun t ↦ ⟨t, rfl⟩, id⟩
  | sum cs ih =>
    rw [collapseSums_sum]
    let flat := collapseSumsFlat cs
    have hflat_mem : ∀ x ∈ flat, ∃ cg ∈ cs, x ∈ expandSumChild cg.1 cg.2.collapseSums := by
      intro x hx
      rw [show flat = collapseSumsFlat cs from rfl, collapseSumsFlat_eq, List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      obtain ⟨cg, hcg, rfl⟩ := List.mem_map.mp hl
      exact ⟨cg, hcg, hxl⟩
    have hexp_ne : ∀ cg ∈ cs, expandSumChild cg.1 cg.2.collapseSums ≠ [] := by
      intro cg hcg
      have hih := ih cg hcg (hwf.child hcg)
      cases h : cg.2.collapseSums with
      | constOne | var _ | prod _ => simp [expandSumChild]
      | sum sub =>
        have hwf_c := hih.1
        rw [h] at hwf_c
        simpa [expandSumChild_sum] using hwf_c.1
    have hflat_ne : flat ≠ [] := by
      obtain ⟨cg, tl, hcs⟩ := List.exists_cons_of_ne_nil hwf.1
      have hmem : cg ∈ cs := hcs ▸ List.mem_cons_self
      obtain ⟨x, _, hx⟩ := List.exists_cons_of_ne_nil (hexp_ne cg hmem)
      intro hnil
      have hx_mem : x ∈ flat := by
        rw [show flat = collapseSumsFlat cs from rfl, collapseSumsFlat_eq, List.mem_flatten]
        exact ⟨expandSumChild cg.1 cg.2.collapseSums, List.mem_map.mpr ⟨cg, hmem, rfl⟩,
          hx ▸ List.mem_cons_self⟩
      rw [hnil] at hx_mem; cases hx_mem
    have hwf_flat : (AlgFormula.sum flat).IsWellFormed := by
      refine ⟨hflat_ne, fun x hx ↦ ?_⟩
      obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
      have hih := ih cg hcg (hwf.child hcg)
      have hcg_wf := hwf.2 cg hcg
      cases h : cg.2.collapseSums with
      | constOne | var _ | prod _ =>
        rw [h] at hxe
        simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
          List.mem_cons, List.not_mem_nil, or_false] at hxe
        subst hxe
        exact ⟨hcg_wf.1, h ▸ hih.2.1 hcg_wf.2⟩
      | sum sub =>
        rw [h, expandSumChild_sum, List.mem_map] at hxe
        obtain ⟨y, hy, rfl⟩ := hxe
        have hwf_c := hih.1
        rw [h] at hwf_c
        exact ⟨mul_ne_zero hcg_wf.1 (hwf_c.2 y hy).1, (hwf_c.2 y hy).2⟩
    have hnoAdj_flat : (AlgFormula.sum flat).NoAdjacentSums := by
      rw [noAdjacentSums_sum_iff]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
        have hih := (ih cg hcg (hwf.child hcg)).2.2.2.2.1
        cases h : cg.2.collapseSums with
        | constOne | var _ | prod _ =>
          rw [h] at hxe
          simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
            List.mem_cons, List.not_mem_nil, or_false] at hxe
          subst hxe; trivial
        | sum sub =>
          rw [h, expandSumChild_sum, List.mem_map] at hxe
          obtain ⟨y, hy, rfl⟩ := hxe
          rw [h, noAdjacentSums_sum_iff] at hih
          exact hih.1 y hy
      · obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
        have hih := (ih cg hcg (hwf.child hcg)).2.2.2.2.1
        cases h : cg.2.collapseSums with
        | constOne | var _ | prod _ =>
          rw [h] at hxe
          simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
            List.mem_cons, List.not_mem_nil, or_false] at hxe
          subst hxe
          rwa [h] at hih
        | sum sub =>
          rw [h, expandSumChild_sum, List.mem_map] at hxe
          obtain ⟨y, hy, rfl⟩ := hxe
          rw [h, noAdjacentSums_sum_iff] at hih
          exact hih.2 y hy
    have heval_flat : (AlgFormula.sum flat).evalNC = (AlgFormula.sum cs).evalNC := by
      rw [show flat = collapseSumsFlat cs from rfl, collapseSumsFlat_eq, evalNC_sum, evalNC_sum,
        List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun cg hcg ↦ ?_
      dsimp only [Function.comp_def]
      rw [expandSumChild_evalNC, (ih cg hcg (hwf.child hcg)).2.2.2.2.2.1]
    have hdeg_flat : (AlgFormula.sum flat).syntacticDegree =
        (AlgFormula.sum cs).syntacticDegree := by
      rw [show flat = collapseSumsFlat cs from rfl, collapseSumsFlat_eq, syntacticDegree_sum,
        syntacticDegree_sum, flatten_foldr_max, List.map_map]
      congr 1
      refine List.map_congr_left fun cg hcg ↦ ?_
      dsimp only [Function.comp_def]
      rw [expandSumChild_syntacticDegree, (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.1]
    refine ⟨hwf_flat, ?_, (fun _ h ↦ nomatch h), rfl, hnoAdj_flat, heval_flat, ?_, ?_, ?_, ?_,
      hdeg_flat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnc
      obtain ⟨_, ⟨cg, hcg, hne⟩, _⟩ := (isNonConstSubformula_sum_iff cs).mp hnc
      rw [isNonConstSubformula_sum_iff]
      refine ⟨hflat_ne, ?_, fun x hx ↦ hwf_flat.2 x hx⟩
      have hih := ih cg hcg (hwf.child hcg)
      have hnc_c := hih.2.1 (hwf.2 cg hcg).2
      have hne_c := hih.2.2.1 hne
      cases h : cg.2.collapseSums with
      | constOne => exact False.elim (hne_c h)
      | var v =>
        refine ⟨(cg.1, .var v), ?_, fun h0 ↦ nomatch h0⟩
        rw [collapseSumsFlat_eq, List.mem_flatten]
        exact ⟨expandSumChild cg.1 cg.2.collapseSums, List.mem_map.mpr ⟨cg, hcg, rfl⟩,
          by rw [h, expandSumChild_var]; exact List.mem_cons_self⟩
      | prod sub =>
        refine ⟨(cg.1, .prod sub), ?_, fun h0 ↦ nomatch h0⟩
        rw [collapseSumsFlat_eq, List.mem_flatten]
        exact ⟨expandSumChild cg.1 cg.2.collapseSums, List.mem_map.mpr ⟨cg, hcg, rfl⟩,
          by rw [h, expandSumChild_prod]; exact List.mem_cons_self⟩
      | sum sub =>
        rw [h, isNonConstSubformula_sum_iff] at hnc_c
        obtain ⟨_, ⟨y, hy, hne_y⟩, _⟩ := hnc_c
        refine ⟨(cg.1 * y.1, y.2), ?_, hne_y⟩
        rw [collapseSumsFlat_eq, List.mem_flatten]
        exact ⟨expandSumChild cg.1 cg.2.collapseSums, List.mem_map.mpr ⟨cg, hcg, rfl⟩,
          by rw [h, expandSumChild_sum, List.mem_map]; exact ⟨y, hy, rfl⟩⟩
    · rw [collapseSumsFlat_eq, size_sum, size_sum,
        List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun cg hcg ↦ ?_
      dsimp only [Function.comp_def]
      rw [expandSumChild_size, (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.1]
    · rw [depth_sum, depth_sum]
      refine Nat.add_le_add_left ((foldr_max_le_iff_s flat _ _).mpr fun x hx ↦ ?_) 1
      obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
      have hih_d := (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.1
      have hle_cs := le_foldr_max_of_mem_s (g := fun c : F × AlgFormula F ι ↦ c.2.depth) hcg
      cases h : cg.2.collapseSums with
      | constOne | var _ | prod _ =>
        rw [h] at hxe hih_d
        simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
          List.mem_cons, List.not_mem_nil, or_false] at hxe
        subst hxe; exact hih_d.trans hle_cs
      | sum sub =>
        rw [h, expandSumChild_sum, List.mem_map] at hxe
        obtain ⟨y, hy, rfl⟩ := hxe
        rw [h, depth_sum] at hih_d
        have hy_le := le_foldr_max_of_mem_s (g := fun c : F × AlgFormula F ι ↦ c.2.depth) hy
        dsimp only
        omega
    · rw [collapseSumsFlat_eq, prodDepth_sum, prodDepth_sum, flatten_foldr_max, List.map_map]
      congr 1
      refine List.map_congr_left fun cg hcg ↦ ?_
      dsimp only [Function.comp_def]
      rw [expandSumChild_prodDepth, (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.1]
    · rw [sumDepth_sum, sumDepth_sum]
      refine Nat.add_le_add_left ((foldr_max_le_iff_s flat _ _).mpr fun x hx ↦ ?_) 1
      obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
      have hih_sd := (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.1
      have hle_cs := le_foldr_max_of_mem_s (g := fun c : F × AlgFormula F ι ↦ c.2.sumDepth) hcg
      cases h : cg.2.collapseSums with
      | constOne | var _ | prod _ =>
        rw [h] at hxe hih_sd
        simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
          List.mem_cons, List.not_mem_nil, or_false] at hxe
        subst hxe; exact hih_sd.trans hle_cs
      | sum sub =>
        rw [h, expandSumChild_sum, List.mem_map] at hxe
        obtain ⟨y, hy, rfl⟩ := hxe
        rw [h, sumDepth_sum] at hih_sd
        have hy_le := le_foldr_max_of_mem_s (g := fun c : F × AlgFormula F ι ↦ c.2.sumDepth) hy
        dsimp only
        omega
    · intro k hk
      have hgate := (hasMinFanIn_sum_iff k cs).mp hk
      rw [hasMinFanIn_sum_iff]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · refine hgate.1.trans ?_
        rw [collapseSumsFlat_eq, List.length_flatten, List.map_map]
        suffices hlen : ∀ l : List (F × AlgFormula F ι),
            (∀ cg ∈ l, expandSumChild cg.1 cg.2.collapseSums ≠ []) →
            l.length ≤ (l.map (List.length ∘ fun cg ↦
              expandSumChild cg.1 cg.2.collapseSums)).sum from
          hlen cs hexp_ne
        intro l hl
        induction l with
        | nil => simp
        | cons hd tl iht =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 : 1 ≤ (List.length ∘ fun cg : F × AlgFormula F ι ↦
              expandSumChild cg.1 cg.2.collapseSums) hd :=
            List.length_pos_of_ne_nil (hl hd List.mem_cons_self)
          have h2 := iht fun cg hcg ↦ hl cg (List.mem_cons_of_mem hd hcg)
          omega
      · obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
        have hih := (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.1 k (hgate.2 cg hcg)
        cases h : cg.2.collapseSums with
        | constOne | var _ | prod _ =>
          rw [h] at hxe hih
          simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
            List.mem_cons, List.not_mem_nil, or_false] at hxe
          subst hxe; exact hih
        | sum sub =>
          rw [h, expandSumChild_sum, List.mem_map] at hxe
          obtain ⟨y, hy, rfl⟩ := hxe
          rw [h, hasMinFanIn_sum_iff] at hih
          exact hih.2 y hy
    · intro k hk
      have hgate := (hasMinProdFanIn_sum_iff k cs).mp hk
      rw [hasMinProdFanIn_sum_iff]
      intro x hx
      obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
      have hih := (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.1 k (hgate cg hcg)
      cases h : cg.2.collapseSums with
      | constOne | var _ | prod _ =>
        rw [h] at hxe hih
        simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
          List.mem_cons, List.not_mem_nil, or_false] at hxe
        subst hxe; exact hih
      | sum sub =>
        rw [h, expandSumChild_sum, List.mem_map] at hxe
        obtain ⟨y, hy, rfl⟩ := hxe
        rw [h, hasMinProdFanIn_sum_iff] at hih
        exact hih y hy
    · intro k hk
      have hgate := (hasExactProdFanIn_sum_iff k cs).mp hk
      rw [hasExactProdFanIn_sum_iff]
      intro x hx
      obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
      have hih := (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hgate cg hcg)
      cases h : cg.2.collapseSums with
      | constOne | var _ | prod _ =>
        rw [h] at hxe hih
        simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
          List.mem_cons, List.not_mem_nil, or_false] at hxe
        subst hxe; exact hih
      | sum sub =>
        rw [h, expandSumChild_sum, List.mem_map] at hxe
        obtain ⟨y, hy, rfl⟩ := hxe
        rw [h, hasExactProdFanIn_sum_iff] at hih
        exact hih y hy
    · intro hskew
      have hgate := (isSkew_sum_iff cs).mp hskew
      rw [isSkew_sum_iff]
      intro x hx
      obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
      have hih := (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hgate cg hcg)
      cases h : cg.2.collapseSums with
      | constOne | var _ | prod _ =>
        rw [h] at hxe hih
        simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
          List.mem_cons, List.not_mem_nil, or_false] at hxe
        subst hxe; exact hih
      | sum sub =>
        rw [h, expandSumChild_sum, List.mem_map] at hxe
        obtain ⟨y, hy, rfl⟩ := hxe
        rw [h, isSkew_sum_iff] at hih
        exact hih y hy
    · intro hsub g hg
      cases hg with
      | refl => rw [heval_flat]; exact hsub (.sum cs) (.refl _)
      | child_sum hmem_g hsub_g =>
        obtain ⟨cg, hcg, hxe⟩ := hflat_mem _ hmem_g
        have hih := (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun g' hg' ↦ hsub g' (.child_sum hcg hg'))
        cases h : cg.2.collapseSums with
        | constOne | var _ | prod _ =>
          rw [h] at hxe hih
          simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
            List.mem_cons, List.not_mem_nil, or_false] at hxe
          subst hxe; exact hih g hsub_g
        | sum sub =>
          rw [h, expandSumChild_sum, List.mem_map] at hxe
          obtain ⟨y, hy, rfl⟩ := hxe
          rw [h] at hih
          exact hih g (.child_sum hy hsub_g)
    · intro t
      cases t with
      | sum k tk =>
        have hk_ll : k.1 < (cs.map fun cg ↦ expandSumChild cg.1 cg.2.collapseSums).flatten.length :=
          k.isLt
        obtain ⟨i, j, hij⟩ := flatten_getElem_mem
          (cs.map fun cg ↦ expandSumChild cg.1 cg.2.collapseSums) k.1 hk_ll
        have hi_cs : i.1 < cs.length := Nat.lt_of_lt_of_eq i.isLt (List.length_map _)
        have hih := ih (cs[i.1]'hi_cs) (List.getElem_mem hi_cs)
          (hwf.child (List.getElem_mem hi_cs))
        have hget_i : (cs.map fun cg ↦ expandSumChild cg.1 cg.2.collapseSums)[i] =
            expandSumChild (cs[i.1]'hi_cs).1 (cs[i.1]'hi_cs).2.collapseSums := by simp
        have hk_opt : (collapseSumsFlat cs)[k.1]? = some (collapseSumsFlat cs)[k] :=
          List.getElem?_eq_getElem k.isLt
        have hflat_k_opt : (collapseSumsFlat cs)[k.1]? =
            (expandSumChild (cs[i.1]'hi_cs).1 (cs[i.1]'hi_cs).2.collapseSums)[j.1]? := by
          calc (collapseSumsFlat cs)[k.1]?
              = some ((cs.map fun cg ↦
                  expandSumChild cg.1 cg.2.collapseSums).flatten[k.1]'hk_ll) :=
                List.getElem?_eq_getElem k.isLt
            _ = some ((cs.map fun cg ↦ expandSumChild cg.1 cg.2.collapseSums)[i][j]) := by
                rw [hij]
            _ = (cs.map fun cg ↦ expandSumChild cg.1 cg.2.collapseSums)[i][j.1]? :=
                (List.getElem?_eq_getElem j.isLt).symm
            _ = (expandSumChild (cs[i.1]'hi_cs).1 (cs[i.1]'hi_cs).2.collapseSums)[j.1]? :=
                congrArg (·[j.1]?) hget_i
        cases hc : (cs[i.1]'hi_cs).2.collapseSums with
        | constOne | var _ | prod _ =>
          have hsome : some (collapseSumsFlat cs)[k] =
              ([((cs[i.1]'hi_cs).1, (cs[i.1]'hi_cs).2.collapseSums)] :
                List (F × AlgFormula F ι))[j.1]? := by
            rw [← hk_opt, hflat_k_opt, hc]
            rfl
          have heq_snd : (collapseSumsFlat cs)[k].2 = (cs[i.1]'hi_cs).2.collapseSums := by
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
            · rw [hj0] at hsome
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hsome
              rw [hsome]
            · have hnone : ([((cs[i.1]'hi_cs).1, (cs[i.1]'hi_cs).2.collapseSums)] :
                  List (F × AlgFormula F ι))[j.1]? = none :=
                List.getElem?_eq_none (by simp; omega)
              rw [hnone] at hsome
              cases hsome
          obtain ⟨t0, ht0⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tk.cast heq_snd)
          refine ⟨.sum ⟨i.1, hi_cs⟩ t0, ?_⟩
          rw [ParseTree.word_sum, ht0, ParseTree.word_cast, ParseTree.word_sum]
        | sum sub =>
          rw [hc, expandSumChild_sum] at hflat_k_opt
          have hsome : some (collapseSumsFlat cs)[k] =
              Option.map (fun x ↦ ((cs[i.1]'hi_cs).1 * x.1, x.2)) sub[j.1]? := by
            rw [← hk_opt, hflat_k_opt, List.getElem?_map]
          obtain ⟨y, hy_opt, hy_eq⟩ := Option.map_eq_some_iff.mp hsome.symm
          obtain ⟨hj_sub, rfl⟩ := List.getElem?_eq_some_iff.mp hy_opt
          have heq_snd : (collapseSumsFlat cs)[k].2 = sub[j.1].2 := by rw [← hy_eq]
          let t_sum : ParseTree F ι (.sum sub) := .sum ⟨j.1, hj_sub⟩ (tk.cast heq_snd)
          obtain ⟨t0, ht0⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t_sum.cast hc.symm)
          refine ⟨.sum ⟨i.1, hi_cs⟩ t0, ?_⟩
          rw [ParseTree.word_sum, ht0, ParseTree.word_cast, ParseTree.word_sum,
            ParseTree.word_cast, ParseTree.word_sum]
    · intro hhom
      have hgate := (isSyntacticallyHomogeneous_sum_iff cs).mp hhom
      rw [isSyntacticallyHomogeneous_sum_iff]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
        have hih := ih cg hcg (hwf.child hcg)
        have hhom_c := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hgate.2 cg hcg)
        have hdeg_c := hih.2.2.2.2.2.2.2.2.2.2.1
        cases h : cg.2.collapseSums with
        | constOne | var _ | prod _ =>
          rw [h] at hxe hdeg_c
          simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
            List.mem_cons, List.not_mem_nil, or_false] at hxe
          subst hxe
          rw [hdeg_c, hgate.1 cg hcg, hdeg_flat]
        | sum sub =>
          rw [h, expandSumChild_sum, List.mem_map] at hxe
          obtain ⟨y, hy, rfl⟩ := hxe
          rw [h, isSyntacticallyHomogeneous_sum_iff] at hhom_c
          rw [h] at hdeg_c
          rw [hhom_c.1 y hy, hdeg_c, hgate.1 cg hcg, hdeg_flat]
      · obtain ⟨cg, hcg, hxe⟩ := hflat_mem x hx
        have hhom_c :=
          (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hgate.2 cg hcg)
        cases h : cg.2.collapseSums with
        | constOne | var _ | prod _ =>
          rw [h] at hxe hhom_c
          simp only [expandSumChild_constOne, expandSumChild_var, expandSumChild_prod,
            List.mem_cons, List.not_mem_nil, or_false] at hxe
          subst hxe; exact hhom_c
        | sum sub =>
          rw [h, expandSumChild_sum, List.mem_map] at hxe
          obtain ⟨y, hy, rfl⟩ := hxe
          rw [h, isSyntacticallyHomogeneous_sum_iff] at hhom_c
          exact hhom_c.2 y hy
  | prod cs ih =>
    rw [collapseSums_prod]
    let mapped := cs.map fun cg ↦ (cg.1, cg.2.collapseSums)
    have hm_len : mapped.length = cs.length := List.length_map _
    have hm_ne : mapped ≠ [] := by intro h; rw [List.map_eq_nil_iff] at h; exact hwf.1 h
    have hm_mem : ∀ x ∈ mapped, ∃ cg ∈ cs, x.1 = cg.1 ∧ x.2 = cg.2.collapseSums := by
      intro x hx
      obtain ⟨cg, hcg, rfl⟩ := List.mem_map.mp hx
      exact ⟨cg, hcg, rfl, rfl⟩
    have hnc_m : (AlgFormula.prod mapped).IsNonConstSubformula := by
      rw [isNonConstSubformula_prod_iff]
      refine ⟨hm_ne, fun x hx ↦ ?_⟩
      obtain ⟨cg, hcg, hc1, hc2⟩ := hm_mem x hx
      have hih := ih cg hcg (hwf.child hcg)
      have hcg_wf := hwf.2 cg hcg
      exact ⟨hc1 ▸ hcg_wf.1, hc2 ▸ hih.2.2.1 hcg_wf.2.1, hc2 ▸ hih.2.1 hcg_wf.2.2⟩
    have hwf_m : (AlgFormula.prod mapped).IsWellFormed :=
      isWellFormed_of_isNonConstSubformula hnc_m
    have heval_m : (AlgFormula.prod mapped).evalNC = (AlgFormula.prod cs).evalNC := by
      rw [evalNC_prod, evalNC_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun cg hcg ↦ ?_
      dsimp only [Function.comp_def]
      rw [(ih cg hcg (hwf.child hcg)).2.2.2.2.2.1]
    refine ⟨hwf_m, fun _ ↦ hnc_m, (fun _ h ↦ nomatch h), rfl, ?_, heval_m, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [noAdjacentSums_prod_iff]
      intro x hx
      obtain ⟨cg, hcg, _, hc2⟩ := hm_mem x hx
      exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.1
    · rw [size_prod, size_prod, List.map_map]
      congr 1
      exact List.map_congr_left fun cg hcg ↦ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.1
    · rw [depth_prod, depth_prod, List.map_map]
      exact Nat.add_le_add_left
        (foldr_max_mono_s cs _ _ fun cg hcg ↦ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.1) 1
    · rw [prodDepth_prod, prodDepth_prod, List.map_map]
      congr 2
      exact List.map_congr_left fun cg hcg ↦ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.1
    · rw [sumDepth_prod, sumDepth_prod, List.map_map]
      exact foldr_max_mono_s cs _ _ fun cg hcg ↦
        (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.1
    · rw [syntacticDegree_prod, syntacticDegree_prod, List.map_map]
      congr 1
      exact List.map_congr_left fun cg hcg ↦ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.1
    · intro k hk
      have hgate := (hasMinFanIn_prod_iff k cs).mp hk
      rw [hasMinFanIn_prod_iff, hm_len]
      refine ⟨hgate.1, fun x hx ↦ ?_⟩
      obtain ⟨cg, hcg, _, hc2⟩ := hm_mem x hx
      exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.1 k (hgate.2 cg hcg)
    · intro k hk
      have hgate := (hasMinProdFanIn_prod_iff k cs).mp hk
      rw [hasMinProdFanIn_prod_iff, hm_len]
      refine ⟨hgate.1, fun x hx ↦ ?_⟩
      obtain ⟨cg, hcg, _, hc2⟩ := hm_mem x hx
      exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.1 k (hgate.2 cg hcg)
    · intro k hk
      have hgate := (hasExactProdFanIn_prod_iff k cs).mp hk
      rw [hasExactProdFanIn_prod_iff, hm_len]
      refine ⟨hgate.1, fun x hx ↦ ?_⟩
      obtain ⟨cg, hcg, _, hc2⟩ := hm_mem x hx
      exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hgate.2 cg hcg)
    · intro hskew
      have hgate := (isSkew_prod_iff cs).mp hskew
      rw [isSkew_prod_iff]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · have hlen_filt : (mapped.filter fun x ↦ !x.2.isLeaf).length =
            (cs.filter fun cg ↦ !cg.2.isLeaf).length :=
          length_filter_map_eq cs (fun cg ↦ (cg.1, cg.2.collapseSums))
            (fun cg ↦ !cg.2.isLeaf) (fun x ↦ !x.2.isLeaf) fun cg hcg ↦ by
              simp [(ih cg hcg (hwf.child hcg)).2.2.2.1]
        rw [hlen_filt]
        exact hgate.1
      · obtain ⟨cg, hcg, _, hc2⟩ := hm_mem x hx
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hgate.2 cg hcg)
    · intro hsub g hg
      cases hg with
      | refl => rw [heval_m]; exact hsub (.prod cs) (.refl _)
      | child_prod hmem_g hsub_g =>
        obtain ⟨cg, hcg, _, hc2⟩ := hm_mem _ hmem_g
        exact (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun g' hg' ↦ hsub g' (.child_prod hcg hg')) g (hc2 ▸ hsub_g)
    · intro t
      cases t with
      | prod ts =>
        have hchoose : ∀ i : Fin cs.length, ∃ t0 : ParseTree F ι cs[i].2,
            t0.word = (ts ⟨i.1, hm_len.symm ▸ i.isLt⟩).word := by
          intro i
          have hih := ih cs[i] (List.getElem_mem _) (hwf.child (List.getElem_mem _))
          have heq : (mapped[i.1]'(hm_len.symm ▸ i.isLt)).2 = cs[i].2.collapseSums := by
            simp [mapped]
          obtain ⟨t0, ht0⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            ((ts ⟨i.1, hm_len.symm ▸ i.isLt⟩).cast heq)
          exact ⟨t0, ht0.trans (ParseTree.word_cast heq _)⟩
        choose ts_cs hts_cs using hchoose
        refine ⟨.prod ts_cs, ?_⟩
        simp only [ParseTree.word_prod]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        have hi_cs : i < cs.length := by rw [List.length_ofFn] at hi1; exact hi1
        simp only [List.getElem_ofFn]
        exact hts_cs ⟨i, hi_cs⟩
    · intro hhom
      have hgate := (isSyntacticallyHomogeneous_prod_iff cs).mp hhom
      rw [isSyntacticallyHomogeneous_prod_iff]
      intro x hx
      obtain ⟨cg, hcg, _, hc2⟩ := hm_mem x hx
      exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hgate cg hcg)

/-- `collapseSums` produces a formula with no adjacent `+`-gates (`NoAdjacentSums`). -/
theorem collapseSums_noAdjacentSums [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseSums.NoAdjacentSums :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.1

/-- After `collapseSums`, formula depth is bounded by `2 * prodDepth + 1`. -/
theorem collapseSums_depth_le_two_mul_prodDepth_add_one [Field F] {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) :
    f.collapseSums.depth ≤ 2 * f.collapseSums.prodDepth + 1 :=
  (collapseSums_noAdjacentSums hwf).depth_le_two_mul_prodDepth_add_one

/-- `collapseSums` preserves `IsWellFormed`. -/
theorem collapseSums_isWellFormed [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseSums.IsWellFormed :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).1

/-- `collapseSums` preserves non-commutative evaluation in `FreeAlgebra F ι`. -/
@[simp] theorem collapseSums_evalNC [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseSums.evalNC = f.evalNC :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.1

/-- `collapseSums` preserves commutative evaluation in `MvPolynomial ι F`. -/
@[simp] theorem collapseSums_evalComm [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseSums.evalComm = f.evalComm := by
  rw [← abelianize_evalNC, ← abelianize_evalNC, collapseSums_evalNC hwf]

/-- `collapseSums` preserves leaf size `size`. -/
@[simp] theorem collapseSums_size_eq [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseSums.size = f.size :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.1

/-- `collapseSums` never increases `depth`. -/
theorem collapseSums_depth_le [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseSums.depth ≤ f.depth :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.1

/-- `collapseSums` preserves `prodDepth`. -/
@[simp] theorem collapseSums_prodDepth_eq [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseSums.prodDepth = f.prodDepth :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.1

/-- `collapseSums` never increases `sumDepth`. -/
theorem collapseSums_sumDepth_le [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseSums.sumDepth ≤ f.sumDepth :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.1

/-- `collapseSums` preserves `syntacticDegree`. -/
@[simp] theorem collapseSums_syntacticDegree_eq [Field F] {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) : f.collapseSums.syntacticDegree = f.syntacticDegree :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.2.1

/-- `collapseSums` preserves `HasMinFanIn k`. -/
theorem collapseSums_hasMinFanIn [Field F] {k : ℕ} {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hfan : f.HasMinFanIn k) : f.collapseSums.HasMinFanIn k :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.2.2.1 k hfan

/-- `collapseSums` preserves `HasMinProdFanIn k`. -/
theorem collapseSums_hasMinProdFanIn [Field F] {k : ℕ} {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hfan : f.HasMinProdFanIn k) : f.collapseSums.HasMinProdFanIn k :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.2.2.2.1 k hfan

/-- `collapseSums` preserves `HasExactProdFanIn k`. -/
theorem collapseSums_hasExactProdFanIn [Field F] {k : ℕ} {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hfan : f.HasExactProdFanIn k) : f.collapseSums.HasExactProdFanIn k :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hfan

/-- `collapseSums` preserves `IsSkew`. -/
theorem collapseSums_isSkew [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hskew : f.IsSkew) : f.collapseSums.IsSkew :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hskew

/-- `collapseSums` preserves `NoZeroGateNC`. -/
theorem collapseSums_noZeroGateNC [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) : f.collapseSums.NoZeroGateNC := by
  rw [noZeroGateNC_iff] at hnz ⊢
  exact (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hnz

/-- `collapseSums` preserves `NoZeroGateComm`. -/
theorem collapseSums_noZeroGateComm [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) : f.collapseSums.NoZeroGateComm := by
  rw [noZeroGateComm_iff] at hnz ⊢
  let φ := FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F)
  have hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0 := fun g hg ↦ by
    rw [abelianize_evalNC]; exact hnz g hg
  intro g hg
  have hout := (collapseSums_spec φ f hwf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsub g hg
  rwa [abelianize_evalNC] at hout

/-- `collapseSums` preserves syntactic homogeneity. -/
theorem collapseSums_isSyntacticallyHomogeneous [Field F] {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hhom : f.IsSyntacticallyHomogeneous) :
    f.collapseSums.IsSyntacticallyHomogeneous :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hhom

/-- Every parse tree word of `f.collapseSums` arises from a parse tree of `f`. -/
theorem collapseSums_parseTree_word [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (t : ParseTree F ι f.collapseSums) :
    ∃ t' : ParseTree F ι f, t'.word = t.word :=
  (collapseSums_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t

/-- `collapseSums` preserves `IsMonotoneNC`. -/
theorem collapseSums_isMonotoneNC [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hm : f.IsMonotoneNC) : f.collapseSums.IsMonotoneNC :=
  isMonotoneNC_of_evalNC_eq_of_words_subset hm (collapseSums_evalNC hwf)
    (collapseSums_parseTree_word hwf)

/-- `collapseSums` preserves `IsMonotoneComm`. -/
theorem collapseSums_isMonotoneComm [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hm : f.IsMonotoneComm) : f.collapseSums.IsMonotoneComm :=
  isMonotoneComm_of_evalNC_eq_of_words_subset hm (collapseSums_evalNC hwf)
    (collapseSums_parseTree_word hwf)

end SumCollapse

end AlgFormula

end PaperLib
