module

public import PaperLib.Computability.Circuit.AlgebraicFormula.Normalize

/-!
# Unary Gate Collapse for Algebraic Formulas

This module defines `PaperLib.AlgFormula.collapseUnary`, which eliminates unary (`fan-in = 1`)
internal `+`- and `×`-gates from an algebraic formula by accumulating edge scalars along unary
chains and absorbing the accumulated root scalar via `PaperLib.AlgFormula.scaleRoot`.

## Main definitions

- `PaperLib.AlgFormula.collapseUnary`: unary gate elimination pass.

## Main results

- `PaperLib.AlgFormula.collapseUnary_evalNC`, `PaperLib.AlgFormula.collapseUnary_evalComm`:
  evaluation preservation in `FreeAlgebra F ι` and `MvPolynomial ι F`.
- `PaperLib.AlgFormula.collapseUnary_isWellFormed`,
  `PaperLib.AlgFormula.collapseUnary_hasMinFanIn_of_two_le_size`: well-formedness and minimum
  fan-in `2` when `2 ≤ f.size`.
- `PaperLib.AlgFormula.collapseUnary_size_eq`, `PaperLib.AlgFormula.collapseUnary_depth_le`,
  `PaperLib.AlgFormula.collapseUnary_prodDepth_le`,
  `PaperLib.AlgFormula.collapseUnary_syntacticDegree_eq`: structural bounds.
- `PaperLib.AlgFormula.collapseUnary_noZeroGateNC`,
  `PaperLib.AlgFormula.collapseUnary_noZeroGateComm`,
  `PaperLib.AlgFormula.collapseUnary_isSyntacticallyHomogeneous`,
  `PaperLib.AlgFormula.collapseUnary_isMonotoneNC`,
  `PaperLib.AlgFormula.collapseUnary_isMonotoneComm`: semantic class preservation.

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

section UnaryCollapse

variable {F ι : Type*}

private def collapseUnaryAux [One F] [Mul F] : AlgFormula F ι → F × AlgFormula F ι
  | .constOne => (1, .constOne)
  | .var x => (1, .var x)
  | .sum cs =>
    let mapped := cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      let r := collapseUnaryAux cg.1.2
      (cg.1.1 * r.1, r.2)
    match mapped with
    | [] => (1, .constOne)
    | [(w, g)] => (w, g)
    | m => (1, .sum m)
  | .prod cs =>
    let mapped := cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      let r := collapseUnaryAux cg.1.2
      (cg.1.1 * r.1, r.2)
    match mapped with
    | [] => (1, .constOne)
    | [(w, g)] => (w, g)
    | m => (1, .prod m)
termination_by f => sizeOf f

private lemma attach_map_val_u {α β : Type*} (l : List α) (g : α → β) :
    (l.attach.map fun x ↦ g x.1) = l.map g := by
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

private def collapseMapped [One F] [Mul F] (cs : List (F × AlgFormula F ι)) :
    List (F × AlgFormula F ι) :=
  cs.map fun cg ↦ let r := collapseUnaryAux cg.2; (cg.1 * r.1, r.2)

private lemma collapseMapped_eq [One F] [Mul F] (cs : List (F × AlgFormula F ι)) :
    collapseMapped cs = cs.map fun cg ↦ let r := collapseUnaryAux cg.2; (cg.1 * r.1, r.2) := rfl

private lemma collapseUnaryAux_sum [One F] [Mul F] (cs : List (F × AlgFormula F ι)) :
    collapseUnaryAux (.sum cs) =
      match collapseMapped cs with
      | [] => (1, .constOne)
      | [(w, g)] => (w, g)
      | m => (1, .sum m) := by
  have hm : (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      let r := collapseUnaryAux cg.1.2
      (cg.1.1 * r.1, r.2)) = collapseMapped cs :=
    attach_map_val_u cs fun cg ↦ let r := collapseUnaryAux cg.2; (cg.1 * r.1, r.2)
  rw [collapseUnaryAux]
  dsimp only
  rw [hm]
  rfl

private lemma collapseUnaryAux_prod [One F] [Mul F] (cs : List (F × AlgFormula F ι)) :
    collapseUnaryAux (.prod cs) =
      match collapseMapped cs with
      | [] => (1, .constOne)
      | [(w, g)] => (w, g)
      | m => (1, .prod m) := by
  have hm : (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      let r := collapseUnaryAux cg.1.2
      (cg.1.1 * r.1, r.2)) = collapseMapped cs :=
    attach_map_val_u cs fun cg ↦ let r := collapseUnaryAux cg.2; (cg.1 * r.1, r.2)
  rw [collapseUnaryAux]
  dsimp only
  rw [hm]
  rfl

private lemma foldr_max_le_iff_u {α : Type*} (l : List α) (g : α → ℕ) (n : ℕ) :
    (l.map g).foldr max 0 ≤ n ↔ ∀ a ∈ l, g a ≤ n := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma le_foldr_max_of_mem_u {α : Type*} {l : List α} {g : α → ℕ} {a : α}
    (ha : a ∈ l) : g a ≤ (l.map g).foldr max 0 :=
  (foldr_max_le_iff_u l g _).mp le_rfl a ha

private lemma foldr_max_mono_u {α : Type*} (l : List α) (g h : α → ℕ)
    (hgh : ∀ a ∈ l, g a ≤ h a) :
    (l.map g).foldr max 0 ≤ (l.map h).foldr max 0 :=
  (foldr_max_le_iff_u l g _).mpr fun a ha ↦ (hgh a ha).trans (le_foldr_max_of_mem_u ha)

private lemma collapseUnaryAux_spec [Field F] {A : Type*} [Ring A] [Algebra F A]
    (φ : FreeAlgebra F ι →ₐ[F] A) (f : AlgFormula F ι) (hwf : f.IsWellFormed) :
    let r := collapseUnaryAux f
    r.1 ≠ 0 ∧
    r.2.IsWellFormed ∧
    (f.IsNonConstSubformula → r.2.IsNonConstSubformula) ∧
    (f.IsNonConstSubformula → f ≠ .constOne → r.2 ≠ .constOne) ∧
    r.2.HasMinFanIn 2 ∧
    r.1 • r.2.evalNC = f.evalNC ∧
    r.2.size = f.size ∧
    r.2.depth ≤ f.depth ∧
    r.2.prodDepth ≤ f.prodDepth ∧
    r.2.sumDepth ≤ f.sumDepth ∧
    r.2.syntacticDegree = f.syntacticDegree ∧
    (∀ k, f.HasFanInLe k → r.2.HasFanInLe k) ∧
    (∀ k, f.HasMinProdFanIn k → r.2.HasMinProdFanIn k) ∧
    (∀ k, f.HasExactProdFanIn k → r.2.HasExactProdFanIn k) ∧
    ((∀ g, Subformula g f → φ g.evalNC ≠ 0) → ∀ g, Subformula g r.2 → φ g.evalNC ≠ 0) ∧
    (∀ t : ParseTree F ι r.2, ∃ t' : ParseTree F ι f, t'.word = t.word) ∧
    (f.IsSyntacticallyHomogeneous → r.2.IsSyntacticallyHomogeneous) := by
  induction f using AlgFormula.ind with
  | constOne =>
    rw [collapseUnaryAux]
    exact ⟨one_ne_zero, trivial, id, fun _ hne ↦ False.elim (hne rfl), hasMinFanIn_constOne 2,
      by simp, rfl, le_rfl, le_rfl, le_rfl, rfl, fun k _ ↦ hasFanInLe_constOne k,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun hsub ↦ hsub, fun t ↦ ⟨t, rfl⟩, id⟩
  | var x =>
    rw [collapseUnaryAux]
    exact ⟨one_ne_zero, trivial, id, (fun _ _ h ↦ nomatch h), hasMinFanIn_var 2 x,
      by simp, rfl, le_rfl, le_rfl, le_rfl, rfl, fun k _ ↦ hasFanInLe_var k x,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun hsub ↦ hsub, fun t ↦ ⟨t, rfl⟩, id⟩
  | sum cs ih =>
    rcases cs with _ | ⟨hd, _ | ⟨b, tl⟩⟩
    · exact False.elim (hwf.1 rfl)
    · have hhd_wf : hd.2.IsWellFormed := hwf.child List.mem_cons_self
      have hhd_w : hd.1 ≠ 0 := (hwf.2 hd List.mem_cons_self).1
      have hhd_nc : hd.2.IsNonConstSubformula := (hwf.2 hd List.mem_cons_self).2
      have hih := ih hd List.mem_cons_self hhd_wf
      have hres : collapseUnaryAux (.sum [hd]) =
          (hd.1 * (collapseUnaryAux hd.2).1, (collapseUnaryAux hd.2).2) := by
        rw [collapseUnaryAux_sum, collapseMapped_eq, List.map_cons, List.map_nil]
      rw [hres]
      dsimp only
      refine ⟨mul_ne_zero hhd_w hih.1, hih.2.1, ?_, ?_, hih.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hnc
        obtain ⟨_, ⟨cg, hcg, hne⟩, _⟩ := (isNonConstSubformula_sum_iff [hd]).mp hnc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
        subst hcg
        exact hih.2.2.1 hhd_nc
      · intro hnc _
        obtain ⟨_, ⟨cg, hcg, hne⟩, _⟩ := (isNonConstSubformula_sum_iff [hd]).mp hnc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
        subst hcg
        exact hih.2.2.2.1 hhd_nc hne
      · simp only [evalNC_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          mul_smul, hih.2.2.2.2.2.1]
      · simp [hih.2.2.2.2.2.2.1]
      · simp only [depth_sum, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Nat.max_zero]
        have := hih.2.2.2.2.2.2.2.1; omega
      · simp only [prodDepth_sum, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Nat.max_zero]
        exact hih.2.2.2.2.2.2.2.2.1
      · simp only [sumDepth_sum, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Nat.max_zero]
        have := hih.2.2.2.2.2.2.2.2.2.1; omega
      · simp [hih.2.2.2.2.2.2.2.2.2.2.1]
      · intro k hk
        exact hih.2.2.2.2.2.2.2.2.2.2.2.1 k
          (((hasFanInLe_sum_iff k [hd]).mp hk).2 hd List.mem_cons_self)
      · intro k hk
        exact hih.2.2.2.2.2.2.2.2.2.2.2.2.1 k
          ((hasMinProdFanIn_sum_iff k [hd]).mp hk hd List.mem_cons_self)
      · intro k hk
        exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
          ((hasExactProdFanIn_sum_iff k [hd]).mp hk hd List.mem_cons_self)
      · intro hsub g hg
        exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun g' hg' ↦ hsub g' (.child_sum List.mem_cons_self hg')) g hg
      · intro t
        obtain ⟨t0, ht0⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
        exact ⟨.sum ⟨0, by simp⟩ t0, by rw [ParseTree.word_sum, ht0]⟩
      · intro hhom
        exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (((isSyntacticallyHomogeneous_sum_iff [hd]).mp hhom).2 hd List.mem_cons_self)
    · let cs' := hd :: b :: tl
      let mapped := collapseMapped cs'
      have hres : collapseUnaryAux (.sum cs') = ((1 : F), .sum mapped) := by
        rw [collapseUnaryAux_sum]
        simp [mapped, cs', collapseMapped_eq]
      rw [hres]
      dsimp only
      have hmapped_mem : ∀ cg' ∈ mapped, ∃ cg ∈ cs',
          cg'.1 = cg.1 * (collapseUnaryAux cg.2).1 ∧ cg'.2 = (collapseUnaryAux cg.2).2 := by
        intro cg' hcg'
        rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, List.mem_map] at hcg'
        obtain ⟨cg, hcg, rfl⟩ := hcg'
        exact ⟨cg, hcg, rfl, rfl⟩
      have hmapped_ne : mapped ≠ [] := by
        simp [mapped, cs', collapseMapped_eq]
      have hmapped_len : mapped.length = cs'.length := by
        simp [mapped, collapseMapped_eq]
      have hwf_m : (AlgFormula.sum mapped).IsWellFormed := by
        refine ⟨hmapped_ne, fun cg' hcg' ↦ ?_⟩
        obtain ⟨cg, hcg, hc1, hc2⟩ := hmapped_mem cg' hcg'
        have hih := ih cg hcg (hwf.child hcg)
        exact ⟨hc1 ▸ mul_ne_zero (hwf.2 cg hcg).1 hih.1, hc2 ▸ hih.2.2.1 (hwf.2 cg hcg).2⟩
      have heval_m : (AlgFormula.sum mapped).evalNC = (AlgFormula.sum cs').evalNC := by
        rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, evalNC_sum, evalNC_sum,
          List.map_map]
        congr 1
        refine List.map_congr_left fun cg hcg ↦ ?_
        have hih := ih cg hcg (hwf.child hcg)
        dsimp only [Function.comp_def]
        rw [mul_smul, hih.2.2.2.2.2.1]
      have hdeg_m : (AlgFormula.sum mapped).syntacticDegree =
          (AlgFormula.sum cs').syntacticDegree := by
        rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, syntacticDegree_sum,
          syntacticDegree_sum, List.map_map]
        congr 1
        exact List.map_congr_left fun cg hcg ↦
          (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.1
      refine ⟨one_ne_zero, hwf_m, ?_, (fun _ _ h ↦ nomatch h), ?_,
        (by simp only [one_smul]; exact heval_m),
        ?_, ?_, ?_, ?_, hdeg_m, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hnc
        obtain ⟨_, ⟨cg, hcg, hne⟩, _⟩ := (isNonConstSubformula_sum_iff cs').mp hnc
        rw [isNonConstSubformula_sum_iff]
        refine ⟨hmapped_ne, ?_, fun cg' hcg' ↦ hwf_m.2 cg' hcg'⟩
        have hih := ih cg hcg (hwf.child hcg)
        refine ⟨(cg.1 * (collapseUnaryAux cg.2).1, (collapseUnaryAux cg.2).2), ?_,
          hih.2.2.2.1 (hwf.2 cg hcg).2 hne⟩
        rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, List.mem_map]
        exact ⟨cg, hcg, rfl⟩
      · rw [hasMinFanIn_sum_iff]
        refine ⟨by rw [hmapped_len]; simp [cs'], fun cg' hcg' ↦ ?_⟩
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.1
      · rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, size_sum, size_sum,
          List.map_map]
        congr 1
        exact List.map_congr_left fun cg hcg ↦ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.1
      · rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, depth_sum, depth_sum,
          List.map_map]
        exact Nat.add_le_add_left
          (foldr_max_mono_u cs' _ _ fun cg hcg ↦ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.1) 1
      · rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, prodDepth_sum,
          prodDepth_sum, List.map_map]
        exact foldr_max_mono_u cs' _ _ fun cg hcg ↦
          (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.1
      · rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, sumDepth_sum,
          sumDepth_sum, List.map_map]
        exact Nat.add_le_add_left
          (foldr_max_mono_u cs' _ _ fun cg hcg ↦
            (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.1) 1
      · intro k hk
        have hgate := (hasFanInLe_sum_iff k cs').mp hk
        rw [hasFanInLe_sum_iff, hmapped_len]
        refine ⟨hgate.1, fun cg' hcg' ↦ ?_⟩
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.1 k (hgate.2 cg hcg)
      · intro k hk
        have hgate := (hasMinProdFanIn_sum_iff k cs').mp hk
        rw [hasMinProdFanIn_sum_iff]
        intro cg' hcg'
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.1 k (hgate cg hcg)
      · intro k hk
        have hgate := (hasExactProdFanIn_sum_iff k cs').mp hk
        rw [hasExactProdFanIn_sum_iff]
        intro cg' hcg'
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hgate cg hcg)
      · intro hsub g hg
        cases hg with
        | refl => rw [heval_m]; exact hsub (.sum cs') (.refl _)
        | child_sum hmem_g hsub_g =>
          obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem _ hmem_g
          exact (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            (fun g' hg' ↦ hsub g' (.child_sum hcg hg')) g (hc2 ▸ hsub_g)
      · intro t
        cases t with
        | sum i t' =>
          have hi_cs : i.1 < cs'.length := hmapped_len ▸ i.isLt
          have heq : mapped[i.1].2 = (collapseUnaryAux (cs'[i.1]'hi_cs).2).2 := by
            simp [mapped, collapseMapped_eq]
          have hih := ih (cs'[i.1]'hi_cs) (List.getElem_mem hi_cs)
            (hwf.child (List.getElem_mem hi_cs))
          obtain ⟨t0, ht0⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t'.cast heq)
          exact ⟨.sum ⟨i.1, hi_cs⟩ t0, by
            rw [ParseTree.word_sum, ParseTree.word_sum]
            exact ht0.trans (ParseTree.word_cast heq t')⟩
      · intro hhom
        have hgate := (isSyntacticallyHomogeneous_sum_iff cs').mp hhom
        rw [isSyntacticallyHomogeneous_sum_iff]
        refine ⟨fun cg' hcg' ↦ ?_, fun cg' hcg' ↦ ?_⟩
        · obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
          rw [hc2, (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.1, hgate.1 cg hcg, hdeg_m]
        · obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
          exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hgate.2 cg hcg)
  | prod cs ih =>
    rcases cs with _ | ⟨hd, _ | ⟨b, tl⟩⟩
    · exact False.elim (hwf.1 rfl)
    · have hhd_wf : hd.2.IsWellFormed := hwf.child List.mem_cons_self
      have hhd_w : hd.1 ≠ 0 := (hwf.2 hd List.mem_cons_self).1
      have hhd_ne : hd.2 ≠ .constOne := (hwf.2 hd List.mem_cons_self).2.1
      have hhd_nc : hd.2.IsNonConstSubformula := (hwf.2 hd List.mem_cons_self).2.2
      have hih := ih hd List.mem_cons_self hhd_wf
      have hres : collapseUnaryAux (.prod [hd]) =
          (hd.1 * (collapseUnaryAux hd.2).1, (collapseUnaryAux hd.2).2) := by
        rw [collapseUnaryAux_prod, collapseMapped_eq, List.map_cons, List.map_nil]
      rw [hres]
      dsimp only
      refine ⟨mul_ne_zero hhd_w hih.1, hih.2.1, fun _ ↦ hih.2.2.1 hhd_nc,
        fun _ _ ↦ hih.2.2.2.1 hhd_nc hhd_ne, hih.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · simp only [evalNC_prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, mul_smul, hih.2.2.2.2.2.1]
      · simp [hih.2.2.2.2.2.2.1]
      · simp only [depth_prod, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Nat.max_zero]
        have := hih.2.2.2.2.2.2.2.1; omega
      · simp only [prodDepth_prod, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Nat.max_zero]
        have := hih.2.2.2.2.2.2.2.2.1; omega
      · simp only [sumDepth_prod, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Nat.max_zero]
        exact hih.2.2.2.2.2.2.2.2.2.1
      · simp [hih.2.2.2.2.2.2.2.2.2.2.1]
      · intro k hk
        exact hih.2.2.2.2.2.2.2.2.2.2.2.1 k
          (((hasFanInLe_prod_iff k [hd]).mp hk).2 hd List.mem_cons_self)
      · intro k hk
        exact hih.2.2.2.2.2.2.2.2.2.2.2.2.1 k
          (((hasMinProdFanIn_prod_iff k [hd]).mp hk).2 hd List.mem_cons_self)
      · intro k hk
        exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
          (((hasExactProdFanIn_prod_iff k [hd]).mp hk).2 hd List.mem_cons_self)
      · intro hsub g hg
        exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun g' hg' ↦ hsub g' (.child_prod List.mem_cons_self hg')) g hg
      · intro t
        obtain ⟨t0, ht0⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
        refine ⟨.prod fun i ↦ t0.cast (by fin_cases i; rfl), ?_⟩
        rw [ParseTree.word_prod, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
          mul_one, ParseTree.word_cast, ht0]
      · intro hhom
        exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          ((isSyntacticallyHomogeneous_prod_iff [hd]).mp hhom hd List.mem_cons_self)
    · let cs' := hd :: b :: tl
      let mapped := collapseMapped cs'
      have hres : collapseUnaryAux (.prod cs') = ((1 : F), .prod mapped) := by
        rw [collapseUnaryAux_prod]
        simp [mapped, cs', collapseMapped_eq]
      rw [hres]
      dsimp only
      have hmapped_mem : ∀ cg' ∈ mapped, ∃ cg ∈ cs',
          cg'.1 = cg.1 * (collapseUnaryAux cg.2).1 ∧ cg'.2 = (collapseUnaryAux cg.2).2 := by
        intro cg' hcg'
        rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, List.mem_map] at hcg'
        obtain ⟨cg, hcg, rfl⟩ := hcg'
        exact ⟨cg, hcg, rfl, rfl⟩
      have hmapped_ne : mapped ≠ [] := by
        simp [mapped, cs', collapseMapped_eq]
      have hmapped_len : mapped.length = cs'.length := by
        simp [mapped, collapseMapped_eq]
      have hnc_m : (AlgFormula.prod mapped).IsNonConstSubformula := by
        rw [isNonConstSubformula_prod_iff]
        refine ⟨hmapped_ne, fun cg' hcg' ↦ ?_⟩
        obtain ⟨cg, hcg, hc1, hc2⟩ := hmapped_mem cg' hcg'
        have hih := ih cg hcg (hwf.child hcg)
        have hcg_wf := hwf.2 cg hcg
        exact ⟨hc1 ▸ mul_ne_zero hcg_wf.1 hih.1, hc2 ▸ hih.2.2.2.1 hcg_wf.2.2 hcg_wf.2.1,
          hc2 ▸ hih.2.2.1 hcg_wf.2.2⟩
      have hwf_m : (AlgFormula.prod mapped).IsWellFormed :=
        isWellFormed_of_isNonConstSubformula hnc_m
      have heval_m : (AlgFormula.prod mapped).evalNC = (AlgFormula.prod cs').evalNC := by
        rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, evalNC_prod, evalNC_prod,
          List.map_map]
        congr 1
        refine List.map_congr_left fun cg hcg ↦ ?_
        have hih := ih cg hcg (hwf.child hcg)
        dsimp only [Function.comp_def]
        rw [mul_smul, hih.2.2.2.2.2.1]
      have hdeg_m : (AlgFormula.prod mapped).syntacticDegree =
          (AlgFormula.prod cs').syntacticDegree := by
        rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, syntacticDegree_prod,
          syntacticDegree_prod, List.map_map]
        congr 1
        exact List.map_congr_left fun cg hcg ↦
          (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.1
      refine ⟨one_ne_zero, hwf_m, fun _ ↦ hnc_m, (fun _ _ h ↦ nomatch h), ?_,
        (by simp only [one_smul]; exact heval_m), ?_, ?_, ?_, ?_, hdeg_m, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hasMinFanIn_prod_iff]
        refine ⟨by rw [hmapped_len]; simp [cs'], fun cg' hcg' ↦ ?_⟩
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.1
      · rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, size_prod, size_prod,
          List.map_map]
        congr 1
        exact List.map_congr_left fun cg hcg ↦ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.1
      · rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, depth_prod, depth_prod,
          List.map_map]
        exact Nat.add_le_add_left
          (foldr_max_mono_u cs' _ _ fun cg hcg ↦ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.1) 1
      · rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, prodDepth_prod,
          prodDepth_prod, List.map_map]
        exact Nat.add_le_add_left
          (foldr_max_mono_u cs' _ _ fun cg hcg ↦
            (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.1) 1
      · rw [show mapped = collapseMapped cs' from rfl, collapseMapped_eq, sumDepth_prod,
          sumDepth_prod, List.map_map]
        exact foldr_max_mono_u cs' _ _ fun cg hcg ↦
          (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.1
      · intro k hk
        have hgate := (hasFanInLe_prod_iff k cs').mp hk
        rw [hasFanInLe_prod_iff, hmapped_len]
        refine ⟨hgate.1, fun cg' hcg' ↦ ?_⟩
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.1 k (hgate.2 cg hcg)
      · intro k hk
        have hgate := (hasMinProdFanIn_prod_iff k cs').mp hk
        rw [hasMinProdFanIn_prod_iff, hmapped_len]
        refine ⟨hgate.1, fun cg' hcg' ↦ ?_⟩
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.1 k (hgate.2 cg hcg)
      · intro k hk
        have hgate := (hasExactProdFanIn_prod_iff k cs').mp hk
        rw [hasExactProdFanIn_prod_iff, hmapped_len]
        refine ⟨hgate.1, fun cg' hcg' ↦ ?_⟩
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hgate.2 cg hcg)
      · intro hsub g hg
        cases hg with
        | refl => rw [heval_m]; exact hsub (.prod cs') (.refl _)
        | child_prod hmem_g hsub_g =>
          obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem _ hmem_g
          exact (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            (fun g' hg' ↦ hsub g' (.child_prod hcg hg')) g (hc2 ▸ hsub_g)
      · intro t
        cases t with
        | prod ts =>
          have hchoose : ∀ i : Fin cs'.length, ∃ t0 : ParseTree F ι cs'[i].2,
              t0.word = (ts ⟨i.1, hmapped_len.symm ▸ i.isLt⟩).word := by
            intro i
            have hih := ih cs'[i] (List.getElem_mem _) (hwf.child (List.getElem_mem _))
            have heq : (mapped[i.1]'(hmapped_len.symm ▸ i.isLt)).2 =
                (collapseUnaryAux cs'[i].2).2 := by
              simp [mapped, collapseMapped_eq]
            obtain ⟨t0, ht0⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              ((ts ⟨i.1, hmapped_len.symm ▸ i.isLt⟩).cast heq)
            exact ⟨t0, ht0.trans (ParseTree.word_cast heq _)⟩
          choose ts_cs hts_cs using hchoose
          refine ⟨.prod ts_cs, ?_⟩
          simp only [ParseTree.word_prod]
          congr 1
          refine List.ext_getElem (by simp [hmapped_len]) fun i hi1 hi2 ↦ ?_
          have hi_cs : i < cs'.length := by rw [List.length_ofFn] at hi1; exact hi1
          simp only [List.getElem_ofFn]
          exact hts_cs ⟨i, hi_cs⟩
      · intro hhom
        have hgate := (isSyntacticallyHomogeneous_prod_iff cs').mp hhom
        rw [isSyntacticallyHomogeneous_prod_iff]
        intro cg' hcg'
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
        exact hc2 ▸ (ih cg hcg (hwf.child hcg)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hgate cg hcg)

/-- Collapses all unary (`fan-in = 1`) internal `+`- and `×`-gates in an algebraic formula `f`,
absorbing accumulated edge scalars via `AlgFormula.scaleRoot`. -/
noncomputable def collapseUnary [One F] [Mul F] (f : AlgFormula F ι) : AlgFormula F ι :=
  let r := collapseUnaryAux f
  scaleRoot r.1 r.2

private lemma collapseUnary_eq [One F] [Mul F] (f : AlgFormula F ι) :
    collapseUnary f = scaleRoot (collapseUnaryAux f).1 (collapseUnaryAux f).2 := rfl

@[simp] theorem collapseUnary_constOne [One F] [Mul F] :
    (.constOne : AlgFormula F ι).collapseUnary = .constOne := by
  rw [collapseUnary_eq, collapseUnaryAux]
  exact scaleRoot_one_of_isLeaf isLeaf_constOne

@[simp] theorem collapseUnary_var [One F] [Mul F] (x : ι) :
    (.var x : AlgFormula F ι).collapseUnary = .var x := by
  rw [collapseUnary_eq, collapseUnaryAux]
  exact scaleRoot_one_of_isLeaf (isLeaf_var x)

/-- `collapseUnary` preserves non-commutative evaluation in `FreeAlgebra F ι`. -/
theorem collapseUnary_evalNC [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseUnary.evalNC = f.evalNC := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  rw [collapseUnary_eq, evalNC_scaleRoot _ (fun hl ↦ hr.2.1.nonempty_children hl)]
  exact hr.2.2.2.2.2.1

/-- `collapseUnary` preserves commutative evaluation in `MvPolynomial ι F`. -/
theorem collapseUnary_evalComm [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseUnary.evalComm = f.evalComm := by
  rw [← abelianize_evalNC, ← abelianize_evalNC, collapseUnary_evalNC hwf]

/-- `collapseUnary` preserves `IsWellFormed`. -/
theorem collapseUnary_isWellFormed [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseUnary.IsWellFormed := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  exact hr.2.1.scaleRoot hr.1

/-- `collapseUnary` preserves exact leaf size `size`. -/
@[simp] theorem collapseUnary_size_eq [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseUnary.size = f.size := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  rw [collapseUnary_eq, size_scaleRoot, hr.2.2.2.2.2.2.1]

private lemma depth_eq_zero_of_isLeaf {g : AlgFormula F ι} (hl : g.isLeaf = true) :
    g.depth = 0 := by
  cases g with
  | constOne | var _ => simp
  | sum _ | prod _ => simp at hl

/-- `collapseUnary` never increases `depth`. -/
theorem collapseUnary_depth_le [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseUnary.depth ≤ f.depth := by
  cases f with
  | constOne | var _ => simp
  | sum cs =>
    have hf_pos : 1 ≤ (AlgFormula.sum cs).depth := by simp [depth_sum]
    have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) (.sum cs) hwf
    rw [collapseUnary_eq]
    cases hl : (collapseUnaryAux (.sum cs)).2.isLeaf with
    | true =>
      have hd0 := depth_eq_zero_of_isLeaf hl
      have hle := depth_scaleRoot_le (collapseUnaryAux (.sum cs)).1 (collapseUnaryAux (.sum cs)).2
      omega
    | false =>
      rw [depth_scaleRoot_of_not_isLeaf _ hl]
      exact hr.2.2.2.2.2.2.2.1
  | prod cs =>
    have hf_pos : 1 ≤ (AlgFormula.prod cs).depth := by simp [depth_prod]
    have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) (.prod cs) hwf
    rw [collapseUnary_eq]
    cases hl : (collapseUnaryAux (.prod cs)).2.isLeaf with
    | true =>
      have hd0 := depth_eq_zero_of_isLeaf hl
      have hle := depth_scaleRoot_le (collapseUnaryAux (.prod cs)).1 (collapseUnaryAux (.prod cs)).2
      omega
    | false =>
      rw [depth_scaleRoot_of_not_isLeaf _ hl]
      exact hr.2.2.2.2.2.2.2.1

/-- `collapseUnary` never increases `prodDepth`. -/
theorem collapseUnary_prodDepth_le [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseUnary.prodDepth ≤ f.prodDepth := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  rw [collapseUnary_eq, prodDepth_scaleRoot]
  exact hr.2.2.2.2.2.2.2.2.1

/-- `collapseUnary` increases `sumDepth` by at most `1`. -/
theorem collapseUnary_sumDepth_le [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseUnary.sumDepth ≤ f.sumDepth + 1 := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  rw [collapseUnary_eq]
  exact (sumDepth_scaleRoot_le _ _).trans (Nat.add_le_add_right hr.2.2.2.2.2.2.2.2.2.1 1)

/-- `collapseUnary` preserves `syntacticDegree`. -/
@[simp] theorem collapseUnary_syntacticDegree_eq [Field F] {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) : f.collapseUnary.syntacticDegree = f.syntacticDegree := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  rw [collapseUnary_eq, syntacticDegree_scaleRoot, hr.2.2.2.2.2.2.2.2.2.2.1]

/-- When `2 ≤ f.size`, `f.collapseUnary` has minimum fan-in `2` at every internal gate. -/
theorem collapseUnary_hasMinFanIn_of_two_le_size [Field F] {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsz : 2 ≤ f.size) : f.collapseUnary.HasMinFanIn 2 := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  have hnot_leaf : (collapseUnaryAux f).2.isLeaf = false := by
    cases h : (collapseUnaryAux f).2 with
    | constOne | var _ =>
      have hsz_eq := hr.2.2.2.2.2.2.1
      rw [h] at hsz_eq; simp at hsz_eq; omega
    | sum _ | prod _ => rfl
  rw [collapseUnary_eq]
  exact hr.2.2.2.2.1.scaleRoot_of_not_isLeaf _ hnot_leaf

/-- `f.collapseUnary` always has minimum product fan-in `2`, even when `f.size = 1`. -/
theorem collapseUnary_hasMinProdFanIn_two [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed) :
    f.collapseUnary.HasMinProdFanIn 2 := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  rw [collapseUnary_eq]
  exact hr.2.2.2.2.1.hasMinProdFanIn.scaleRoot _

/-- `collapseUnary` preserves `HasFanInLe k` whenever `1 ≤ k`. -/
theorem collapseUnary_hasFanInLe [Field F] {k : ℕ} (hk1 : 1 ≤ k) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hfan : f.HasFanInLe k) : f.collapseUnary.HasFanInLe k := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  exact (hr.2.2.2.2.2.2.2.2.2.2.2.1 k hfan).scaleRoot hk1 _

/-- `collapseUnary` preserves `HasMinProdFanIn k`. -/
theorem collapseUnary_hasMinProdFanIn [Field F] {k : ℕ} {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hfan : f.HasMinProdFanIn k) : f.collapseUnary.HasMinProdFanIn k := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  exact (hr.2.2.2.2.2.2.2.2.2.2.2.2.1 k hfan).scaleRoot _

/-- `collapseUnary` preserves `HasExactProdFanIn k`. -/
theorem collapseUnary_hasExactProdFanIn [Field F] {k : ℕ} {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hfan : f.HasExactProdFanIn k) :
    f.collapseUnary.HasExactProdFanIn k := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  exact (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hfan).scaleRoot _

/-- `collapseUnary` preserves `NoZeroGateNC`. -/
theorem collapseUnary_noZeroGateNC [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) : f.collapseUnary.NoZeroGateNC := by
  rw [noZeroGateNC_iff] at hnz ⊢
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  exact eval_scaleRoot_nonzero (AlgHom.id F _) hr.1 (fun hl ↦ hr.2.1.nonempty_children hl)
    (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnz)

/-- `collapseUnary` preserves `NoZeroGateComm`. -/
theorem collapseUnary_noZeroGateComm [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) : f.collapseUnary.NoZeroGateComm := by
  rw [noZeroGateComm_iff] at hnz ⊢
  let φ := FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F)
  have hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0 := fun g hg ↦ by
    rw [abelianize_evalNC]; exact hnz g hg
  have hr := collapseUnaryAux_spec φ f hwf
  intro g hg
  have hout := eval_scaleRoot_nonzero φ hr.1 (fun hl ↦ hr.2.1.nonempty_children hl)
    (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsub) g hg
  rwa [abelianize_evalNC] at hout

/-- `collapseUnary` preserves syntactic homogeneity. -/
theorem collapseUnary_isSyntacticallyHomogeneous [Field F] {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hhom : f.IsSyntacticallyHomogeneous) :
    f.collapseUnary.IsSyntacticallyHomogeneous := by
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  exact (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hhom).scaleRoot _

/-- Every parse tree word of `f.collapseUnary` arises from a parse tree of `f`. -/
theorem collapseUnary_parseTree_word [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (t : ParseTree F ι f.collapseUnary) :
    ∃ t' : ParseTree F ι f, t'.word = t.word := by
  obtain ⟨t1, ht1⟩ := parseTree_word_scaleRoot _ _ t
  have hr := collapseUnaryAux_spec (AlgHom.id F (FreeAlgebra F ι)) f hwf
  obtain ⟨t2, ht2⟩ := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1
  exact ⟨t2, ht2.trans ht1⟩

/-- `collapseUnary` preserves `IsMonotoneNC`. -/
theorem collapseUnary_isMonotoneNC [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hm : f.IsMonotoneNC) : f.collapseUnary.IsMonotoneNC :=
  isMonotoneNC_of_evalNC_eq_of_words_subset hm (collapseUnary_evalNC hwf)
    (collapseUnary_parseTree_word hwf)

/-- `collapseUnary` preserves `IsMonotoneComm`. -/
theorem collapseUnary_isMonotoneComm [Field F] {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hm : f.IsMonotoneComm) : f.collapseUnary.IsMonotoneComm :=
  isMonotoneComm_of_evalNC_eq_of_words_subset hm (collapseUnary_evalNC hwf)
    (collapseUnary_parseTree_word hwf)

end UnaryCollapse

end AlgFormula

end PaperLib
