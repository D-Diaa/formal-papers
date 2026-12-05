module

public import PaperLib.Computability.Circuit.AlgebraicFormula.Normalize

/-!
# Balanced Zero-Gate-Safe Binarization of Algebraic Formulas

This module develops balanced fan-in-`2` binarization for algebraic formulas over a field `F`,
preserving evaluation (in `FreeAlgebra F ι` or `MvPolynomial ι F`), well-formedness, zero-gate
absence (`NoZeroGateNC` / `NoZeroGateComm`), syntactic homogeneity, and monotonicity (`IsMonotoneNC`
/ `IsMonotoneComm`) with at most a factor-of-`2` increase in leaf size (and `≤ f.size` when
`2 ≤ f.size` or `f.HasMinFanIn 2`).

## Main definitions

- `PaperLib.AlgFormula.binarizeWith`: generic binarization relative to an `F`-algebra homomorphism
  `φ : FreeAlgebra F ι →ₐ[F] A` into an `F`-algebra domain `A`, dropping cancelling sub-sums so
  every internal gate evaluates non-trivially under `φ`.
- `PaperLib.AlgFormula.binarizeNC`: non-commutative binarization in `FreeAlgebra F ι`.
- `PaperLib.AlgFormula.binarizeComm`: commutative binarization in `MvPolynomial ι F`.

## Main results

- `PaperLib.AlgFormula.binarizeWith_eval`, `PaperLib.AlgFormula.binarizeWith_hasExactFanIn`,
  `PaperLib.AlgFormula.binarizeWith_size_le`, `PaperLib.AlgFormula.binarizeWith_eval_nonzero`:
  generic domain-safe binarization guarantees.
- `PaperLib.AlgFormula.binarizeNC_evalNC`, `PaperLib.AlgFormula.binarizeNC_hasExactFanIn`,
  `PaperLib.AlgFormula.binarizeNC_size_le_of_two_le`,
  `PaperLib.AlgFormula.binarizeNC_noZeroGateNC`, `PaperLib.AlgFormula.binarizeNC_isMonotoneNC`:
  non-commutative binarization invariants.
- `PaperLib.AlgFormula.binarizeComm_evalComm`, `PaperLib.AlgFormula.binarizeComm_hasExactFanIn`,
  `PaperLib.AlgFormula.binarizeComm_size_le_of_two_le`,
  `PaperLib.AlgFormula.binarizeComm_noZeroGateComm`,
  `PaperLib.AlgFormula.binarizeComm_isMonotoneComm`: commutative binarization invariants.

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

section ConstOneHelper

variable {F ι : Type*}

private def isConstOneNode : AlgFormula F ι → Bool
  | .constOne => true
  | _ => false

private lemma isConstOneNode_constOne : isConstOneNode (.constOne : AlgFormula F ι) = true := rfl

private lemma isConstOneNode_var (x : ι) : isConstOneNode (.var x : AlgFormula F ι) = false := rfl

private lemma isConstOneNode_sum (cs : List (F × AlgFormula F ι)) :
    isConstOneNode (.sum cs : AlgFormula F ι) = false := rfl

private lemma isConstOneNode_prod (cs : List (F × AlgFormula F ι)) :
    isConstOneNode (.prod cs : AlgFormula F ι) = false := rfl

private lemma filter_size_le_sum (l : List (F × AlgFormula F ι)) (p : F × AlgFormula F ι → Bool) :
    ((l.filter p).map fun cg ↦ cg.2.size).sum ≤ (l.map fun cg ↦ cg.2.size).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

private lemma filter_syntacticDegree_le_sum (l : List (F × AlgFormula F ι))
    (p : F × AlgFormula F ι → Bool) :
    ((l.filter p).map fun cg ↦ cg.2.syntacticDegree).sum ≤
      (l.map fun cg ↦ cg.2.syntacticDegree).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

private lemma length_le_sum_size (l : List (F × AlgFormula F ι))
    (h : ∀ cg ∈ l, 1 ≤ cg.2.size) :
    l.length ≤ (l.map fun cg ↦ cg.2.size).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h hd List.mem_cons_self
    have h2 := ih fun cg hcg ↦ h cg (List.mem_cons_of_mem hd hcg)
    omega

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : ℕ} (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by
  subst h; rfl

private lemma filter_size_partition (l : List (F × AlgFormula F ι))
    (p : F × AlgFormula F ι → Bool) :
    ((l.filter p).map fun cg ↦ cg.2.size).sum +
      ((l.filter fun cg ↦ !p cg).map fun cg ↦ cg.2.size).sum =
      (l.map fun cg ↦ cg.2.size).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p hd <;> simp [List.map_cons, List.sum_cons] <;> omega

private lemma filter_nonConst_prod_parseTrees :
    ∀ (l : List (F × AlgFormula F ι))
      (ts_f : ∀ i : Fin (l.filter (fun cg ↦ !isConstOneNode cg.2)).length,
        ParseTree F ι (l.filter (fun cg ↦ !isConstOneNode cg.2))[i].2),
      (∀ cg ∈ l, cg.2 = .constOne → ∃ t0 : ParseTree F ι cg.2, t0.word = 1) →
      ∃ ts_l : ∀ i : Fin l.length, ParseTree F ι l[i].2,
        (List.ofFn fun i ↦ (ts_l i).word).prod = (List.ofFn fun i ↦ (ts_f i).word).prod
  | [], _, _ => ⟨fun i ↦ i.elim0, by simp⟩
  | hd :: tl, ts_f, hco_l => by
    cases hhd : !isConstOneNode hd.2 with
    | false =>
      have hco_hd : hd.2 = .constOne := by
        cases hc : hd.2 <;> simp_all [isConstOneNode]
      obtain ⟨t_hd, ht_hd⟩ := hco_l hd List.mem_cons_self hco_hd
      have hfilt_eq : (hd :: tl).filter (fun cg ↦ !isConstOneNode cg.2) =
          tl.filter (fun cg ↦ !isConstOneNode cg.2) := by simp [hhd]
      have hlen_eq : (tl.filter (fun cg ↦ !isConstOneNode cg.2)).length =
          ((hd :: tl).filter (fun cg ↦ !isConstOneNode cg.2)).length :=
        congrArg List.length hfilt_eq.symm
      let ts_tl : ∀ i : Fin (tl.filter (fun cg ↦ !isConstOneNode cg.2)).length,
          ParseTree F ι (tl.filter (fun cg ↦ !isConstOneNode cg.2))[i].2 := fun i ↦
        (ts_f (i.cast hlen_eq)).cast (congrArg Prod.snd
          (list_getElem_of_eq hfilt_eq (i.cast hlen_eq).isLt i.isLt))
      obtain ⟨ts_l, hts_l⟩ := filter_nonConst_prod_parseTrees tl ts_tl
        (fun cg hcg ↦ hco_l cg (List.mem_cons_of_mem hd hcg))
      let ts_all : ∀ i : Fin (hd :: tl).length, ParseTree F ι (hd :: tl)[i].2 := fun i ↦
        match i with
        | ⟨0, _⟩ => t_hd
        | ⟨k + 1, hk⟩ => ts_l ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      refine ⟨ts_all, ?_⟩
      have hsplit : (List.ofFn fun i : Fin (hd :: tl).length ↦ (ts_all i).word) =
          t_hd.word :: List.ofFn fun i : Fin tl.length ↦ (ts_l i).word := by
        refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
        rw [List.getElem_ofFn]
        cases k with
        | zero => rfl
        | succ m => simp [ts_all]
      have htail : (List.ofFn fun i : Fin (tl.filter (fun cg ↦ !isConstOneNode cg.2)).length ↦
            (ts_tl i).word) =
          List.ofFn fun i ↦ (ts_f i).word := by
        refine List.ext_getElem (by simp only [List.length_ofFn]; exact hlen_eq) fun k hk1 hk2 ↦ ?_
        simp only [List.getElem_ofFn, ts_tl, ParseTree.word_cast, Fin.cast_mk]
      rw [hsplit, List.prod_cons, ht_hd, one_mul, hts_l, htail]
    | true =>
      have hfilt_eq : (hd :: tl).filter (fun cg ↦ !isConstOneNode cg.2) =
          hd :: tl.filter (fun cg ↦ !isConstOneNode cg.2) := by simp [hhd]
      have hlen_eq : ((hd :: tl).filter (fun cg ↦ !isConstOneNode cg.2)).length =
          1 + (tl.filter (fun cg ↦ !isConstOneNode cg.2)).length := by simp [hfilt_eq]; omega
      let t_hd : ParseTree F ι hd.2 :=
        (ts_f ⟨0, by omega⟩).cast (congrArg Prod.snd
          (list_getElem_of_eq hfilt_eq (by omega) (Nat.zero_lt_succ _)))
      let ts_tl : ∀ i : Fin (tl.filter (fun cg ↦ !isConstOneNode cg.2)).length,
          ParseTree F ι (tl.filter (fun cg ↦ !isConstOneNode cg.2))[i].2 := fun i ↦
        (ts_f ⟨i.1 + 1, by omega⟩).cast (congrArg Prod.snd
          (list_getElem_of_eq hfilt_eq (by omega) (Nat.succ_lt_succ i.isLt)))
      obtain ⟨ts_l, hts_l⟩ := filter_nonConst_prod_parseTrees tl ts_tl
        (fun cg hcg ↦ hco_l cg (List.mem_cons_of_mem hd hcg))
      let ts_all : ∀ i : Fin (hd :: tl).length, ParseTree F ι (hd :: tl)[i].2 := fun i ↦
        match i with
        | ⟨0, _⟩ => t_hd
        | ⟨k + 1, hk⟩ => ts_l ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      refine ⟨ts_all, ?_⟩
      have hlhs : (List.ofFn fun i : Fin (hd :: tl).length ↦ (ts_all i).word) =
          t_hd.word :: List.ofFn fun i : Fin tl.length ↦ (ts_l i).word := by
        refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
        rw [List.getElem_ofFn]
        cases k with
        | zero => rfl
        | succ m => simp [ts_all]
      have hrhs : (List.ofFn fun i :
            Fin ((hd :: tl).filter (fun cg ↦ !isConstOneNode cg.2)).length ↦ (ts_f i).word) =
          t_hd.word :: List.ofFn fun i : Fin (tl.filter (fun cg ↦ !isConstOneNode cg.2)).length ↦
            (ts_tl i).word := by
        refine List.ext_getElem (by simp only [List.length_ofFn, List.length_cons]; omega)
          fun k hk1 hk2 ↦ ?_
        rw [List.getElem_ofFn]
        cases k with
        | zero => simp only [List.getElem_cons_zero, t_hd, ParseTree.word_cast]
        | succ m =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, ts_tl, ParseTree.word_cast]
      rw [hlhs, hrhs, List.prod_cons, List.prod_cons, hts_l]

end ConstOneHelper

section Binarization

variable {F ι A : Type*} [Field F] [Ring A] [Algebra F A]

private noncomputable def binarizeNonConstSumList (φ : FreeAlgebra F ι →ₐ[F] A) :
    List (F × AlgFormula F ι) → F × AlgFormula F ι
  | [] => (1, .constOne)
  | [(w, g)] => (w, g)
  | a :: b :: tl =>
    let cs := a :: b :: tl
    let m := cs.length / 2
    let L := cs.take m
    let R := cs.drop m
    have hm1 : 0 < m := Nat.div_pos (by simp [cs]) (by decide)
    have hL_lt : L.length < cs.length := by
      dsimp only [L, m]; rw [List.length_take]
      exact lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.div_lt_self (by simp [cs]) (by decide))
    have hR_lt : R.length < cs.length := by
      dsimp only [R]; rw [List.length_drop]; exact Nat.sub_lt (by simp [cs]) hm1
    have _ := hL_lt
    have _ := hR_lt
    let _ := Classical.propDecidable
    if φ (AlgFormula.sum L).evalNC = 0 then binarizeNonConstSumList φ R
    else if φ (AlgFormula.sum R).evalNC = 0 then binarizeNonConstSumList φ L
    else
      let rL := binarizeNonConstSumList φ L
      let rR := binarizeNonConstSumList φ R
      (1, .sum [(rL.1, rL.2), (rR.1, rR.2)])
termination_by cs => cs.length

private noncomputable def binarizeProdList : List (F × AlgFormula F ι) → F × AlgFormula F ι
  | [] => (1, .constOne)
  | [(w, g)] => (w, g)
  | a :: b :: tl =>
    let cs := a :: b :: tl
    let m := cs.length / 2
    let L := cs.take m
    let R := cs.drop m
    have hm1 : 0 < m := Nat.div_pos (by simp [cs]) (by decide)
    have hL_lt : L.length < cs.length := by
      dsimp only [L, m]; rw [List.length_take]
      exact lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.div_lt_self (by simp [cs]) (by decide))
    have hR_lt : R.length < cs.length := by
      dsimp only [R]; rw [List.length_drop]; exact Nat.sub_lt (by simp [cs]) hm1
    have _ := hL_lt
    have _ := hR_lt
    let rL := binarizeProdList L
    let rR := binarizeProdList R
    (rL.1 * rR.1, .prod [(1, rL.2), (1, rR.2)])
termination_by cs => cs.length

private noncomputable def binarizeAux (φ : FreeAlgebra F ι →ₐ[F] A) :
    AlgFormula F ι → F × AlgFormula F ι
  | .constOne => (1, .constOne)
  | .var x => (1, .var x)
  | .sum cs =>
    let mapped := cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      let r := binarizeAux φ cg.1.2
      (cg.1.1 * r.1, r.2)
    let constWt := (mapped.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).sum
    let nonConst := mapped.filter (fun cg ↦ !isConstOneNode cg.2)
    let _ := Classical.propDecidable
    if nonConst = [] then (constWt, .constOne)
    else if φ (AlgFormula.sum nonConst).evalNC = 0 then (constWt, .constOne)
    else
      let rNC := binarizeNonConstSumList φ nonConst
      if constWt = 0 then rNC
      else (1, .sum [(constWt, .constOne), (rNC.1, rNC.2)])
  | .prod cs =>
    let mapped := cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      let r := binarizeAux φ cg.1.2
      (cg.1.1 * r.1, r.2)
    let constProd := (mapped.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).prod
    let nonConst := mapped.filter (fun cg ↦ !isConstOneNode cg.2)
    if nonConst = [] then (constProd, .constOne)
    else
      let rP := binarizeProdList nonConst
      (constProd * rP.1, rP.2)
termination_by f => sizeOf f

private lemma eval_sum_split (L R cs : List (F × AlgFormula F ι)) (hsplit : L ++ R = cs) :
    (AlgFormula.sum L).evalNC + (AlgFormula.sum R).evalNC = (AlgFormula.sum cs).evalNC := by
  simp only [evalNC_sum, ← List.sum_append, ← List.map_append, hsplit]

private lemma foldr_max_le_iff' {α : Type*} (l : List α) (g : α → ℕ) (n : ℕ) :
    (l.map g).foldr max 0 ≤ n ↔ ∀ a ∈ l, g a ≤ n := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma le_foldr_max_of_mem' {α : Type*} {l : List α} {g : α → ℕ} {a : α} (ha : a ∈ l) :
    g a ≤ (l.map g).foldr max 0 := (foldr_max_le_iff' l g _).mp le_rfl a ha

private lemma foldr_max_mono' {α : Type*} (l : List α) (g h : α → ℕ) (hgh : ∀ a ∈ l, g a ≤ h a) :
    (l.map g).foldr max 0 ≤ (l.map h).foldr max 0 :=
  (foldr_max_le_iff' l g _).mpr fun a ha ↦ (hgh a ha).trans (le_foldr_max_of_mem' ha)

private lemma filter_sum_evalNC (l : List (F × AlgFormula F ι)) :
    (l.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).sum • (1 : FreeAlgebra F ι) +
      (AlgFormula.sum (l.filter (fun cg ↦ !isConstOneNode cg.2))).evalNC =
      (AlgFormula.sum l).evalNC := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨w, g⟩
    simp only [evalNC_sum, List.map_cons, List.sum_cons, List.filter_cons]
    cases g with
    | constOne =>
      simp only [isConstOneNode_constOne, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, add_smul, evalNC_constOne]
      rw [add_assoc, ← evalNC_sum, ih, evalNC_sum]
    | var _ | sum _ | prod _ =>
      simp only [isConstOneNode_var, isConstOneNode_sum, isConstOneNode_prod, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, evalNC_sum, List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih, add_left_comm]

private lemma filter_prod_evalNC (l : List (F × AlgFormula F ι)) :
    (l.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).prod •
      (AlgFormula.prod (l.filter (fun cg ↦ !isConstOneNode cg.2))).evalNC =
      (AlgFormula.prod l).evalNC := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨w, g⟩
    simp only [evalNC_prod, List.map_cons, List.prod_cons, List.filter_cons]
    cases g with
    | constOne =>
      simp only [isConstOneNode_constOne, ↓reduceIte, List.map_cons, List.prod_cons,
        Bool.not_true, Bool.false_eq_true, evalNC_constOne, mul_smul]
      rw [← evalNC_prod, ih, evalNC_prod, smul_mul_assoc, one_mul]
    | var _ | sum _ | prod _ =>
      simp only [isConstOneNode_var, isConstOneNode_sum, isConstOneNode_prod, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, evalNC_prod, List.map_cons, List.prod_cons] at ih ⊢
      rw [← mul_smul_comm, ih]

private lemma filter_const_prod_ne_zero (l : List (F × AlgFormula F ι))
    (hw : ∀ cg ∈ l, cg.1 ≠ 0) :
    (l.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).prod ≠ 0 := by
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨cg, hcg, hfst⟩ := List.mem_map.mp h0
  exact hw cg (List.mem_filter.mp hcg).1 hfst

private lemma mem_pair_elim {α : Type*} {P : α → Prop} {a b x : α}
    (hx : x ∈ [a, b]) (ha : P a) (hb : P b) : P x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

private lemma binarizeNonConstSumList_spec (φ : FreeAlgebra F ι →ₐ[F] A) :
    ∀ (n : ℕ) (cs : List (F × AlgFormula F ι)), cs.length ≤ n → cs ≠ [] →
      φ (AlgFormula.sum cs).evalNC ≠ 0 →
      (∀ cg ∈ cs, cg.1 ≠ 0 ∧ cg.2.IsNonConstSubformula ∧ cg.2 ≠ .constOne ∧
        cg.2.HasExactFanIn 2 ∧ (∀ g, Subformula g cg.2 → φ g.evalNC ≠ 0)) →
      let r := binarizeNonConstSumList φ cs
      r.1 ≠ 0 ∧
      r.2.IsNonConstSubformula ∧
      r.2 ≠ .constOne ∧
      r.2.HasExactFanIn 2 ∧
      φ (r.1 • r.2.evalNC) = φ (AlgFormula.sum cs).evalNC ∧
      r.2.size ≤ (cs.map fun cg ↦ cg.2.size).sum ∧
      r.2.syntacticDegree ≤ (AlgFormula.sum cs).syntacticDegree ∧
      (∀ g, Subformula g r.2 → φ g.evalNC ≠ 0) ∧
      (∀ t : ParseTree F ι r.2, ∃ cg ∈ cs, ∃ t' : ParseTree F ι cg.2, t'.word = t.word) ∧
      (∀ d : ℕ, (∀ cg ∈ cs, cg.2.IsSyntacticallyHomogeneous ∧ cg.2.syntacticDegree = d) →
        r.2.IsSyntacticallyHomogeneous ∧ r.2.syntacticDegree = d) := by
  intro n
  induction n with
  | zero =>
    intro cs hlen hne
    exfalso; exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
  | succ n ih =>
    intro cs hlen hne heval hmem
    rcases cs with _ | ⟨⟨w, g⟩, _ | ⟨b, tl⟩⟩
    · exact False.elim (hne rfl)
    · have hg := hmem (w, g) List.mem_cons_self
      rw [binarizeNonConstSumList]
      refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, ?_, by simp, by simp, hg.2.2.2.2,
        fun t ↦ ⟨(w, g), List.mem_cons_self, t, rfl⟩,
        fun d hd ↦ hd (w, g) List.mem_cons_self⟩
      simp
    · let m := ((w, g) :: b :: tl).length / 2
      obtain ⟨L, hL_eq⟩ : ∃ L, L = ((w, g) :: b :: tl).take m := ⟨_, rfl⟩
      obtain ⟨R, hR_eq⟩ : ∃ R, R = ((w, g) :: b :: tl).drop m := ⟨_, rfl⟩
      have hL_sub : ∀ cg ∈ L, cg ∈ (w, g) :: b :: tl :=
        fun cg hcg ↦ List.mem_of_mem_take (hL_eq ▸ hcg)
      have hR_sub : ∀ cg ∈ R, cg ∈ (w, g) :: b :: tl :=
        fun cg hcg ↦ List.mem_of_mem_drop (hR_eq ▸ hcg)
      have hLR_app : L ++ R = (w, g) :: b :: tl := by
        rw [hL_eq, hR_eq, List.take_append_drop]
      have hm1 : 0 < m := Nat.div_pos (by simp) (by decide)
      have hL_ne : L ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [hL_eq, List.length_take, List.length_nil] at this
        have := Nat.div_le_self ((w, g) :: b :: tl).length 2; omega
      have hR_ne : R ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [hR_eq, List.length_drop, List.length_nil] at this
        have hlt : m < ((w, g) :: b :: tl).length := Nat.div_lt_self (by simp) (by decide)
        omega
      have hL_len : L.length ≤ n := by
        have hlt : L.length < ((w, g) :: b :: tl).length := by
          rw [hL_eq, List.length_take]
          exact lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.div_lt_self (by simp) (by decide))
        omega
      have hR_len : R.length ≤ n := by
        have hlt : R.length < ((w, g) :: b :: tl).length := by
          rw [hR_eq, List.length_drop]; exact Nat.sub_lt (by simp) hm1
        omega
      have hL_mem : ∀ cg ∈ L, cg.1 ≠ 0 ∧ cg.2.IsNonConstSubformula ∧ cg.2 ≠ .constOne ∧
          cg.2.HasExactFanIn 2 ∧ (∀ g, Subformula g cg.2 → φ g.evalNC ≠ 0) :=
        fun cg hcg ↦ hmem cg (hL_sub cg hcg)
      have hR_mem : ∀ cg ∈ R, cg.1 ≠ 0 ∧ cg.2.IsNonConstSubformula ∧ cg.2 ≠ .constOne ∧
          cg.2.HasExactFanIn 2 ∧ (∀ g, Subformula g cg.2 → φ g.evalNC ≠ 0) :=
        fun cg hcg ↦ hmem cg (hR_sub cg hcg)
      have hsum_split := eval_sum_split L R ((w, g) :: b :: tl) hLR_app
      have hsz_split : (L.map fun cg ↦ cg.2.size).sum + (R.map fun cg ↦ cg.2.size).sum =
          (((w, g) :: b :: tl).map fun cg ↦ cg.2.size).sum := by
        rw [← List.sum_append, ← List.map_append, hLR_app]
      have hdeg_split : max (AlgFormula.sum L).syntacticDegree (AlgFormula.sum R).syntacticDegree =
          (AlgFormula.sum ((w, g) :: b :: tl)).syntacticDegree := by
        apply le_antisymm
        · simp only [max_le_iff, syntacticDegree_sum, foldr_max_le_iff']
          exact ⟨fun cg hcg ↦ le_foldr_max_of_mem'
              (g := fun cg : F × AlgFormula F ι ↦ cg.2.syntacticDegree) (hL_sub cg hcg),
            fun cg hcg ↦ le_foldr_max_of_mem'
              (g := fun cg : F × AlgFormula F ι ↦ cg.2.syntacticDegree) (hR_sub cg hcg)⟩
        · simp only [syntacticDegree_sum, foldr_max_le_iff']
          intro cg hcg; rw [← hLR_app] at hcg
          rcases List.mem_append.mp hcg with hcgL | hcgR
          · exact (le_foldr_max_of_mem'
              (g := fun cg : F × AlgFormula F ι ↦ cg.2.syntacticDegree) hcgL).trans
              (le_max_left _ _)
          · exact (le_foldr_max_of_mem'
              (g := fun cg : F × AlgFormula F ι ↦ cg.2.syntacticDegree) hcgR).trans
              (le_max_right _ _)
      by_cases hL0 : φ (AlgFormula.sum L).evalNC = 0
      · have hres : binarizeNonConstSumList φ ((w, g) :: b :: tl) =
            binarizeNonConstSumList φ R := by
          classical
          rw [binarizeNonConstSumList]; dsimp only [m] at hL_eq hR_eq ⊢
          rw [← hL_eq, ← hR_eq]; split_ifs; rfl
        rw [hres]; dsimp only
        have hevalR : φ (AlgFormula.sum R).evalNC ≠ 0 := by
          have := congrArg φ hsum_split; rw [map_add, hL0, zero_add] at this; rwa [this]
        have hr := ih R hR_len hR_ne hevalR hR_mem
        refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_,
          hr.2.2.2.2.2.1.trans (hsz_split ▸ Nat.le_add_left _ _),
          hr.2.2.2.2.2.2.1.trans (hdeg_split ▸ le_max_right _ _), hr.2.2.2.2.2.2.2.1,
          fun t ↦ let ⟨cg, hcg, t', ht'⟩ := hr.2.2.2.2.2.2.2.2.1 t; ⟨cg, hR_sub cg hcg, t', ht'⟩,
          fun d hd ↦ hr.2.2.2.2.2.2.2.2.2 d fun cg hcg ↦ hd cg (hR_sub cg hcg)⟩
        rw [hr.2.2.2.2.1]; have := congrArg φ hsum_split; rw [map_add, hL0, zero_add] at this
        exact this
      · by_cases hR0 : φ (AlgFormula.sum R).evalNC = 0
        · have hres : binarizeNonConstSumList φ ((w, g) :: b :: tl) =
              binarizeNonConstSumList φ L := by
            classical
            rw [binarizeNonConstSumList]; dsimp only [m] at hL_eq hR_eq ⊢
            rw [← hL_eq, ← hR_eq]; split_ifs; rfl
          rw [hres]; dsimp only
          have hr := ih L hL_len hL_ne hL0 hL_mem
          refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_,
            hr.2.2.2.2.2.1.trans (hsz_split ▸ Nat.le_add_right _ _),
            hr.2.2.2.2.2.2.1.trans (hdeg_split ▸ le_max_left _ _), hr.2.2.2.2.2.2.2.1,
            fun t ↦ let ⟨cg, hcg, t', ht'⟩ := hr.2.2.2.2.2.2.2.2.1 t; ⟨cg, hL_sub cg hcg, t', ht'⟩,
            fun d hd ↦ hr.2.2.2.2.2.2.2.2.2 d fun cg hcg ↦ hd cg (hL_sub cg hcg)⟩
          rw [hr.2.2.2.2.1]; have := congrArg φ hsum_split; rw [map_add, hR0, add_zero] at this
          exact this
        · have hres : binarizeNonConstSumList φ ((w, g) :: b :: tl) =
              ((1 : F), .sum [((binarizeNonConstSumList φ L).1, (binarizeNonConstSumList φ L).2),
                ((binarizeNonConstSumList φ R).1, (binarizeNonConstSumList φ R).2)]) := by
            classical
            rw [binarizeNonConstSumList]; dsimp only [m] at hL_eq hR_eq ⊢
            rw [← hL_eq, ← hR_eq]; split_ifs; rfl
          rw [hres]; dsimp only
          have ihL := ih L hL_len hL_ne hL0 hL_mem
          have ihR := ih R hR_len hR_ne hR0 hR_mem
          have hev : φ (AlgFormula.sum [((binarizeNonConstSumList φ L).1,
                (binarizeNonConstSumList φ L).2),
              ((binarizeNonConstSumList φ R).1, (binarizeNonConstSumList φ R).2)]).evalNC =
              φ (AlgFormula.sum ((w, g) :: b :: tl)).evalNC := by
            rw [evalNC_sum, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_cons, List.sum_nil, add_zero, map_add, ihL.2.2.2.2.1, ihR.2.2.2.2.1,
              ← map_add, hsum_split]
          refine ⟨one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [isNonConstSubformula_sum_iff]
            refine ⟨List.cons_ne_nil _ _, ⟨_, List.mem_cons_self, ihL.2.2.1⟩, fun cg hcg ↦ ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
            rcases hcg with rfl | rfl
            · exact ⟨ihL.1, ihL.2.1⟩
            · exact ⟨ihR.1, ihR.2.1⟩
          · intro h; cases h
          · rw [hasExactFanIn_sum_iff]
            refine ⟨by simp, fun cg hcg ↦ ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
            rcases hcg with rfl | rfl <;> [exact ihL.2.2.2.1; exact ihR.2.2.2.1]
          · simp only [one_smul]; exact hev
          · rw [size_sum, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, add_zero]
            exact (Nat.add_le_add ihL.2.2.2.2.2.1 ihR.2.2.2.2.2.1).trans_eq hsz_split
          · rw [syntacticDegree_sum, List.map_cons, List.map_cons, List.map_nil, List.foldr_cons,
              List.foldr_cons, List.foldr_nil, Nat.max_zero, ← hdeg_split]
            exact max_le_max ihL.2.2.2.2.2.2.1 ihR.2.2.2.2.2.2.1
          · intro g' hg'
            cases hg' with
            | refl => rw [hev]; exact heval
            | child_sum hmem_g hsub_g =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_g
              rcases hmem_g with rfl | rfl
              · exact ihL.2.2.2.2.2.2.2.1 g' hsub_g
              · exact ihR.2.2.2.2.2.2.2.1 g' hsub_g
          · intro t
            cases t with
            | sum i t' =>
              fin_cases i
              · obtain ⟨cg, hcg, t0, ht0⟩ := ihL.2.2.2.2.2.2.2.2.1 t'
                exact ⟨cg, hL_sub cg hcg, t0, by rw [ParseTree.word_sum]; exact ht0⟩
              · obtain ⟨cg, hcg, t0, ht0⟩ := ihR.2.2.2.2.2.2.2.2.1 t'
                exact ⟨cg, hR_sub cg hcg, t0, by rw [ParseTree.word_sum]; exact ht0⟩
          · intro d hd
            have hL := ihL.2.2.2.2.2.2.2.2.2 d fun cg hcg ↦ hd cg (hL_sub cg hcg)
            have hR := ihR.2.2.2.2.2.2.2.2.2 d fun cg hcg ↦ hd cg (hR_sub cg hcg)
            have hdeg : (AlgFormula.sum [((binarizeNonConstSumList φ L).1,
                  (binarizeNonConstSumList φ L).2),
                ((binarizeNonConstSumList φ R).1,
                  (binarizeNonConstSumList φ R).2)]).syntacticDegree = d := by simp [hL.2, hR.2]
            refine ⟨(isSyntacticallyHomogeneous_sum_iff _).mpr ⟨fun cg hcg ↦ ?_, fun cg hcg ↦ ?_⟩,
              hdeg⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
              rcases hcg with rfl | rfl <;> simp [hL.2, hR.2, hdeg]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
              rcases hcg with rfl | rfl <;> [exact hL.1; exact hR.1]

private lemma binarizeProdList_spec [NoZeroDivisors A] (φ : FreeAlgebra F ι →ₐ[F] A) :
    ∀ (n : ℕ) (cs : List (F × AlgFormula F ι)), cs.length ≤ n → cs ≠ [] →
      (∀ cg ∈ cs, cg.1 ≠ 0 ∧ cg.2.IsNonConstSubformula ∧ cg.2 ≠ .constOne ∧
        cg.2.HasExactFanIn 2 ∧ (∀ g, Subformula g cg.2 → φ g.evalNC ≠ 0)) →
      let r := binarizeProdList cs
      r.1 ≠ 0 ∧
      r.2.IsNonConstSubformula ∧
      r.2 ≠ .constOne ∧
      r.2.HasExactFanIn 2 ∧
      r.1 • r.2.evalNC = (AlgFormula.prod cs).evalNC ∧
      r.2.size = (cs.map fun cg ↦ cg.2.size).sum ∧
      r.2.syntacticDegree = (AlgFormula.prod cs).syntacticDegree ∧
      (∀ g, Subformula g r.2 → φ g.evalNC ≠ 0) ∧
      (∀ t : ParseTree F ι r.2, ∃ ts : ∀ i : Fin cs.length, ParseTree F ι cs[i].2,
        t.word = (List.ofFn fun i ↦ (ts i).word).prod) ∧
      ((∀ cg ∈ cs, cg.2.IsSyntacticallyHomogeneous) → r.2.IsSyntacticallyHomogeneous) := by
  intro n
  induction n with
  | zero =>
    intro cs hlen hne
    exfalso; exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
  | succ n ih =>
    intro cs hlen hne hmem
    rcases cs with _ | ⟨⟨w, g⟩, _ | ⟨b, tl⟩⟩
    · exact False.elim (hne rfl)
    · have hg := hmem (w, g) List.mem_cons_self
      rw [binarizeProdList]
      refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, by simp, by simp, by simp, hg.2.2.2.2,
        fun t ↦ ⟨fun i ↦ t.cast (by fin_cases i; rfl), by
          rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
            ParseTree.word_cast]⟩,
        fun hhom ↦ hhom (w, g) List.mem_cons_self⟩
    · let m := ((w, g) :: b :: tl).length / 2
      obtain ⟨L, hL_eq⟩ : ∃ L, L = ((w, g) :: b :: tl).take m := ⟨_, rfl⟩
      obtain ⟨R, hR_eq⟩ : ∃ R, R = ((w, g) :: b :: tl).drop m := ⟨_, rfl⟩
      have hL_sub : ∀ cg ∈ L, cg ∈ (w, g) :: b :: tl :=
        fun cg hcg ↦ List.mem_of_mem_take (hL_eq ▸ hcg)
      have hR_sub : ∀ cg ∈ R, cg ∈ (w, g) :: b :: tl :=
        fun cg hcg ↦ List.mem_of_mem_drop (hR_eq ▸ hcg)
      have hLR_app : L ++ R = (w, g) :: b :: tl := by
        rw [hL_eq, hR_eq, List.take_append_drop]
      have hm1 : 0 < m := Nat.div_pos (by simp) (by decide)
      have hL_ne : L ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [hL_eq, List.length_take, List.length_nil] at this
        have := Nat.div_le_self ((w, g) :: b :: tl).length 2; omega
      have hR_ne : R ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [hR_eq, List.length_drop, List.length_nil] at this
        have hlt : m < ((w, g) :: b :: tl).length := Nat.div_lt_self (by simp) (by decide)
        omega
      have hL_len : L.length ≤ n := by
        have hlt : L.length < ((w, g) :: b :: tl).length := by
          rw [hL_eq, List.length_take]
          exact lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.div_lt_self (by simp) (by decide))
        omega
      have hR_len : R.length ≤ n := by
        have hlt : R.length < ((w, g) :: b :: tl).length := by
          rw [hR_eq, List.length_drop]; exact Nat.sub_lt (by simp) hm1
        omega
      have ihL := ih L hL_len hL_ne (fun cg hcg ↦ hmem cg (hL_sub cg hcg))
      have ihR := ih R hR_len hR_ne (fun cg hcg ↦ hmem cg (hR_sub cg hcg))
      have hres : binarizeProdList ((w, g) :: b :: tl) =
          ((binarizeProdList L).1 * (binarizeProdList R).1,
            AlgFormula.prod [(1, (binarizeProdList L).2), (1, (binarizeProdList R).2)]) := by
        rw [binarizeProdList]
        dsimp only [m] at hL_eq hR_eq ⊢
        rw [← hL_eq, ← hR_eq]
      rw [hres]
      dsimp only
      refine ⟨mul_ne_zero ihL.1 ihR.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isNonConstSubformula_prod_iff]
        refine ⟨List.cons_ne_nil _ _, fun cg hcg ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
        rcases hcg with rfl | rfl
        · exact ⟨one_ne_zero, ihL.2.2.1, ihL.2.1⟩
        · exact ⟨one_ne_zero, ihR.2.2.1, ihR.2.1⟩
      · intro h; cases h
      · rw [hasExactFanIn_prod_iff]
        refine ⟨by simp, fun cg hcg ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
        rcases hcg with rfl | rfl <;> [exact ihL.2.2.2.1; exact ihR.2.2.2.1]
      · rw [evalNC_prod, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_cons, List.prod_nil, mul_one, one_smul, one_smul,
          mul_comm (binarizeProdList L).1, mul_smul, ← smul_mul_assoc, ← mul_smul_comm]
        dsimp only
        rw [ihL.2.2.2.2.1, ihR.2.2.2.2.1, evalNC_prod, evalNC_prod, evalNC_prod, ← List.prod_append,
          ← List.map_append, hLR_app]
      · rw [size_prod, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
          List.sum_nil, add_zero, ihL.2.2.2.2.2.1, ihR.2.2.2.2.2.1, ← List.sum_append,
          ← List.map_append, hLR_app]
      · rw [syntacticDegree_prod, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_cons, List.sum_nil, add_zero, ihL.2.2.2.2.2.2.1, ihR.2.2.2.2.2.2.1,
          syntacticDegree_prod, syntacticDegree_prod, syntacticDegree_prod, ← List.sum_append,
          ← List.map_append, hLR_app]
      · intro g' hg'
        cases hg' with
        | refl =>
          simp only [evalNC_prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, one_smul, map_mul]
          exact mul_ne_zero (ihL.2.2.2.2.2.2.2.1 _ (.refl _))
            (ihR.2.2.2.2.2.2.2.1 _ (.refl _))
        | child_prod hmem_g hsub_g =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_g
          rcases hmem_g with rfl | rfl
          · exact ihL.2.2.2.2.2.2.2.1 g' hsub_g
          · exact ihR.2.2.2.2.2.2.2.1 g' hsub_g
      · intro t
        cases t with
        | prod ts =>
          obtain ⟨tsL, htsL⟩ := ihL.2.2.2.2.2.2.2.2.1 (ts 0)
          obtain ⟨tsR, htsR⟩ := ihR.2.2.2.2.2.2.2.2.1 (ts 1)
          have hlen_split : L.length + R.length = ((w, g) :: b :: tl).length := by
            rw [← List.length_append, hLR_app]
          let ts' : ∀ i : Fin ((w, g) :: b :: tl).length,
              ParseTree F ι ((w, g) :: b :: tl)[i].2 := fun i ↦
            if hi : i.1 < L.length then
              have hget : L[i.1]'hi = ((w, g) :: b :: tl)[i.1]'i.isLt :=
                (list_getElem_of_eq hL_eq hi (by rw [← hL_eq]; exact hi)).trans List.getElem_take
              (tsL ⟨i.1, hi⟩).cast (congrArg Prod.snd hget)
            else
              have hiR : i.1 - L.length < R.length := by omega
              have hget : R[i.1 - L.length]'hiR = ((w, g) :: b :: tl)[i.1]'i.isLt := by
                refine (list_getElem_of_eq hR_eq hiR (by rw [← hR_eq]; exact hiR)).trans ?_
                rw [List.getElem_drop]
                congr 1
                have : L.length = min m ((w, g) :: b :: tl).length := by
                  rw [hL_eq, List.length_take]
                have hmin : m ≤ ((w, g) :: b :: tl).length := Nat.div_le_self _ _
                omega
              (tsR ⟨i.1 - L.length, hiR⟩).cast (congrArg Prod.snd hget)
          refine ⟨ts', ?_⟩
          calc
            (ParseTree.prod ts).word
              = (ts 0).word * (ts 1).word := by
                rw [ParseTree.word_prod, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
                  List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
                rfl
            _ = (List.ofFn fun i ↦ (tsL i).word).prod *
                  (List.ofFn fun i ↦ (tsR i).word).prod := congrArg₂ (· * ·) htsL htsR
            _ = ((List.ofFn fun i ↦ (tsL i).word) ++ (List.ofFn fun i ↦ (tsR i).word)).prod :=
                List.prod_append.symm
            _ = (List.ofFn fun i ↦ (ts' i).word).prod := by
                congr 1
                refine List.ext_getElem
                  (by simp only [List.length_ofFn, List.length_append]; exact hlen_split)
                  fun k hk1 hk2 ↦ ?_
                simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
                by_cases hkL : k < L.length <;> simp [hkL, ts', ParseTree.word_cast]
      · intro hhom
        rw [isSyntacticallyHomogeneous_prod_iff]
        intro cg hcg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
        rcases hcg with rfl | rfl
        · exact ihL.2.2.2.2.2.2.2.2.2 fun cg' hcg' ↦ hhom cg' (hL_sub cg' hcg')
        · exact ihR.2.2.2.2.2.2.2.2.2 fun cg' hcg' ↦ hhom cg' (hR_sub cg' hcg')

private lemma attach_map_val_b {α β : Type*} (l : List α) (g : α → β) :
    (l.attach.map fun x ↦ g x.1) = l.map g := by
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

private noncomputable def binarizeMapped (φ : FreeAlgebra F ι →ₐ[F] A)
    (cs : List (F × AlgFormula F ι)) : List (F × AlgFormula F ι) :=
  cs.map fun cg ↦ let r := binarizeAux φ cg.2; (cg.1 * r.1, r.2)

private lemma binarizeMapped_eq (φ : FreeAlgebra F ι →ₐ[F] A) (cs : List (F × AlgFormula F ι)) :
    binarizeMapped φ cs = cs.map fun cg ↦ let r := binarizeAux φ cg.2; (cg.1 * r.1, r.2) := rfl

private lemma binarizeAux_sum (φ : FreeAlgebra F ι →ₐ[F] A) (cs : List (F × AlgFormula F ι)) :
    let mapped := binarizeMapped φ cs
    let constWt := (mapped.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).sum
    let nonConst := mapped.filter (fun cg ↦ !isConstOneNode cg.2)
    binarizeAux φ (.sum cs) =
      let _ := Classical.propDecidable
      if nonConst = [] then (constWt, .constOne)
      else if φ (AlgFormula.sum nonConst).evalNC = 0 then (constWt, .constOne)
      else
        let rNC := binarizeNonConstSumList φ nonConst
        if constWt = 0 then rNC
        else (1, .sum [(constWt, .constOne), (rNC.1, rNC.2)]) := by
  have hm : (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      let r := binarizeAux φ cg.1.2
      (cg.1.1 * r.1, r.2)) = binarizeMapped φ cs :=
    attach_map_val_b cs fun cg ↦ let r := binarizeAux φ cg.2; (cg.1 * r.1, r.2)
  rw [binarizeAux]; dsimp only; rw [hm]

private lemma binarizeAux_prod (φ : FreeAlgebra F ι →ₐ[F] A) (cs : List (F × AlgFormula F ι)) :
    let mapped := binarizeMapped φ cs
    let constProd := (mapped.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).prod
    let nonConst := mapped.filter (fun cg ↦ !isConstOneNode cg.2)
    binarizeAux φ (.prod cs) =
      if nonConst = [] then (constProd, .constOne)
      else
        let rP := binarizeProdList nonConst
        (constProd * rP.1, rP.2) := by
  have hm : (cs.attach.map fun cg ↦
      have := sizeOf_snd_lt_list cg.2
      let r := binarizeAux φ cg.1.2
      (cg.1.1 * r.1, r.2)) = binarizeMapped φ cs :=
    attach_map_val_b cs fun cg ↦ let r := binarizeAux φ cg.2; (cg.1 * r.1, r.2)
  rw [binarizeAux]; dsimp only; rw [hm]

private lemma binarizeAux_spec [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) (f : AlgFormula F ι)
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    let r := binarizeAux φ f
    r.1 ≠ 0 ∧
    r.2.IsNonConstSubformula ∧
    r.2.HasExactFanIn 2 ∧
    φ (r.1 • r.2.evalNC) = φ f.evalNC ∧
    r.2.size ≤ f.size ∧
    r.2.syntacticDegree ≤ f.syntacticDegree ∧
    (∀ g, Subformula g r.2 → φ g.evalNC ≠ 0) ∧
    (∀ t : ParseTree F ι r.2, ∃ t' : ParseTree F ι f, t'.word = t.word) ∧
    (f.IsSyntacticallyHomogeneous →
      r.2.IsSyntacticallyHomogeneous ∧ r.2.syntacticDegree = f.syntacticDegree) := by
  induction f using AlgFormula.ind with
  | constOne =>
    rw [binarizeAux]
    exact ⟨one_ne_zero, by simp, hasExactFanIn_constOne 2, by simp, le_rfl, le_rfl, hsub,
      fun t ↦ ⟨t, rfl⟩, fun _ ↦ ⟨isSyntacticallyHomogeneous_constOne, rfl⟩⟩
  | var x =>
    rw [binarizeAux]
    exact ⟨one_ne_zero, by simp, hasExactFanIn_var 2 x, by simp, le_rfl, le_rfl, hsub,
      fun t ↦ ⟨t, rfl⟩, fun _ ↦ ⟨isSyntacticallyHomogeneous_var x, rfl⟩⟩
  | sum cs ih =>
    let mapped := binarizeMapped φ cs
    have hmapped_mem : ∀ cg' ∈ mapped, ∃ cg ∈ cs,
        cg'.1 = cg.1 * (binarizeAux φ cg.2).1 ∧ cg'.2 = (binarizeAux φ cg.2).2 := by
      intro cg' hcg'
      rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, List.mem_map] at hcg'
      obtain ⟨cg, hcg, rfl⟩ := hcg'
      exact ⟨cg, hcg, rfl, rfl⟩
    have heval_mapped : φ (AlgFormula.sum mapped).evalNC = φ (AlgFormula.sum cs).evalNC := by
      rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, evalNC_sum, evalNC_sum,
        List.map_map, map_list_sum, map_list_sum, List.map_map, List.map_map]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      have hi : i < cs.length := by simpa using hi1
      simp only [List.getElem_map, Function.comp_def, mul_smul, map_smul]
      have hcg := ih (cs[i]'hi) (List.getElem_mem hi) (hwf.child (List.getElem_mem hi))
        (fun g hg ↦ hsub g (.child_sum (List.getElem_mem hi) hg))
      rw [← map_smul, hcg.2.2.2.1]
    have hsz_mapped : (mapped.map fun cg ↦ cg.2.size).sum ≤ (cs.map fun cg ↦ cg.2.size).sum := by
      rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, List.map_map]
      exact List.sum_le_sum fun cg hcg ↦
        (ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_sum hcg hg))).2.2.2.2.1
    have hdeg_mapped : (AlgFormula.sum mapped).syntacticDegree ≤
        (AlgFormula.sum cs).syntacticDegree := by
      rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, syntacticDegree_sum,
        syntacticDegree_sum, List.map_map]
      exact foldr_max_mono' cs _ _ fun cg hcg ↦
        (ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_sum hcg hg))).2.2.2.2.2.1
    let constWt := (mapped.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).sum
    let nonConst := mapped.filter (fun cg ↦ !isConstOneNode cg.2)
    have hfilt_eval : φ (constWt • (1 : FreeAlgebra F ι) + (AlgFormula.sum nonConst).evalNC) =
        φ (AlgFormula.sum cs).evalNC := by
      rw [← heval_mapped, ← filter_sum_evalNC mapped]
    have hnonConst_mem : ∀ cg' ∈ nonConst, cg'.1 ≠ 0 ∧ cg'.2.IsNonConstSubformula ∧
        cg'.2 ≠ .constOne ∧ cg'.2.HasExactFanIn 2 ∧
        (∀ g, Subformula g cg'.2 → φ g.evalNC ≠ 0) := by
      intro cg' hcg'
      have hf1 := List.mem_filter.mp hcg'
      obtain ⟨cg, hcg, hc1, hc2⟩ := hmapped_mem cg' hf1.1
      have hih := ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_sum hcg hg))
      have hne_co : cg'.2 ≠ .constOne := by
        intro h; rw [h] at hf1; simp [isConstOneNode] at hf1
      exact ⟨hc1 ▸ mul_ne_zero (hwf.2 cg hcg).1 hih.1, hc2 ▸ hih.2.1, hne_co,
        hc2 ▸ hih.2.2.1, hc2 ▸ hih.2.2.2.2.2.2.1⟩
    have hconst_word : constWt ≠ 0 → ∃ cg ∈ cs, ∃ t' : ParseTree F ι cg.2, t'.word = 1 := by
      intro hcw
      have hne_f : mapped.filter (fun cg ↦ isConstOneNode cg.2) ≠ [] := by
        intro hnil; simp [constWt, hnil] at hcw
      obtain ⟨cg', hcg'⟩ := List.exists_mem_of_ne_nil _ hne_f
      have hf1 := List.mem_filter.mp hcg'
      obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hf1.1
      have hco : (binarizeAux φ cg.2).2 = .constOne := by
        cases h : (binarizeAux φ cg.2).2 with
        | constOne => rfl
        | var _ | sum _ | prod _ =>
          exfalso; have := hf1.2; rw [hc2, h] at this; simp [isConstOneNode] at this
      have hih := ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_sum hcg hg))
      obtain ⟨t', ht'⟩ := hih.2.2.2.2.2.2.2.1 (ParseTree.cast hco.symm .constOne)
      exact ⟨cg, hcg, t', ht'.trans (by rw [ParseTree.word_cast, ParseTree.word_constOne])⟩
    have heval_cs : φ (AlgFormula.sum cs).evalNC ≠ 0 := hsub (.sum cs) (.refl _)
    have hconst_ne0 : nonConst = [] ∨ φ (AlgFormula.sum nonConst).evalNC = 0 →
        constWt ≠ 0 := by
      intro hor hcw
      rcases hor with hnil | h0
      · have hnc0 : (AlgFormula.sum nonConst).evalNC = 0 := by simp [hnil]
        rw [hnc0, hcw, zero_smul, add_zero, map_zero] at hfilt_eval
        exact heval_cs hfilt_eval.symm
      · rw [map_add, h0, add_zero, hcw, zero_smul, map_zero] at hfilt_eval
        exact heval_cs hfilt_eval.symm
    have hconst_deg0 : constWt ≠ 0 → (AlgFormula.sum cs).IsSyntacticallyHomogeneous →
        (AlgFormula.sum cs).syntacticDegree = 0 := by
      intro hcw hhom
      have hgate := (isSyntacticallyHomogeneous_sum_iff cs).mp hhom
      have hne_f : mapped.filter (fun x ↦ isConstOneNode x.2) ≠ [] := by
        intro hnil; simp [constWt, hnil] at hcw
      obtain ⟨c1, hc1_mem⟩ := List.exists_mem_of_ne_nil _ hne_f
      obtain ⟨cg1, hcg1, _, hc1_2⟩ := hmapped_mem c1 (List.mem_filter.mp hc1_mem).1
      have hco1 : (binarizeAux φ cg1.2).2 = .constOne := by
        cases h : (binarizeAux φ cg1.2).2 with
        | constOne => rfl
        | var _ | sum _ | prod _ =>
          exfalso; have := (List.mem_filter.mp hc1_mem).2; rw [hc1_2, h] at this
          simp [isConstOneNode] at this
      have hih1 := ih cg1 hcg1 (hwf.child hcg1) (fun g hg ↦ hsub g (.child_sum hcg1 hg))
      have hdeg0 := (hih1.2.2.2.2.2.2.2.2 (hgate.2 cg1 hcg1)).2
      rw [hco1, syntacticDegree_constOne] at hdeg0
      exact (hgate.1 cg1 hcg1).symm.trans hdeg0.symm
    have hhom_const_zero : (AlgFormula.sum cs).IsSyntacticallyHomogeneous →
        nonConst = [] ∨ constWt = 0 := by
      intro hhom
      by_cases hcw : constWt = 0
      · exact Or.inr hcw
      · left
        have hdeg0 := hconst_deg0 hcw hhom
        have hgate := (isSyntacticallyHomogeneous_sum_iff cs).mp hhom
        rw [List.eq_nil_iff_forall_not_mem]
        intro cg' hcg'
        have hf1 := List.mem_filter.mp hcg'
        obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hf1.1
        have hne_co : (binarizeAux φ cg.2).2 ≠ .constOne := by
          intro h; have := hf1.2; rw [hc2, h] at this; simp [isConstOneNode] at this
        have hdeg1 : 1 ≤ cg.2.syntacticDegree := by
          by_cases hco : cg.2 = .constOne
          · exfalso; apply hne_co; rw [hco, binarizeAux]
          · exact one_le_syntacticDegree_of_nonConst (hwf.2 cg hcg).2 hco
        have heq_deg := (hgate.1 cg hcg).trans hdeg0
        omega
    by_cases hnn : nonConst = []
    · have hres : binarizeAux φ (.sum cs) = (constWt, .constOne) := by
        classical
        rw [binarizeAux_sum]; dsimp only [constWt, nonConst, mapped] at hnn ⊢; split_ifs; rfl
      rw [hres]; dsimp only
      have hcw := hconst_ne0 (Or.inl hnn)
      refine ⟨hcw, by simp, hasExactFanIn_constOne 2, ?_, ?_, by simp, ?_, ?_, ?_⟩
      · have hnc0 : (AlgFormula.sum nonConst).evalNC = 0 := by simp [hnn]
        rw [evalNC_constOne, ← hfilt_eval, hnc0, add_zero]
      · rw [size_constOne]; exact hwf.one_le_size
      · intro g hg; cases hg; simp only [evalNC_constOne, map_one]; exact one_ne_zero
      · intro t
        obtain ⟨cg, hcg, t0, ht0⟩ := hconst_word hcw
        obtain ⟨idx, hidx1, hidx2⟩ := List.getElem_of_mem hcg
        refine ⟨.sum ⟨idx, hidx1⟩ (t0.cast (congrArg Prod.snd hidx2).symm), ?_⟩
        cases t
        rw [ParseTree.word_sum, ParseTree.word_cast, ht0, ParseTree.word_constOne]
      · intro hhom
        exact ⟨isSyntacticallyHomogeneous_constOne,
          by rw [syntacticDegree_constOne, hconst_deg0 hcw hhom]⟩
    · by_cases hnc0 : φ (AlgFormula.sum nonConst).evalNC = 0
      · have hres : binarizeAux φ (.sum cs) = (constWt, .constOne) := by
          classical
          rw [binarizeAux_sum]; dsimp only [constWt, nonConst, mapped] at hnn hnc0 ⊢; split_ifs; rfl
        rw [hres]; dsimp only
        have hcw := hconst_ne0 (Or.inr hnc0)
        refine ⟨hcw, by simp, hasExactFanIn_constOne 2, ?_, ?_, by simp, ?_, ?_, ?_⟩
        · rw [evalNC_constOne, ← hfilt_eval, map_add, hnc0, add_zero]
        · rw [size_constOne]; exact hwf.one_le_size
        · intro g hg; cases hg; simp only [evalNC_constOne, map_one]; exact one_ne_zero
        · intro t
          obtain ⟨cg, hcg, t0, ht0⟩ := hconst_word hcw
          obtain ⟨idx, hidx1, hidx2⟩ := List.getElem_of_mem hcg
          refine ⟨.sum ⟨idx, hidx1⟩ (t0.cast (congrArg Prod.snd hidx2).symm), ?_⟩
          cases t
          rw [ParseTree.word_sum, ParseTree.word_cast, ht0, ParseTree.word_constOne]
        · intro hhom
          exfalso
          rcases hhom_const_zero hhom with hnil | hzero
          · exact hnn hnil
          · exact hcw hzero
      · have hrNC := binarizeNonConstSumList_spec φ nonConst.length nonConst le_rfl hnn hnc0
          hnonConst_mem
        have hdeg_nc : (AlgFormula.sum nonConst).syntacticDegree ≤
            (AlgFormula.sum mapped).syntacticDegree := by
          simp only [syntacticDegree_sum, foldr_max_le_iff']
          intro cg' hcg'
          exact le_foldr_max_of_mem' (g := fun cg : F × AlgFormula F ι ↦ cg.2.syntacticDegree)
            (List.mem_filter.mp hcg').1
        have hsz_nc : (nonConst.map fun cg ↦ cg.2.size).sum ≤ (cs.map fun cg ↦ cg.2.size).sum :=
          (filter_size_le_sum mapped _).trans hsz_mapped
        by_cases hcw0 : constWt = 0
        · have hres : binarizeAux φ (.sum cs) = binarizeNonConstSumList φ nonConst := by
            classical
            rw [binarizeAux_sum]; dsimp only [constWt, nonConst, mapped] at hnn hnc0 hcw0 ⊢
            split_ifs; rfl
          rw [hres]
          refine ⟨hrNC.1, hrNC.2.1, hrNC.2.2.2.1, ?_,
            hrNC.2.2.2.2.2.1.trans (hsz_nc.trans (by rw [size_sum])),
            hrNC.2.2.2.2.2.2.1.trans (hdeg_nc.trans hdeg_mapped), hrNC.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · calc
              φ ((binarizeNonConstSumList φ nonConst).1 •
                  (binarizeNonConstSumList φ nonConst).2.evalNC)
                = φ (AlgFormula.sum nonConst).evalNC := hrNC.2.2.2.2.1
              _ = φ (constWt • (1 : FreeAlgebra F ι) + (AlgFormula.sum nonConst).evalNC) := by
                rw [hcw0, zero_smul, zero_add]
              _ = φ (AlgFormula.sum cs).evalNC := hfilt_eval
          · intro t
            obtain ⟨cg', hcg', t0, ht0⟩ := hrNC.2.2.2.2.2.2.2.2.1 t
            obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' (List.mem_filter.mp hcg').1
            have hih := ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_sum hcg hg))
            obtain ⟨t1, ht1⟩ := hih.2.2.2.2.2.2.2.1 (t0.cast hc2)
            obtain ⟨idx, hidx1, hidx2⟩ := List.getElem_of_mem hcg
            refine ⟨.sum ⟨idx, hidx1⟩ (t1.cast (congrArg Prod.snd hidx2).symm), ?_⟩
            rw [ParseTree.word_sum, ParseTree.word_cast, ht1, ParseTree.word_cast, ht0]
          · intro hhom
            have hgate := (isSyntacticallyHomogeneous_sum_iff cs).mp hhom
            refine hrNC.2.2.2.2.2.2.2.2.2 (AlgFormula.sum cs).syntacticDegree fun cg' hcg' ↦ ?_
            obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' (List.mem_filter.mp hcg').1
            have hih := (ih cg hcg (hwf.child hcg)
              (fun g hg ↦ hsub g (.child_sum hcg hg))).2.2.2.2.2.2.2.2 (hgate.2 cg hcg)
            exact ⟨hc2 ▸ hih.1, by rw [hc2, hih.2, hgate.1 cg hcg]⟩
        · have hres : binarizeAux φ (.sum cs) =
              ((1 : F), .sum [(constWt, .constOne),
                ((binarizeNonConstSumList φ nonConst).1,
                  (binarizeNonConstSumList φ nonConst).2)]) := by
            classical
            rw [binarizeAux_sum]; dsimp only [constWt, nonConst, mapped] at hnn hnc0 hcw0 ⊢
            split_ifs; rfl
          rw [hres]; dsimp only
          have hsz_const : 1 ≤ (mapped.filter (fun cg ↦ isConstOneNode cg.2)).length := by
            by_contra h0
            have hnil : mapped.filter (fun cg ↦ isConstOneNode cg.2) = [] := by
              rw [List.eq_nil_iff_length_eq_zero]; omega
            apply hcw0; simp [constWt, hnil]
          have hsz_sum :
              1 + (nonConst.map fun cg ↦ cg.2.size).sum ≤ (cs.map fun cg ↦ cg.2.size).sum := by
            have hsplit_sum := filter_size_partition mapped (fun cg ↦ isConstOneNode cg.2)
            have hlen_sum :
                (mapped.filter (fun cg ↦ isConstOneNode cg.2)).length ≤
                  (mapped.filter (fun cg ↦ isConstOneNode cg.2) |>.map
                    fun cg ↦ cg.2.size).sum := by
              refine length_le_sum_size _ fun cg' hcg' ↦ ?_
              obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' (List.mem_filter.mp hcg').1
              have hih := ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_sum hcg hg))
              exact (isWellFormed_of_isNonConstSubformula (hc2 ▸ hih.2.1)).one_le_size
            change _ + (nonConst.map fun cg ↦ cg.2.size).sum = _ at hsplit_sum
            omega
          have hev : φ (AlgFormula.sum [(constWt, .constOne),
              ((binarizeNonConstSumList φ nonConst).1,
                (binarizeNonConstSumList φ nonConst).2)]).evalNC =
              φ (AlgFormula.sum cs).evalNC := by
            rw [evalNC_sum, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_cons, List.sum_nil, add_zero]
            dsimp only
            rw [evalNC_constOne, map_add, hrNC.2.2.2.2.1, ← map_add, hfilt_eval]
          refine ⟨one_ne_zero, ?_, ?_, by simp only [one_smul]; exact hev, ?_, ?_, ?_, ?_, ?_⟩
          · rw [isNonConstSubformula_sum_iff]
            refine ⟨List.cons_ne_nil _ _, ⟨_, by simp, hrNC.2.2.1⟩, fun cg hcg ↦ ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
            rcases hcg with rfl | rfl
            · exact ⟨hcw0, by simp⟩
            · exact ⟨hrNC.1, hrNC.2.1⟩
          · rw [hasExactFanIn_sum_iff]
            refine ⟨by simp, fun cg hcg ↦ ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
            rcases hcg with rfl | rfl <;> [exact hasExactFanIn_constOne 2; exact hrNC.2.2.2.1]
          · simp only [size_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, size_constOne]
            have := hrNC.2.2.2.2.2.1; omega
          · rw [syntacticDegree_sum, List.map_cons, List.map_cons, List.map_nil, List.foldr_cons,
              List.foldr_cons, List.foldr_nil]
            dsimp only
            rw [syntacticDegree_constOne, Nat.max_zero, Nat.zero_max]
            exact hrNC.2.2.2.2.2.2.1.trans (hdeg_nc.trans hdeg_mapped)
          · intro g hg
            cases hg with
            | refl => rw [hev]; exact heval_cs
            | child_sum hmem_g hsub_g =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_g
              rcases hmem_g with rfl | rfl
              · cases hsub_g; simp only [evalNC_constOne, map_one]; exact one_ne_zero
              · exact hrNC.2.2.2.2.2.2.2.1 g hsub_g
          · intro t
            cases t with
            | sum i t' =>
              fin_cases i
              · cases t'
                obtain ⟨cg, hcg, t0, ht0⟩ := hconst_word hcw0
                obtain ⟨idx, hidx1, hidx2⟩ := List.getElem_of_mem hcg
                refine ⟨.sum ⟨idx, hidx1⟩ (t0.cast (congrArg Prod.snd hidx2).symm), ?_⟩
                rw [ParseTree.word_sum, ParseTree.word_cast, ht0, ParseTree.word_sum,
                  ParseTree.word_constOne]
              · obtain ⟨cg', hcg', t0, ht0⟩ := hrNC.2.2.2.2.2.2.2.2.1 t'
                obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' (List.mem_filter.mp hcg').1
                have hih := ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_sum hcg hg))
                obtain ⟨t1, ht1⟩ := hih.2.2.2.2.2.2.2.1 (t0.cast hc2)
                obtain ⟨idx, hidx1, hidx2⟩ := List.getElem_of_mem hcg
                refine ⟨.sum ⟨idx, hidx1⟩ (t1.cast (congrArg Prod.snd hidx2).symm), ?_⟩
                rw [ParseTree.word_sum, ParseTree.word_cast, ht1, ParseTree.word_cast, ht0,
                  ParseTree.word_sum]
          · intro hhom
            exfalso
            rcases hhom_const_zero hhom with hnil | hzero
            · exact hnn hnil
            · exact hcw0 hzero
  | prod cs ih =>
    let mapped := binarizeMapped φ cs
    have hmapped_mem : ∀ cg' ∈ mapped, ∃ cg ∈ cs,
        cg'.1 = cg.1 * (binarizeAux φ cg.2).1 ∧ cg'.2 = (binarizeAux φ cg.2).2 := by
      intro cg' hcg'
      rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, List.mem_map] at hcg'
      obtain ⟨cg, hcg, rfl⟩ := hcg'
      exact ⟨cg, hcg, rfl, rfl⟩
    have hmapped_ne0 : ∀ cg' ∈ mapped, cg'.1 ≠ 0 := by
      intro cg' hcg'
      obtain ⟨cg, hcg, hc1, _⟩ := hmapped_mem cg' hcg'
      have hih := ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_prod hcg hg))
      exact hc1 ▸ mul_ne_zero (hwf.2 cg hcg).1 hih.1
    have heval_mapped : φ (AlgFormula.prod mapped).evalNC = φ (AlgFormula.prod cs).evalNC := by
      rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, evalNC_prod, evalNC_prod,
        List.map_map, map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      have hi : i < cs.length := by simpa using hi1
      simp only [List.getElem_map, Function.comp_def, mul_smul, map_smul]
      have hcg := ih (cs[i]'hi) (List.getElem_mem hi) (hwf.child (List.getElem_mem hi))
        (fun g hg ↦ hsub g (.child_prod (List.getElem_mem hi) hg))
      rw [← map_smul, hcg.2.2.2.1]
    have hsz_mapped : (mapped.map fun cg ↦ cg.2.size).sum ≤ (cs.map fun cg ↦ cg.2.size).sum := by
      rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, List.map_map]
      exact List.sum_le_sum fun cg hcg ↦
        (ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_prod hcg hg))).2.2.2.2.1
    have hdeg_mapped : (AlgFormula.prod mapped).syntacticDegree ≤
        (AlgFormula.prod cs).syntacticDegree := by
      rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, syntacticDegree_prod,
        syntacticDegree_prod, List.map_map]
      exact List.sum_le_sum fun cg hcg ↦
        (ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_prod hcg hg))).2.2.2.2.2.1
    let constProd := (mapped.filter (fun cg ↦ isConstOneNode cg.2) |>.map Prod.fst).prod
    let nonConst := mapped.filter (fun cg ↦ !isConstOneNode cg.2)
    have hconst_ne0 : constProd ≠ 0 := filter_const_prod_ne_zero mapped hmapped_ne0
    have hfilt_eval : φ (constProd • (AlgFormula.prod nonConst).evalNC) =
        φ (AlgFormula.prod cs).evalNC := by
      rw [← heval_mapped, ← filter_prod_evalNC mapped]
    have hnonConst_mem : ∀ cg' ∈ nonConst, cg'.1 ≠ 0 ∧ cg'.2.IsNonConstSubformula ∧
        cg'.2 ≠ .constOne ∧ cg'.2.HasExactFanIn 2 ∧
        (∀ g, Subformula g cg'.2 → φ g.evalNC ≠ 0) := by
      intro cg' hcg'
      have hf1 := List.mem_filter.mp hcg'
      obtain ⟨cg, hcg, hc1, hc2⟩ := hmapped_mem cg' hf1.1
      have hih := ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_prod hcg hg))
      have hne_co : cg'.2 ≠ .constOne := by
        intro h; rw [h] at hf1; simp [isConstOneNode] at hf1
      exact ⟨hc1 ▸ mul_ne_zero (hwf.2 cg hcg).1 hih.1, hc2 ▸ hih.2.1, hne_co,
        hc2 ▸ hih.2.2.1, hc2 ▸ hih.2.2.2.2.2.2.1⟩
    have hconst_word : ∀ i : Fin cs.length, (binarizeAux φ cs[i].2).2 = .constOne →
        ∃ t' : ParseTree F ι cs[i].2, t'.word = 1 := by
      intro i hi
      have hih := ih cs[i] (List.getElem_mem _) (hwf.child (List.getElem_mem _))
        (fun g hg ↦ hsub g (.child_prod (List.getElem_mem _) hg))
      obtain ⟨t', ht'⟩ := hih.2.2.2.2.2.2.2.1 (ParseTree.cast hi.symm .constOne)
      exact ⟨t', ht'.trans (by rw [ParseTree.word_cast, ParseTree.word_constOne])⟩
    have hhom_all_nonConst : (AlgFormula.prod cs).IsSyntacticallyHomogeneous →
        nonConst = mapped := by
      intro hhom
      have hgate := (isSyntacticallyHomogeneous_prod_iff cs).mp hhom
      rw [List.filter_eq_self]
      intro cg' hcg'
      obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' hcg'
      have hih := (ih cg hcg (hwf.child hcg)
        (fun g hg ↦ hsub g (.child_prod hcg hg))).2.2.2.2.2.2.2.2 (hgate cg hcg)
      have hne_co : cg.2 ≠ .constOne := (hwf.2 cg hcg).2.1
      have hdeg1 : 1 ≤ cg.2.syntacticDegree :=
        one_le_syntacticDegree_of_nonConst (hwf.2 cg hcg).2.2 hne_co
      have hne2 : (binarizeAux φ cg.2).2 ≠ .constOne := by
        intro h; rw [h, syntacticDegree_constOne] at hih; omega
      cases h : cg'.2 with
      | constOne => exact False.elim (hne2 (hc2.symm.trans h))
      | var _ | sum _ | prod _ => rfl
    by_cases hnn : nonConst = []
    · have hres : binarizeAux φ (.prod cs) = (constProd, .constOne) := by
        rw [binarizeAux_prod]; dsimp only [constProd, nonConst, mapped] at hnn ⊢; split_ifs; rfl
      rw [hres]; dsimp only
      refine ⟨hconst_ne0, by simp, hasExactFanIn_constOne 2, ?_, ?_, by simp, ?_, ?_, ?_⟩
      · rw [← hfilt_eval, hnn, evalNC_prod, List.map_nil, List.prod_nil, evalNC_constOne]
      · rw [size_constOne]; exact hwf.one_le_size
      · intro g hg; cases hg; simp only [evalNC_constOne, map_one]; exact one_ne_zero
      · intro t
        have hchoose : ∀ i : Fin cs.length, ∃ t0 : ParseTree F ι cs[i].2, t0.word = 1 := by
          intro i
          have hmem_m :
              (cs[i].1 * (binarizeAux φ cs[i].2).1, (binarizeAux φ cs[i].2).2) ∈ mapped := by
            rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, List.mem_map]
            exact ⟨cs[i], List.getElem_mem _, rfl⟩
          have hco : (binarizeAux φ cs[i].2).2 = .constOne := by
            by_contra hne_co
            have hmem_nc :
                (cs[i].1 * (binarizeAux φ cs[i].2).1, (binarizeAux φ cs[i].2).2) ∈ nonConst := by
              refine List.mem_filter.mpr ⟨hmem_m, ?_⟩
              cases h : (binarizeAux φ cs[i].2).2 with
              | constOne => exact False.elim (hne_co h)
              | var _ | sum _ | prod _ => rfl
            rw [hnn] at hmem_nc; cases hmem_nc
          exact hconst_word i hco
        choose ts' hts' using hchoose
        refine ⟨.prod ts', ?_⟩
        cases t; simp [ParseTree.word_prod, ParseTree.word_constOne, hts']
      · intro hhom
        exfalso
        rw [hhom_all_nonConst hhom, show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq,
          List.map_eq_nil_iff] at hnn
        exact hwf.1 hnn
    · have hres : binarizeAux φ (.prod cs) =
          (constProd * (binarizeProdList nonConst).1, (binarizeProdList nonConst).2) := by
        rw [binarizeAux_prod]; dsimp only [constProd, nonConst, mapped] at hnn ⊢; split_ifs; rfl
      rw [hres]; dsimp only
      have hrP := binarizeProdList_spec φ nonConst.length nonConst le_rfl hnn hnonConst_mem
      have hdeg_nc : (AlgFormula.prod nonConst).syntacticDegree ≤
          (AlgFormula.prod mapped).syntacticDegree := by
        rw [syntacticDegree_prod, syntacticDegree_prod]
        exact filter_syntacticDegree_le_sum mapped _
      have hsz_nc : (nonConst.map fun cg ↦ cg.2.size).sum ≤ (cs.map fun cg ↦ cg.2.size).sum :=
        (filter_size_le_sum mapped _).trans hsz_mapped
      refine ⟨mul_ne_zero hconst_ne0 hrP.1, hrP.2.1, hrP.2.2.2.1,
        by rw [mul_smul, hrP.2.2.2.2.1]; exact hfilt_eval,
        hrP.2.2.2.2.2.1.trans_le (hsz_nc.trans (by rw [size_prod])),
        hrP.2.2.2.2.2.2.1.trans_le (hdeg_nc.trans hdeg_mapped), hrP.2.2.2.2.2.2.2.1, ?_, ?_⟩
      · intro t
        obtain ⟨ts_nc, hts_nc⟩ := hrP.2.2.2.2.2.2.2.2.1 t
        have hco_mapped :
            ∀ cg' ∈ mapped, cg'.2 = .constOne → ∃ t0 : ParseTree F ι cg'.2, t0.word = 1 :=
          fun cg' _ hco ↦
            ⟨ParseTree.cast hco.symm .constOne,
              by rw [ParseTree.word_cast, ParseTree.word_constOne]⟩
        obtain ⟨ts_m, hts_m⟩ := filter_nonConst_prod_parseTrees mapped ts_nc hco_mapped
        have hm_len : cs.length = mapped.length := by
          rw [show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, List.length_map]
        have hchoose_cs : ∀ i : Fin cs.length,
            ∃ t0 : ParseTree F ι cs[i].2,
              t0.word = (ts_m ⟨i.1, hm_len ▸ i.isLt⟩).word := by
          intro i
          have hih := ih cs[i] (List.getElem_mem _) (hwf.child (List.getElem_mem _))
            (fun g hg ↦ hsub g (.child_prod (List.getElem_mem _) hg))
          have heq : (mapped[i.1]'(hm_len ▸ i.isLt)).2 = (binarizeAux φ cs[i].2).2 := by
            simp [mapped, binarizeMapped_eq]
          obtain ⟨t0, ht0⟩ := hih.2.2.2.2.2.2.2.1 ((ts_m ⟨i.1, hm_len ▸ i.isLt⟩).cast heq)
          exact ⟨t0, ht0.trans (ParseTree.word_cast heq _)⟩
        choose ts_cs hts_cs using hchoose_cs
        refine ⟨.prod ts_cs, ?_⟩
        rw [hts_nc, ← hts_m]; simp only [ParseTree.word_prod]; congr 1
        refine List.ext_getElem (by simp [hm_len]) fun i hi1 hi2 ↦ ?_
        have hi_cs : i < cs.length := by simpa using hi1
        simp only [List.getElem_ofFn]; exact hts_cs ⟨i, hi_cs⟩
      · intro hhom
        have hgate := (isSyntacticallyHomogeneous_prod_iff cs).mp hhom
        have hhom_nc : ∀ cg' ∈ nonConst, cg'.2.IsSyntacticallyHomogeneous := by
          intro cg' hcg'
          obtain ⟨cg, hcg, _, hc2⟩ := hmapped_mem cg' (List.mem_filter.mp hcg').1
          exact hc2 ▸ (ih cg hcg (hwf.child hcg)
            (fun g hg ↦ hsub g (.child_prod hcg hg))).2.2.2.2.2.2.2.2 (hgate cg hcg) |>.1
        refine ⟨hrP.2.2.2.2.2.2.2.2.2 hhom_nc, ?_⟩
        rw [hrP.2.2.2.2.2.2.1, hhom_all_nonConst hhom,
          show mapped = binarizeMapped φ cs from rfl, binarizeMapped_eq, syntacticDegree_prod,
          syntacticDegree_prod, List.map_map]
        congr 1
        exact List.map_congr_left fun cg hcg ↦
          ((ih cg hcg (hwf.child hcg) (fun g hg ↦ hsub g (.child_prod hcg hg))).2.2.2.2.2.2.2.2
            (hgate cg hcg)).2

/-- Balanced fan-in-`2` binarization relative to an algebra homomorphism
`φ : FreeAlgebra F ι →ₐ[F] A` into a domain `A`, dropping cancelling sub-sums so no zero gates
are introduced. -/
noncomputable def binarizeWith (φ : FreeAlgebra F ι →ₐ[F] A) (f : AlgFormula F ι) :
    AlgFormula F ι :=
  let r := binarizeAux φ f
  scaleRootFanInTwo r.1 r.2

private lemma binarizeWith_eq (φ : FreeAlgebra F ι →ₐ[F] A) (f : AlgFormula F ι) :
    binarizeWith φ f = scaleRootFanInTwo (binarizeAux φ f).1 (binarizeAux φ f).2 := rfl

@[simp] theorem binarizeWith_constOne (φ : FreeAlgebra F ι →ₐ[F] A) :
    binarizeWith φ (.constOne : AlgFormula F ι) = .constOne := by
  rw [binarizeWith_eq, binarizeAux]
  exact scaleRootFanInTwo_one_of_isLeaf isLeaf_constOne

@[simp] theorem binarizeWith_var (φ : FreeAlgebra F ι →ₐ[F] A) (x : ι) :
    binarizeWith φ (.var x : AlgFormula F ι) = .var x := by
  rw [binarizeWith_eq, binarizeAux]
  exact scaleRootFanInTwo_one_of_isLeaf (isLeaf_var x)

/-- `binarizeWith φ` preserves evaluation under `φ`. -/
theorem binarizeWith_eval [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    φ (binarizeWith φ f).evalNC = φ f.evalNC := by
  have hr := binarizeAux_spec φ f hwf hsub
  have hwf_r : (binarizeAux φ f).2.IsWellFormed := isWellFormed_of_isNonConstSubformula hr.2.1
  rw [binarizeWith_eq, evalNC_scaleRootFanInTwo _ (fun hl ↦ hwf_r.nonempty_children hl)]
  exact hr.2.2.2.1

/-- `binarizeWith φ` preserves well-formedness. -/
theorem binarizeWith_isWellFormed [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    (binarizeWith φ f).IsWellFormed := by
  have hr := binarizeAux_spec φ f hwf hsub
  exact (isWellFormed_of_isNonConstSubformula hr.2.1).scaleRootFanInTwo hr.1

/-- `binarizeWith φ` produces a formula with exact fan-in `2`. -/
theorem binarizeWith_hasExactFanIn [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    (binarizeWith φ f).HasExactFanIn 2 :=
  (binarizeAux_spec φ f hwf hsub).2.2.1.scaleRootFanInTwo _

/-- `binarizeWith φ` increases leaf size by at most a factor of `2`. -/
theorem binarizeWith_size_le [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    (binarizeWith φ f).size ≤ 2 * f.size :=
  (size_scaleRootFanInTwo _ _).trans
    (Nat.mul_le_mul_left 2 (binarizeAux_spec φ f hwf hsub).2.2.2.2.1)

/-- `binarizeWith φ` keeps leaf size at most `max 2 f.size`. -/
theorem binarizeWith_size_le_max [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    (binarizeWith φ f).size ≤ max 2 f.size := by
  rw [binarizeWith_eq]
  cases hl : (binarizeAux φ f).2.isLeaf with
  | true =>
    have h1 : (binarizeAux φ f).2.size = 1 := by cases h : (binarizeAux φ f).2 <;> simp_all
    have hle := size_scaleRootFanInTwo (binarizeAux φ f).1 (binarizeAux φ f).2
    omega
  | false =>
    rw [size_scaleRootFanInTwo_of_not_isLeaf _ hl]
    exact (binarizeAux_spec φ f hwf hsub).2.2.2.2.1.trans (le_max_right _ _)

/-- `binarizeWith φ` does not increase syntactic degree. -/
theorem binarizeWith_syntacticDegree_le [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    (binarizeWith φ f).syntacticDegree ≤ f.syntacticDegree := by
  rw [binarizeWith_eq, syntacticDegree_scaleRootFanInTwo]
  exact (binarizeAux_spec φ f hwf hsub).2.2.2.2.2.1

/-- Every subformula of `binarizeWith φ f` evaluates non-trivially under `φ`. -/
theorem binarizeWith_eval_nonzero [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0) :
    ∀ g, Subformula g (binarizeWith φ f) → φ g.evalNC ≠ 0 := by
  have hr := binarizeAux_spec φ f hwf hsub
  have hwf_r : (binarizeAux φ f).2.IsWellFormed := isWellFormed_of_isNonConstSubformula hr.2.1
  exact eval_scaleRootFanInTwo_nonzero φ hr.1 (fun hl ↦ hwf_r.nonempty_children hl)
    hr.2.2.2.2.2.2.1

/-- `binarizeWith φ` preserves syntactic homogeneity and exact syntactic degree. -/
theorem binarizeWith_isSyntacticallyHomogeneous [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0)
    (hhom : f.IsSyntacticallyHomogeneous) :
    (binarizeWith φ f).IsSyntacticallyHomogeneous ∧
      (binarizeWith φ f).syntacticDegree = f.syntacticDegree := by
  have hr := (binarizeAux_spec φ f hwf hsub).2.2.2.2.2.2.2.2 hhom
  refine ⟨hr.1.scaleRootFanInTwo _, ?_⟩
  rw [binarizeWith_eq, syntacticDegree_scaleRootFanInTwo, hr.2]

/-- Every parse tree word of `binarizeWith φ f` arises from a parse tree of `f`. -/
theorem binarizeWith_parseTree_word [NoZeroDivisors A] [Nontrivial A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι}
    (hwf : f.IsWellFormed) (hsub : ∀ g, Subformula g f → φ g.evalNC ≠ 0)
    (t : ParseTree F ι (binarizeWith φ f)) :
    ∃ t' : ParseTree F ι f, t'.word = t.word := by
  obtain ⟨t1, ht1⟩ := parseTree_word_scaleRootFanInTwo _ _ t
  obtain ⟨t2, ht2⟩ := (binarizeAux_spec φ f hwf hsub).2.2.2.2.2.2.2.1 t1
  exact ⟨t2, ht2.trans ht1⟩

/-- Non-commutative balanced fan-in-`2` binarization in `FreeAlgebra F ι`. -/
@[expose] noncomputable def binarizeNC (f : AlgFormula F ι) : AlgFormula F ι :=
  binarizeWith (AlgHom.id F (FreeAlgebra F ι)) f

@[simp] theorem binarizeNC_constOne : binarizeNC (.constOne : AlgFormula F ι) = .constOne := by
  rw [binarizeNC, binarizeWith_constOne]

@[simp] theorem binarizeNC_var (x : ι) : binarizeNC (.var x : AlgFormula F ι) = .var x := by
  rw [binarizeNC, binarizeWith_var]

/-- `binarizeNC` preserves non-commutative evaluation. -/
theorem binarizeNC_evalNC {f : AlgFormula F ι} (hwf : f.IsWellFormed) (hnz : f.NoZeroGateNC) :
    (binarizeNC f).evalNC = f.evalNC := by
  simpa [binarizeNC] using
    binarizeWith_eval (AlgHom.id F (FreeAlgebra F ι)) hwf (noZeroGateNC_iff.mp hnz)

/-- `binarizeNC` preserves well-formedness. -/
theorem binarizeNC_isWellFormed {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) : (binarizeNC f).IsWellFormed :=
  binarizeWith_isWellFormed (AlgHom.id F _) hwf (noZeroGateNC_iff.mp hnz)

/-- `binarizeNC` produces a formula with exact fan-in `2`. -/
theorem binarizeNC_hasExactFanIn {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) : (binarizeNC f).HasExactFanIn 2 :=
  binarizeWith_hasExactFanIn (AlgHom.id F _) hwf (noZeroGateNC_iff.mp hnz)

/-- `binarizeNC` at most doubles leaf size. -/
theorem binarizeNC_size_le {f : AlgFormula F ι} (hwf : f.IsWellFormed) (hnz : f.NoZeroGateNC) :
    (binarizeNC f).size ≤ 2 * f.size :=
  binarizeWith_size_le (AlgHom.id F _) hwf (noZeroGateNC_iff.mp hnz)

/-- `binarizeNC` does not increase leaf size when `2 ≤ f.size`. -/
theorem binarizeNC_size_le_of_two_le {f : AlgFormula F ι} (hf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) (hsz : 2 ≤ f.size) : (binarizeNC f).size ≤ f.size :=
  (binarizeWith_size_le_max (AlgHom.id F _) hf (noZeroGateNC_iff.mp hnz)).trans (max_le hsz le_rfl)

/-- `binarizeNC` does not increase leaf size when every gate has fan-in at least `2`. -/
theorem binarizeNC_size_le_of_hasMinFanIn_two {f : AlgFormula F ι} (hf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) (hmin : f.HasMinFanIn 2) : (binarizeNC f).size ≤ f.size := by
  cases f with
  | constOne => simp
  | var _ => simp
  | sum cs | prod cs =>
    have hdp := hmin.depth_add_one_le_size hf
    simp only [depth_sum, depth_prod] at hdp
    exact binarizeNC_size_le_of_two_le hf hnz (by omega)

/-- `binarizeNC` does not increase syntactic degree. -/
theorem binarizeNC_syntacticDegree_le {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) : (binarizeNC f).syntacticDegree ≤ f.syntacticDegree :=
  binarizeWith_syntacticDegree_le (AlgHom.id F _) hwf (noZeroGateNC_iff.mp hnz)

/-- `binarizeNC` preserves `NoZeroGateNC`. -/
theorem binarizeNC_noZeroGateNC {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) : (binarizeNC f).NoZeroGateNC :=
  noZeroGateNC_iff.mpr (binarizeWith_eval_nonzero (AlgHom.id F _) hwf (noZeroGateNC_iff.mp hnz))

/-- `binarizeNC` preserves syntactic homogeneity and exact syntactic degree. -/
theorem binarizeNC_isSyntacticallyHomogeneous {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) (hhom : f.IsSyntacticallyHomogeneous) :
    (binarizeNC f).IsSyntacticallyHomogeneous ∧
      (binarizeNC f).syntacticDegree = f.syntacticDegree :=
  binarizeWith_isSyntacticallyHomogeneous (AlgHom.id F _) hwf (noZeroGateNC_iff.mp hnz) hhom

/-- `binarizeNC` preserves non-commutative monotonicity. -/
theorem binarizeNC_isMonotoneNC {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) (hm : f.IsMonotoneNC) : (binarizeNC f).IsMonotoneNC :=
  isMonotoneNC_of_evalNC_eq_of_words_subset hm (binarizeNC_evalNC hwf hnz)
    (binarizeWith_parseTree_word (AlgHom.id F _) hwf (noZeroGateNC_iff.mp hnz))

/-- `binarizeNC` preserves commutative monotonicity. -/
theorem binarizeNC_isMonotoneComm {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateNC) (hm : f.IsMonotoneComm) : (binarizeNC f).IsMonotoneComm :=
  isMonotoneComm_of_evalNC_eq_of_words_subset hm (binarizeNC_evalNC hwf hnz)
    (binarizeWith_parseTree_word (AlgHom.id F _) hwf (noZeroGateNC_iff.mp hnz))

/-- Commutative balanced fan-in-`2` binarization in `MvPolynomial ι F`. -/
@[expose] noncomputable def binarizeComm (f : AlgFormula F ι) : AlgFormula F ι :=
  binarizeWith (FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F)) f

@[simp] theorem binarizeComm_constOne :
    binarizeComm (.constOne : AlgFormula F ι) = .constOne := by
  rw [binarizeComm, binarizeWith_constOne]

@[simp] theorem binarizeComm_var (x : ι) : binarizeComm (.var x : AlgFormula F ι) = .var x := by
  rw [binarizeComm, binarizeWith_var]

private lemma subformula_abelianize_nonzero {f : AlgFormula F ι} (hnz : f.NoZeroGateComm) :
    ∀ g, Subformula g f →
      FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F) g.evalNC ≠ 0 := by
  intro g hg; rw [abelianize_evalNC]; exact noZeroGateComm_iff.mp hnz g hg

/-- `binarizeComm` preserves commutative evaluation. -/
theorem binarizeComm_evalComm {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) : (binarizeComm f).evalComm = f.evalComm := by
  have hev := binarizeWith_eval
    (FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F)) hwf
    (subformula_abelianize_nonzero hnz)
  rwa [← binarizeComm, abelianize_evalNC, abelianize_evalNC] at hev

/-- `binarizeComm` preserves well-formedness. -/
theorem binarizeComm_isWellFormed {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) : (binarizeComm f).IsWellFormed :=
  binarizeWith_isWellFormed _ hwf (subformula_abelianize_nonzero hnz)

/-- `binarizeComm` produces a formula with exact fan-in `2`. -/
theorem binarizeComm_hasExactFanIn {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) : (binarizeComm f).HasExactFanIn 2 :=
  binarizeWith_hasExactFanIn _ hwf (subformula_abelianize_nonzero hnz)

/-- `binarizeComm` at most doubles leaf size. -/
theorem binarizeComm_size_le {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) : (binarizeComm f).size ≤ 2 * f.size :=
  binarizeWith_size_le _ hwf (subformula_abelianize_nonzero hnz)

/-- `binarizeComm` does not increase leaf size when `2 ≤ f.size`. -/
theorem binarizeComm_size_le_of_two_le {f : AlgFormula F ι} (hf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) (hsz : 2 ≤ f.size) : (binarizeComm f).size ≤ f.size :=
  (binarizeWith_size_le_max _ hf (subformula_abelianize_nonzero hnz)).trans (max_le hsz le_rfl)

/-- `binarizeComm` does not increase leaf size when every gate has fan-in at least `2`. -/
theorem binarizeComm_size_le_of_hasMinFanIn_two {f : AlgFormula F ι} (hf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) (hmin : f.HasMinFanIn 2) : (binarizeComm f).size ≤ f.size := by
  cases f with
  | constOne => simp
  | var _ => simp
  | sum cs | prod cs =>
    have hdp := hmin.depth_add_one_le_size hf
    simp only [depth_sum, depth_prod] at hdp
    exact binarizeComm_size_le_of_two_le hf hnz (by omega)

/-- `binarizeComm` does not increase syntactic degree. -/
theorem binarizeComm_syntacticDegree_le {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) : (binarizeComm f).syntacticDegree ≤ f.syntacticDegree :=
  binarizeWith_syntacticDegree_le _ hwf (subformula_abelianize_nonzero hnz)

/-- `binarizeComm` preserves `NoZeroGateComm`. -/
theorem binarizeComm_noZeroGateComm {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) : (binarizeComm f).NoZeroGateComm := by
  rw [noZeroGateComm_iff]
  intro g hg
  have hout := binarizeWith_eval_nonzero
    (FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F)) hwf
    (subformula_abelianize_nonzero hnz) g hg
  rwa [abelianize_evalNC] at hout

/-- `binarizeComm` preserves syntactic homogeneity and exact syntactic degree. -/
theorem binarizeComm_isSyntacticallyHomogeneous {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) (hhom : f.IsSyntacticallyHomogeneous) :
    (binarizeComm f).IsSyntacticallyHomogeneous ∧
      (binarizeComm f).syntacticDegree = f.syntacticDegree :=
  binarizeWith_isSyntacticallyHomogeneous _ hwf (subformula_abelianize_nonzero hnz) hhom

/-- `binarizeComm` preserves commutative monotonicity. -/
theorem binarizeComm_isMonotoneComm {f : AlgFormula F ι} (hwf : f.IsWellFormed)
    (hnz : f.NoZeroGateComm) (hm : f.IsMonotoneComm) : (binarizeComm f).IsMonotoneComm := by
  refine isMonotoneComm_of_evalComm_eq_of_monomials_subset hm (binarizeComm_evalComm hwf hnz)
    fun t ↦ ?_
  obtain ⟨t', ht'⟩ := binarizeWith_parseTree_word
    (FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F)) hwf
    (subformula_abelianize_nonzero hnz) t
  refine ⟨t', ?_⟩
  rw [ParseTree.monomial_eq_wordToMonomial, ParseTree.monomial_eq_wordToMonomial]
  exact congrArg wordToMonomial ht'

end Binarization

end AlgFormula

end PaperLib
