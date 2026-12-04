module

public import PaperLib.GroupTheory.Coxeter.ReflectionSubgroup
public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Basic
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.Subexpression
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Monodromic Coxeter Systems, Endoscopic Subgroups, and Block Groupoids

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`, and let `O` be a type of monodromy parameters equipped with a right `W`-action encoded via
`MulAction Wᵐᵒᵖ O`. This module establishes the foundational combinatorial and group-theoretic
structures of monodromic Coxeter systems:

* Right-action helpers (`CoxeterSystem.monAct`), morphism sets `CoxeterSystem.monodromyHom`, and
  stabilizer subgroups `CoxeterSystem.monodromyStab`.
* Left-starting alternating expressions `CoxeterSystem.altWord`.
* Monodromic step indices `CoxeterSystem.monodromicIndices`, block-minimal subexpressions and
  evaluations (`CoxeterSystem.blockMinSubexpr`, `CoxeterSystem.blockMinExpr`,
  `CoxeterSystem.blockMinEval`), and monodromic expression length
  `CoxeterSystem.monodromicExprLength`.
* Endoscopic reflection subgroups `CoxeterSystem.endoscopicSubgroup`, their canonical
  Dyer–Deodhar Coxeter systems (`CoxeterSystem.endoscopicCoxeterSystem`,
  `CoxeterSystem.endoscopicSimples`), and the monodromic length function
  `CoxeterSystem.monodromicLength`.
* Monodromy blocks `CoxeterSystem.MonodromyBlock` forming the block groupoid, block-minimal
  elements `CoxeterSystem.IsBlockMinimal`, endo-reduced expressions `CoxeterSystem.IsEndoReduced`,
  and endosimple expansions `CoxeterSystem.EndosimpleExpansion`.
* Monodromic subexpressions (`CoxeterSystem.IsMonodromicSubexpr`,
  `CoxeterSystem.MonodromicSubexpr`, `CoxeterSystem.MonodromicSubexprTo`) and light-leaves
  rigidifications `CoxeterSystem.LightLeavesRigidification`, together with universal non-vacuity
  and concrete examples.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

namespace CoxeterSystem

/-! ### Right action, monodromy morphisms, and stabilizers -/

section MonodromyAction

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- The right action of `w : W` on a monodromy parameter `L : O` via `MulOpposite.op w • L`. -/
def monAct (L : O) (w : W) : O :=
  MulOpposite.op w • L

theorem monAct_def (L : O) (w : W) : monAct L w = MulOpposite.op w • L := by rfl

@[simp, grind =]
theorem monAct_one (L : O) : monAct L (1 : W) = L := by simp [monAct_def]

@[simp, grind =]
theorem monAct_mul (L : O) (u v : W) : monAct L (u * v) = monAct (monAct L u) v := by
  simp [monAct_def, mul_smul]

@[simp]
theorem monAct_mul_inv (L : O) (w : W) : monAct (monAct L w) w⁻¹ = L := by
  rw [← monAct_mul, mul_inv_cancel, monAct_one]

@[simp]
theorem monAct_inv_mul (L : O) (w : W) : monAct (monAct L w⁻¹) w = L := by
  rw [← monAct_mul, inv_mul_cancel, monAct_one]

theorem monAct_eq_iff (L L' : O) (w : W) : monAct L w = L' ↔ L = monAct L' w⁻¹ :=
  ⟨by rintro rfl; simp, by rintro rfl; simp⟩

theorem monAct_wordProd_nil (L : O) : monAct L (cs.wordProd ([] : List B)) = L := by simp

@[simp]
theorem monAct_wordProd_cons (L : O) (s : B) (u : List B) :
    monAct L (cs.wordProd (s :: u)) = monAct (monAct L (cs.simple s)) (cs.wordProd u) := by
  simp [cs.wordProd_cons]

@[simp]
theorem monAct_wordProd_append (L : O) (u v : List B) :
    monAct L (cs.wordProd (u ++ v)) = monAct (monAct L (cs.wordProd u)) (cs.wordProd v) := by
  simp [cs.wordProd_append]

/-- The morphism set `{w ∈ W | L · w = L'}` carrying `L` to `L'` under the right action. -/
def monodromyHom (_ : CoxeterSystem M W) (L L' : O) : Set W :=
  {w : W | monAct L w = L'}

theorem monodromyHom_def (L L' : O) : cs.monodromyHom L L' = {w : W | monAct L w = L'} := by rfl

@[simp, grind =]
theorem mem_monodromyHom_iff (L L' : O) (w : W) : w ∈ cs.monodromyHom L L' ↔ monAct L w = L' := by
  rfl

theorem one_mem_monodromyHom (L : O) : (1 : W) ∈ cs.monodromyHom L L := by simp

theorem mul_mem_monodromyHom {L L' L'' : O} {u v : W}
    (hu : u ∈ cs.monodromyHom L L') (hv : v ∈ cs.monodromyHom L' L'') :
    u * v ∈ cs.monodromyHom L L'' := by
  simp only [mem_monodromyHom_iff] at hu hv ⊢; rw [monAct_mul, hu, hv]

theorem inv_mem_monodromyHom {L L' : O} {w : W} (hw : w ∈ cs.monodromyHom L L') :
    w⁻¹ ∈ cs.monodromyHom L' L := by
  simp only [mem_monodromyHom_iff] at hw ⊢; rw [← hw, monAct_mul_inv]

/-- The stabilizer subgroup `W_L = {w ∈ W | L · w = L}` of a monodromy parameter `L : O`. -/
def monodromyStab (L : O) : Subgroup W where
  carrier := cs.monodromyHom L L
  one_mem' := cs.one_mem_monodromyHom L
  mul_mem' hu hv := cs.mul_mem_monodromyHom hu hv
  inv_mem' hw := cs.inv_mem_monodromyHom hw

@[simp]
theorem coe_monodromyStab (L : O) : (cs.monodromyStab L : Set W) = cs.monodromyHom L L := by rfl

@[simp, grind =]
theorem mem_monodromyStab_iff (L : O) (w : W) : w ∈ cs.monodromyStab L ↔ monAct L w = L := by rfl

/-- Stabilizers along a `W`-orbit are conjugate in `W`. -/
theorem monodromyStab_monAct (L : O) (w : W) :
    cs.monodromyStab (monAct L w) = (cs.monodromyStab L).map (MulAut.conj w⁻¹ : W →* W) := by
  ext x
  simp only [mem_monodromyStab_iff, Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨w * x * w⁻¹, by rw [monAct_mul, monAct_mul, hx, monAct_mul_inv], ?_⟩
    change MulAut.conj w⁻¹ (w * x * w⁻¹) = x; simp [mul_assoc]
  · rintro ⟨y, hy, rfl⟩
    change monAct (monAct L w) (MulAut.conj w⁻¹ y) = monAct L w; simp [hy]

end MonodromyAction

/-! ### Left-starting alternating expressions -/

section AlternatingWords

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The left-starting alternating expression of length `k`, beginning with `s` and alternating
between `s` and `t`. -/
def altWord (s t : B) : ℕ → List B
  | 0 => []
  | k + 1 => s :: altWord t s k

@[simp, grind =]
theorem altWord_zero (s t : B) : altWord s t 0 = [] := by rfl

@[simp, grind =]
theorem altWord_succ (s t : B) (k : ℕ) : altWord s t (k + 1) = s :: altWord t s k := by rfl

theorem altWord_eq_leftAlternatingWord (s t : B) (k : ℕ) :
    altWord s t k = leftAlternatingWord s t k := by
  induction k generalizing s t with
  | zero => rw [altWord_zero, leftAlternatingWord_zero]
  | succ k ih => rw [altWord_succ, leftAlternatingWord_succ, ih]

@[simp, grind =]
theorem length_altWord (s t : B) (k : ℕ) : (altWord s t k).length = k := by
  rw [altWord_eq_leftAlternatingWord, length_leftAlternatingWord]

theorem altWord_succ_right (s t : B) (k : ℕ) :
    altWord s t (k + 1) = altWord s t k ++ [if Even k then s else t] := by
  rw [altWord_eq_leftAlternatingWord, altWord_eq_leftAlternatingWord,
    leftAlternatingWord_succ_right]

theorem altWord_take (s t : B) {k m : ℕ} (h : k ≤ m) :
    (altWord s t m).take k = altWord s t k := by
  induction k generalizing m s t with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [altWord_succ, List.take_succ_cons]
      rw [ih t s (Nat.le_of_succ_le_succ h)]

theorem wordProd_altWord_braid (cs : CoxeterSystem M W) (s t : B) :
    cs.wordProd (altWord s t (M s t)) = cs.wordProd (altWord t s (M s t)) := by
  rw [altWord_eq_leftAlternatingWord, altWord_eq_leftAlternatingWord,
    ← leftBraidWord_def, M.symmetric s t, ← leftBraidWord_def]
  exact cs.wordProd_leftBraidWord_eq s t

theorem isReduced_altWord_braid (cs : CoxeterSystem M W) (s t : B) :
    cs.IsReduced (altWord s t (M s t)) := by
  rw [altWord_eq_leftAlternatingWord, ← leftBraidWord_def]
  exact cs.isReduced_leftBraidWord s t

end AlternatingWords

/-! ### Monodromic step indices and block-minimal subexpressions -/

section MonodromicIndices

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- The finite set of monodromic step indices of an expression `w` starting at `L`, consisting of
all `i : Fin w.length` such that `L · w_{≤ i+1} = L · w_{≤ i}`. -/
noncomputable def monodromicIndices (L : O) (w : List B) : Finset (Fin w.length) := by
  classical
  exact Finset.univ.filter fun i ↦
    monAct L (cs.wordProd (w.take (i.val + 1))) = monAct L (cs.wordProd (w.take i.val))

theorem monodromicIndices_def (L : O) (w : List B) :
    cs.monodromicIndices L w =
      let _ := Classical.decEq O
      Finset.univ.filter fun i ↦
        monAct L (cs.wordProd (w.take (i.val + 1))) = monAct L (cs.wordProd (w.take i.val)) := by
  rfl

@[simp, grind =]
theorem mem_monodromicIndices_iff (L : O) (w : List B) (i : Fin w.length) :
    i ∈ cs.monodromicIndices L w ↔
      monAct L (cs.wordProd (w.take (i.val + 1))) = monAct L (cs.wordProd (w.take i.val)) := by
  classical
  simp [monodromicIndices_def]

/-- Characterization of monodromic indices via the `i`-th simple reflection acting on the
intermediate parameter. -/
theorem mem_monodromicIndices_iff_simple (L : O) (w : List B) (i : Fin w.length) :
    i ∈ cs.monodromicIndices L w ↔
      monAct (monAct L (cs.wordProd (w.take i.val))) (cs.simple w[i.val]) =
        monAct L (cs.wordProd (w.take i.val)) := by
  rw [mem_monodromicIndices_iff, List.take_add_one, List.getElem?_eq_getElem i.isLt,
    Option.toList_some, cs.wordProd_append, cs.wordProd_singleton, monAct_mul]

/-- Characterization of monodromic indices via prefix-conjugated reflections in the stabilizer. -/
theorem mem_monodromicIndices_iff_conj_mem_monodromyStab (L : O) (w : List B)
    (i : Fin w.length) :
    i ∈ cs.monodromicIndices L w ↔
      cs.wordProd (w.take i.val) * cs.simple w[i.val] * (cs.wordProd (w.take i.val))⁻¹ ∈
        cs.monodromyStab L := by
  rw [mem_monodromicIndices_iff_simple, mem_monodromyStab_iff, monAct_mul, monAct_mul]
  exact ⟨fun h ↦ by rw [h, monAct_mul_inv], fun h ↦ by
    calc monAct (monAct L (cs.wordProd (w.take i.val))) (cs.simple w[i.val])
        = monAct (monAct (monAct (monAct L (cs.wordProd (w.take i.val))) (cs.simple w[i.val]))
            (cs.wordProd (w.take i.val))⁻¹) (cs.wordProd (w.take i.val)) := by rw [monAct_inv_mul]
      _ = monAct L (cs.wordProd (w.take i.val)) := by rw [h]⟩

@[simp]
theorem monodromicIndices_nil (L : O) : cs.monodromicIndices L ([] : List B) = ∅ := by
  ext i; exact Fin.elim0 i

@[simp]
theorem mem_monodromicIndices_cons_zero (L : O) (s : B) (w : List B) :
    (0 : Fin (s :: w).length) ∈ cs.monodromicIndices L (s :: w) ↔ monAct L (cs.simple s) = L := by
  rw [mem_monodromicIndices_iff]; simp [List.take_succ_cons, cs.wordProd_singleton]

@[simp]
theorem mem_monodromicIndices_cons_succ (L : O) (s : B) (w : List B) (i : Fin w.length) :
    i.succ ∈ cs.monodromicIndices L (s :: w) ↔
      i ∈ cs.monodromicIndices (monAct L (cs.simple s)) w := by
  rw [mem_monodromicIndices_iff, mem_monodromicIndices_iff]
  simp [List.take_succ_cons, cs.wordProd_cons, monAct_mul]

/-- The block-minimal subexpression indicator of `w` at `L`: `false` on monodromic indices and
`true` otherwise. -/
noncomputable def blockMinSubexpr (L : O) (w : List B) : Fin w.length → Bool :=
  fun i ↦ decide (i ∉ cs.monodromicIndices L w)

theorem blockMinSubexpr_def (L : O) (w : List B) :
    cs.blockMinSubexpr L w = fun i ↦ decide (i ∉ cs.monodromicIndices L w) := by rfl

@[simp, grind =]
theorem blockMinSubexpr_apply (L : O) (w : List B) (i : Fin w.length) :
    cs.blockMinSubexpr L w i = decide (i ∉ cs.monodromicIndices L w) := by rfl

theorem blockMinSubexpr_eq_false_iff (L : O) (w : List B) (i : Fin w.length) :
    cs.blockMinSubexpr L w i = false ↔ i ∈ cs.monodromicIndices L w := by
  simp [blockMinSubexpr_apply]

theorem blockMinSubexpr_eq_true_iff (L : O) (w : List B) (i : Fin w.length) :
    cs.blockMinSubexpr L w i = true ↔ i ∉ cs.monodromicIndices L w := by
  simp [blockMinSubexpr_apply]

theorem blockMinSubexpr_cons_zero (L : O) (s : B) (w : List B) :
    cs.blockMinSubexpr L (s :: w) 0 =
      let _ := Classical.decEq O; decide (monAct L (cs.simple s) ≠ L) := by
  classical
  rw [blockMinSubexpr_apply]
  simp only [mem_monodromicIndices_cons_zero]

theorem blockMinSubexpr_cons_succ (L : O) (s : B) (w : List B) (i : Fin w.length) :
    cs.blockMinSubexpr L (s :: w) i.succ = cs.blockMinSubexpr (monAct L (cs.simple s)) w i := by
  rw [blockMinSubexpr_apply, blockMinSubexpr_apply]; simp only [mem_monodromicIndices_cons_succ]

/-- The block-minimal subexpression word obtained by deleting all monodromic steps of `w`. -/
noncomputable def blockMinExpr (L : O) (w : List B) : List B :=
  subexprWord w (cs.blockMinSubexpr L w)

theorem blockMinExpr_def (L : O) (w : List B) :
    cs.blockMinExpr L w = subexprWord w (cs.blockMinSubexpr L w) := by rfl

@[simp]
theorem blockMinExpr_nil (L : O) : cs.blockMinExpr L [] = [] := by simp [blockMinExpr_def]

theorem blockMinExpr_cons (L : O) (s : B) (w : List B) :
    cs.blockMinExpr L (s :: w) =
      let _ := Classical.decEq O
      if monAct L (cs.simple s) = L then cs.blockMinExpr (monAct L (cs.simple s)) w
      else s :: cs.blockMinExpr (monAct L (cs.simple s)) w := by
  classical
  have hcomp : cs.blockMinSubexpr L (s :: w) ∘ Fin.succ =
      cs.blockMinSubexpr (monAct L (cs.simple s)) w := by
    ext i; exact cs.blockMinSubexpr_cons_succ L s w i
  rw [blockMinExpr_def, subexprWord_cons, hcomp, blockMinSubexpr_cons_zero, ← blockMinExpr_def]
  by_cases h : monAct L (cs.simple s) = L <;> simp [h]

theorem blockMinExpr_sublist (L : O) (w : List B) : (cs.blockMinExpr L w).Sublist w :=
  subexprWord_sublist w (cs.blockMinSubexpr L w)

/-- The group element evaluated from `CoxeterSystem.blockMinExpr`. -/
noncomputable def blockMinEval (L : O) (w : List B) : W :=
  cs.wordProd (cs.blockMinExpr L w)

theorem blockMinEval_def (L : O) (w : List B) :
    cs.blockMinEval L w = cs.wordProd (cs.blockMinExpr L w) := by rfl

theorem blockMinEval_eq_subexprProd (L : O) (w : List B) :
    cs.blockMinEval L w = cs.subexprProd w (cs.blockMinSubexpr L w) := by
  rw [blockMinEval_def, blockMinExpr_def, subexprProd_def]

@[simp]
theorem blockMinEval_nil (L : O) : cs.blockMinEval L [] = 1 := by simp [blockMinEval_def]

theorem blockMinEval_cons (L : O) (s : B) (w : List B) :
    cs.blockMinEval L (s :: w) =
      let _ := Classical.decEq O
      if monAct L (cs.simple s) = L then cs.blockMinEval (monAct L (cs.simple s)) w
      else cs.simple s * cs.blockMinEval (monAct L (cs.simple s)) w := by
  classical
  rw [blockMinEval_def, blockMinExpr_cons]
  split_ifs <;> simp [blockMinEval_def, cs.wordProd_cons]

/-- `cs.blockMinEval L w` carries `L` to the same monodromy parameter as `cs.wordProd w`. -/
theorem monAct_blockMinEval (L : O) (w : List B) :
    monAct L (cs.blockMinEval L w) = monAct L (cs.wordProd w) := by
  induction w generalizing L with
  | nil => simp
  | cons s w ih =>
    classical
    rw [blockMinEval_cons]
    split_ifs with h
    · rw [h, ih L, monAct_wordProd_cons, h]
    · rw [monAct_mul, ih, monAct_wordProd_cons]

/-- The monodromic length of an expression `w` at `L`: the number of monodromic steps. -/
noncomputable def monodromicExprLength (L : O) (w : List B) : ℕ :=
  (cs.monodromicIndices L w).card

theorem monodromicExprLength_def (L : O) (w : List B) :
    cs.monodromicExprLength L w = (cs.monodromicIndices L w).card := by rfl

@[simp]
theorem monodromicExprLength_nil (L : O) : cs.monodromicExprLength L [] = 0 := by
  simp [monodromicExprLength_def]

theorem monodromicExprLength_le_length (L : O) (w : List B) :
    cs.monodromicExprLength L w ≤ w.length := by
  rw [monodromicExprLength_def]
  calc (cs.monodromicIndices L w).card
      ≤ (Finset.univ : Finset (Fin w.length)).card := Finset.card_le_univ _
    _ = w.length := by simp

theorem monodromicExprLength_cons (L : O) (s : B) (w : List B) :
    cs.monodromicExprLength L (s :: w) =
      (let _ := Classical.decEq O; if monAct L (cs.simple s) = L then 1 else 0) +
        cs.monodromicExprLength (monAct L (cs.simple s)) w := by
  classical
  simp only [monodromicExprLength_def]
  have hcard : ∀ {n : ℕ} (S : Finset (Fin n)),
      S.card = ∑ i : Fin n, if i ∈ S then 1 else 0 := fun S ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard, hcard]
  have hsum := Fin.sum_univ_succ (n := w.length)
    (fun i : Fin (w.length + 1) ↦ if i ∈ cs.monodromicIndices L (s :: w) then (1 : ℕ) else 0)
  have h0 : ((0 : Fin (w.length + 1)) ∈ cs.monodromicIndices L (s :: w)) ↔
      monAct L (cs.simple s) = L := cs.mem_monodromicIndices_cons_zero L s w
  rw [show (∑ i : Fin (s :: w).length, if i ∈ cs.monodromicIndices L (s :: w) then 1 else 0) =
      (∑ i : Fin (w.length + 1), if i ∈ cs.monodromicIndices L (s :: w) then 1 else 0) from rfl,
    hsum]
  simp only [h0, mem_monodromicIndices_cons_succ]

/-- The monodromic length and the length of the block-minimal expression sum to `w.length`. -/
theorem monodromicExprLength_add_length_blockMinExpr (L : O) (w : List B) :
    cs.monodromicExprLength L w + (cs.blockMinExpr L w).length = w.length := by
  induction w generalizing L with
  | nil => simp
  | cons s w ih =>
    classical
    rw [monodromicExprLength_cons, blockMinExpr_cons]
    split_ifs <;> have h := ih (monAct L (cs.simple s)) <;> simp <;> omega

end MonodromicIndices

/-! ### Endoscopic Coxeter subgroups and monodromic length -/

section EndoscopicSubgroup

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- The endoscopic reflection subgroup `W_L^∘` generated by all reflections stabilizing `L`. -/
def endoscopicSubgroup (L : O) : Subgroup W :=
  Subgroup.closure {r : W | cs.IsReflection r ∧ r ∈ cs.monodromyStab L}

theorem endoscopicSubgroup_def (L : O) :
    cs.endoscopicSubgroup L =
      Subgroup.closure {r : W | cs.IsReflection r ∧ r ∈ cs.monodromyStab L} := by rfl

theorem endoscopicSubgroup_le_monodromyStab (L : O) :
    cs.endoscopicSubgroup L ≤ cs.monodromyStab L :=
  (Subgroup.closure_le _).mpr fun _ h ↦ h.2

theorem monAct_of_mem_endoscopicSubgroup {L : O} {w : W}
    (hw : w ∈ cs.endoscopicSubgroup L) : monAct L w = L :=
  (cs.mem_monodromyStab_iff L w).mp (cs.endoscopicSubgroup_le_monodromyStab L hw)

theorem reflection_mem_endoscopicSubgroup_iff {L : O} {r : W} (hr : cs.IsReflection r) :
    r ∈ cs.endoscopicSubgroup L ↔ r ∈ cs.monodromyStab L :=
  ⟨fun h ↦ cs.endoscopicSubgroup_le_monodromyStab L h, fun h ↦ Subgroup.subset_closure ⟨hr, h⟩⟩

/-- `cs.endoscopicSubgroup L` is a reflection subgroup of `cs`. -/
theorem isReflectionSubgroup_endoscopicSubgroup (L : O) :
    cs.IsReflectionSubgroup (cs.endoscopicSubgroup L) :=
  cs.isReflectionSubgroup_iff_exists_subset.mpr
    ⟨{r : W | cs.IsReflection r ∧ r ∈ cs.monodromyStab L}, fun _ h ↦ h.1, rfl⟩

/-- Endoscopic subgroups along a `W`-orbit are conjugate in `W`. -/
theorem endoscopicSubgroup_monAct (L : O) (w : W) :
    cs.endoscopicSubgroup (monAct L w) =
      (cs.endoscopicSubgroup L).map (MulAut.conj w⁻¹ : W →* W) := by
  rw [endoscopicSubgroup_def, endoscopicSubgroup_def, MonoidHom.map_closure]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_monodromyStab_iff]
  constructor
  · rintro ⟨hr, hstab⟩
    refine ⟨w * r * w⁻¹, ⟨hr.conj w, by rw [monAct_mul, monAct_mul, hstab, monAct_mul_inv]⟩, ?_⟩
    change MulAut.conj w⁻¹ (w * r * w⁻¹) = r; simp [mul_assoc]
  · rintro ⟨t, ⟨ht, hstab⟩, rfl⟩
    change cs.IsReflection (MulAut.conj w⁻¹ t) ∧
      monAct (monAct L w) (MulAut.conj w⁻¹ t) = monAct L w
    exact ⟨by simpa using ht.conj w⁻¹, by simp [hstab]⟩

/-- `cs.endoscopicSubgroup L` is normalized by `cs.monodromyStab L`. -/
theorem conj_mem_endoscopicSubgroup_of_mem_monodromyStab {L : O} {u w : W}
    (hu : u ∈ cs.endoscopicSubgroup L) (hw : w ∈ cs.monodromyStab L) :
    w * u * w⁻¹ ∈ cs.endoscopicSubgroup L := by
  have hstab : monAct L w⁻¹ = L :=
    (cs.mem_monodromyStab_iff L w⁻¹).mp ((cs.monodromyStab L).inv_mem hw)
  have h := cs.endoscopicSubgroup_monAct L w⁻¹
  rw [hstab] at h; rw [h]
  exact ⟨u, hu, by simp [MulAut.conj_apply]⟩

/-- The canonical Dyer–Deodhar Coxeter system on `cs.endoscopicSubgroup L`. -/
noncomputable def endoscopicCoxeterSystem (L : O) :
    CoxeterSystem (cs.reflectionSubgroupMatrix (cs.endoscopicSubgroup L))
      (cs.endoscopicSubgroup L) :=
  cs.reflectionSubgroupSystem (cs.isReflectionSubgroup_endoscopicSubgroup L)

theorem endoscopicCoxeterSystem_def (L : O) :
    cs.endoscopicCoxeterSystem L =
      cs.reflectionSubgroupSystem (cs.isReflectionSubgroup_endoscopicSubgroup L) := by rfl

/-- The canonical endosimple reflection generating set `S_L^∘` of `W_L^∘`. -/
abbrev endoscopicSimples (L : O) : Set W :=
  cs.canonicalGenerators (cs.endoscopicSubgroup L)

theorem mem_endoscopicSimples_iff (L : O) (t : W) :
    t ∈ cs.endoscopicSimples L ↔
      cs.IsReflection t ∧ t ∈ cs.endoscopicSubgroup L ∧
        cs.subLeftInversions (cs.endoscopicSubgroup L) t = {t} :=
  cs.mem_canonicalGenerators

theorem closure_endoscopicSimples (L : O) :
    Subgroup.closure (cs.endoscopicSimples L) = cs.endoscopicSubgroup L :=
  cs.closure_canonicalGenerators_eq (cs.isReflectionSubgroup_endoscopicSubgroup L)

@[simp]
theorem endoscopicCoxeterSystem_simple (L : O) (s : cs.endoscopicSimples L) :
    ((cs.endoscopicCoxeterSystem L).simple s : W) = s.1 :=
  cs.reflectionSubgroupSystem_simple (cs.isReflectionSubgroup_endoscopicSubgroup L) s

@[simp]
theorem endoscopicCoxeterSystem_wordProd (L : O) (ω : List (cs.endoscopicSimples L)) :
    ((cs.endoscopicCoxeterSystem L).wordProd ω : W) = (ω.map Subtype.val).prod :=
  cs.reflectionSubgroupSystem_wordProd (cs.isReflectionSubgroup_endoscopicSubgroup L) ω

theorem endoscopicCoxeterSystem_length (L : O) (w : cs.endoscopicSubgroup L) :
    (cs.endoscopicCoxeterSystem L).length w =
      (cs.subLeftInversions (cs.endoscopicSubgroup L) w.1).ncard :=
  cs.reflectionSubgroupSystem_length (cs.isReflectionSubgroup_endoscopicSubgroup L) w

theorem endoscopicCoxeterSystem_isReflection_iff (L : O) (t : cs.endoscopicSubgroup L) :
    (cs.endoscopicCoxeterSystem L).IsReflection t ↔ cs.IsReflection t.1 :=
  cs.reflectionSubgroupSystem_isReflection_iff (cs.isReflectionSubgroup_endoscopicSubgroup L) t

/-- The monodromic length of `w : W` at `L`, defined as the infimum of `monodromicExprLength L u`
over all reduced expressions `u` of `w`. -/
noncomputable def monodromicLength (L : O) (w : W) : ℕ :=
  sInf {n : ℕ | ∃ u : List B, cs.IsReduced u ∧ cs.wordProd u = w ∧
    cs.monodromicExprLength L u = n}

theorem monodromicLength_def (L : O) (w : W) :
    cs.monodromicLength L w =
      sInf {n : ℕ | ∃ u : List B, cs.IsReduced u ∧ cs.wordProd u = w ∧
        cs.monodromicExprLength L u = n} := by rfl

theorem monodromicLength_le_monodromicExprLength {L : O} {w : W} {u : List B}
    (hu : cs.IsReduced u) (hw : cs.wordProd u = w) :
    cs.monodromicLength L w ≤ cs.monodromicExprLength L u :=
  Nat.sInf_le ⟨u, hu, hw, rfl⟩

theorem exists_isReduced_monodromicExprLength_eq (L : O) (w : W) :
    ∃ u : List B, cs.IsReduced u ∧ cs.wordProd u = w ∧
      cs.monodromicExprLength L u = cs.monodromicLength L w := by
  obtain ⟨u₀, hu₀, hw₀⟩ := cs.exists_isReduced w
  have hne : {n : ℕ | ∃ u : List B, cs.IsReduced u ∧ cs.wordProd u = w ∧
      cs.monodromicExprLength L u = n}.Nonempty :=
    ⟨cs.monodromicExprLength L u₀, u₀, hu₀, hw₀.symm, rfl⟩
  exact Nat.sInf_mem hne

theorem monodromicLength_le_length (L : O) (w : W) : cs.monodromicLength L w ≤ cs.length w := by
  obtain ⟨u, hu, hw⟩ := cs.exists_isReduced w
  calc cs.monodromicLength L w
      ≤ cs.monodromicExprLength L u := cs.monodromicLength_le_monodromicExprLength hu hw.symm
    _ ≤ u.length := cs.monodromicExprLength_le_length L u
    _ = cs.length w := by rw [← hu, ← hw]

@[simp]
theorem monodromicLength_one (L : O) : cs.monodromicLength L (1 : W) = 0 :=
  Nat.eq_zero_of_le_zero <| by simpa [cs.length_one] using cs.monodromicLength_le_length L (1 : W)

theorem monodromicLength_simple (L : O) (s : B) :
    cs.monodromicLength L (cs.simple s) =
      let _ := Classical.decEq O; if monAct L (cs.simple s) = L then 1 else 0 := by
  classical
  have hsingle : cs.monodromicExprLength L [s] = if monAct L (cs.simple s) = L then 1 else 0 := by
    simp [monodromicExprLength_cons]
  obtain ⟨u, hu, hw, hlen⟩ := cs.exists_isReduced_monodromicExprLength_eq L (cs.simple s)
  have hu_len : u.length = 1 := by rw [← hu, hw, cs.length_simple]
  rcases List.length_eq_one_iff.mp hu_len with ⟨t, rfl⟩
  have hst : t = s := cs.simple_injective (by simpa [cs.wordProd_singleton] using hw)
  subst hst; rw [← hlen, hsingle]

end EndoscopicSubgroup

/-! ### Monodromy blocks, block groupoid, endo-reduced words, and endosimple expansions -/

section MonodromyBlocks

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- Equivalence relation placing `w₁, w₂ : W` in the same monodromy block at `L` iff
`w₁ * w₂⁻¹ ∈ cs.endoscopicSubgroup L`. -/
def SameMonodromyBlock (L : O) (w₁ w₂ : W) : Prop :=
  w₁ * w₂⁻¹ ∈ cs.endoscopicSubgroup L

theorem sameMonodromyBlock_def (L : O) (w₁ w₂ : W) :
    cs.SameMonodromyBlock L w₁ w₂ = (w₁ * w₂⁻¹ ∈ cs.endoscopicSubgroup L) := by rfl

@[simp, grind =]
theorem sameMonodromyBlock_iff (L : O) (w₁ w₂ : W) :
    cs.SameMonodromyBlock L w₁ w₂ ↔ w₁ * w₂⁻¹ ∈ cs.endoscopicSubgroup L := by rfl

theorem sameMonodromyBlock_refl (L : O) (w : W) : cs.SameMonodromyBlock L w w := by
  simp [sameMonodromyBlock_iff]

theorem sameMonodromyBlock_symm {L : O} {w₁ w₂ : W} (h : cs.SameMonodromyBlock L w₁ w₂) :
    cs.SameMonodromyBlock L w₂ w₁ := by
  rw [sameMonodromyBlock_iff] at h ⊢
  simpa [mul_inv_rev] using (cs.endoscopicSubgroup L).inv_mem h

theorem sameMonodromyBlock_trans {L : O} {w₁ w₂ w₃ : W}
    (h₁ : cs.SameMonodromyBlock L w₁ w₂) (h₂ : cs.SameMonodromyBlock L w₂ w₃) :
    cs.SameMonodromyBlock L w₁ w₃ := by
  rw [sameMonodromyBlock_iff] at h₁ h₂ ⊢
  simpa [mul_assoc] using (cs.endoscopicSubgroup L).mul_mem h₁ h₂

theorem equivalence_sameMonodromyBlock (L : O) : Equivalence (cs.SameMonodromyBlock L) :=
  ⟨cs.sameMonodromyBlock_refl L, fun h ↦ cs.sameMonodromyBlock_symm h,
    fun h₁ h₂ ↦ cs.sameMonodromyBlock_trans h₁ h₂⟩

theorem SameMonodromyBlock.monAct_eq {cs : CoxeterSystem M W} {L : O} {w₁ w₂ : W}
    (h : cs.SameMonodromyBlock L w₁ w₂) : monAct L w₁ = monAct L w₂ := by
  have hfix := cs.monAct_of_mem_endoscopicSubgroup h
  calc monAct L w₁ = monAct L (w₁ * w₂⁻¹ * w₂) := by group
    _ = monAct (monAct L (w₁ * w₂⁻¹)) w₂ := monAct_mul L (w₁ * w₂⁻¹) w₂
    _ = monAct L w₂ := by rw [hfix]

theorem SameMonodromyBlock.mem_monodromyHom_iff {cs : CoxeterSystem M W} {L L' : O} {w₁ w₂ : W}
    (h : cs.SameMonodromyBlock L w₁ w₂) :
    w₁ ∈ cs.monodromyHom L L' ↔ w₂ ∈ cs.monodromyHom L L' := by
  rw [cs.mem_monodromyHom_iff, cs.mem_monodromyHom_iff, h.monAct_eq]

/-- Setoid on `{w : W // w ∈ cs.monodromyHom L L'}` induced by `SameMonodromyBlock`. -/
@[expose] def sameMonodromyBlockSetoid (L L' : O) : Setoid {w : W // w ∈ cs.monodromyHom L L'} where
  r x y := cs.SameMonodromyBlock L x.1 y.1
  iseqv := ⟨fun x ↦ cs.sameMonodromyBlock_refl L x.1, fun h ↦ cs.sameMonodromyBlock_symm h,
    fun h₁ h₂ ↦ cs.sameMonodromyBlock_trans h₁ h₂⟩

@[simp]
theorem sameMonodromyBlockSetoid_r {L L' : O} (x y : {w : W // w ∈ cs.monodromyHom L L'}) :
    (cs.sameMonodromyBlockSetoid L L').r x y ↔ cs.SameMonodromyBlock L x.1 y.1 :=
  Iff.rfl

/-- The set of monodromy blocks from `L` to `L'`, as the quotient by right cosets of `W_L^∘`. -/
@[expose] def MonodromyBlock (L L' : O) : Type _ :=
  Quotient (cs.sameMonodromyBlockSetoid L L')

/-- The monodromy block represented by `w ∈ cs.monodromyHom L L'`. -/
@[expose] def blockOfElem (L L' : O) (w : W) (hw : w ∈ cs.monodromyHom L L') :
    cs.MonodromyBlock L L' :=
  Quotient.mk (cs.sameMonodromyBlockSetoid L L') ⟨w, hw⟩

theorem blockOfElem_def (L L' : O) (w : W) (hw : w ∈ cs.monodromyHom L L') :
    cs.blockOfElem L L' w hw = Quotient.mk (cs.sameMonodromyBlockSetoid L L') ⟨w, hw⟩ := by
  rfl

/-- Descend a map on `{w : W // w ∈ cs.monodromyHom L L'}` to `cs.MonodromyBlock L L'`. -/
@[expose] def blockLift {α : Sort*} {L L' : O}
    (f : ∀ w : W, w ∈ cs.monodromyHom L L' → α)
    (hf : ∀ {w₁ w₂ : W} (hw₁ : w₁ ∈ cs.monodromyHom L L') (hw₂ : w₂ ∈ cs.monodromyHom L L'),
      cs.SameMonodromyBlock L w₁ w₂ → f w₁ hw₁ = f w₂ hw₂) :
    cs.MonodromyBlock L L' → α :=
  Quotient.lift (fun x ↦ f x.1 x.2) (fun x y h ↦ hf x.2 y.2 h)

@[simp]
theorem blockLift_blockOfElem {α : Sort*} {L L' : O}
    (f : ∀ w : W, w ∈ cs.monodromyHom L L' → α)
    (hf : ∀ {w₁ w₂ : W} (hw₁ : w₁ ∈ cs.monodromyHom L L') (hw₂ : w₂ ∈ cs.monodromyHom L L'),
      cs.SameMonodromyBlock L w₁ w₂ → f w₁ hw₁ = f w₂ hw₂)
    (w : W) (hw : w ∈ cs.monodromyHom L L') :
    cs.blockLift f hf (cs.blockOfElem L L' w hw) = f w hw := by
  rfl

/-- Descend a binary map on composable monodromy homs to monodromy blocks. -/
@[expose] def blockLift₂ {α : Sort*} {L L' L'' : O}
    (f : ∀ u : W, u ∈ cs.monodromyHom L L' → ∀ v : W, v ∈ cs.monodromyHom L' L'' → α)
    (hf : ∀ {u₁ u₂ : W} (hu₁ : u₁ ∈ cs.monodromyHom L L') (hu₂ : u₂ ∈ cs.monodromyHom L L')
      {v₁ v₂ : W} (hv₁ : v₁ ∈ cs.monodromyHom L' L'') (hv₂ : v₂ ∈ cs.monodromyHom L' L''),
      cs.SameMonodromyBlock L u₁ u₂ → cs.SameMonodromyBlock L' v₁ v₂ →
        f u₁ hu₁ v₁ hv₁ = f u₂ hu₂ v₂ hv₂) :
    cs.MonodromyBlock L L' → cs.MonodromyBlock L' L'' → α :=
  Quotient.lift₂ (fun x y ↦ f x.1 x.2 y.1 y.2)
    (fun x₁ y₁ x₂ y₂ hx hy ↦ hf x₁.2 x₂.2 y₁.2 y₂.2 hx hy)

@[simp]
theorem blockLift₂_blockOfElem {α : Sort*} {L L' L'' : O}
    (f : ∀ u : W, u ∈ cs.monodromyHom L L' → ∀ v : W, v ∈ cs.monodromyHom L' L'' → α)
    (hf : ∀ {u₁ u₂ : W} (hu₁ : u₁ ∈ cs.monodromyHom L L') (hu₂ : u₂ ∈ cs.monodromyHom L L')
      {v₁ v₂ : W} (hv₁ : v₁ ∈ cs.monodromyHom L' L'') (hv₂ : v₂ ∈ cs.monodromyHom L' L''),
      cs.SameMonodromyBlock L u₁ u₂ → cs.SameMonodromyBlock L' v₁ v₂ →
        f u₁ hu₁ v₁ hv₁ = f u₂ hu₂ v₂ hv₂)
    (u : W) (hu : u ∈ cs.monodromyHom L L') (v : W) (hv : v ∈ cs.monodromyHom L' L'') :
    cs.blockLift₂ f hf (cs.blockOfElem L L' u hu) (cs.blockOfElem L' L'' v hv) =
      f u hu v hv := by
  rfl

@[simp]
theorem blockOfElem_eq_iff {L L' : O} {w₁ w₂ : W}
    (hw₁ : w₁ ∈ cs.monodromyHom L L') (hw₂ : w₂ ∈ cs.monodromyHom L L') :
    cs.blockOfElem L L' w₁ hw₁ = cs.blockOfElem L L' w₂ hw₂ ↔ cs.SameMonodromyBlock L w₁ w₂ :=
  Quotient.eq (r := cs.sameMonodromyBlockSetoid L L')

theorem exists_blockOfElem {L L' : O} (β : cs.MonodromyBlock L L') :
    ∃ (w : W) (hw : w ∈ cs.monodromyHom L L'), cs.blockOfElem L L' w hw = β := by
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep β; exact ⟨w, hw, rfl⟩

/-- The subset of `W` comprising all elements belonging to the monodromy block `β`. -/
def blockCarrier {L L' : O} (β : cs.MonodromyBlock L L') : Set W :=
  {w : W | ∃ hw : w ∈ cs.monodromyHom L L', cs.blockOfElem L L' w hw = β}

theorem blockCarrier_def {L L' : O} (β : cs.MonodromyBlock L L') :
    cs.blockCarrier β =
      {w : W | ∃ hw : w ∈ cs.monodromyHom L L', cs.blockOfElem L L' w hw = β} := by rfl

theorem mem_blockCarrier_iff {L L' : O} (β : cs.MonodromyBlock L L') (w : W) :
    w ∈ cs.blockCarrier β ↔
      ∃ hw : w ∈ cs.monodromyHom L L', cs.blockOfElem L L' w hw = β := by rfl

@[simp]
theorem mem_blockCarrier_blockOfElem_iff {L L' : O} {w x : W} (hw : w ∈ cs.monodromyHom L L') :
    x ∈ cs.blockCarrier (cs.blockOfElem L L' w hw) ↔ cs.SameMonodromyBlock L x w := by
  refine ⟨fun ⟨hx, heq⟩ ↦ (cs.blockOfElem_eq_iff hx hw).mp heq, fun hsame ↦ ?_⟩
  have hx : x ∈ cs.monodromyHom L L' := hsame.mem_monodromyHom_iff.mpr hw
  exact ⟨hx, (cs.blockOfElem_eq_iff hx hw).mpr hsame⟩

theorem blockCarrier_nonempty {L L' : O} (β : cs.MonodromyBlock L L') :
    (cs.blockCarrier β).Nonempty := by
  obtain ⟨w, hw, rfl⟩ := cs.exists_blockOfElem β; exact ⟨w, hw, rfl⟩

theorem blockCarrier_subset_monodromyHom {L L' : O} (β : cs.MonodromyBlock L L') :
    cs.blockCarrier β ⊆ cs.monodromyHom L L' := fun _ ⟨hw, _⟩ ↦ hw

/-- The neutral monodromy block at `L`, represented by `1 : W`. -/
def neutralBlock (L : O) : cs.MonodromyBlock L L :=
  cs.blockOfElem L L 1 (cs.one_mem_monodromyHom L)

theorem neutralBlock_def (L : O) :
    cs.neutralBlock L = cs.blockOfElem L L 1 (cs.one_mem_monodromyHom L) := by rfl

@[simp]
theorem blockCarrier_neutralBlock (L : O) :
    cs.blockCarrier (cs.neutralBlock L) = (cs.endoscopicSubgroup L : Set W) := by
  ext w; simp [neutralBlock_def, sameMonodromyBlock_iff]

/-- Compatibility of `SameMonodromyBlock` with multiplication of composable elements. -/
theorem sameMonodromyBlock_mul {L L' : O} {w₁ w₁' w₂ w₂' : W}
    (hw₁ : w₁ ∈ cs.monodromyHom L L')
    (h₁ : cs.SameMonodromyBlock L w₁ w₁') (h₂ : cs.SameMonodromyBlock L' w₂ w₂') :
    cs.SameMonodromyBlock L (w₁ * w₂) (w₁' * w₂') := by
  rw [sameMonodromyBlock_iff] at h₁ h₂ ⊢
  have hconj : w₁ * (w₂ * w₂'⁻¹) * w₁⁻¹ ∈ cs.endoscopicSubgroup L := by
    have hL' : L' = monAct L w₁ := ((cs.mem_monodromyHom_iff L L' w₁).mp hw₁).symm
    rw [hL', cs.endoscopicSubgroup_monAct L w₁] at h₂
    obtain ⟨u, hu, hu_eq⟩ := h₂
    have hu_eq' : w₁⁻¹ * u * w₁ = w₂ * w₂'⁻¹ := by simpa [MulAut.conj_apply] using hu_eq
    have heq : w₁ * (w₂ * w₂'⁻¹) * w₁⁻¹ = u := by rw [← hu_eq']; group
    rwa [heq]
  have hid : w₁ * (w₂ * w₂'⁻¹) * w₁⁻¹ * (w₁ * w₁'⁻¹) = w₁ * w₂ * (w₁' * w₂')⁻¹ := by group
  rw [← hid]
  exact (cs.endoscopicSubgroup L).mul_mem hconj h₁

/-- Compatibility of `SameMonodromyBlock` with inversion. -/
theorem sameMonodromyBlock_inv {L L' : O} {w₁ w₂ : W}
    (hw₁ : w₁ ∈ cs.monodromyHom L L') (h : cs.SameMonodromyBlock L w₁ w₂) :
    cs.SameMonodromyBlock L' w₁⁻¹ w₂⁻¹ := by
  rw [sameMonodromyBlock_iff] at h ⊢
  have hL' : L' = monAct L w₁ := ((cs.mem_monodromyHom_iff L L' w₁).mp hw₁).symm
  rw [hL', cs.endoscopicSubgroup_monAct L w₁]
  refine ⟨w₂ * w₁⁻¹, cs.sameMonodromyBlock_symm h, ?_⟩
  change MulAut.conj w₁⁻¹ (w₂ * w₁⁻¹) = w₁⁻¹ * (w₂⁻¹)⁻¹
  simp only [MulAut.conj_apply, inv_inv]; group

/-- Composition of monodromy blocks in the block groupoid. -/
@[expose] def blockMul {L L' L'' : O} :
    cs.MonodromyBlock L L' → cs.MonodromyBlock L' L'' → cs.MonodromyBlock L L'' :=
  Quotient.lift₂
    (fun x y ↦ cs.blockOfElem L L'' (x.1 * y.1) (cs.mul_mem_monodromyHom x.2 y.2))
    (fun x₁ _ _ _ hx hy ↦ (cs.blockOfElem_eq_iff _ _).mpr
      (cs.sameMonodromyBlock_mul x₁.2 hx hy))

theorem blockMul_def {L L' L'' : O} :
    (cs.blockMul (L := L) (L' := L') (L'' := L'')) =
      Quotient.lift₂
        (fun x y ↦ cs.blockOfElem L L'' (x.1 * y.1) (cs.mul_mem_monodromyHom x.2 y.2))
        (fun x₁ _ _ _ hx hy ↦ (cs.blockOfElem_eq_iff _ _).mpr
          (cs.sameMonodromyBlock_mul x₁.2 hx hy)) := by
  rfl

/-- Inversion of monodromy blocks in the block groupoid. -/
@[expose] def blockInv {L L' : O} : cs.MonodromyBlock L L' → cs.MonodromyBlock L' L :=
  Quotient.lift (fun x ↦ cs.blockOfElem L' L x.1⁻¹ (cs.inv_mem_monodromyHom x.2))
    (fun x₁ _ hx ↦ (cs.blockOfElem_eq_iff _ _).mpr (cs.sameMonodromyBlock_inv x₁.2 hx))

theorem blockInv_def {L L' : O} :
    (cs.blockInv (L := L) (L' := L')) =
      Quotient.lift (fun x ↦ cs.blockOfElem L' L x.1⁻¹ (cs.inv_mem_monodromyHom x.2))
        (fun x₁ _ hx ↦ (cs.blockOfElem_eq_iff _ _).mpr (cs.sameMonodromyBlock_inv x₁.2 hx)) := by
  rfl

@[simp]
theorem blockMul_blockOfElem {L L' L'' : O} {u v : W}
    (hu : u ∈ cs.monodromyHom L L') (hv : v ∈ cs.monodromyHom L' L'') :
    cs.blockMul (cs.blockOfElem L L' u hu) (cs.blockOfElem L' L'' v hv) =
      cs.blockOfElem L L'' (u * v) (cs.mul_mem_monodromyHom hu hv) := by rfl

@[simp]
theorem blockInv_blockOfElem {L L' : O} {w : W} (hw : w ∈ cs.monodromyHom L L') :
    cs.blockInv (cs.blockOfElem L L' w hw) =
      cs.blockOfElem L' L w⁻¹ (cs.inv_mem_monodromyHom hw) := by rfl

@[simp]
theorem blockMul_assoc {L₁ L₂ L₃ L₄ : O} (β₁ : cs.MonodromyBlock L₁ L₂)
    (β₂ : cs.MonodromyBlock L₂ L₃) (β₃ : cs.MonodromyBlock L₃ L₄) :
    cs.blockMul (cs.blockMul β₁ β₂) β₃ = cs.blockMul β₁ (cs.blockMul β₂ β₃) := by
  obtain ⟨_, _, rfl⟩ := cs.exists_blockOfElem β₁
  obtain ⟨_, _, rfl⟩ := cs.exists_blockOfElem β₂
  obtain ⟨_, _, rfl⟩ := cs.exists_blockOfElem β₃
  simp [mul_assoc]

@[simp]
theorem neutralBlock_blockMul {L L' : O} (β : cs.MonodromyBlock L L') :
    cs.blockMul (cs.neutralBlock L) β = β := by
  obtain ⟨_, _, rfl⟩ := cs.exists_blockOfElem β; simp [neutralBlock_def]

@[simp]
theorem blockMul_neutralBlock {L L' : O} (β : cs.MonodromyBlock L L') :
    cs.blockMul β (cs.neutralBlock L') = β := by
  obtain ⟨_, _, rfl⟩ := cs.exists_blockOfElem β; simp [neutralBlock_def]

@[simp]
theorem blockMul_blockInv {L L' : O} (β : cs.MonodromyBlock L L') :
    cs.blockMul β (cs.blockInv β) = cs.neutralBlock L := by
  obtain ⟨_, _, rfl⟩ := cs.exists_blockOfElem β; simp [neutralBlock_def]

@[simp]
theorem blockInv_blockMul {L L' : O} (β : cs.MonodromyBlock L L') :
    cs.blockMul (cs.blockInv β) β = cs.neutralBlock L' := by
  obtain ⟨_, _, rfl⟩ := cs.exists_blockOfElem β; simp [neutralBlock_def]

@[simp]
theorem blockInv_blockInv {L L' : O} (β : cs.MonodromyBlock L L') :
    cs.blockInv (cs.blockInv β) = β := by
  obtain ⟨_, _, rfl⟩ := cs.exists_blockOfElem β; simp

/-- An element `w : W` is block-minimal for `L : O` if its monodromic length at `L` is zero. -/
def IsBlockMinimal (L : O) (w : W) : Prop :=
  cs.monodromicLength L w = 0

theorem isBlockMinimal_def (L : O) (w : W) :
    cs.IsBlockMinimal L w = (cs.monodromicLength L w = 0) := by rfl

@[simp, grind =]
theorem isBlockMinimal_iff (L : O) (w : W) :
    cs.IsBlockMinimal L w ↔ cs.monodromicLength L w = 0 := by rfl

theorem isBlockMinimal_one (L : O) : cs.IsBlockMinimal L (1 : W) := cs.monodromicLength_one L

/-- An expression `u : List B` is endo-reduced at `L` if `cs.wordProd u ∈ cs.endoscopicSubgroup L`
and `cs.monodromicExprLength L u = cs.monodromicLength L (cs.wordProd u)`. -/
def IsEndoReduced (L : O) (u : List B) : Prop :=
  cs.wordProd u ∈ cs.endoscopicSubgroup L ∧
    cs.monodromicExprLength L u = cs.monodromicLength L (cs.wordProd u)

theorem isEndoReduced_def (L : O) (u : List B) :
    cs.IsEndoReduced L u =
      (cs.wordProd u ∈ cs.endoscopicSubgroup L ∧
        cs.monodromicExprLength L u = cs.monodromicLength L (cs.wordProd u)) := by rfl

@[simp, grind =]
theorem isEndoReduced_iff (L : O) (u : List B) :
    cs.IsEndoReduced L u ↔
      cs.wordProd u ∈ cs.endoscopicSubgroup L ∧
        cs.monodromicExprLength L u = cs.monodromicLength L (cs.wordProd u) := by rfl

theorem isEndoReduced_nil (L : O) : cs.IsEndoReduced L ([] : List B) := by
  simp [isEndoReduced_iff]

/-- An endosimple expansion for `L : O`, assigning to each endosimple reflection `s ∈ S_L^∘` an
endo-reduced expression in `W` evaluating to `s`. -/
structure EndosimpleExpansion (L : O) where
  /-- Chosen expression in `W` expanding each endosimple reflection. -/
  expand : cs.endoscopicSimples L → List B
  /-- Each expansion evaluates to the corresponding endosimple reflection. -/
  wordProd_expand : ∀ s : cs.endoscopicSimples L, cs.wordProd (expand s) = s.1
  /-- Each expansion is endo-reduced at `L`. -/
  isEndoReduced_expand : ∀ s : cs.endoscopicSimples L, cs.IsEndoReduced L (expand s)

/-- Monoid extension of an endosimple expansion to expressions in `S_L^∘`. -/
def EndosimpleExpansion.expandWord {cs : CoxeterSystem M W} {L : O}
    (ι : cs.EndosimpleExpansion L) (ω : List (cs.endoscopicSimples L)) : List B :=
  ω.flatMap ι.expand

theorem EndosimpleExpansion.expandWord_def {cs : CoxeterSystem M W} {L : O}
    (ι : cs.EndosimpleExpansion L) (ω : List (cs.endoscopicSimples L)) :
    ι.expandWord ω = ω.flatMap ι.expand := by rfl

@[simp]
theorem EndosimpleExpansion.expandWord_nil {cs : CoxeterSystem M W} {L : O}
    (ι : cs.EndosimpleExpansion L) : ι.expandWord [] = [] := by rfl

@[simp]
theorem EndosimpleExpansion.expandWord_cons {cs : CoxeterSystem M W} {L : O}
    (ι : cs.EndosimpleExpansion L) (s : cs.endoscopicSimples L)
    (ω : List (cs.endoscopicSimples L)) :
    ι.expandWord (s :: ω) = ι.expand s ++ ι.expandWord ω := by rfl

@[simp]
theorem EndosimpleExpansion.expandWord_append {cs : CoxeterSystem M W} {L : O}
    (ι : cs.EndosimpleExpansion L) (ω₁ ω₂ : List (cs.endoscopicSimples L)) :
    ι.expandWord (ω₁ ++ ω₂) = ι.expandWord ω₁ ++ ι.expandWord ω₂ :=
  List.flatMap_append

theorem EndosimpleExpansion.wordProd_expandWord {cs : CoxeterSystem M W} {L : O}
    (ι : cs.EndosimpleExpansion L) (ω : List (cs.endoscopicSimples L)) :
    cs.wordProd (ι.expandWord ω) = ((cs.endoscopicCoxeterSystem L).wordProd ω : W) := by
  induction ω with
  | nil => simp
  | cons s ω ih =>
    rw [expandWord_cons, cs.wordProd_append, ι.wordProd_expand, ih,
      endoscopicCoxeterSystem_wordProd, endoscopicCoxeterSystem_wordProd,
      List.map_cons, List.prod_cons]

/-- Every monodromy parameter `L : O` admits an endosimple expansion. -/
theorem EndosimpleExpansion.nonempty (L : O) : Nonempty (cs.EndosimpleExpansion L) := by
  refine ⟨⟨fun s ↦ (cs.exists_isReduced_monodromicExprLength_eq L s.1).choose,
    fun s ↦ (cs.exists_isReduced_monodromicExprLength_eq L s.1).choose_spec.2.1, fun s ↦ ?_⟩⟩
  have hspec := (cs.exists_isReduced_monodromicExprLength_eq L s.1).choose_spec
  rw [isEndoReduced_iff, hspec.2.1]
  exact ⟨((cs.mem_endoscopicSimples_iff L s.1).mp s.2).2.1, hspec.2.2⟩

end MonodromyBlocks

/-! ### Monodromic subexpressions and light-leaves rigidifications -/

section MonodromicSubexpressions

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- A subexpression `e` of `w` is `L`-monodromic if `e i = true` whenever
`i ∉ cs.monodromicIndices L w`. -/
def IsMonodromicSubexpr (L : O) (w : List B) (e : Fin w.length → Bool) : Prop :=
  ∀ i : Fin w.length, i ∉ cs.monodromicIndices L w → e i = true

theorem isMonodromicSubexpr_def (L : O) (w : List B) (e : Fin w.length → Bool) :
    cs.IsMonodromicSubexpr L w e =
      (∀ i : Fin w.length, i ∉ cs.monodromicIndices L w → e i = true) := by rfl

@[simp, grind =]
theorem isMonodromicSubexpr_iff (L : O) (w : List B) (e : Fin w.length → Bool) :
    cs.IsMonodromicSubexpr L w e ↔
      ∀ i : Fin w.length, i ∉ cs.monodromicIndices L w → e i = true := by rfl

theorem isMonodromicSubexpr_true (L : O) (w : List B) :
    cs.IsMonodromicSubexpr L w (fun _ ↦ true) := fun _ _ ↦ rfl

theorem isMonodromicSubexpr_blockMinSubexpr (L : O) (w : List B) :
    cs.IsMonodromicSubexpr L w (cs.blockMinSubexpr L w) := fun _ hi ↦ by simp [hi]

theorem isMonodromicSubexpr_cons_iff (L : O) (s : B) (w : List B)
    (e : Fin (s :: w).length → Bool) :
    cs.IsMonodromicSubexpr L (s :: w) e ↔
      (monAct L (cs.simple s) ≠ L → e 0 = true) ∧
        cs.IsMonodromicSubexpr (monAct L (cs.simple s)) w (e ∘ Fin.succ) := by
  refine ⟨fun h ↦ ⟨fun hne ↦ h 0 (mt (cs.mem_monodromicIndices_cons_zero L s w).mp hne),
    fun i hi ↦ h i.succ (mt (cs.mem_monodromicIndices_cons_succ L s w i).mp hi)⟩,
    fun ⟨h0, htail⟩ i hi ↦ Fin.cases
      (fun h0' ↦ h0 (mt (cs.mem_monodromicIndices_cons_zero L s w).mpr h0'))
      (fun j hj ↦ htail j (mt (cs.mem_monodromicIndices_cons_succ L s w j).mpr hj)) i hi⟩

/-- Every `L`-monodromic subexpression of `w` evaluates to an element carrying `L` to the same
monodromy parameter as `cs.wordProd w`. -/
theorem monAct_subexprProd_of_isMonodromicSubexpr {L : O} {w : List B}
    {e : Fin w.length → Bool} (he : cs.IsMonodromicSubexpr L w e) :
    monAct L (cs.subexprProd w e) = monAct L (cs.wordProd w) := by
  induction w generalizing L with
  | nil => simp
  | cons s w ih =>
    obtain ⟨h0, htail⟩ := (cs.isMonodromicSubexpr_cons_iff L s w e).mp he
    rw [cs.subexprProd_cons, monAct_wordProd_cons]
    cases he0 : e 0
    · have hstab : monAct L (cs.simple s) = L := by
        by_contra hne; exact Bool.false_ne_true (he0 ▸ h0 hne)
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := ih htail
      rw [hstab] at hih ⊢; exact hih
    · simp only [↓reduceIte, monAct_mul]; exact ih htail

/-- The subtype of `L`-monodromic subexpressions of `w`. -/
abbrev MonodromicSubexpr (L : O) (w : List B) : Type _ :=
  {e : Fin w.length → Bool // cs.IsMonodromicSubexpr L w e}

/-- The subtype of `L`-monodromic subexpressions of `w` evaluating to `x : W`. -/
abbrev MonodromicSubexprTo (L : O) (w : List B) (x : W) : Type _ :=
  {e : cs.MonodromicSubexpr L w // cs.subexprProd w e.1 = x}

/-- A light-leaves rigidification for a Coxeter system `cs`, choosing a reduced expression for
each element, a reduced expression ending in `s` for each element having right descent `s`, and a
walk in the reduced-expression graph between any two reduced expressions of the same element. -/
structure LightLeavesRigidification where
  /-- Chosen reduced expression for each element of `W`. -/
  rex : W → List B
  /-- Each `rex w` is reduced. -/
  isReduced_rex : ∀ w : W, cs.IsReduced (rex w)
  /-- Each `rex w` evaluates to `w`. -/
  wordProd_rex : ∀ w : W, cs.wordProd (rex w) = w
  /-- Chosen reduced expression ending in `s` for each element having `s` as a right descent. -/
  rexEnding : (s : B) → (w : W) → cs.IsRightDescent w s → List B
  /-- Each `rexEnding s w h` is reduced. -/
  isReduced_rexEnding : ∀ (s : B) (w : W) (h : cs.IsRightDescent w s),
    cs.IsReduced (rexEnding s w h)
  /-- Each `rexEnding s w h` evaluates to `w`. -/
  wordProd_rexEnding : ∀ (s : B) (w : W) (h : cs.IsRightDescent w s),
    cs.wordProd (rexEnding s w h) = w
  /-- Each `rexEnding s w h` has last letter `s`. -/
  getLast?_rexEnding : ∀ (s : B) (w : W) (h : cs.IsRightDescent w s),
    (rexEnding s w h).getLast? = some s
  /-- Chosen walk in the reduced-expression graph between any two reduced expressions of `w`. -/
  rexPath : ∀ (w : W) (u v : cs.ReducedWord w), (cs.reducedWordGraph w).Walk u v

theorem LightLeavesRigidification.exists_rexEnding_eq_append {cs : CoxeterSystem M W}
    (ll : cs.LightLeavesRigidification) (s : B) (w : W) (h : cs.IsRightDescent w s) :
    ∃ u : List B, ll.rexEnding s w h = u ++ [s] := by
  have hlast := ll.getLast?_rexEnding s w h
  cases hlist : ll.rexEnding s w h with
  | nil => simp [hlist] at hlast
  | cons a l =>
    have hne : a :: l ≠ [] := List.cons_ne_nil a l
    refine ⟨(a :: l).dropLast, ?_⟩
    have hs : (a :: l).getLast hne = s := by
      rw [hlist, List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
    rw [← hs, List.dropLast_append_getLast hne]

private lemma exists_isReduced_ending {cs : CoxeterSystem M W}
    (s : B) (w : W) (h : cs.IsRightDescent w s) :
    ∃ u : List B, cs.IsReduced u ∧ cs.wordProd u = w ∧ u.getLast? = some s := by
  obtain ⟨v, hv, hvw⟩ := cs.exists_isReduced (w * cs.simple s)
  refine ⟨v ++ [s], ?_, ?_, by simp⟩
  · rw [IsReduced, cs.wordProd_append, cs.wordProd_singleton, hvw.symm, mul_assoc,
      cs.simple_mul_simple_self, mul_one, List.length_append, List.length_singleton,
      ← hv, hvw.symm]
    exact ((cs.isRightDescent_iff).mp h).symm
  · rw [cs.wordProd_append, cs.wordProd_singleton, hvw.symm, mul_assoc,
      cs.simple_mul_simple_self, mul_one]

/-- Every Coxeter system admits a light-leaves rigidification. -/
theorem LightLeavesRigidification.nonempty (cs : CoxeterSystem M W) :
    Nonempty cs.LightLeavesRigidification :=
  ⟨⟨fun w ↦ (cs.exists_isReduced w).choose,
    fun w ↦ (cs.exists_isReduced w).choose_spec.1,
    fun w ↦ (cs.exists_isReduced w).choose_spec.2.symm,
    fun s w h ↦ (exists_isReduced_ending s w h).choose,
    fun s w h ↦ (exists_isReduced_ending s w h).choose_spec.1,
    fun s w h ↦ (exists_isReduced_ending s w h).choose_spec.2.1,
    fun s w h ↦ (exists_isReduced_ending s w h).choose_spec.2.2,
    fun w u v ↦ Classical.choice ((cs.connected_reducedWordGraph w) u v)⟩⟩

end MonodromicSubexpressions

/-! ### Non-vacuous concrete examples -/

section Examples

private lemma finTwo_if_decide_eq_one (x : Fin 2) :
    (if decide (x = 1) then (1 : Fin 2) else 0) = x := by
  fin_cases x <;> rfl

/-- Under the trivial action on `PUnit`, the endoscopic subgroup is `⊤` and monodromic length
equals Coxeter length. -/
theorem endoscopicSubgroup_punit {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    let _ : MulAction Wᵐᵒᵖ PUnit :=
      { smul := fun _ _ ↦ PUnit.unit, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    cs.endoscopicSubgroup PUnit.unit = ⊤ ∧
      ∀ w : W, cs.monodromicLength PUnit.unit w = cs.length w := by
  let _ : MulAction Wᵐᵒᵖ PUnit :=
    { smul := fun _ _ ↦ PUnit.unit, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  refine ⟨eq_top_iff.mpr ?_, fun w ↦ le_antisymm (cs.monodromicLength_le_length PUnit.unit w) ?_⟩
  · rw [← cs.subgroupClosure_range_simple]
    exact Subgroup.closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨cs.isReflection_simple i, rfl⟩)
  · obtain ⟨u, hu, hw, hlen⟩ := cs.exists_isReduced_monodromicExprLength_eq PUnit.unit w
    have hall : cs.monodromicIndices PUnit.unit u = Finset.univ := by
      ext i; simp [mem_monodromicIndices_iff]
    rw [← hlen, monodromicExprLength_def, hall, Finset.card_univ, Fintype.card_fin, ← hu, hw]

/-- Under the regular right action of `W` on itself, every endoscopic subgroup is `⊥` and every
element has monodromic length `0`. -/
theorem endoscopicSubgroup_regular {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) :
    let _ : MulAction Wᵐᵒᵖ W :=
      { smul := fun w y ↦ y * w.unop
        one_smul := fun y ↦ mul_one y
        mul_smul := fun _ _ _ ↦ by simp [mul_assoc] }
    cs.endoscopicSubgroup x = ⊥ ∧ ∀ w : W, cs.monodromicLength x w = 0 := by
  let _ : MulAction Wᵐᵒᵖ W :=
    { smul := fun w y ↦ y * w.unop
      one_smul := fun y ↦ mul_one y
      mul_smul := fun _ _ _ ↦ by simp [mul_assoc] }
  constructor
  · refine eq_bot_iff.mpr (le_trans (cs.endoscopicSubgroup_le_monodromyStab x) fun w hw ↦ ?_)
    rw [cs.mem_monodromyStab_iff, monAct_def] at hw
    exact Subgroup.mem_bot.mpr (mul_left_cancel (by rw [mul_one]; exact hw))
  · intro w
    obtain ⟨u, hu, hw⟩ := cs.exists_isReduced w
    refine Nat.eq_zero_of_le_zero <|
      (cs.monodromicLength_le_monodromicExprLength hu hw.symm).trans_eq ?_
    rw [monodromicExprLength_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_monodromicIndices_iff_simple, monAct_def, monAct_def] at hi
    exact cs.simple_ne_one u[i.val] (mul_left_cancel (by rw [mul_one]; exact hi))

/-- Concrete type `A_1` example: for `Equiv.Perm (Fin 2)` acting transitively on `Bool`, the
endoscopic subgroup at `false` is `⊥` even though the Coxeter group has order `2`. -/
theorem endoscopicSubgroup_permTwo_bool :
    let cs := TauCeti.permCoxeterSystem 2
    let _ : MulAction (Equiv.Perm (Fin 2))ᵐᵒᵖ Bool :=
      { smul := fun σ b ↦ decide (σ.unop⁻¹ (if b then (1 : Fin 2) else 0) = 1)
        one_smul := fun b ↦ by cases b <;> rfl
        mul_smul := fun σ τ b ↦ by
          change decide ((τ.unop * σ.unop)⁻¹ (if b then (1 : Fin 2) else 0) = 1) =
            decide (σ.unop⁻¹ (if decide (τ.unop⁻¹ (if b then (1 : Fin 2) else 0) = 1) then
              (1 : Fin 2) else 0) = 1)
          rw [finTwo_if_decide_eq_one, mul_inv_rev]; rfl }
    cs.endoscopicSubgroup false = ⊥ ∧ cs.monodromicLength false (cs.simple (0 : Fin 1)) = 0 := by
  let cs := TauCeti.permCoxeterSystem 2
  let _ : MulAction (Equiv.Perm (Fin 2))ᵐᵒᵖ Bool :=
    { smul := fun σ b ↦ decide (σ.unop⁻¹ (if b then (1 : Fin 2) else 0) = 1)
      one_smul := fun b ↦ by cases b <;> rfl
      mul_smul := fun σ τ b ↦ by
        change decide ((τ.unop * σ.unop)⁻¹ (if b then (1 : Fin 2) else 0) = 1) =
          decide (σ.unop⁻¹ (if decide (τ.unop⁻¹ (if b then (1 : Fin 2) else 0) = 1) then
            (1 : Fin 2) else 0) = 1)
        rw [finTwo_if_decide_eq_one, mul_inv_rev]; rfl }
  have hact : monAct false (cs.simple (0 : Fin 1)) ≠ false := by
    change decide (((TauCeti.permCoxeterSystem 2).simple 0)⁻¹ (0 : Fin 2) = 1) ≠ false
    rw [TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ (m := 1)]
    decide
  constructor
  · refine eq_bot_iff.mpr (le_trans (cs.endoscopicSubgroup_le_monodromyStab false) fun σ hσ ↦ ?_)
    have h0 : σ⁻¹ (0 : Fin 2) = 0 := by
      have hne : σ⁻¹ (0 : Fin 2) ≠ 1 := of_decide_eq_false (hσ : decide _ = false)
      match h : σ⁻¹ (0 : Fin 2) with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact absurd h hne
    have hσ0 : σ (0 : Fin 2) = 0 := by simpa using (congrArg σ h0).symm
    refine Subgroup.mem_bot.mpr ?_
    ext i
    fin_cases i
    · exact congrArg Fin.val hσ0
    · have hne : σ (1 : Fin 2) ≠ σ (0 : Fin 2) := σ.injective.ne (by decide)
      rw [hσ0] at hne
      match hv : σ (1 : Fin 2) with
      | ⟨0, _⟩ => exact absurd hv hne
      | ⟨1, _⟩ => rfl
  · rw [cs.monodromicLength_simple]; simp [hact]

/-- Concrete type `A_2` example: for `Equiv.Perm (Fin 3)` acting on `Fin 3`, the endoscopic
subgroup at `2` is proper and nontrivial, containing `cs.simple 0` and excluding `cs.simple 1`. -/
theorem endoscopicSubgroup_permThree_finThree :
    let cs := TauCeti.permCoxeterSystem 3
    let _ : MulAction (Equiv.Perm (Fin 3))ᵐᵒᵖ (Fin 3) :=
      { smul := fun σ i ↦ σ.unop⁻¹ i
        one_smul := fun _ ↦ rfl
        mul_smul := fun σ τ i ↦ by
          change (τ.unop * σ.unop)⁻¹ i = σ.unop⁻¹ (τ.unop⁻¹ i); simp [mul_inv_rev] }
    cs.simple (0 : Fin 2) ∈ cs.endoscopicSubgroup (2 : Fin 3) ∧
      cs.simple (1 : Fin 2) ∉ cs.endoscopicSubgroup (2 : Fin 3) := by
  let cs := TauCeti.permCoxeterSystem 3
  let _ : MulAction (Equiv.Perm (Fin 3))ᵐᵒᵖ (Fin 3) :=
    { smul := fun σ i ↦ σ.unop⁻¹ i
      one_smul := fun _ ↦ rfl
      mul_smul := fun σ τ i ↦ by
        change (τ.unop * σ.unop)⁻¹ i = σ.unop⁻¹ (τ.unop⁻¹ i); simp [mul_inv_rev] }
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [cs.reflection_mem_endoscopicSubgroup_iff (cs.isReflection_simple 0),
      cs.mem_monodromyStab_iff]
    change ((TauCeti.permCoxeterSystem 3).simple (0 : Fin 2))⁻¹ (2 : Fin 3) = 2
    rw [TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ (m := 2)]
    decide
  · have hstab := cs.monAct_of_mem_endoscopicSubgroup hmem
    have hne : ((TauCeti.permCoxeterSystem 3).simple (1 : Fin 2))⁻¹ (2 : Fin 3) ≠ 2 := by
      rw [TauCeti.permCoxeterSystem_simple,
        TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ (m := 2)]
      decide
    exact hne hstab

end Examples

end CoxeterSystem
