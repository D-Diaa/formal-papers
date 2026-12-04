module

public import PaperLib.SetTheory.IteratedProperForcing.ModelReflection

/-!
# Ordinal-Carrier Forced Collapse `forcedCollapseLe`

This module constructs the canonical ordinal-carrier `P`-name forcing poset
`(Q, forcedCollapseLe M pSet leSet om1 β Q enum, ∅)` pulling back `Col(om1, β)` along an
enumeration `enum` truncated to the bounded name slice `nameSlice M pSet (colSliceOrd om1 β)`:

1. **Collapse Formula & Projection (`CollapseFormula`)**:
   - `fColCond`, `realize_fColCond`, `colProj`, `colProj_empty`, `colProj_eq_self`,
     `fColLe`, `realize_fColLe`, `colSliceOrd`, `colSliceSet`, `candApp`, `forcedCollapseLe`,
     `mem_forcedCollapseLe_iff`.
2. **Uniform Transitive-Class Definability & Absoluteness (`CollapseDefinability`)**:
   - `IsClassForcedCollapseLe`, `uDef_isClassForcedCollapseLe`, `IsZFModel.forcedCollapseLe_mem`,
     `isClassForcedCollapseLe_iff_eq`, `isClassForcedCollapseLe_rankSlice_iff`,
     `UltCollapse.forcedCollapseLe_jApp_eq`.
3. **Evaluation, Poset Laws, Forced Properness, and Collapse Injection (`CollapseSemantics`)**:
   - `nameVal_forcedCollapseLe_iff`, `forcesMem_forcedCollapseLe_iff`,
     `IsZFCModel.isNamePoset_forcedCollapseLe`, `CoversColNames`, `uDef_coversColNames`,
     `IsZFCModel.isForcedProper_forcedCollapseLe`,
     `IsZFCModel.forcedCollapseLe_exists_injection`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

open PaperLib.SetTheory

/-! ### 1. Collapse Formula, Projection, and Name Order -/

section CollapseFormula

/-- Bounded formula asserting that `tz` is a valid condition in `Col(tom1, tβ)`:
`tz ⊆ tom1 × tβ ∧ IsZFPartialFunc tz ∧ pfaDm tz ∈ tom1`. -/
def fColCond {k m : ℕ} (tom1 tβ tz : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let w := bVar (k := k) (Fin.last m)
  let a := bVar (k := k) (Fin.last (m + 1))
  let b := bVar (k := k) (Fin.last (m + 2))
  let hSubProd := ((w.bdMem (liftT tz)).imp <|
    ((a.bdMem (liftT (liftT tom1))) ⊓
      ((b.bdMem (liftT (liftT (liftT tβ)))) ⊓
        fPair (liftT a) b (liftT (liftT w))).ex).ex).all
  let a' := bVar (k := k) (Fin.last m)
  let b1 := bVar (k := k) (Fin.last (m + 1))
  let b2 := bVar (k := k) (Fin.last (m + 2))
  let hUniq := ((fPairMem (liftT (liftT a')) (liftT b1) (liftT (liftT (liftT tz)))).imp <|
    ((fPairMem (liftT (liftT a')) b2 (liftT (liftT (liftT tz)))).imp <|
      (liftT b1).bdEqual b2)).all.all.all
  let d := bVar (k := k) (Fin.last m)
  let x := bVar (k := k) (Fin.last (m + 1))
  let y := bVar (k := k) (Fin.last (m + 2))
  let hDom := ((d.bdMem (liftT tom1)) ⊓
    (((x.bdMem (liftT d)).iff
      ((fPairMem (liftT x) y (liftT (liftT (liftT tz)))).ex)).all)).ex
  (hSubProd ⊓ hUniq) ⊓ hDom

/-- Exact realization of `fColCond` in any transitive class `C`. -/
theorem realize_fColCond {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tom1 tβ tz : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fColCond tom1 tβ tz).Realize v xs ↔
      let om1 := (tom1.realize (Sum.elim v xs)).1
      let β := (tβ.realize (Sum.elim v xs)).1
      let z := (tz.realize (Sum.elim v xs)).1
      z ⊆ om1.prod β ∧ ZFSet.IsZFPartialFunc z ∧ ZFSet.pfaDm z ∈ om1 := by
  let om1 := tom1.realize (Sum.elim v xs)
  let β := tβ.realize (Sum.elim v xs)
  let z := tz.realize (Sum.elim v xs)
  simp only [fColCond, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Term.realize_bdMem, realize_fPair htr, realize_fPairMem htr,
    realize_liftT, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  constructor
  · rintro ⟨⟨hsub, huniq⟩, ⟨d, hd, hdom⟩⟩
    have hzSub : z.1 ⊆ om1.1.prod β.1 := fun w hw ↦ by
      obtain ⟨a, ha, b, hb, hEq⟩ := hsub ⟨w, htr.mem_of_mem z.2 hw⟩ hw
      exact ZFSet.mem_prod.mpr ⟨a.1, ha, b.1, hb, hEq⟩
    have hzPF : ZFSet.IsZFPartialFunc z.1 :=
      ⟨fun w hw ↦ let ⟨a, _, b, _, hEq⟩ := ZFSet.mem_prod.mp (hzSub hw); ⟨a, b, hEq⟩,
       fun a b1 b2 h1 h2 ↦ congrArg Subtype.val <| huniq
         ⟨a, pfa_pairL_mem htr (htr.mem_of_mem z.2 h1)⟩
         ⟨b1, pfa_pairR_mem htr (htr.mem_of_mem z.2 h1)⟩
         ⟨b2, pfa_pairR_mem htr (htr.mem_of_mem z.2 h2)⟩ h1 h2⟩
    have hdEq : d.1 = ZFSet.pfaDm z.1 := ZFSet.ext fun x ↦ by
      rw [ZFSet.pfa_mem_dom_i]
      constructor
      · intro hxd
        obtain ⟨y, hxy⟩ := (hdom ⟨x, htr.mem_of_mem d.2 hxd⟩).mp hxd
        exact ⟨y.1, hxy⟩
      · rintro ⟨y, hxy⟩
        exact (hdom ⟨x, pfa_pairL_mem htr (htr.mem_of_mem z.2 hxy)⟩).mpr
          ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem z.2 hxy)⟩, hxy⟩
    exact ⟨hzSub, hzPF, hdEq ▸ hd⟩
  · rintro ⟨hzSub, hzPF, hdom⟩
    refine ⟨⟨fun w hw ↦ ?_, fun a b1 b2 h1 h2 ↦ Subtype.ext (hzPF.2 a.1 b1.1 b2.1 h1 h2)⟩,
      ⟨⟨ZFSet.pfaDm z.1, htr.mem_of_mem om1.2 hdom⟩, hdom, fun x ↦ ?_⟩⟩
    · obtain ⟨a, ha, b, hb, hEq⟩ := ZFSet.mem_prod.mp (hzSub hw)
      exact ⟨⟨a, htr.mem_of_mem om1.2 ha⟩, ha, ⟨b, htr.mem_of_mem β.2 hb⟩, hb, hEq⟩
    · change x.1 ∈ ZFSet.pfaDm z.1 ↔ ∃ y : C, ZFSet.pair x.1 y.1 ∈ z.1
      rw [ZFSet.pfa_mem_dom_i]
      exact ⟨fun ⟨y, hxy⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem z.2 hxy)⟩, hxy⟩,
        fun ⟨y, hxy⟩ ↦ ⟨y.1, hxy⟩⟩

/-- Projection sending valid `Col(om1, β)` conditions to themselves and all other sets to `∅`. -/
noncomputable def colProj (om1 β z : ZFSet.{u}) : ZFSet.{u} :=
  @ite _ (z ⊆ om1.prod β ∧ ZFSet.IsZFPartialFunc z ∧ ZFSet.pfaDm z ∈ om1)
    (Classical.dec _) z ∅

@[simp]
theorem colProj_empty {om1 β : ZFSet.{u}} : colProj om1 β ∅ = ∅ := by
  unfold colProj; split_ifs <;> rfl

theorem colProj_eq_self {om1 β z : ZFSet.{u}}
    (h : z ⊆ om1.prod β ∧ ZFSet.IsZFPartialFunc z ∧ ZFSet.pfaDm z ∈ om1) :
    colProj om1 β z = z := by
  unfold colProj; split_ifs; rfl

theorem colProj_eq_empty_of_not {om1 β z : ZFSet.{u}}
    (h : ¬ (z ⊆ om1.prod β ∧ ZFSet.IsZFPartialFunc z ∧ ZFSet.pfaDm z ∈ om1)) :
    colProj om1 β z = ∅ := by
  unfold colProj; split_ifs; rfl

/-- Formula asserting `colProj om1 β y ⊆ colProj om1 β x` (`0 = om1, 1 = β, 2 = x, 3 = y`). -/
def fColLe : Language.set.Formula (Fin 4) :=
  let w := bVar (k := 4) (Fin.last 0)
  let hEmptyY := (w.bdMem (fVar 3)).not.all
  (fColCond (fVar 0) (fVar 1) (fVar 3)).imp <|
    hEmptyY ⊔ (fColCond (fVar 0) (fVar 1) (fVar 2) ⊓ fSub (fVar 3) (fVar 2))

/-- Exact realization of `fColLe` in any transitive class `C`. -/
theorem realize_fColLe {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {om1 β x y : ZFSet.{u}} (hom1 : om1 ∈ C) (hβ : β ∈ C) (hx : x ∈ C) (hy : y ∈ C) :
    fColLe.Realize (M := C) ![⟨om1, hom1⟩, ⟨β, hβ⟩, ⟨x, hx⟩, ⟨y, hy⟩] ↔
      colProj om1 β y ⊆ colProj om1 β x := by
  change BoundedFormula.Realize fColLe (M := C)
    ![⟨om1, hom1⟩, ⟨β, hβ⟩, ⟨x, hx⟩, ⟨y, hy⟩] default ↔ _
  simp only [fColLe, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_not,
    Term.realize_bdMem, realize_fColCond htr, realize_fSub htr, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hEmpty : (∀ a : C, ¬ Structure.RelMap memSymb ![a, ⟨y, hy⟩]) ↔ y = ∅ :=
    ⟨fun h ↦ ZFSet.ext fun w ↦ ⟨fun hw ↦ (h ⟨w, htr.mem_of_mem hy hw⟩ hw).elim,
        fun hw ↦ (ZFSet.notMem_empty w hw).elim⟩,
     fun h a ha ↦ ZFSet.notMem_empty a.1 (h ▸ ha)⟩
  rw [hEmpty]
  unfold colProj
  split_ifs with hyC hxC
  · exact ⟨fun h ↦ (h hyC).elim (fun he ↦ he ▸ ZFSet.empty_subset x) (fun h2 ↦ h2.2),
      fun h _ ↦ .inr ⟨hxC, h⟩⟩
  · exact ⟨fun h ↦ (h hyC).elim (fun he ↦ he ▸ ZFSet.empty_subset ∅)
        (fun h2 ↦ (hxC h2.1).elim),
      fun hsub _ ↦ .inl (ZFSet.ext fun w ↦
        ⟨fun hw ↦ (ZFSet.notMem_empty w (hsub hw)).elim,
          fun hw ↦ (ZFSet.notMem_empty w hw).elim⟩)⟩
  · exact ⟨fun _ ↦ ZFSet.empty_subset _, fun _ hy ↦ (hyC hy).elim⟩
  · exact ⟨fun _ ↦ ZFSet.empty_subset _, fun _ hy ↦ (hyC hy).elim⟩

/-- Name-slice ordinal bound for `fColLe` on `(om1, β)`. -/
noncomputable def colSliceOrd (om1 β : ZFSet.{u}) : Ordinal.{u} :=
  max om1.rank β.rank + 8

/-- Von Neumann ordinal `colSliceOrd om1 β` as a `ZFSet`. -/
noncomputable def colSliceSet (om1 β : ZFSet.{u}) : ZFSet.{u} :=
  (colSliceOrd om1 β).toZFSet

theorem colSliceSet_eq_succIter {om1 β : ZFSet.{u}} (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) :
    colSliceSet om1 β = succIter 8 (om1 ∪ β) := by
  have hU : om1 ∪ β = (max om1.rank β.rank).toZFSet := by
    let α := om1.rank
    let γ := β.rank
    have h1 : om1 = α.toZFSet := hom1.toZFSet_rank_eq.symm
    have h2 : β = γ.toZFSet := hβ.toZFSet_rank_eq.symm
    conv_lhs => rw [h1, h2]
    ext z
    simp only [ZFSet.mem_union, Ordinal.mem_toZFSet_iff, lt_max_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨δ, hδ, hz⟩ ↦ ⟨δ, .inl hδ, hz⟩)
        (fun ⟨δ, hδ, hz⟩ ↦ ⟨δ, .inr hδ, hz⟩),
      fun ⟨δ, hδ, hz⟩ ↦ hδ.elim (fun h ↦ .inl ⟨δ, h, hz⟩)
        (fun h ↦ .inr ⟨δ, h, hz⟩)⟩
  rw [hU, succIter_toZFSet]; rfl

theorem colSliceSet_mem_of_isOrdinal {M : ZFClass.{u}} (hM : M.IsZFModel) {om1 β : ZFSet.{u}}
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (hom1M : om1 ∈ M) (hβM : β ∈ M) :
    colSliceSet om1 β ∈ M := by
  rw [colSliceSet_eq_succIter hom1 hβ]
  have hUM : om1 ∪ β ∈ M := hM.isRudimentaryClosed.union_mem hom1M hβM
  have hIter : ∀ n : ℕ, ∀ x ∈ M, succIter n x ∈ M := fun n ↦ by
    induction n with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; exact hM.isRudimentaryClosed.insert_mem (ih x hx) (ih x hx)
  exact hIter 8 _ hUM

/-- Truncated lookup of `zfApp enum a` inside a name slice `K`, clamped to `∅` at `a = ∅`
so that `∅` is unconditionally the top element of `forcedCollapseLe`. -/
noncomputable def candApp (K enum a : ZFSet.{u}) : ZFSet.{u} :=
  @ite _ (a ≠ ∅ ∧ a ∈ ZFSet.pfaDm enum ∧ ZFSet.zfApp enum a ∈ K) (Classical.dec _)
    (ZFSet.zfApp enum a) ∅

@[simp]
theorem candApp_empty {K enum : ZFSet.{u}} : candApp K enum ∅ = ∅ := by
  simp [candApp]

theorem candApp_mem_of_empty_mem {K enum a : ZFSet.{u}} (heK : (∅ : ZFSet.{u}) ∈ K) :
    candApp K enum a ∈ K := by
  unfold candApp; split_ifs with h
  · exact h.2.2
  · exact heK

/-- Ordinal-carrier `P`-name preorder pulling back `Col(om1, β)` along `enum` restricted to `K`. -/
noncomputable def forcedCollapseLe (M : ZFClass.{u}) (pSet leSet om1 β Q enum : ZFSet.{u}) :
    ZFSet.{u} :=
  let K := nameSlice M pSet (colSliceOrd om1 β)
  ((ZFSet.iUnion fun z : Q.prod Q ↦ {ZFSet.checkName (∅ : ZFSet.{u}) z.1}).prod pSet).sep
    fun w ↦
      ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
        w = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair a b)) p ∧
        PfaForces (setClass K) pSet leSet p fColLe
          ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β,
            candApp K enum a, candApp K enum b] default

@[simp]
theorem mem_forcedCollapseLe_iff {M : ZFClass.{u}} {pSet leSet om1 β Q enum w : ZFSet.{u}} :
    w ∈ forcedCollapseLe M pSet leSet om1 β Q enum ↔
      ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
        w = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair a b)) p ∧
        PfaForces (setClass (nameSlice M pSet (colSliceOrd om1 β))) pSet leSet p fColLe
          ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β,
            candApp (nameSlice M pSet (colSliceOrd om1 β)) enum a,
            candApp (nameSlice M pSet (colSliceOrd om1 β)) enum b] default := by
  simp only [forcedCollapseLe, ZFSet.mem_sep, ZFSet.mem_prod, ZFSet.mem_iUnion,
    ZFSet.mem_singleton, Subtype.exists, and_iff_right_iff_imp]
  rintro ⟨a, ha, b, hb, p, hp, rfl, _⟩
  exact ⟨_, ⟨ZFSet.pair a b, ⟨a, ha, b, hb, rfl⟩, rfl⟩, p, hp, rfl⟩

end CollapseFormula

/-! ### 2. Uniform Transitive-Class Definability and Absoluteness -/

section CollapseDefinability

/-- Fixing the last coordinate of a `ModelDef` predicate. -/
theorem ModelDef.fixLast {M : ZFClass.{u}} {n : ℕ} {R : (Fin (n + 1) → M) → Prop}
    (hR : ModelDef M (n + 1) R) (c : M) :
    ModelDef M n (fun xs ↦ R (Fin.snoc xs c)) := by
  have h1 : ModelDef M (n + 1) (fun ys ↦ R (Fin.snoc (fun i ↦ ys i.succ) (ys 0))) :=
    ModelDef.congr (fun ys ↦ by
      have hEq : Fin.snoc (fun i : Fin n ↦ ys i.succ) (ys 0) =
          ys ∘ Fin.lastCases 0 Fin.succ := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rw [hEq]) (hR.relabel (Fin.lastCases 0 Fin.succ))
  exact ModelDef.congr (fun xs ↦ by simp [Matrix.vecCons]) (h1.fix c)

/-- Fixing a suffix tuple of `k` parameters in a `ModelDef` predicate. -/
theorem ModelDef.fixSuffix {M : ZFClass.{u}} {n k : ℕ} {R : (Fin (n + k) → M) → Prop}
    (hR : ModelDef M (n + k) R) (ps : Fin k → M) :
    ModelDef M n (fun xs ↦ R (Fin.append xs ps)) := by
  induction k with
  | zero =>
    exact ModelDef.congr (fun xs ↦ by
      have hEq : Fin.append xs ps = xs := by funext i; exact Fin.append_left xs ps i
      rw [hEq]) hR
  | succ k ih =>
    have hstep : ModelDef M (n + k) (fun zs ↦ R (Fin.snoc zs (ps (Fin.last k)))) :=
      hR.fixLast (ps (Fin.last k))
    refine ModelDef.congr (fun xs ↦ ?_) (ih hstep (fun i ↦ ps i.castSucc))
    have hEq : Fin.append xs ps =
        Fin.snoc (Fin.append xs (fun i : Fin k ↦ ps i.castSucc)) (ps (Fin.last k)) := by
      funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · have hA : Fin.castAdd (k + 1) a = (Fin.castAdd k a).castSucc := by ext; simp
        rw [Fin.append_left, hA, Fin.snoc_castSucc, Fin.append_left]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · have hLast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by ext; simp
          rw [Fin.append_right, hLast]; simp
        · have hCast : Fin.natAdd n j.castSucc = (Fin.natAdd n j).castSucc := by ext; simp
          rw [Fin.append_right, hCast, Fin.snoc_castSucc, Fin.append_right]
    rw [hEq]

/-- Transitive-class predicate for `ta = candApp K enum a` when `enum` is a partial function. -/
def IsClassCandApp (C : ZFClass.{u}) (K enum e a t : ZFSet.{u}) : Prop :=
  (a ≠ e ∧ ZFSet.pair a t ∈ enum ∧ t ∈ K) ∨
    ((a = e ∨ ¬ ∃ y ∈ C, ZFSet.pair a y ∈ enum ∧ y ∈ K) ∧ t = e)

theorem uDef_isClassCandApp :
    UniformDef IsTransitiveClass.{u} 5
      (fun C ys ↦ IsClassCandApp C (ys 2).1 (ys 3).1 (ys 4).1 (ys 1).1 (ys 0).1) := by
  have hEx : UniformDef IsTransitiveClass.{u} 5
      (fun C zs ↦ ∃ y ∈ C, ZFSet.pair (zs 1).1 y ∈ (zs 3).1 ∧ y ∈ (zs 2).1) :=
    UniformDef.congr (fun _ _ zs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨y, hyC, h⟩ ↦ ⟨⟨y, hyC⟩, h⟩,
        fun ⟨y, h⟩ ↦ ⟨y.1, y.2, h⟩⟩) <|
      UniformDef.ex (n := 5) <|
        (uDef_pairMem.relabel ![2, 0, 4]).and (UniformDef.of_mem 0 3)
  exact UniformDef.congr (fun _ _ ys ↦ by
    simp only [IsClassCandApp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Subtype.ext_iff]) <|
    ((UniformDef.of_eq 1 4).not.and <|
      (uDef_pairMem.relabel ![1, 0, 3]).and (UniformDef.of_mem 0 2)).or <|
    (((UniformDef.of_eq 1 4).or hEx.not).and (UniformDef.of_eq 0 4))

theorem isClassCandApp_iff {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {K enum a t : ZFSet.{u}} (hKC : K ∈ C) (henum : ZFSet.IsZFPartialFunc enum)
    (heC : (∅ : ZFSet.{u}) ∈ C) :
    (t ∈ C ∧ IsClassCandApp C K enum ∅ a t) ↔ t = candApp K enum a := by
  by_cases ha0 : a = ∅
  · subst ha0
    simp only [IsClassCandApp, candApp_empty, ne_eq, not_true_eq_false, false_and, true_or,
      true_and, false_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ heC, h⟩⟩
  · by_cases hdom : a ∈ ZFSet.pfaDm enum
    · by_cases hmem : ZFSet.zfApp enum a ∈ K
      · have hEq : candApp K enum a = ZFSet.zfApp enum a := by
          unfold candApp; split_ifs with h
          · rfl
          · exact (h ⟨ha0, hdom, hmem⟩).elim
        rw [hEq]
        constructor
        · rintro ⟨_, ⟨_, hat, _⟩ | ⟨haEq | hno, _⟩⟩
          · exact (ZFSet.zfApp_eq_of_pair_mem henum hat).symm
          · exact (ha0 haEq).elim
          · exact (hno ⟨_, htr.mem_of_mem hKC hmem, ZFSet.pair_zfApp_mem hdom, hmem⟩).elim
        · rintro rfl
          exact ⟨htr.mem_of_mem hKC hmem, .inl ⟨ha0, ZFSet.pair_zfApp_mem hdom, hmem⟩⟩
      · have hEq : candApp K enum a = ∅ := by
          unfold candApp; split_ifs with h
          · exact (hmem h.2.2).elim
          · rfl
        rw [hEq]
        constructor
        · rintro ⟨_, ⟨_, hat, htK⟩ | ⟨_, rfl⟩⟩
          · exact (hmem ((ZFSet.zfApp_eq_of_pair_mem henum hat) ▸ htK)).elim
          · rfl
        · rintro rfl
          exact ⟨heC, .inr ⟨.inr fun ⟨y, _, hay, hyK⟩ ↦
            hmem ((ZFSet.zfApp_eq_of_pair_mem henum hay) ▸ hyK), rfl⟩⟩
    · have hEq : candApp K enum a = ∅ := by
        unfold candApp; split_ifs with h
        · exact (hdom h.2.1).elim
        · rfl
      rw [hEq]
      constructor
      · rintro ⟨_, ⟨_, hat, _⟩ | ⟨_, rfl⟩⟩
        · exact (hdom (ZFSet.pfa_mem_dom_i.mpr ⟨t, hat⟩)).elim
        · rfl
      · rintro rfl
        exact ⟨heC, .inr ⟨.inr fun ⟨y, _, hay, _⟩ ↦
          hdom (ZFSet.pfa_mem_dom_i.mpr ⟨y, hay⟩), rfl⟩⟩

/-- Transitive-class formulation of `leOut = forcedCollapseLe C pSet leSet om1 β Q enum`. -/
def IsClassForcedCollapseLe (C : ZFClass.{u})
    (pSet leSet om1 β Q enum leOut : ZFSet.{u}) : Prop :=
  ∃ e ∈ C, e = ∅ ∧
  ∃ u ∈ C, u = om1 ∪ β ∧
  ∃ μ ∈ C, μ = succIter 8 u ∧
  ∃ K ∈ C, HasNameSlice C pSet μ K ∧
  ∃ c1 ∈ C, HasCheckName C om1 c1 ∧
  ∃ c2 ∈ C, HasCheckName C β c2 ∧
  ∀ w ∈ C, w ∈ leOut ↔
    ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
      ∃ z ∈ C, z = ZFSet.pair a b ∧
      ∃ c ∈ C, HasCheckName C z c ∧ w = ZFSet.pair c p ∧
      ∃ ta ∈ C, IsClassCandApp C K enum e a ta ∧
      ∃ tb ∈ C, IsClassCandApp C K enum e b tb ∧
      ClassForces C K pSet leSet p fColLe ![c1, c2, ta, tb] default

/-- Uniform transitive-class definability of `ClassForces` for `fColLe`. -/
theorem uDef_classForces_fColLe :
    UniformDef IsTransitiveClass.{u} 8
      (fun C ys ↦ ClassForces C (ys 0).1 (ys 1).1 (ys 2).1 (ys 3).1 fColLe
        ![(ys 4).1, (ys 5).1, (ys 6).1, (ys 7).1] default) := by
  refine UniformDef.congr (fun C _ ys ↦ ?_) (uDef_classForces fColLe)
  have hvs : (fun i : Fin 4 ↦ (ys ⟨4 + i.1, by omega⟩).1) =
      ![(ys 4).1, (ys 5).1, (ys 6).1, (ys 7).1] := by
    funext i; fin_cases i <;> rfl
  have hxs : (fun j : Fin 0 ↦ (ys ⟨4 + 4 + j.1, by omega⟩).1) = default :=
    funext fun j ↦ Fin.elim0 j
  change ClassForces C (ys 0).1 (ys 1).1 (ys 2).1 (ys 3).1 fColLe _ _ ↔
    ClassForces C (ys 0).1 (ys 1).1 (ys 2).1 (ys 3).1 fColLe
      (fun i : Fin 4 ↦ (ys ⟨4 + i.1, by omega⟩).1)
      (fun j : Fin 0 ↦ (ys ⟨4 + 4 + j.1, by omega⟩).1)
  rw [hvs, hxs]

private theorem uDef_forcedCollapseElem :
    UniformDef IsTransitiveClass.{u} 14
      (fun C xs ↦
        ∃ a ∈ (xs 11).1, ∃ b ∈ (xs 11).1, ∃ p ∈ (xs 7).1,
          ∃ z ∈ C, z = ZFSet.pair a b ∧
          ∃ c ∈ C, HasCheckName C z c ∧ (xs 0).1 = ZFSet.pair c p ∧
          ∃ ta ∈ C, IsClassCandApp C (xs 3).1 (xs 12).1 (xs 6).1 a ta ∧
          ∃ tb ∈ C, IsClassCandApp C (xs 3).1 (xs 12).1 (xs 6).1 b tb ∧
          ClassForces C (xs 3).1 (xs 7).1 (xs 8).1 p fColLe
            ![(xs 2).1, (xs 1).1, ta, tb] default) := by
  refine UniformDef.congr (fun C htr xs ↦ ?_) <|
    UniformDef.ex <| (UniformDef.of_mem 0 12).and <|
    UniformDef.ex <| (UniformDef.of_mem 0 13).and <|
    UniformDef.ex <| (UniformDef.of_mem 0 10).and <|
    UniformDef.ex <| (uDef_isPair.relabel ![3, 2, 0]).and <|
    UniformDef.ex <| (uDef_hasCheckName.relabel ![1, 0]).and <|
    (uDef_isPair.relabel ![0, 2, 5]).and <|
    UniformDef.ex <| (uDef_isClassCandApp.relabel ![0, 5, 9, 18, 12]).and <|
    UniformDef.ex <| (uDef_isClassCandApp.relabel ![0, 5, 10, 19, 13]).and <|
    (uDef_classForces_fColLe.relabel ![10, 14, 15, 4, 9, 8, 1, 0])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨a, ha, b, hb, p, hp, z, hzC, hzEq, c, hcC, hcChk, hwEq, ta, htaC, hta, tb, htbC,
      htb, hcf⟩
    exact ⟨⟨a, htr.mem_of_mem (xs 11).2 ha⟩, ha, ⟨b, htr.mem_of_mem (xs 11).2 hb⟩, hb,
      ⟨p, htr.mem_of_mem (xs 7).2 hp⟩, hp, ⟨z, hzC⟩, hzEq, ⟨c, hcC⟩, hcChk, hwEq,
      ⟨ta, htaC⟩, hta, ⟨tb, htbC⟩, htb, hcf⟩
  · rintro ⟨a, ha, b, hb, p, hp, z, hzEq, c, hcChk, hwEq, ta, hta, tb, htb, hcf⟩
    exact ⟨a.1, ha, b.1, hb, p.1, hp, z.1, z.2, hzEq, c.1, c.2, hcChk, hwEq,
      ta.1, ta.2, hta, tb.1, tb.2, htb, hcf⟩

/-- `IsClassForcedCollapseLe` is uniformly first-order definable across transitive classes. -/
theorem uDef_isClassForcedCollapseLe :
    UniformDef IsTransitiveClass.{u} 7
      (fun C xs ↦ IsClassForcedCollapseLe C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1
        (xs 4).1 (xs 5).1 (xs 6).1) := by
  refine UniformDef.congr (fun C _ xs ↦ ?_) <|
    UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
    UniformDef.ex <| (uDef_isUnion.relabel ![4, 5, 0]).and <|
    UniformDef.ex <| ((uDef_succIter 8).relabel ![1, 0]).and <|
    UniformDef.ex <| (uDef_hasNameSlice.relabel ![4, 1, 0]).and <|
    UniformDef.ex <| (uDef_hasCheckName.relabel ![7, 0]).and <|
    UniformDef.ex <| (uDef_hasCheckName.relabel ![9, 0]).and <|
    UniformDef.all <| (UniformDef.of_mem 0 13).iff uDef_forcedCollapseElem
  simp only [IsClassForcedCollapseLe, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨e, heC, he, u, huC, hu, μ, hμC, hμ, K, hKC, hK, c1, hc1C, hc1, c2, hc2C, hc2,
      hall⟩
    exact ⟨⟨e, heC⟩, he, ⟨u, huC⟩, hu, ⟨μ, hμC⟩, hμ, ⟨K, hKC⟩, hK,
      ⟨c1, hc1C⟩, hc1, ⟨c2, hc2C⟩, hc2, fun w ↦ hall w.1 w.2⟩
  · rintro ⟨e, he, u, hu, μ, hμ, K, hK, c1, hc1, c2, hc2, hall⟩
    exact ⟨e.1, e.2, he, u.1, u.2, hu, μ.1, μ.2, hμ, K.1, K.2, hK, c1.1, c1.2, hc1,
      c2.1, c2.2, hc2, fun w hwC ↦ hall ⟨w, hwC⟩⟩

private theorem isClassForcedCollapseLe_iff_of_exact {C M : ZFClass.{u}}
    (htr : C.IsTransitiveClass)
    {pSet leSet om1 β Q enum leOut : ZFSet.{u}}
    (hleOutC : leOut ∈ C)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (henum : ZFSet.IsZFPartialFunc enum)
    (heC : (∅ : ZFSet.{u}) ∈ C) (huC : om1 ∪ β ∈ C)
    (hμC : colSliceSet om1 β ∈ C)
    (hKC : nameSlice M pSet (colSliceOrd om1 β) ∈ C)
    (hNS : ∀ y, HasNameSlice C pSet (colSliceSet om1 β) y ↔
      y = nameSlice M pSet (colSliceOrd om1 β))
    (hc1C : ZFSet.checkName ∅ om1 ∈ C)
    (hc1 : ∀ y, HasCheckName C om1 y ↔ y = ZFSet.checkName ∅ om1)
    (hc2C : ZFSet.checkName ∅ β ∈ C)
    (hc2 : ∀ y, HasCheckName C β y ↔ y = ZFSet.checkName ∅ β)
    (hpairC : ∀ a ∈ Q, ∀ b ∈ Q, ZFSet.pair a b ∈ C)
    (hchkPairC : ∀ a ∈ Q, ∀ b ∈ Q, ZFSet.checkName ∅ (ZFSet.pair a b) ∈ C)
    (hchkPair : ∀ a ∈ Q, ∀ b ∈ Q, ∀ y,
      HasCheckName C (ZFSet.pair a b) y ↔ y = ZFSet.checkName ∅ (ZFSet.pair a b))
    (hpairOutC : ∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet,
      ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair a b)) p ∈ C)
    (hCF : ∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet,
      ClassForces C (nameSlice M pSet (colSliceOrd om1 β)) pSet leSet p fColLe
        ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β,
          candApp (nameSlice M pSet (colSliceOrd om1 β)) enum a,
          candApp (nameSlice M pSet (colSliceOrd om1 β)) enum b] default ↔
      PfaForces (setClass (nameSlice M pSet (colSliceOrd om1 β))) pSet leSet p fColLe
        ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β,
          candApp (nameSlice M pSet (colSliceOrd om1 β)) enum a,
          candApp (nameSlice M pSet (colSliceOrd om1 β)) enum b] default) :
    IsClassForcedCollapseLe C pSet leSet om1 β Q enum leOut ↔
      leOut = forcedCollapseLe M pSet leSet om1 β Q enum := by
  let K := nameSlice M pSet (colSliceOrd om1 β)
  have hμEq : colSliceSet om1 β = succIter 8 (om1 ∪ β) := colSliceSet_eq_succIter hom1 hβ
  have hElemIff : ∀ w ∈ C,
      (∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
        ∃ z ∈ C, z = ZFSet.pair a b ∧
        ∃ c ∈ C, HasCheckName C z c ∧ w = ZFSet.pair c p ∧
        ∃ ta ∈ C, IsClassCandApp C K enum ∅ a ta ∧
        ∃ tb ∈ C, IsClassCandApp C K enum ∅ b tb ∧
        ClassForces C K pSet leSet p fColLe
          ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, ta, tb] default) ↔
      w ∈ forcedCollapseLe M pSet leSet om1 β Q enum := fun w _ ↦ by
    rw [mem_forcedCollapseLe_iff]
    constructor
    · rintro ⟨a, ha, b, hb, p, hp, z, _, rfl, c, _, hcChk, hwEq, ta, htaC, hta,
        tb, htbC, htb, hcf⟩
      have hcEq : c = ZFSet.checkName ∅ (ZFSet.pair a b) := (hchkPair a ha b hb c).mp hcChk
      have htaEq : ta = candApp K enum a :=
        (isClassCandApp_iff htr hKC henum heC).mp ⟨htaC, hta⟩
      have htbEq : tb = candApp K enum b :=
        (isClassCandApp_iff htr hKC henum heC).mp ⟨htbC, htb⟩
      subst hcEq; subst htaEq; subst htbEq
      exact ⟨a, ha, b, hb, p, hp, hwEq, (hCF a ha b hb p hp).mp hcf⟩
    · rintro ⟨a, ha, b, hb, p, hp, hwEq, hfor⟩
      have htaSpec := (isClassCandApp_iff htr hKC henum heC).mpr (rfl : candApp K enum a = _)
      have htbSpec := (isClassCandApp_iff htr hKC henum heC).mpr (rfl : candApp K enum b = _)
      exact ⟨a, ha, b, hb, p, hp, ZFSet.pair a b, hpairC a ha b hb, rfl,
        ZFSet.checkName ∅ (ZFSet.pair a b), hchkPairC a ha b hb,
        (hchkPair a ha b hb _).mpr rfl, hwEq,
        candApp K enum a, htaSpec.1, htaSpec.2, candApp K enum b, htbSpec.1, htbSpec.2,
        (hCF a ha b hb p hp).mpr hfor⟩
  constructor
  · rintro ⟨e, _, rfl, u, _, rfl, μ, _, hμ, K', _, hK', c1, _, hc1', c2, _, hc2', hall⟩
    have hμ' : μ = colSliceSet om1 β := hμ.trans hμEq.symm
    subst hμ'
    have hKEq : K' = K := (hNS K').mp hK'
    have hc1Eq : c1 = ZFSet.checkName ∅ om1 := (hc1 c1).mp hc1'
    have hc2Eq : c2 = ZFSet.checkName ∅ β := (hc2 c2).mp hc2'
    subst hKEq; subst hc1Eq; subst hc2Eq
    apply ZFSet.ext; intro w
    constructor
    · intro hw
      have hwC : w ∈ C := htr.mem_of_mem hleOutC hw
      exact (hElemIff w hwC).mp ((hall w hwC).mp hw)
    · intro hw
      obtain ⟨a, ha, b, hb, p, hp, rfl, _⟩ := mem_forcedCollapseLe_iff.mp hw
      have hwC : ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair a b)) p ∈ C :=
        hpairOutC a ha b hb p hp
      exact (hall _ hwC).mpr ((hElemIff _ hwC).mpr hw)
  · rintro rfl
    refine ⟨∅, heC, rfl, om1 ∪ β, huC, rfl, colSliceSet om1 β, hμC, hμEq, K, hKC,
      (hNS K).mpr rfl, ZFSet.checkName ∅ om1, hc1C, (hc1 _).mpr rfl,
      ZFSet.checkName ∅ β, hc2C, (hc2 _).mpr rfl, fun w hwC ↦ ?_⟩
    exact (hElemIff w hwC).symm

private theorem nameSlice_colSliceOrd_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet om1 β : ZFSet.{u}} (hpM : pSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) :
    nameSlice M pSet (colSliceOrd om1 β) ∈ M :=
  hM.nameSlice_mem hpM (colSliceSet_mem_of_isOrdinal hM hom1 hβ hom1M hβM)

/-- Inside any transitive `ZF` model `M`, `forcedCollapseLe` belongs to `M`. -/
theorem IsZFModel.forcedCollapseLe_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet om1 β Q enum : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hQM : Q ∈ M) (henumM : enum ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (henum : ZFSet.IsZFPartialFunc enum) :
    forcedCollapseLe M pSet leSet om1 β Q enum ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have heM : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  let K := nameSlice M pSet (colSliceOrd om1 β)
  have hKM : K ∈ M := nameSlice_colSliceOrd_mem hM hpM hom1M hβM hom1 hβ
  have hc1M : ZFSet.checkName ∅ om1 ∈ M := hM.pfa_check_mem heM hom1M
  have hc2M : ZFSet.checkName ∅ β ∈ M := hM.pfa_check_mem heM hβM
  have hQQM : Q.prod Q ∈ M := hrud.prod_mem hQM hQM
  obtain ⟨cf', hcf'M, hcf'pf, hcf'Dom, hcf'Val⟩ := hM.exists_checkName_func heM hQQM
  have hRanEq : (ZFSet.iUnion fun z : Q.prod Q ↦ {ZFSet.checkName (∅ : ZFSet.{u}) z.1}) =
      ZFSet.pfaRn cf' := by
    ext y
    rw [ZFSet.mem_iUnion, ZFSet.pfa_mem_ran_i]
    constructor
    · rintro ⟨⟨z, hz⟩, hy⟩
      exact ⟨z, (ZFSet.mem_singleton.mp hy) ▸ hcf'Val z hz⟩
    · rintro ⟨z, hzy⟩
      have hz : z ∈ Q.prod Q := hcf'Dom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hzy⟩
      exact ⟨⟨z, hz⟩, ZFSet.mem_singleton.mpr (hcf'pf.2 z y _ hzy (hcf'Val z hz))⟩
  have hAmbM : (ZFSet.pfaRn cf').prod pSet ∈ M :=
    hrud.prod_mem (hM.zfRan_mem hcf'M) hpM
  let params : Fin 13 → M :=
    ![⟨ZFSet.checkName ∅ β, hc2M⟩, ⟨ZFSet.checkName ∅ om1, hc1M⟩, ⟨K, hKM⟩,
      ⟨colSliceSet om1 β, colSliceSet_mem_of_isOrdinal hM hom1 hβ hom1M hβM⟩,
      ⟨om1 ∪ β, hrud.union_mem hom1M hβM⟩, ⟨∅, heM⟩,
      ⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨om1, hom1M⟩, ⟨β, hβM⟩, ⟨Q, hQM⟩,
      ⟨enum, henumM⟩, ⟨∅, heM⟩]
  let P : ZFSet.{u} → Prop := fun w ↦
    ∃ a ∈ Q, ∃ b ∈ Q, ∃ p ∈ pSet,
      ∃ z ∈ M, z = ZFSet.pair a b ∧
      ∃ c ∈ M, HasCheckName M z c ∧ w = ZFSet.pair c p ∧
      ∃ ta ∈ M, IsClassCandApp M K enum ∅ a ta ∧
      ∃ tb ∈ M, IsClassCandApp M K enum ∅ b tb ∧
      ClassForces M K pSet leSet p fColLe
        ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, ta, tb] default
  have hDef1 : ModelDef M 1 (fun xs ↦ P (xs 0).1) :=
    ModelDef.congr (fun _ ↦ Iff.rfl) <|
      (uDef_forcedCollapseElem.toModelDef htr).fixSuffix params
  have hSepM : ((ZFSet.pfaRn cf').prod pSet).sep P ∈ M :=
    hDef1.sep_mem htr hM.satisfiesComprehension hAmbM
  have hEq : forcedCollapseLe M pSet leSet om1 β Q enum =
      ((ZFSet.pfaRn cf').prod pSet).sep P := by
    ext w
    rw [mem_forcedCollapseLe_iff, ZFSet.mem_sep, ← hRanEq, ZFSet.mem_prod]
    have hCF : ∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet,
        ClassForces M K pSet leSet p fColLe
          ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β,
            candApp K enum a, candApp K enum b] default ↔
        PfaForces (setClass K) pSet leSet p fColLe
          ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β,
            candApp K enum a, candApp K enum b] default := fun a _ b _ _ _ ↦ by
      have htaM : candApp K enum a ∈ M :=
        ((isClassCandApp_iff htr hKM henum heM).mpr rfl).1
      have htbM : candApp K enum b ∈ M :=
        ((isClassCandApp_iff htr hKM henum heM).mpr rfl).1
      exact classForces_iff_forces fColLe (S := {z | z ∈ M})
        (fun τ hτ ↦ htr.mem_of_mem hKM hτ)
        (fun _ _ _ hσ hτ ↦ hasForcesEq_iff_forcesEq hM hpM hleM hσ hτ)
        (fun _ _ _ hσ hτ ↦ hasForcesMem_iff_forcesMem hM hpM hleM hσ hτ)
        (fun i ↦ by fin_cases i <;> assumption) (fun j ↦ Fin.elim0 j)
    constructor
    · rintro ⟨a, ha, b, hb, p, hp, rfl, hfor⟩
      have habM : ZFSet.pair a b ∈ M :=
        hrud.pair_mem (htr.mem_of_mem hQM ha) (htr.mem_of_mem hQM hb)
      have htaSpec := (isClassCandApp_iff htr hKM henum heM).mpr (rfl : candApp K enum a = _)
      have htbSpec := (isClassCandApp_iff htr hKM henum heM).mpr (rfl : candApp K enum b = _)
      refine ⟨⟨_, ZFSet.mem_iUnion.mpr
            ⟨⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩,
              ZFSet.mem_singleton.mpr rfl⟩, p, hp, rfl⟩,
        a, ha, b, hb, p, hp, ZFSet.pair a b, habM, rfl,
        ZFSet.checkName ∅ (ZFSet.pair a b), hM.pfa_check_mem heM habM,
        (hasCheckName_iff_eq hM habM).mpr rfl, rfl,
        candApp K enum a, htaSpec.1, htaSpec.2, candApp K enum b, htbSpec.1, htbSpec.2,
        (hCF a ha b hb p hp).mpr hfor⟩
    · rintro ⟨_, a, ha, b, hb, p, hp, z, hzM, rfl, c, _, hcChk, hwEq, ta, htaM, hta,
        tb, htbM, htb, hcf⟩
      have hcEq : c = ZFSet.checkName ∅ (ZFSet.pair a b) := (hasCheckName_iff_eq hM hzM).mp hcChk
      have htaEq : ta = candApp K enum a :=
        (isClassCandApp_iff htr hKM henum heM).mp ⟨htaM, hta⟩
      have htbEq : tb = candApp K enum b :=
        (isClassCandApp_iff htr hKM henum heM).mp ⟨htbM, htb⟩
      subst hcEq; subst htaEq; subst htbEq
      exact ⟨a, ha, b, hb, p, hp, hwEq, (hCF a ha b hb p hp).mp hcf⟩
  exact hEq.symm ▸ hSepM

/-- Inside any transitive `ZF` model `M`, `IsClassForcedCollapseLe M` equals equality with
`forcedCollapseLe M`. -/
theorem isClassForcedCollapseLe_iff_eq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet om1 β Q enum leOut : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hQM : Q ∈ M) (hleOutM : leOut ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (henum : ZFSet.IsZFPartialFunc enum) :
    IsClassForcedCollapseLe M pSet leSet om1 β Q enum leOut ↔
      leOut = forcedCollapseLe M pSet leSet om1 β Q enum := by
  have hμM : colSliceSet om1 β ∈ M := colSliceSet_mem_of_isOrdinal hM hom1 hβ hom1M hβM
  have hKM : nameSlice M pSet (colSliceOrd om1 β) ∈ M :=
    nameSlice_colSliceOrd_mem hM hpM hom1M hβM hom1 hβ
  have heM : (∅ : ZFSet.{u}) ∈ M := hM.isRudimentaryClosed.empty_mem
  have hc1M : ZFSet.checkName ∅ om1 ∈ M := hM.pfa_check_mem heM hom1M
  have hc2M : ZFSet.checkName ∅ β ∈ M := hM.pfa_check_mem heM hβM
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let K := nameSlice M pSet (colSliceOrd om1 β)
  refine isClassForcedCollapseLe_iff_of_exact htr hleOutM hom1 hβ henum
    heM (hrud.union_mem hom1M hβM) hμM hKM
    (fun _ ↦ hasNameSlice_iff_eq hM hpM hμM)
    hc1M (fun _ ↦ hasCheckName_iff_eq hM hom1M)
    hc2M (fun _ ↦ hasCheckName_iff_eq hM hβM)
    (fun a ha b hb ↦ hrud.pair_mem (htr.mem_of_mem hQM ha) (htr.mem_of_mem hQM hb))
    (fun a ha b hb ↦ hM.pfa_check_mem heM
      (hrud.pair_mem (htr.mem_of_mem hQM ha) (htr.mem_of_mem hQM hb)))
    (fun a ha b hb _ ↦ hasCheckName_iff_eq hM
      (hrud.pair_mem (htr.mem_of_mem hQM ha) (htr.mem_of_mem hQM hb)))
    (fun a ha b hb p hp ↦ hrud.pair_mem
      (hM.pfa_check_mem heM (hrud.pair_mem (htr.mem_of_mem hQM ha) (htr.mem_of_mem hQM hb)))
      (htr.mem_of_mem hpM hp))
    (fun a _ b _ _ _ ↦ by
      have htaM : candApp K enum a ∈ M := ((isClassCandApp_iff htr hKM henum heM).mpr rfl).1
      have htbM : candApp K enum b ∈ M := ((isClassCandApp_iff htr hKM henum heM).mpr rfl).1
      exact classForces_iff_forces fColLe (S := {z | z ∈ M})
        (fun τ hτ ↦ htr.mem_of_mem hKM hτ)
        (fun _ _ _ hσ hτ ↦ hasForcesEq_iff_forcesEq hM hpM hleM hσ hτ)
        (fun _ _ _ hσ hτ ↦ hasForcesMem_iff_forcesMem hM hpM hleM hσ hτ)
        (fun i ↦ by fin_cases i <;> assumption) (fun j ↦ Fin.elim0 j))

private lemma pair_mem_rankSlice_of_isSuccLimit {M : ZFClass.{u}} (hM : M.IsZFModel)
    {θ : Ordinal.{u}} (hθLim : Order.IsSuccLimit θ) {a b : ZFSet.{u}}
    (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    ZFSet.pair a b ∈ rankSlice M θ := by
  obtain ⟨har, haM⟩ := mem_rankSlice_iff.mp ha
  obtain ⟨hbr, hbM⟩ := mem_rankSlice_iff.mp hb
  let γ := max a.rank b.rank + 1
  have hγθ : γ < θ :=
    hθLim.succ_lt (max_lt (ZFSet.mem_vonNeumann.mp har) (ZFSet.mem_vonNeumann.mp hbr))
  have haγ : a ∈ rankSlice M γ :=
    mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_left _ _)), haM⟩
  have hbγ : b ∈ rankSlice M γ :=
    mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_right _ _)), hbM⟩
  have hγ2 : γ + 2 < θ := by
    have h1 : γ + 1 < θ := hθLim.succ_lt hγθ
    have h2 : (γ + 1) + 1 < θ := hθLim.succ_lt h1
    have h11 : (1 : Ordinal.{u}) + 1 = 2 := by norm_num
    rw [add_assoc, h11] at h2
    exact h2
  exact rankSlice_subset_of_le hγ2.le (pair_mem_rankSlice hM haγ hbγ)

/-- On `setClass (rankSlice M θ)` (`ω < θ` an `M`-cardinal), `IsClassForcedCollapseLe` agrees
with `forcedCollapseLe M`. -/
theorem isClassForcedCollapseLe_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet leSet om1 β Q enum leOut : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hom1θ : om1 ∈ rankSlice M θ) (hβθ : β ∈ rankSlice M θ)
    (hQθ : Q ∈ rankSlice M θ) (hleOutθ : leOut ∈ rankSlice M θ)
    (hKθ : nameSlice M pSet (colSliceOrd om1 β) ∈ rankSlice M θ)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (henum : ZFSet.IsZFPartialFunc enum) :
    IsClassForcedCollapseLe (setClass (rankSlice M θ)) pSet leSet om1 β Q enum leOut ↔
      leOut = forcedCollapseLe M pSet leSet om1 β Q enum := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hVtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have heθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ :=
    empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hωθ)
  have huθ : om1 ∪ β ∈ rankSlice M θ := by
    have h1 := mem_rankSlice_iff.mp hom1θ
    have h2 := mem_rankSlice_iff.mp hβθ
    have hurk : (om1 ∪ β).rank < θ := by
      have hle : (om1 ∪ β).rank ≤ max om1.rank β.rank :=
        ZFSet.subset_vonNeumann.mp fun z hz ↦ by
          rw [ZFSet.mem_vonNeumann]
          rcases ZFSet.mem_union.mp hz with h | h
          · exact (ZFSet.rank_lt_of_mem h).trans_le (le_max_left _ _)
          · exact (ZFSet.rank_lt_of_mem h).trans_le (le_max_right _ _)
      exact hle.trans_lt (max_lt (ZFSet.mem_vonNeumann.mp h1.1) (ZFSet.mem_vonNeumann.mp h2.1))
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hurk, hrud.union_mem h1.2 h2.2⟩
  have hμθ : colSliceSet om1 β ∈ rankSlice M θ := by
    have h1 := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hom1θ).1
    have h2 := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hβθ).1
    have h8ω : (8 : Ordinal.{u}) < Ordinal.omega0 := by
      exact_mod_cast Ordinal.natCast_lt_omega0 8
    have hlt : colSliceOrd om1 β < θ :=
      hM.add_lt_of_isInnerModelCardinal hωθ.le hθ (max_lt h1 h2) (h8ω.trans hωθ)
    exact ord_mem_rankSlice (colSliceSet_mem_of_isOrdinal hzf hom1 hβ
      (mem_rankSlice_iff.mp hom1θ).2 (mem_rankSlice_iff.mp hβθ).2) hlt
  have hc1θ : ZFSet.checkName ∅ om1 ∈ rankSlice M θ :=
    checkName_mem_rankSlice hM hωθ hθ hom1θ
  have hc2θ : ZFSet.checkName ∅ β ∈ rankSlice M θ :=
    checkName_mem_rankSlice hM hωθ hθ hβθ
  have hPairθ : ∀ a ∈ Q, ∀ b ∈ Q, ZFSet.pair a b ∈ rankSlice M θ := fun a ha b hb ↦ by
    have hlim := hzf.pfa_isSuccLim_card hωθ.le hθ
    exact pair_mem_rankSlice_of_isSuccLimit hzf hlim (hVtr _ hQθ ha) (hVtr _ hQθ hb)
  have hPairOutθ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ p ∈ pSet,
      ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair a b)) p ∈ rankSlice M θ :=
    fun a ha b hb p hp ↦ by
      have hlim := hzf.pfa_isSuccLim_card hωθ.le hθ
      exact pair_mem_rankSlice_of_isSuccLimit hzf hlim
        (checkName_mem_rankSlice hM hωθ hθ (hPairθ a ha b hb)) (hVtr _ hpθ hp)
  let K := nameSlice M pSet (colSliceOrd om1 β)
  refine isClassForcedCollapseLe_iff_of_exact hVtr hleOutθ hom1 hβ henum
    heθ huθ hμθ hKθ
    (fun _ ↦ hasNameSlice_rankSlice_iff hM hωθ hθ hpθ hμθ hKθ)
    hc1θ (fun _ ↦ hasCheckName_rankSlice_iff hM hωθ hθ hom1θ)
    hc2θ (fun _ ↦ hasCheckName_rankSlice_iff hM hωθ hθ hβθ)
    hPairθ (fun a ha b hb ↦ checkName_mem_rankSlice hM hωθ hθ (hPairθ a ha b hb))
    (fun a ha b hb _ ↦ hasCheckName_rankSlice_iff hM hωθ hθ (hPairθ a ha b hb))
    hPairOutθ
    (fun a _ b _ _ _ ↦ by
      have htaθ : candApp K enum a ∈ rankSlice M θ :=
        ((isClassCandApp_iff hVtr hKθ henum heθ).mpr rfl).1
      have htbθ : candApp K enum b ∈ rankSlice M θ :=
        ((isClassCandApp_iff hVtr hKθ henum heθ).mpr rfl).1
      exact classForces_iff_forces fColLe (S := {z | z ∈ rankSlice M θ})
        (fun τ hτ ↦ hVtr _ hKθ hτ)
        (fun _ _ _ hσ hτ ↦ hasForcesEq_rankSlice_iff hM hωθ hθ hpθ hleθ hσ hτ)
        (fun _ _ _ hσ hτ ↦ hasForcesMem_rankSlice_iff hM hωθ hθ hpθ hleθ hσ hτ)
        (fun i ↦ by fin_cases i <;> assumption) (fun j ↦ Fin.elim0 j))

end CollapseDefinability

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section CollapseDefinability

/-- Preservation of `forcedCollapseLe` by `uc.jApp` into `IsClassForcedCollapseLe (setClass uc.N)`.
-/
theorem UltCollapse.isClassForcedCollapseLe_jApp {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet om1 β Q enum leOut : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hom1θ : om1 ∈ rankSlice M θ) (hβθ : β ∈ rankSlice M θ)
    (hQθ : Q ∈ rankSlice M θ) (henumθ : enum ∈ rankSlice M θ)
    (hleOutθ : leOut ∈ rankSlice M θ)
    (hKθ : nameSlice M pSet (colSliceOrd om1 β) ∈ rankSlice M θ)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (henum : ZFSet.IsZFPartialFunc enum) :
    leOut = forcedCollapseLe M pSet leSet om1 β Q enum ↔
      IsClassForcedCollapseLe (setClass uc.N) (uc.jApp pSet) (uc.jApp leSet)
        (uc.jApp om1) (uc.jApp β) (uc.jApp Q) (uc.jApp enum) (uc.jApp leOut) := by
  rw [← isClassForcedCollapseLe_rankSlice_iff hM hωθ hθ hpθ hleθ hom1θ hβθ hQθ hleOutθ
    hKθ hom1 hβ henum]
  exact uc.elementary_rankSlice hM hU hωθ hθ uDef_isClassForcedCollapseLe
    ![⟨pSet, hpθ⟩, ⟨leSet, hleθ⟩, ⟨om1, hom1θ⟩, ⟨β, hβθ⟩, ⟨Q, hQθ⟩,
      ⟨enum, henumθ⟩, ⟨leOut, hleOutθ⟩]

end CollapseDefinability

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

section CollapseDefinability

/-- `CoversColNames M pSet om1 β Q enum` says that `candApp K enum` restricted to `Q` hits every
`τ ∈ nameSlice M pSet (colSliceOrd om1 β)`. -/
def CoversColNames (C : ZFClass.{u}) (pSet om1 β Q enum : ZFSet.{u}) : Prop :=
  ∃ e ∈ C, e = ∅ ∧
  ∃ u ∈ C, u = om1 ∪ β ∧
  ∃ μ ∈ C, μ = succIter 8 u ∧
  ∃ K ∈ C, HasNameSlice C pSet μ K ∧
  ∀ τ ∈ K, ∃ a ∈ Q, IsClassCandApp C K enum e a τ

/-- `CoversColNames` is uniformly first-order definable over transitive classes. -/
theorem uDef_coversColNames :
    UniformDef IsTransitiveClass.{u} 5
      (fun C xs ↦ CoversColNames C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1) := by
  refine UniformDef.congr (fun C htr xs ↦ ?_) <|
    UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
    UniformDef.ex <| (uDef_isUnion.relabel ![3, 4, 0]).and <|
    UniformDef.ex <| ((uDef_succIter 8).relabel ![1, 0]).and <|
    UniformDef.ex <| (uDef_hasNameSlice.relabel ![4, 1, 0]).and <|
    UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
    UniformDef.ex <| (UniformDef.of_mem 0 9).and <|
      (uDef_isClassCandApp.relabel ![1, 0, 2, 10, 5])
  simp only [CoversColNames, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · rintro ⟨e, heC, he, u, huC, hu, μ, hμC, hμ, K, hKC, hK, hcov⟩
    refine ⟨⟨e, heC⟩, he, ⟨u, huC⟩, hu, ⟨μ, hμC⟩, hμ,
      ⟨K, hKC⟩, hK, fun τ hτ ↦ ?_⟩
    obtain ⟨a, haQ, hca⟩ := hcov τ.1 hτ
    exact ⟨⟨a, htr.mem_of_mem (xs 3).2 haQ⟩, haQ, hca⟩
  · rintro ⟨e, he, u, hu, μ, hμ, K, hK, hcov⟩
    refine ⟨e.1, e.2, he, u.1, u.2, hu, μ.1, μ.2, hμ, K.1, K.2, hK, fun τ hτ ↦ ?_⟩
    obtain ⟨a, haQ, hca⟩ := hcov ⟨τ, htr.mem_of_mem K.2 hτ⟩ hτ
    exact ⟨a.1, haQ, hca⟩

theorem coversColNames_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet om1 β Q enum : ZFSet.{u}} (hpM : pSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (henum : ZFSet.IsZFPartialFunc enum) :
    CoversColNames M pSet om1 β Q enum ↔
      ∀ τ ∈ nameSlice M pSet (colSliceOrd om1 β),
        ∃ a ∈ Q, candApp (nameSlice M pSet (colSliceOrd om1 β)) enum a = τ := by
  have hμM : colSliceSet om1 β ∈ M := colSliceSet_mem_of_isOrdinal hM hom1 hβ hom1M hβM
  have hKM : nameSlice M pSet (colSliceOrd om1 β) ∈ M := hM.nameSlice_mem hpM hμM
  have heM : (∅ : ZFSet.{u}) ∈ M := hM.isRudimentaryClosed.empty_mem
  let K := nameSlice M pSet (colSliceOrd om1 β)
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  constructor
  · rintro ⟨e, _, rfl, u, _, rfl, μ, _, hμ, K', _, hK', hcov⟩ τ hτ
    have hμEq : μ = colSliceSet om1 β := hμ.trans (colSliceSet_eq_succIter hom1 hβ).symm
    subst hμEq
    have hKEq : K' = K := (hasNameSlice_iff_eq hM hpM hμM).mp hK'
    subst hKEq
    obtain ⟨a, haQ, hca⟩ := hcov τ hτ
    exact ⟨a, haQ,
      ((isClassCandApp_iff htr hKM henum heM).mp ⟨htr.mem_of_mem hKM hτ, hca⟩).symm⟩
  · intro hcov
    refine ⟨∅, heM, rfl, om1 ∪ β, hrud.union_mem hom1M hβM, rfl, colSliceSet om1 β, hμM,
      colSliceSet_eq_succIter hom1 hβ, K, hKM, (hasNameSlice_iff_eq hM hpM hμM).mpr rfl,
      fun τ hτ ↦ ?_⟩
    obtain ⟨a, haQ, hEq⟩ := hcov τ hτ
    exact ⟨a, haQ, ((isClassCandApp_iff htr hKM henum heM).mpr hEq.symm).2⟩

end CollapseDefinability

end ZFClass
