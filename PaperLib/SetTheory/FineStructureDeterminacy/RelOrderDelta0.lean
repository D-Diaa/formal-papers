module

public import PaperLib.SetTheory.FineStructureDeterminacy.RelDefinableDelta0

/-!
# $\Delta_0$ Formulas for the Canonical Well-Ordering Step

This module establishes $\Delta_0$ `Language.set` formulas and inner-model membership theorems for:
1. `isUnionRangeF` (union of the range of a function `F`),
2. `TermLT0`, `OptRel`, and parametric `CodeLex` (`isTermLT0F`, `isOptRelF`, `isCodeLexF`),
3. `wCodeBase`, `wCodeStep`, `wCodeSeq`, `wCodeAll` and their membership in every inner model,
4. `CodeDefines`, `IsLeastCode`, `nextWellOrder` and `nextWellOrder_mem_of_isInnerModel`,
5. The bundled auxiliary witness `stageAux a t Wt` and the $\Delta_0$ successor-stage formula
   `isNextStageF` characterizing `t' = relDefinablePowerset a t ∧ Wt' = nextWellOrder a t Wt ∧
   aux = stageAux a t Wt`.

## Main declarations
* `ZFSet.isUnionRangeF`, `ZFSet.isTermLT0F`, `ZFSet.isOptRelF`, `ZFSet.isCodeLexF`.
* `ZFSet.isWCodeBaseMemF`, `ZFSet.isWCodeBaseF`, `ZFSet.isWCodeStepCondF`,
  `ZFSet.isWCodeStepMemF`, `ZFSet.isWCodeStepF`, `ZFSet.isWCodeSeqF`,
  `ZFSet.pairDom_mem_of_isInnerModel`, `ZFSet.wCodeBase_mem_of_isInnerModel`,
  `ZFSet.wCodeStep_mem_of_isInnerModel`, `ZFSet.wCodeLevel_mem_of_isInnerModel`,
  `ZFSet.wCodeSeq_mem_of_isInnerModel`, `ZFSet.wCodeAll_mem_of_isInnerModel`.
* `ZFSet.codeDefinesF`, `ZFSet.isLeastCodeF`, `ZFSet.isNextOrderCondF`, `ZFSet.isNextOrderMemF`,
  `ZFSet.isNextOrderF`, `ZFSet.nextWellOrder_mem_of_isInnerModel`.
* `ZFSet.stageAux`, `ZFSet.stageAux_mem_of_isInnerModel`, `ZFSet.isNextStageF`,
  `ZFSet.realize_isNextStageF_zfSet`.
-/

@[expose] public section

open FirstOrder Language FirstOrder.Language.BoundedFormula

universe u

namespace ZFSet

section OrderDelta0

variable {α : Type*}

/-! ### $\Delta_0$ union of range of a function -/

/-- $\Delta_0$ formula characterizing `U = ⋃ { y | ∃ k, pair k y ∈ F }`. -/
def isUnionRangeF {n : ℕ} (U F : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll U
    (bdEx (liftT F)
      (bdExPair (lastVar (n + 1))
        ((liftT3 (lastVar n)).bdMem (lastVar (n + 3))))) ⊓
  bdAll F
    (bdAllPair (lastVar n)
      (isSubsetF (lastVar (n + 2)) (liftT3 U)))

lemma isDelta0_isUnionRangeF {n : ℕ} (U F : Language.set.Term (α ⊕ Fin n)) :
    (isUnionRangeF U F).IsDelta0 :=
  (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdExPair _ (IsDelta0.mem _ _)))).inf
    (IsDelta0.bdAll _ (isDelta0_bdAllPair _ (isDelta0_isSubsetF _ _)))

lemma realize_isUnionRangeF_zfSet {n : ℕ} (U F : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isUnionRangeF U F).Realize v xs ↔
      ∀ x : ZFSet.{u}, x ∈ U.realize (Sum.elim v xs) ↔
        ∃ k y : ZFSet.{u}, pair k y ∈ F.realize (Sum.elim v xs) ∧ x ∈ y := by
  simp only [isUnionRangeF, realize_inf, realize_bdAll, realize_bdEx, realize_bdExPair_zfSet,
    realize_bdAllPair_zfSet, realize_isSubsetF_zfSet, Term.realize_bdMem, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨h1, h2⟩ x
    constructor
    · intro hx
      obtain ⟨p, hp, k, y, rfl, hxy⟩ := h1 x hx
      exact ⟨k, y, hp, hxy⟩
    · rintro ⟨k, y, hky, hxy⟩
      exact h2 (pair k y) hky k y rfl hxy
  · intro h
    refine ⟨fun x hx ↦ ?_, fun p hp k y hky x hxy ↦ ?_⟩
    · obtain ⟨k, y, hky, hxy⟩ := (h x).mp hx
      exact ⟨pair k y, hky, k, y, rfl, hxy⟩
    · subst hky
      exact (h x).mpr ⟨k, y, hp, hxy⟩

lemma realize_isUnionRangeF_mkFnNat {n : ℕ} (U F : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (g : ℕ → ZFSet.{u})
    (hF : F.realize (Sum.elim v xs) = mkFnNat g) :
    (isUnionRangeF U F).Realize v xs ↔ U.realize (Sum.elim v xs) = iUnion g := by
  rw [realize_isUnionRangeF_zfSet, hF]
  constructor
  · intro h
    ext x
    rw [h x, mem_iUnion]
    constructor
    · rintro ⟨k, y, hky, hxy⟩
      obtain ⟨m, hm⟩ := mem_mkFnNat_iff.mp hky
      obtain ⟨_, rfl⟩ := pair_inj.mp hm
      exact ⟨m, hxy⟩
    · rintro ⟨m, hxm⟩
      exact ⟨zfNat m, g m, mem_mkFnNat_iff.mpr ⟨m, rfl⟩, hxm⟩
  · intro hU x
    rw [hU, mem_iUnion]
    constructor
    · rintro ⟨m, hxm⟩
      exact ⟨zfNat m, g m, mem_mkFnNat_iff.mpr ⟨m, rfl⟩, hxm⟩
    · rintro ⟨k, y, hky, hxy⟩
      obtain ⟨m, hm⟩ := mem_mkFnNat_iff.mp hky
      obtain ⟨_, rfl⟩ := pair_inj.mp hm
      exact ⟨m, hxy⟩

/-! ### $\Delta_0$ formulas for `TermLT0`, `OptRel`, and `CodeLex` -/

/-- $\Delta_0$ formula characterizing `TermLT0 t Wt u1 u2` (given `T = termsSet t`, `w = omega`). -/
def isTermLT0F {n : ℕ} (t Wt T w u1 u2 : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  (isEmptyF u1 ⊓ u2.bdMem T) ⊔
  bdExPair u1
    (bdExPair (liftT2 u2)
      (let t4 := liftT4 t
       let Wt4 := liftT4 Wt
       let w4 := liftT4 w
       let a1 := liftT3 (lastVar n)
       let b1 := liftT2 (lastVar (n + 1))
       let a2 := liftT (lastVar (n + 2))
       let b2 := lastVar (n + 3)
       (isNatConstF 0 a1 ⊓ b1.bdMem w4 ⊓ isNatConstF 0 a2 ⊓ b2.bdMem w4 ⊓ b1.bdMem b2) ⊔
       (isNatConstF 0 a1 ⊓ b1.bdMem w4 ⊓ isNatConstF 1 a2 ⊓ b2.bdMem t4) ⊔
       (isNatConstF 1 a1 ⊓ b1.bdMem t4 ⊓ isNatConstF 1 a2 ⊓ b2.bdMem t4 ⊓ isPairMemF b1 b2 Wt4)))

lemma isDelta0_isTermLT0F {n : ℕ} (t Wt T w u1 u2 : Language.set.Term (α ⊕ Fin n)) :
    (isTermLT0F t Wt T w u1 u2).IsDelta0 := by
  refine ((isDelta0_isEmptyF _).inf (IsDelta0.mem _ _)).sup
    (isDelta0_bdExPair _ (isDelta0_bdExPair _ (IsDelta0.sup (IsDelta0.sup ?_ ?_) ?_)))
  · exact ((((isDelta0_isNatConstF 0 _).inf (IsDelta0.mem _ _)).inf
      (isDelta0_isNatConstF 0 _)).inf (IsDelta0.mem _ _)).inf (IsDelta0.mem _ _)
  · exact (((isDelta0_isNatConstF 0 _).inf (IsDelta0.mem _ _)).inf
      (isDelta0_isNatConstF 1 _)).inf (IsDelta0.mem _ _)
  · exact ((((isDelta0_isNatConstF 1 _).inf (IsDelta0.mem _ _)).inf
      (isDelta0_isNatConstF 1 _)).inf (IsDelta0.mem _ _)).inf (isDelta0_isPairMemF _ _ _)

lemma realize_isTermLT0F_zfSet {n : ℕ} (t Wt T w u1 u2 : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hT : T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isTermLT0F t Wt T w u1 u2).Realize v xs ↔
      TermLT0 (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))
        (u1.realize (Sum.elim v xs)) (u2.realize (Sum.elim v xs)) := by
  simp only [isTermLT0F, realize_sup, realize_inf, realize_isEmptyF_zfSet, realize_bdExPair_zfSet,
    realize_isNatConstF_zfSet, realize_isPairMemF_zfSet, Term.realize_bdMem, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT, hT, hw, and_assoc]
  constructor
  · rintro (h0 | ⟨a1, b1, hu1, a2, b2, hu2, (⟨rfl, hb1, rfl, hb2, hlt⟩ | ⟨rfl, hb1, rfl, hb2⟩) |
        ⟨rfl, hb1, rfl, hb2, hW⟩⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨b1, hb1, b2, hb2, hu1, hu2, hlt⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b1, hb1, b2, hb2, hu1, hu2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨b1, hb1, b2, hb2, hu1, hu2, hW⟩))
  · rintro (h0 | ⟨i1, hi1, i2, hi2, hu1, hu2, hlt⟩ |
        ⟨i1, hi1, p2, hp2, hu1, hu2⟩ | ⟨p1, hp1, p2, hp2, hu1, hu2, hW⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨zfNat 0, i1, hu1, zfNat 0, i2, hu2, Or.inl (Or.inl ⟨rfl, hi1, rfl, hi2, hlt⟩)⟩
    · exact Or.inr ⟨zfNat 0, i1, hu1, zfNat 1, p2, hu2, Or.inl (Or.inr ⟨rfl, hi1, rfl, hp2⟩)⟩
    · exact Or.inr ⟨zfNat 1, p1, hu1, zfNat 1, p2, hu2, Or.inr ⟨rfl, hp1, rfl, hp2, hW⟩⟩

/-- $\Delta_0$ formula characterizing `OptRel (pairDom D) W x y`. -/
def isOptRelF {n : ℕ} (D W x y : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  (isEmptyF x ⊓ isPairDomMemF y D) ⊔
  (isPairDomMemF x D ⊓ isPairDomMemF y D ⊓ isPairMemF x y W)

lemma isDelta0_isOptRelF {n : ℕ} (D W x y : Language.set.Term (α ⊕ Fin n)) :
    (isOptRelF D W x y).IsDelta0 :=
  ((isDelta0_isEmptyF _).inf (isDelta0_isPairDomMemF _ _)).sup
    (((isDelta0_isPairDomMemF _ _).inf (isDelta0_isPairDomMemF _ _)).inf
      (isDelta0_isPairMemF _ _ _))

@[simp] lemma realize_isOptRelF_zfSet {n : ℕ} (D W x y : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isOptRelF D W x y).Realize v xs ↔
      OptRel (pairDom (D.realize (Sum.elim v xs))) (W.realize (Sum.elim v xs))
        (x.realize (Sum.elim v xs)) (y.realize (Sum.elim v xs)) := by
  simp only [isOptRelF, realize_sup, realize_inf, realize_isEmptyF_zfSet,
    realize_isPairDomMemF_zfSet, realize_isPairMemF_zfSet, and_assoc]
  rfl

/-- Parametric $\Delta_0$ formula characterizing `CodeLex r c1 c2`. -/
def isCodeLexF {n : ℕ}
    (rF : Language.set.Term (α ⊕ Fin (n + 8)) → Language.set.Term (α ⊕ Fin (n + 8)) →
      Language.set.BoundedFormula α (n + 8))
    (c1 c2 : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  bdExQuad c1
    (bdExQuad (liftT4 c2)
      (let t1 := liftT3 (liftT4 (lastVar n))
       let n1 := liftT2 (liftT4 (lastVar (n + 1)))
       let a1 := liftT (liftT4 (lastVar (n + 2)))
       let b1 := liftT4 (lastVar (n + 3))
       let t2 := liftT3 (lastVar (n + 4))
       let n2 := liftT2 (lastVar (n + 5))
       let a2 := liftT (lastVar (n + 6))
       let b2 := lastVar (n + 7)
       t1.bdMem t2 ⊔
       (t1.bdEqual t2 ⊓
         (n1.bdMem n2 ⊔
          (n1.bdEqual n2 ⊓
            (rF a1 a2 ⊔ (a1.bdEqual a2 ⊓ rF b1 b2)))))))

lemma isDelta0_isCodeLexF {n : ℕ}
    {rF : Language.set.Term (α ⊕ Fin (n + 8)) → Language.set.Term (α ⊕ Fin (n + 8)) →
      Language.set.BoundedFormula α (n + 8)}
    (hrF : ∀ u1 u2, (rF u1 u2).IsDelta0)
    (c1 c2 : Language.set.Term (α ⊕ Fin n)) :
    (isCodeLexF rF c1 c2).IsDelta0 :=
  isDelta0_bdExQuad _ (isDelta0_bdExQuad _
    ((IsDelta0.mem _ _).sup
      ((IsDelta0.equal _ _).inf
        ((IsDelta0.mem _ _).sup
          ((IsDelta0.equal _ _).inf
            ((hrF _ _).sup ((IsDelta0.equal _ _).inf (hrF _ _))))))))

lemma realize_isCodeLexF_zfSet {n : ℕ}
    (rF : Language.set.Term (α ⊕ Fin (n + 8)) → Language.set.Term (α ⊕ Fin (n + 8)) →
      Language.set.BoundedFormula α (n + 8))
    (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (c1 c2 : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hrF : ∀ (t1 n1 a1 b1 t2 n2 a2 b2 : ZFSet.{u})
        (u1 u2 : Language.set.Term (α ⊕ Fin (n + 8))),
      (rF u1 u2).Realize v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs t1) n1) a1) b1) t2) n2) a2) b2) ↔
        r (u1.realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs t1) n1) a1) b1) t2) n2) a2) b2)))
          (u2.realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs t1) n1) a1) b1) t2) n2) a2) b2)))) :
    (isCodeLexF rF c1 c2).Realize v xs ↔
      CodeLex r (c1.realize (Sum.elim v xs)) (c2.realize (Sum.elim v xs)) := by
  simp only [isCodeLexF, realize_bdExQuad_zfSet, realize_sup, realize_inf, realize_bdEqual,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    hrF, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨t1, n1, a1, b1, hc1, t2, n2, a2, b2, hc2, hlex⟩
    exact ⟨t1, n1, a1, b1, t2, n2, a2, b2, hc1, hc2, hlex⟩
  · rintro ⟨t1, n1, a1, b1, t2, n2, a2, b2, hc1, hc2, hlex⟩
    exact ⟨t1, n1, a1, b1, hc1, t2, n2, a2, b2, hc2, hlex⟩

/-! ### $\Delta_0$ formulas for `wCodeBase`, `wCodeStep`, `wCodeSeq`, `wCodeAll` -/

/-- $\Delta_0$ formula characterizing `p ∈ wCodeBase t D0 Wt`. -/
def isWCodeBaseMemF {n : ℕ} (t D0 Wt T w p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair p
    (isPairDomMemF (liftT (lastVar n)) (liftT2 D0) ⊓
     isPairDomMemF (lastVar (n + 1)) (liftT2 D0) ⊓
     isCodeLexF
       (isTermLT0F (liftT4 (liftT4 (liftT2 t))) (liftT4 (liftT4 (liftT2 Wt)))
         (liftT4 (liftT4 (liftT2 T))) (liftT4 (liftT4 (liftT2 w))))
       (liftT (lastVar n)) (lastVar (n + 1)))

lemma isDelta0_isWCodeBaseMemF {n : ℕ} (t D0 Wt T w p : Language.set.Term (α ⊕ Fin n)) :
    (isWCodeBaseMemF t D0 Wt T w p).IsDelta0 :=
  isDelta0_bdExPair _ (((isDelta0_isPairDomMemF _ _).inf (isDelta0_isPairDomMemF _ _)).inf
    (isDelta0_isCodeLexF (fun _ _ ↦ isDelta0_isTermLT0F _ _ _ _ _ _) _ _))

lemma realize_isWCodeBaseMemF_zfSet {n : ℕ} (t D0 Wt T w p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hT : T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isWCodeBaseMemF t D0 Wt T w p).Realize v xs ↔
      p.realize (Sum.elim v xs) ∈
        wCodeBase (t.realize (Sum.elim v xs)) (D0.realize (Sum.elim v xs))
          (Wt.realize (Sum.elim v xs)) := by
  simp only [isWCodeBaseMemF, realize_bdExPair_zfSet, realize_inf, realize_isPairDomMemF_zfSet]
  have hlex : ∀ c1 c2,
      (isCodeLexF
        (isTermLT0F (liftT4 (liftT4 (liftT2 t))) (liftT4 (liftT4 (liftT2 Wt)))
          (liftT4 (liftT4 (liftT2 T))) (liftT4 (liftT4 (liftT2 w))))
        (liftT (lastVar n)) (lastVar (n + 1))).Realize v (Fin.snoc (Fin.snoc xs c1) c2) ↔
        CodeLex (TermLT0 (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))) c1 c2 := by
    intro c1 c2
    rw [realize_isCodeLexF_zfSet _ (TermLT0 (t.realize (Sum.elim v xs))
      (Wt.realize (Sum.elim v xs))) _ _ v (Fin.snoc (Fin.snoc xs c1) c2)
      (fun _ _ _ _ _ _ _ _ u1 u2 ↦ by
        rw [realize_isTermLT0F_zfSet _ _ _ _ _ _ v _ (by simp only [realize_liftT, hT])
          (by simp only [realize_liftT, hw])]
        simp only [realize_liftT])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hlex, realize_liftT, realize_lastVar, mem_wCodeBase_iff, and_assoc]

/-- $\Delta_0$ formula characterizing `W = wCodeBase t D0 Wt`. -/
def isWCodeBaseF {n : ℕ} (W t D0 Wt T w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll W (isWCodeBaseMemF (liftT t) (liftT D0) (liftT Wt) (liftT T) (liftT w) (lastVar n)) ⊓
  bdAll D0
    (bdAllPair (lastVar n)
      (bdAll (liftT3 D0)
        (bdAllPair (lastVar (n + 3))
          (let t14 := liftT4 (liftT4 (liftT2 (liftT4 t)))
           let Wt14 := liftT4 (liftT4 (liftT2 (liftT4 Wt)))
           let T14 := liftT4 (liftT4 (liftT2 (liftT4 T)))
           let w14 := liftT4 (liftT4 (liftT2 (liftT4 w)))
           let c1 := liftT4 (lastVar (n + 1))
           let c2 := liftT (lastVar (n + 4))
           (isCodeLexF (isTermLT0F t14 Wt14 T14 w14) c1 c2).imp
             (isPairMemF c1 c2 (liftT2 (liftT4 W)))))))

lemma isDelta0_isWCodeBaseF {n : ℕ} (W t D0 Wt T w : Language.set.Term (α ⊕ Fin n)) :
    (isWCodeBaseF W t D0 Wt T w).IsDelta0 :=
  (IsDelta0.bdAll _ (isDelta0_isWCodeBaseMemF _ _ _ _ _ _)).inf
    (IsDelta0.bdAll _ (isDelta0_bdAllPair _ (IsDelta0.bdAll _ (isDelta0_bdAllPair _
      ((isDelta0_isCodeLexF (fun _ _ ↦ isDelta0_isTermLT0F _ _ _ _ _ _) _ _).imp
        (isDelta0_isPairMemF _ _ _))))))

lemma realize_isWCodeBaseF_zfSet {n : ℕ} (W t D0 Wt T w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hT : T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isWCodeBaseF W t D0 Wt T w).Realize v xs ↔
      W.realize (Sum.elim v xs) =
        wCodeBase (t.realize (Sum.elim v xs)) (D0.realize (Sum.elim v xs))
          (Wt.realize (Sum.elim v xs)) := by
  simp only [isWCodeBaseF, realize_inf, realize_bdAll, realize_bdAllPair_zfSet, realize_imp,
    realize_isPairMemF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  have hmem : ∀ p,
      (isWCodeBaseMemF (liftT t) (liftT D0) (liftT Wt) (liftT T) (liftT w) (lastVar n)).Realize
        v (Fin.snoc xs p) ↔
        p ∈ wCodeBase (t.realize (Sum.elim v xs)) (D0.realize (Sum.elim v xs))
          (Wt.realize (Sum.elim v xs)) := by
    intro p
    rw [realize_isWCodeBaseMemF_zfSet _ _ _ _ _ _ v (Fin.snoc xs p)
      (by simp only [realize_liftT, hT]) (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
  have hlex : ∀ p1 c1 R1 p2 c2 R2,
      (isCodeLexF
        (isTermLT0F (liftT4 (liftT4 (liftT2 (liftT4 t)))) (liftT4 (liftT4 (liftT2 (liftT4 Wt))))
          (liftT4 (liftT4 (liftT2 (liftT4 T)))) (liftT4 (liftT4 (liftT2 (liftT4 w)))))
        (liftT4 (lastVar (n + 1))) (liftT (lastVar (n + 4)))).Realize v
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs p1) c1) R1) p2) c2) R2) ↔
        CodeLex (TermLT0 (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))) c1 c2 := by
    intro p1 c1 R1 p2 c2 R2
    rw [realize_isCodeLexF_zfSet _ (TermLT0 (t.realize (Sum.elim v xs))
      (Wt.realize (Sum.elim v xs))) _ _ v _ (fun _ _ _ _ _ _ _ _ u1 u2 ↦ by
        rw [realize_isTermLT0F_zfSet _ _ _ _ _ _ v _ (by simp only [realize_liftT, hT])
          (by simp only [realize_liftT, hw])]
        simp only [realize_liftT])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hmem, hlex]
  set Wv := W.realize (Sum.elim v xs)
  set tv := t.realize (Sum.elim v xs)
  set D0v := D0.realize (Sum.elim v xs)
  set Wtv := Wt.realize (Sum.elim v xs)
  constructor
  · rintro ⟨h1, h2⟩
    ext p
    refine ⟨h1 p, fun hp ↦ ?_⟩
    obtain ⟨c1, c2, rfl, hc1, hc2, hcl⟩ := mem_wCodeBase_iff.mp hp
    obtain ⟨R1, hR1⟩ := mem_pairDom_iff.mp hc1
    obtain ⟨R2, hR2⟩ := mem_pairDom_iff.mp hc2
    exact h2 _ hR1 c1 R1 rfl _ hR2 c2 R2 rfl hcl
  · intro hW
    rw [hW]
    refine ⟨fun p hp ↦ hp, fun p1 hp1 c1 R1 h1 p2 hp2 c2 R2 h2 hcl ↦ ?_⟩
    subst h1; subst h2
    exact mem_wCodeBase_iff.mpr
      ⟨c1, c2, rfl, mem_pairDom_iff.mpr ⟨R1, hp1⟩, mem_pairDom_iff.mpr ⟨R2, hp2⟩, hcl⟩

/-- Condition on `(c1, c2)` in `wCodeStep D D' W`. -/
def isWCodeStepCondF {n : ℕ} (D W c1 c2 : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  (isPairDomMemF c1 D ⊓ isPairDomMemF c2 D ⊓ isPairMemF c1 c2 W) ⊔
  (isPairDomMemF c1 D ⊓ (isPairDomMemF c2 D).not) ⊔
  ((isPairDomMemF c1 D).not ⊓ (isPairDomMemF c2 D).not ⊓
    isCodeLexF (isOptRelF (liftT4 (liftT4 D)) (liftT4 (liftT4 W))) c1 c2)

lemma isDelta0_isWCodeStepCondF {n : ℕ} (D W c1 c2 : Language.set.Term (α ⊕ Fin n)) :
    (isWCodeStepCondF D W c1 c2).IsDelta0 :=
  IsDelta0.sup
    (IsDelta0.sup
      (((isDelta0_isPairDomMemF _ _).inf (isDelta0_isPairDomMemF _ _)).inf
        (isDelta0_isPairMemF _ _ _))
      ((isDelta0_isPairDomMemF _ _).inf (isDelta0_isPairDomMemF _ _).not))
    (((isDelta0_isPairDomMemF _ _).not.inf (isDelta0_isPairDomMemF _ _).not).inf
      (isDelta0_isCodeLexF (fun _ _ ↦ isDelta0_isOptRelF _ _ _ _) _ _))

lemma realize_isWCodeStepCondF_zfSet {n : ℕ} (D W c1 c2 : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isWCodeStepCondF D W c1 c2).Realize v xs ↔
      let C := pairDom (D.realize (Sum.elim v xs))
      let Wv := W.realize (Sum.elim v xs)
      let x := c1.realize (Sum.elim v xs)
      let y := c2.realize (Sum.elim v xs)
      (x ∈ C ∧ y ∈ C ∧ pair x y ∈ Wv) ∨
      (x ∈ C ∧ y ∉ C) ∨
      (x ∉ C ∧ y ∉ C ∧ CodeLex (OptRel C Wv) x y) := by
  simp only [isWCodeStepCondF, realize_sup, realize_inf, realize_not, realize_isPairDomMemF_zfSet,
    realize_isPairMemF_zfSet, and_assoc]
  have hlex : (isCodeLexF (isOptRelF (liftT4 (liftT4 D)) (liftT4 (liftT4 W))) c1 c2).Realize v xs ↔
      CodeLex (OptRel (pairDom (D.realize (Sum.elim v xs))) (W.realize (Sum.elim v xs)))
        (c1.realize (Sum.elim v xs)) (c2.realize (Sum.elim v xs)) := by
    rw [realize_isCodeLexF_zfSet _
      (OptRel (pairDom (D.realize (Sum.elim v xs))) (W.realize (Sum.elim v xs))) _ _ v xs
      (fun _ _ _ _ _ _ _ _ u1 u2 ↦ by simp only [realize_isOptRelF_zfSet, realize_liftT])]
  rw [hlex]
  tauto

/-- $\Delta_0$ formula characterizing `p ∈ wCodeStep D D' W`. -/
def isWCodeStepMemF {n : ℕ} (D D' W p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair p
    (isPairDomMemF (liftT (lastVar n)) (liftT2 D') ⊓
     isPairDomMemF (lastVar (n + 1)) (liftT2 D') ⊓
     isWCodeStepCondF (liftT2 D) (liftT2 W) (liftT (lastVar n)) (lastVar (n + 1)))

lemma isDelta0_isWCodeStepMemF {n : ℕ} (D D' W p : Language.set.Term (α ⊕ Fin n)) :
    (isWCodeStepMemF D D' W p).IsDelta0 :=
  isDelta0_bdExPair _ (((isDelta0_isPairDomMemF _ _).inf (isDelta0_isPairDomMemF _ _)).inf
    (isDelta0_isWCodeStepCondF _ _ _ _))

@[simp] lemma realize_isWCodeStepMemF_zfSet {n : ℕ} (D D' W p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isWCodeStepMemF D D' W p).Realize v xs ↔
      p.realize (Sum.elim v xs) ∈
        wCodeStep (D.realize (Sum.elim v xs)) (D'.realize (Sum.elim v xs))
          (W.realize (Sum.elim v xs)) := by
  simp only [isWCodeStepMemF, realize_bdExPair_zfSet, realize_inf, realize_isPairDomMemF_zfSet,
    realize_isWCodeStepCondF_zfSet, realize_lastVar, realize_liftT, mem_wCodeStep_iff, and_assoc]

/-- $\Delta_0$ formula characterizing `W' = wCodeStep D D' W`. -/
def isWCodeStepF {n : ℕ} (D D' W W' : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll W' (isWCodeStepMemF (liftT D) (liftT D') (liftT W) (lastVar n)) ⊓
  bdAll D'
    (bdAllPair (lastVar n)
      (bdAll (liftT3 D')
        (bdAllPair (lastVar (n + 3))
          ((isWCodeStepCondF (liftT2 (liftT4 D)) (liftT2 (liftT4 W))
              (liftT4 (lastVar (n + 1))) (liftT (lastVar (n + 4)))).imp
            (isPairMemF (liftT4 (lastVar (n + 1))) (liftT (lastVar (n + 4)))
              (liftT2 (liftT4 W')))))))

lemma isDelta0_isWCodeStepF {n : ℕ} (D D' W W' : Language.set.Term (α ⊕ Fin n)) :
    (isWCodeStepF D D' W W').IsDelta0 :=
  (IsDelta0.bdAll _ (isDelta0_isWCodeStepMemF _ _ _ _)).inf
    (IsDelta0.bdAll _ (isDelta0_bdAllPair _ (IsDelta0.bdAll _ (isDelta0_bdAllPair _
      ((isDelta0_isWCodeStepCondF _ _ _ _).imp (isDelta0_isPairMemF _ _ _))))))

lemma realize_isWCodeStepF_zfSet {n : ℕ} (D D' W W' : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isWCodeStepF D D' W W').Realize v xs ↔
      W'.realize (Sum.elim v xs) =
        wCodeStep (D.realize (Sum.elim v xs)) (D'.realize (Sum.elim v xs))
          (W.realize (Sum.elim v xs)) := by
  simp only [isWCodeStepF, realize_inf, realize_bdAll, realize_isWCodeStepMemF_zfSet,
    realize_bdAllPair_zfSet, realize_imp, realize_isWCodeStepCondF_zfSet, realize_isPairMemF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  set Dv := D.realize (Sum.elim v xs)
  set D'v := D'.realize (Sum.elim v xs)
  set Wv := W.realize (Sum.elim v xs)
  set W'v := W'.realize (Sum.elim v xs)
  constructor
  · rintro ⟨h1, h2⟩
    ext p
    refine ⟨h1 p, fun hp ↦ ?_⟩
    obtain ⟨c1, c2, rfl, hc1, hc2, hcond⟩ := mem_wCodeStep_iff.mp hp
    obtain ⟨R1, hR1⟩ := mem_pairDom_iff.mp hc1
    obtain ⟨R2, hR2⟩ := mem_pairDom_iff.mp hc2
    exact h2 _ hR1 c1 R1 rfl _ hR2 c2 R2 rfl hcond
  · intro hW'
    rw [hW']
    refine ⟨fun p hp ↦ hp, fun p1 hp1 c1 R1 h1 p2 hp2 c2 R2 h2 hcond ↦ ?_⟩
    subst h1; subst h2
    exact mem_wCodeStep_iff.mpr
      ⟨c1, c2, rfl, mem_pairDom_iff.mpr ⟨R1, hp1⟩, mem_pairDom_iff.mpr ⟨R2, hp2⟩, hcond⟩

/-- $\Delta_0$ recurrence formula characterizing `wCodeSeq a t Wt` on domain `d` (given
`DS = defCodeSeq a t`, `T = termsSet t`, `w = omega`). -/
def isWCodeSeqF {n : ℕ} (WS DS t Wt T w d : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isFnF WS d ⊓
  bdAll d
    ((isEmptyF (lastVar n)).imp
      (bdAllApp (liftT DS) (lastVar n)
        (bdAllApp (liftT2 WS) (liftT (lastVar n))
          (isWCodeBaseF (lastVar (n + 2)) (liftT3 t) (liftT (lastVar (n + 1))) (liftT3 Wt)
            (liftT3 T) (liftT3 w))))) ⊓
  bdAll d
    (bdAll (liftT d)
      ((isSuccF (liftT (lastVar n)) (lastVar (n + 1))).imp
        (bdAllApp (liftT2 DS) (liftT (lastVar n))
          (bdAllApp (liftT3 DS) (liftT (lastVar (n + 1)))
            (bdAllApp (liftT4 WS) (liftT3 (lastVar n))
              (bdAllApp (liftT (liftT4 WS)) (liftT3 (lastVar (n + 1)))
                (isWCodeStepF (liftT3 (lastVar (n + 2))) (liftT2 (lastVar (n + 3)))
                  (liftT (lastVar (n + 4))) (lastVar (n + 5)))))))))

lemma isDelta0_isWCodeSeqF {n : ℕ} (WS DS t Wt T w d : Language.set.Term (α ⊕ Fin n)) :
    (isWCodeSeqF WS DS t Wt T w d).IsDelta0 :=
  ((isDelta0_isFnF _ _).inf
    (IsDelta0.bdAll _ ((isDelta0_isEmptyF _).imp
      (isDelta0_bdAllApp _ _ (isDelta0_bdAllApp _ _ (isDelta0_isWCodeBaseF _ _ _ _ _ _)))))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ ((isDelta0_isSuccF _ _).imp
      (isDelta0_bdAllApp _ _ (isDelta0_bdAllApp _ _ (isDelta0_bdAllApp _ _
        (isDelta0_bdAllApp _ _ (isDelta0_isWCodeStepF _ _ _ _))))))))

lemma realize_isWCodeSeqF_prefix_iff {n : ℕ} (WS DS t Wt T w d : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u}) (m : ℕ)
    (hDS : DS.realize (Sum.elim v xs) = defCodeSeq a (t.realize (Sum.elim v xs)))
    (hT : T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega)
    (hd : d.realize (Sum.elim v xs) = zfNat.{u} (m + 1)) :
    (isWCodeSeqF WS DS t Wt T w d).Realize v xs ↔
      WS.realize (Sum.elim v xs) =
        mkFnPrefix (m + 1)
          (wCodeLevel a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))) := by
  simp only [isWCodeSeqF, realize_inf, realize_isFnF_zfSet, realize_bdAll, realize_imp,
    realize_isEmptyF_zfSet, realize_bdAllApp_zfSet, realize_isSuccF_zfSet,
    realize_isWCodeStepF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hDS, hd]
  have hbase : ∀ k D0 W0,
      (isWCodeBaseF (lastVar (n + 2)) (liftT3 t) (liftT (lastVar (n + 1))) (liftT3 Wt)
        (liftT3 T) (liftT3 w)).Realize v (Fin.snoc (Fin.snoc (Fin.snoc xs k) D0) W0) ↔
        W0 = wCodeBase (t.realize (Sum.elim v xs)) D0 (Wt.realize (Sum.elim v xs)) := by
    intro k D0 W0
    rw [realize_isWCodeBaseF_zfSet _ _ _ _ _ _ v _ (by simp only [realize_liftT, hT])
      (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hbase]
  set tv := t.realize (Sum.elim v xs)
  set Wtv := Wt.realize (Sum.elim v xs)
  set WSv := WS.realize (Sum.elim v xs)
  constructor
  · rintro ⟨⟨hfn, h0⟩, hstep⟩
    have hval : ∀ k : ℕ, k < m + 1 → pair (zfNat.{u} k) (wCodeLevel a tv Wtv k) ∈ WSv := by
      intro k
      induction k with
      | zero =>
        intro hk
        obtain ⟨W0, hW0⟩ := hfn.2.1 (zfNat 0) (zfNat_mem_zfNat_iff.mpr hk)
        have hEq := h0 (zfNat 0) (zfNat_mem_zfNat_iff.mpr hk) zfNat_zero
          (defCodeLevel a tv 0) (pair_mem_defCodeSeq_iff.mpr rfl) W0 hW0
        change pair (zfNat 0) (wCodeBase tv (defCodeLevel a tv 0) Wtv) ∈ WSv
        rwa [← hEq]
      | succ k ih =>
        intro hk1
        have hk : k < m + 1 := Nat.lt_of_succ_lt hk1
        have hWk := ih hk
        obtain ⟨W', hW'⟩ := hfn.2.1 (zfNat (k + 1)) (zfNat_mem_zfNat_iff.mpr hk1)
        have hEq := hstep (zfNat k) (zfNat_mem_zfNat_iff.mpr hk)
          (zfNat (k + 1)) (zfNat_mem_zfNat_iff.mpr hk1) (zfNat_succ k)
          (defCodeLevel a tv k) (pair_mem_defCodeSeq_iff.mpr rfl)
          (defCodeLevel a tv (k + 1)) (pair_mem_defCodeSeq_iff.mpr rfl) _ hWk W' hW'
        change pair (zfNat (k + 1))
          (wCodeStep (defCodeLevel a tv k) (defCodeLevel a tv (k + 1))
            (wCodeLevel a tv Wtv k)) ∈ WSv
        rwa [← hEq]
    refine hfn.ext (isFn_mkFnPrefix _ _) fun x hx y ↦ ?_
    obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hx
    rw [pair_mem_mkFnPrefix_iff]
    exact ⟨fun hy ↦ ⟨hk, hfn.unique hx hy (hval k hk)⟩, fun ⟨_, hy⟩ ↦ hy ▸ hval k hk⟩
  · intro hEq
    rw [hEq]
    refine ⟨⟨isFn_mkFnPrefix _ _, ?_⟩, ?_⟩
    · intro k hk hk0 D0 hD0 W0 hW0
      obtain ⟨j, _, rfl⟩ := mem_zfNat_iff.mp hk
      obtain rfl : j = 0 := zfNat_injective (hk0.trans zfNat_zero.symm)
      obtain rfl := pair_mem_defCodeSeq_iff.mp hD0
      exact (pair_mem_mkFnPrefix_iff.mp hW0).2
    · intro k hk k' hk' hsucc D hD D' hD' W hW W' hW'
      obtain ⟨j, _, rfl⟩ := mem_zfNat_iff.mp hk
      obtain ⟨j', _, rfl⟩ := mem_zfNat_iff.mp hk'
      obtain rfl : j' = j + 1 := zfNat_injective (hsucc.trans (zfNat_succ j).symm)
      obtain rfl := pair_mem_defCodeSeq_iff.mp hD
      obtain rfl := pair_mem_defCodeSeq_iff.mp hD'
      obtain rfl := (pair_mem_mkFnPrefix_iff.mp hW).2
      obtain rfl := (pair_mem_mkFnPrefix_iff.mp hW').2
      rfl

lemma realize_isWCodeSeqF_omega_iff {n : ℕ} (WS DS t Wt T w d : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u})
    (hDS : DS.realize (Sum.elim v xs) = defCodeSeq a (t.realize (Sum.elim v xs)))
    (hT : T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega)
    (hd : d.realize (Sum.elim v xs) = ZFSet.omega) :
    (isWCodeSeqF WS DS t Wt T w d).Realize v xs ↔
      WS.realize (Sum.elim v xs) =
        wCodeSeq a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs)) := by
  simp only [isWCodeSeqF, realize_inf, realize_isFnF_zfSet, realize_bdAll, realize_imp,
    realize_isEmptyF_zfSet, realize_bdAllApp_zfSet, realize_isSuccF_zfSet,
    realize_isWCodeStepF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hDS, hd]
  have hbase : ∀ k D0 W0,
      (isWCodeBaseF (lastVar (n + 2)) (liftT3 t) (liftT (lastVar (n + 1))) (liftT3 Wt)
        (liftT3 T) (liftT3 w)).Realize v (Fin.snoc (Fin.snoc (Fin.snoc xs k) D0) W0) ↔
        W0 = wCodeBase (t.realize (Sum.elim v xs)) D0 (Wt.realize (Sum.elim v xs)) := by
    intro k D0 W0
    rw [realize_isWCodeBaseF_zfSet _ _ _ _ _ _ v _ (by simp only [realize_liftT, hT])
      (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hbase]
  set tv := t.realize (Sum.elim v xs)
  set Wtv := Wt.realize (Sum.elim v xs)
  set WSv := WS.realize (Sum.elim v xs)
  constructor
  · rintro ⟨⟨hfn, h0⟩, hstep⟩
    have hval : ∀ k : ℕ, pair (zfNat.{u} k) (wCodeLevel a tv Wtv k) ∈ WSv := by
      intro k
      induction k with
      | zero =>
        obtain ⟨W0, hW0⟩ := hfn.2.1 (zfNat 0) (zfNat_mem_omega 0)
        have hEq := h0 (zfNat 0) (zfNat_mem_omega 0) zfNat_zero
          (defCodeLevel a tv 0) (pair_mem_defCodeSeq_iff.mpr rfl) W0 hW0
        change pair (zfNat 0) (wCodeBase tv (defCodeLevel a tv 0) Wtv) ∈ WSv
        rwa [← hEq]
      | succ k ih =>
        obtain ⟨W', hW'⟩ := hfn.2.1 (zfNat (k + 1)) (zfNat_mem_omega (k + 1))
        have hEq := hstep (zfNat k) (zfNat_mem_omega k)
          (zfNat (k + 1)) (zfNat_mem_omega (k + 1)) (zfNat_succ k)
          (defCodeLevel a tv k) (pair_mem_defCodeSeq_iff.mpr rfl)
          (defCodeLevel a tv (k + 1)) (pair_mem_defCodeSeq_iff.mpr rfl) _ ih W' hW'
        change pair (zfNat (k + 1))
          (wCodeStep (defCodeLevel a tv k) (defCodeLevel a tv (k + 1))
            (wCodeLevel a tv Wtv k)) ∈ WSv
        rwa [← hEq]
    refine hfn.ext (isFn_wCodeSeq a tv Wtv) fun x hx y ↦ ?_
    obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hx
    rw [pair_mem_wCodeSeq_iff]
    exact ⟨fun hy ↦ hfn.unique hx hy (hval k), fun hy ↦ hy ▸ hval k⟩
  · intro hEq
    rw [hEq]
    refine ⟨⟨isFn_wCodeSeq a tv Wtv, ?_⟩, ?_⟩
    · intro k hk hk0 D0 hD0 W0 hW0
      obtain ⟨j, rfl⟩ := mem_omega_iff_exists_zfNat.mp hk
      obtain rfl : j = 0 := zfNat_injective (hk0.trans zfNat_zero.symm)
      obtain rfl := pair_mem_defCodeSeq_iff.mp hD0
      exact pair_mem_wCodeSeq_iff.mp hW0
    · intro k hk k' hk' hsucc D hD D' hD' W hW W' hW'
      obtain ⟨j, rfl⟩ := mem_omega_iff_exists_zfNat.mp hk
      obtain ⟨j', rfl⟩ := mem_omega_iff_exists_zfNat.mp hk'
      obtain rfl : j' = j + 1 := zfNat_injective (hsucc.trans (zfNat_succ j).symm)
      obtain rfl := pair_mem_defCodeSeq_iff.mp hD
      obtain rfl := pair_mem_defCodeSeq_iff.mp hD'
      obtain rfl := pair_mem_wCodeSeq_iff.mp hW
      obtain rfl := pair_mem_wCodeSeq_iff.mp hW'
      rfl

/-! ### Inner-model membership of `pairDom`, `wCodeSeq`, `wCodeAll` -/

/-- The first-projection domain `pairDom D` belongs to any inner model containing `D`. -/
lemma pairDom_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {D : ZFSet.{u}} (hD : D ∈ M) : pairDom D ∈ M := by
  let φ : Language.set.BoundedFormula M 1 :=
    isPairDomMemF (lastVar 0) (Term.var (Sum.inl ⟨D, hD⟩))
  have hEq : pairDom D = (⋃₀ (⋃₀ D)).sep fun c ↦ φ.Realize Subtype.val ![c] := by
    ext c
    rw [mem_sep]
    simp only [φ, realize_isPairDomMemF_zfSet, Term.realize_var, Sum.elim_inl]
    have hlv : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![c]) = c := rfl
    rw [hlv]
    refine ⟨fun hc ↦ ⟨?_, hc⟩, fun h ↦ h.2⟩
    obtain ⟨R, hR⟩ := mem_pairDom_iff.mp hc
    exact mem_sUnion.mpr ⟨{c, R}, mem_sUnion.mpr ⟨pair c R, hR, by simp [pair]⟩, by simp⟩
  rw [hEq]
  exact ZFClass.IsInnerModel.sep_of_delta0 hM
    (hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem hD))
    φ (isDelta0_isPairDomMemF _ _)

/-- The base code well-ordering `wCodeBase t D0 Wt` belongs to any inner model containing `t`,
`D0`, and `Wt`. -/
lemma wCodeBase_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {t D0 Wt : ZFSet.{u}} (ht : t ∈ M) (hD0 : D0 ∈ M) (hWt : Wt ∈ M) :
    wCodeBase t D0 Wt ∈ M := by
  have hT := termsSet_mem_of_isInnerModel hM ht
  have hC := pairDom_mem_of_isInnerModel hM hD0
  let φ : Language.set.BoundedFormula M 1 :=
    isWCodeBaseMemF (Term.var (Sum.inl ⟨t, ht⟩)) (Term.var (Sum.inl ⟨D0, hD0⟩))
      (Term.var (Sum.inl ⟨Wt, hWt⟩)) (Term.var (Sum.inl ⟨termsSet t, hT⟩))
      (Term.var (Sum.inl ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)) (lastVar 0)
  have hEq : wCodeBase t D0 Wt =
      (prod (pairDom D0) (pairDom D0)).sep fun p ↦ φ.Realize Subtype.val ![p] := by
    ext p
    rw [mem_sep]
    rw [realize_isWCodeBaseMemF_zfSet _ _ _ _ _ _ Subtype.val ![p] rfl rfl]
    have hlv : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![p]) = p := rfl
    rw [hlv]
    refine ⟨fun hp ↦ ⟨?_, hp⟩, fun h ↦ h.2⟩
    obtain ⟨c1, c2, rfl, h1, h2, _⟩ := mem_wCodeBase_iff.mp hp
    exact pair_mem_prod.mpr ⟨h1, h2⟩
  rw [hEq]
  exact ZFClass.IsInnerModel.sep_of_delta0 hM (hM.isRudimentaryClosed.prod_mem hC hC)
    φ (isDelta0_isWCodeBaseMemF _ _ _ _ _ _)

/-- The code well-ordering step `wCodeStep D D' W` belongs to any inner model containing `D`, `D'`,
and `W`. -/
lemma wCodeStep_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {D D' W : ZFSet.{u}} (hD : D ∈ M) (hD' : D' ∈ M) (hW : W ∈ M) :
    wCodeStep D D' W ∈ M := by
  have hC' := pairDom_mem_of_isInnerModel hM hD'
  let φ : Language.set.BoundedFormula M 1 :=
    isWCodeStepMemF (Term.var (Sum.inl ⟨D, hD⟩)) (Term.var (Sum.inl ⟨D', hD'⟩))
      (Term.var (Sum.inl ⟨W, hW⟩)) (lastVar 0)
  have hEq : wCodeStep D D' W =
      (prod (pairDom D') (pairDom D')).sep fun p ↦ φ.Realize Subtype.val ![p] := by
    ext p
    rw [mem_sep]
    rw [realize_isWCodeStepMemF_zfSet]
    have hlv : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![p]) = p := rfl
    rw [hlv]
    refine ⟨fun hp ↦ ⟨?_, hp⟩, fun h ↦ h.2⟩
    obtain ⟨c1, c2, rfl, h1, h2, _⟩ := mem_wCodeStep_iff.mp hp
    exact pair_mem_prod.mpr ⟨h1, h2⟩
  rw [hEq]
  exact ZFClass.IsInnerModel.sep_of_delta0 hM (hM.isRudimentaryClosed.prod_mem hC' hC')
    φ (isDelta0_isWCodeStepMemF _ _ _ _)

/-- Every level `wCodeLevel a t Wt k` belongs to any inner model containing `a`, `t`, and `Wt`. -/
lemma wCodeLevel_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t Wt : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) (hWt : Wt ∈ M) :
    ∀ k : ℕ, wCodeLevel a t Wt k ∈ M
  | 0 => wCodeBase_mem_of_isInnerModel hM ht (defCodeLevel_mem_of_isInnerModel hM ha ht 0) hWt
  | k + 1 => wCodeStep_mem_of_isInnerModel hM
      (defCodeLevel_mem_of_isInnerModel hM ha ht k)
      (defCodeLevel_mem_of_isInnerModel hM ha ht (k + 1))
      (wCodeLevel_mem_of_isInnerModel hM ha ht hWt k)

/-- The `ω`-sequence `wCodeSeq a t Wt` belongs to any inner model containing `a`, `t`, and `Wt`.
-/
lemma wCodeSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t Wt : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) (hWt : Wt ∈ M) :
    wCodeSeq a t Wt ∈ M := by
  have hDS := defCodeSeq_mem_of_isInnerModel hM ha ht
  have hT := termsSet_mem_of_isInnerModel hM ht
  let seqF : Language.set.BoundedFormula M 2 :=
    isWCodeSeqF (liftT (lastVar 0)) (Term.var (Sum.inl ⟨defCodeSeq a t, hDS⟩))
      (Term.var (Sum.inl ⟨t, ht⟩)) (Term.var (Sum.inl ⟨Wt, hWt⟩))
      (Term.var (Sum.inl ⟨termsSet t, hT⟩))
      (Term.var (Sum.inl ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)) (lastVar 1)
  refine ZFClass.IsInnerModel.mkFnNat_mem_of_prefix_delta0 hM
    (wCodeLevel_mem_of_isInnerModel hM ha ht hWt) seqF (isDelta0_isWCodeSeqF _ _ _ _ _ _ _) ?_ ?_
  · intro m
    exact (realize_isWCodeSeqF_prefix_iff _ _ _ _ _ _ _ Subtype.val _ a m rfl rfl rfl rfl).mpr rfl
  · intro m F hF
    exact (realize_isWCodeSeqF_prefix_iff _ _ _ _ _ _ _ Subtype.val _ a m rfl rfl rfl rfl).mp hF

/-- The union well-ordering `wCodeAll a t Wt` on `pairDom (defCodeAll a t)` belongs to any inner
model containing `a`, `t`, and `Wt`. -/
lemma wCodeAll_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t Wt : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) (hWt : Wt ∈ M) :
    wCodeAll a t Wt ∈ M :=
  ZFClass.IsInnerModel.iUnion_mem_of_mkFnNat hM (wCodeSeq_mem_of_isInnerModel hM ha ht hWt)

/-! ### $\Delta_0$ formulas for `CodeDefines`, `IsLeastCode`, `nextWellOrder` -/

/-- $\Delta_0$ formula characterizing `CodeDefines a t c x` (given `DA = defCodeAll a t`). -/
def codeDefinesF {n : ℕ} (t DA c x : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExQuad c (isNatConstF 1 (liftT2 (lastVar (n + 1)))) ⊓
  bdExApp DA c
    (bdAll (liftT t)
      (((lastVar (n + 1)).bdMem (liftT2 x)).iff
        (isSingletonPairEmptyMemF (lastVar (n + 1)) (liftT (lastVar n)))))

lemma isDelta0_codeDefinesF {n : ℕ} (t DA c x : Language.set.Term (α ⊕ Fin n)) :
    (codeDefinesF t DA c x).IsDelta0 :=
  (isDelta0_bdExQuad _ (isDelta0_isNatConstF 1 _)).inf
    (isDelta0_bdExApp _ _ (IsDelta0.bdAll _
      ((IsDelta0.mem _ _).iff (isDelta0_isSingletonPairEmptyMemF _ _))))

lemma realize_codeDefinesF_zfSet {n : ℕ} (t DA c x : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u})
    (hDA : DA.realize (Sum.elim v xs) = defCodeAll a (t.realize (Sum.elim v xs))) :
    (codeDefinesF t DA c x).Realize v xs ↔
      CodeDefines a (t.realize (Sum.elim v xs))
        (c.realize (Sum.elim v xs)) (x.realize (Sum.elim v xs)) := by
  simp only [codeDefinesF, realize_inf, realize_bdExQuad_zfSet, realize_isNatConstF_zfSet,
    realize_bdExApp_zfSet, realize_bdAll, realize_iff, realize_isSingletonPairEmptyMemF_zfSet,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hDA]
  constructor
  · rintro ⟨⟨tag, m, a1, a2, hc, rfl⟩, R, hR, hdef⟩
    exact ⟨tag, a1, a2, R, hc, hR, hdef⟩
  · rintro ⟨tag, a1, a2, R, hc, hR, hdef⟩
    exact ⟨⟨tag, zfNat 1, a1, a2, hc, rfl⟩, R, hR, hdef⟩

/-- $\Delta_0$ formula characterizing `IsLeastCode a t Wt c x` (given `DA = defCodeAll a t`,
`WA = wCodeAll a t Wt`). -/
def isLeastCodeF {n : ℕ} (t DA WA c x : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  codeDefinesF t DA c x ⊓
  bdAll DA
    (bdAllPair (lastVar n)
      ((codeDefinesF (liftT3 t) (liftT3 DA) (liftT (lastVar (n + 1))) (liftT3 x)).imp
        ((liftT (lastVar (n + 1))).bdEqual (liftT3 c) ⊔
         isPairMemF (liftT3 c) (liftT (lastVar (n + 1))) (liftT3 WA))))

lemma isDelta0_isLeastCodeF {n : ℕ} (t DA WA c x : Language.set.Term (α ⊕ Fin n)) :
    (isLeastCodeF t DA WA c x).IsDelta0 :=
  (isDelta0_codeDefinesF _ _ _ _).inf
    (IsDelta0.bdAll _ (isDelta0_bdAllPair _
      ((isDelta0_codeDefinesF _ _ _ _).imp
        ((IsDelta0.equal _ _).sup (isDelta0_isPairMemF _ _ _)))))

lemma realize_isLeastCodeF_zfSet {n : ℕ} (t DA WA c x : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a Wt : ZFSet.{u})
    (hDA : DA.realize (Sum.elim v xs) = defCodeAll a (t.realize (Sum.elim v xs)))
    (hWA : WA.realize (Sum.elim v xs) = wCodeAll a (t.realize (Sum.elim v xs)) Wt) :
    (isLeastCodeF t DA WA c x).Realize v xs ↔
      IsLeastCode a (t.realize (Sum.elim v xs)) Wt
        (c.realize (Sum.elim v xs)) (x.realize (Sum.elim v xs)) := by
  simp only [isLeastCodeF, realize_inf, realize_bdAll, realize_bdAllPair_zfSet, realize_imp,
    realize_sup, realize_bdEqual, realize_isPairMemF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [realize_codeDefinesF_zfSet _ _ _ _ v xs a hDA]
  have hcd : ∀ p c' R',
      (codeDefinesF (liftT3 t) (liftT3 DA) (liftT (lastVar (n + 1))) (liftT3 x)).Realize v
        (Fin.snoc (Fin.snoc (Fin.snoc xs p) c') R') ↔
        CodeDefines a (t.realize (Sum.elim v xs)) c' (x.realize (Sum.elim v xs)) := by
    intro p c' R'
    rw [realize_codeDefinesF_zfSet _ _ _ _ v _ a (by simp only [realize_liftT, hDA])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hcd, realize_liftT, realize_lastVar, hDA, hWA]
  refine and_congr_right fun _ ↦ ⟨fun h c' hc' ↦ ?_, fun h p hp c' R' hpe hc' ↦ ?_⟩
  · have ⟨_, _, _, R', _, hmem', _⟩ := hc'
    exact h _ hmem' c' R' rfl hc'
  · exact h c' hc'

/-- Condition on `(x, y)` in `nextWellOrder a t Wt`. -/
def isNextOrderCondF {n : ℕ} (t Wt DA WA x y : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  (x.bdMem t ⊓ y.bdMem t ⊓ isPairMemF x y Wt) ⊔
  (x.bdMem t ⊓ (y.bdMem t).not) ⊔
  ((x.bdMem t).not ⊓ (y.bdMem t).not ⊓
    bdEx DA
      (bdExPair (lastVar n)
        (bdEx (liftT3 DA)
          (bdExPair (lastVar (n + 3))
            (isLeastCodeF (liftT2 (liftT4 t)) (liftT2 (liftT4 DA)) (liftT2 (liftT4 WA))
                (liftT4 (lastVar (n + 1))) (liftT2 (liftT4 x)) ⊓
             isLeastCodeF (liftT2 (liftT4 t)) (liftT2 (liftT4 DA)) (liftT2 (liftT4 WA))
                (liftT (lastVar (n + 4))) (liftT2 (liftT4 y)) ⊓
             isPairMemF (liftT4 (lastVar (n + 1))) (liftT (lastVar (n + 4)))
                (liftT2 (liftT4 WA)))))))

lemma isDelta0_isNextOrderCondF {n : ℕ} (t Wt DA WA x y : Language.set.Term (α ⊕ Fin n)) :
    (isNextOrderCondF t Wt DA WA x y).IsDelta0 :=
  IsDelta0.sup
    (IsDelta0.sup
      (((IsDelta0.mem _ _).inf (IsDelta0.mem _ _)).inf (isDelta0_isPairMemF _ _ _))
      ((IsDelta0.mem _ _).inf (IsDelta0.mem _ _).not))
    (((IsDelta0.mem _ _).not.inf (IsDelta0.mem _ _).not).inf
      (IsDelta0.bdEx _ (isDelta0_bdExPair _ (IsDelta0.bdEx _ (isDelta0_bdExPair _
        (((isDelta0_isLeastCodeF _ _ _ _ _).inf (isDelta0_isLeastCodeF _ _ _ _ _)).inf
          (isDelta0_isPairMemF _ _ _)))))))

lemma realize_isNextOrderCondF_zfSet {n : ℕ} (t Wt DA WA x y : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u})
    (hDA : DA.realize (Sum.elim v xs) = defCodeAll a (t.realize (Sum.elim v xs)))
    (hWA : WA.realize (Sum.elim v xs) =
      wCodeAll a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))) :
    (isNextOrderCondF t Wt DA WA x y).Realize v xs ↔
      let tv := t.realize (Sum.elim v xs)
      let Wtv := Wt.realize (Sum.elim v xs)
      let xv := x.realize (Sum.elim v xs)
      let yv := y.realize (Sum.elim v xs)
      (xv ∈ tv ∧ yv ∈ tv ∧ pair xv yv ∈ Wtv) ∨
      (xv ∈ tv ∧ yv ∉ tv) ∨
      (xv ∉ tv ∧ yv ∉ tv ∧
        ∃ cx cy : ZFSet.{u},
          IsLeastCode a tv Wtv cx xv ∧ IsLeastCode a tv Wtv cy yv ∧
          pair cx cy ∈ wCodeAll a tv Wtv) := by
  simp only [isNextOrderCondF, realize_sup, realize_inf, realize_not, realize_bdEx,
    realize_bdExPair_zfSet, realize_isPairMemF_zfSet, Term.realize_bdMem, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hlc1 : ∀ p1 cx Rx p2 cy Ry,
      (isLeastCodeF (liftT2 (liftT4 t)) (liftT2 (liftT4 DA)) (liftT2 (liftT4 WA))
          (liftT4 (lastVar (n + 1))) (liftT2 (liftT4 x))).Realize v
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs p1) cx) Rx) p2) cy) Ry) ↔
        IsLeastCode a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))
          cx (x.realize (Sum.elim v xs)) := by
    intro p1 cx Rx p2 cy Ry
    rw [realize_isLeastCodeF_zfSet _ _ _ _ _ v _ a (Wt.realize (Sum.elim v xs))
      (by simp only [realize_liftT, hDA]) (by simp only [realize_liftT, hWA])]
    simp only [realize_liftT, realize_lastVar]
  have hlc2 : ∀ p1 cx Rx p2 cy Ry,
      (isLeastCodeF (liftT2 (liftT4 t)) (liftT2 (liftT4 DA)) (liftT2 (liftT4 WA))
          (liftT (lastVar (n + 4))) (liftT2 (liftT4 y))).Realize v
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs p1) cx) Rx) p2) cy) Ry) ↔
        IsLeastCode a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))
          cy (y.realize (Sum.elim v xs)) := by
    intro p1 cx Rx p2 cy Ry
    rw [realize_isLeastCodeF_zfSet _ _ _ _ _ v _ a (Wt.realize (Sum.elim v xs))
      (by simp only [realize_liftT, hDA]) (by simp only [realize_liftT, hWA])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hlc1, hlc2, realize_liftT, realize_lastVar, hDA, hWA, and_assoc]
  constructor
  · rintro ((h1 | h2) | ⟨hxn, hyn, p1, _, cx, Rx, _, p2, _, cy, Ry, _, hcx, hcy, hlt⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨hxn, hyn, cx, cy, hcx, hcy, hlt⟩)
  · rintro (h1 | h2 | ⟨hxn, hyn, cx, cy, hcx, hcy, hlt⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · obtain ⟨_, _, _, Rx, _, hmx, _⟩ := hcx.1
      obtain ⟨_, _, _, Ry, _, hmy, _⟩ := hcy.1
      exact Or.inr ⟨hxn, hyn, pair cx Rx, hmx, cx, Rx, rfl, pair cy Ry, hmy, cy, Ry, rfl,
        hcx, hcy, hlt⟩

/-- $\Delta_0$ formula characterizing `p ∈ nextWellOrder a t Wt`. -/
def isNextOrderMemF {n : ℕ} (t Wt t' DA WA p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair p
    ((liftT (lastVar n)).bdMem (liftT2 t') ⊓
     (lastVar (n + 1)).bdMem (liftT2 t') ⊓
     isNextOrderCondF (liftT2 t) (liftT2 Wt) (liftT2 DA) (liftT2 WA)
       (liftT (lastVar n)) (lastVar (n + 1)))

lemma isDelta0_isNextOrderMemF {n : ℕ} (t Wt t' DA WA p : Language.set.Term (α ⊕ Fin n)) :
    (isNextOrderMemF t Wt t' DA WA p).IsDelta0 :=
  isDelta0_bdExPair _ (((IsDelta0.mem _ _).inf (IsDelta0.mem _ _)).inf
    (isDelta0_isNextOrderCondF _ _ _ _ _ _))

lemma realize_isNextOrderMemF_zfSet {n : ℕ} (t Wt t' DA WA p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u})
    (ht' : t'.realize (Sum.elim v xs) = relDefinablePowerset (a : ZFClass.{u})
      (t.realize (Sum.elim v xs)))
    (hDA : DA.realize (Sum.elim v xs) = defCodeAll a (t.realize (Sum.elim v xs)))
    (hWA : WA.realize (Sum.elim v xs) =
      wCodeAll a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))) :
    (isNextOrderMemF t Wt t' DA WA p).Realize v xs ↔
      p.realize (Sum.elim v xs) ∈
        nextWellOrder a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs)) := by
  simp only [isNextOrderMemF, realize_bdExPair_zfSet, realize_inf, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcond : ∀ x y,
      (isNextOrderCondF (liftT2 t) (liftT2 Wt) (liftT2 DA) (liftT2 WA)
          (liftT (lastVar n)) (lastVar (n + 1))).Realize v (Fin.snoc (Fin.snoc xs x) y) ↔
        let tv := t.realize (Sum.elim v xs)
        let Wtv := Wt.realize (Sum.elim v xs)
        (x ∈ tv ∧ y ∈ tv ∧ pair x y ∈ Wtv) ∨
        (x ∈ tv ∧ y ∉ tv) ∨
        (x ∉ tv ∧ y ∉ tv ∧
          ∃ cx cy : ZFSet.{u},
            IsLeastCode a tv Wtv cx x ∧ IsLeastCode a tv Wtv cy y ∧
            pair cx cy ∈ wCodeAll a tv Wtv) := by
    intro x y
    rw [realize_isNextOrderCondF_zfSet _ _ _ _ _ _ v _ a
      (by simp only [realize_liftT, hDA]) (by simp only [realize_liftT, hWA])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hcond, realize_liftT, realize_lastVar, ht', mem_nextWellOrder_iff, and_assoc]

/-- $\Delta_0$ formula characterizing `Wt' = nextWellOrder a t Wt`. -/
def isNextOrderF {n : ℕ} (Wt' t Wt t' DA WA : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll Wt' (isNextOrderMemF (liftT t) (liftT Wt) (liftT t') (liftT DA) (liftT WA) (lastVar n)) ⊓
  bdAll t'
    (bdAll (liftT t')
      ((isNextOrderCondF (liftT2 t) (liftT2 Wt) (liftT2 DA) (liftT2 WA)
          (liftT (lastVar n)) (lastVar (n + 1))).imp
        (isPairMemF (liftT (lastVar n)) (lastVar (n + 1)) (liftT2 Wt'))))

lemma isDelta0_isNextOrderF {n : ℕ} (Wt' t Wt t' DA WA : Language.set.Term (α ⊕ Fin n)) :
    (isNextOrderF Wt' t Wt t' DA WA).IsDelta0 :=
  (IsDelta0.bdAll _ (isDelta0_isNextOrderMemF _ _ _ _ _ _)).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _
      ((isDelta0_isNextOrderCondF _ _ _ _ _ _).imp (isDelta0_isPairMemF _ _ _))))

lemma realize_isNextOrderF_zfSet {n : ℕ} (Wt' t Wt t' DA WA : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u})
    (ht' : t'.realize (Sum.elim v xs) = relDefinablePowerset (a : ZFClass.{u})
      (t.realize (Sum.elim v xs)))
    (hDA : DA.realize (Sum.elim v xs) = defCodeAll a (t.realize (Sum.elim v xs)))
    (hWA : WA.realize (Sum.elim v xs) =
      wCodeAll a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs))) :
    (isNextOrderF Wt' t Wt t' DA WA).Realize v xs ↔
      Wt'.realize (Sum.elim v xs) =
        nextWellOrder a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs)) := by
  simp only [isNextOrderF, realize_inf, realize_bdAll, realize_imp, realize_isPairMemF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmem : ∀ p,
      (isNextOrderMemF (liftT t) (liftT Wt) (liftT t') (liftT DA) (liftT WA) (lastVar n)).Realize
        v (Fin.snoc xs p) ↔
        p ∈ nextWellOrder a (t.realize (Sum.elim v xs)) (Wt.realize (Sum.elim v xs)) := by
    intro p
    rw [realize_isNextOrderMemF_zfSet _ _ _ _ _ _ v _ a
      (by simp only [realize_liftT, ht']) (by simp only [realize_liftT, hDA])
      (by simp only [realize_liftT, hWA])]
    simp only [realize_liftT, realize_lastVar]
  have hcond : ∀ x y,
      (isNextOrderCondF (liftT2 t) (liftT2 Wt) (liftT2 DA) (liftT2 WA)
          (liftT (lastVar n)) (lastVar (n + 1))).Realize v (Fin.snoc (Fin.snoc xs x) y) ↔
        let tv := t.realize (Sum.elim v xs)
        let Wtv := Wt.realize (Sum.elim v xs)
        (x ∈ tv ∧ y ∈ tv ∧ pair x y ∈ Wtv) ∨
        (x ∈ tv ∧ y ∉ tv) ∨
        (x ∉ tv ∧ y ∉ tv ∧
          ∃ cx cy : ZFSet.{u},
            IsLeastCode a tv Wtv cx x ∧ IsLeastCode a tv Wtv cy y ∧
            pair cx cy ∈ wCodeAll a tv Wtv) := by
    intro x y
    rw [realize_isNextOrderCondF_zfSet _ _ _ _ _ _ v _ a
      (by simp only [realize_liftT, hDA]) (by simp only [realize_liftT, hWA])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hmem, hcond, realize_liftT, realize_lastVar, ht']
  set Wt'v := Wt'.realize (Sum.elim v xs)
  set tv := t.realize (Sum.elim v xs)
  set Wtv := Wt.realize (Sum.elim v xs)
  constructor
  · rintro ⟨h1, h2⟩
    ext p
    refine ⟨h1 p, fun hp ↦ ?_⟩
    obtain ⟨x, y, rfl, hx, hy, h⟩ := mem_nextWellOrder_iff.mp hp
    exact h2 x hx y hy h
  · intro hEq
    rw [hEq]
    refine ⟨fun p hp ↦ hp, fun x hx y hy h ↦ ?_⟩
    exact mem_nextWellOrder_iff.mpr ⟨x, y, rfl, hx, hy, h⟩

/-- The canonical successor well-ordering `nextWellOrder a t Wt` belongs to any inner model
containing `a`, `t`, and `Wt`. -/
lemma nextWellOrder_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t Wt : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) (hWt : Wt ∈ M) :
    nextWellOrder a t Wt ∈ M := by
  have ht' := relDefinablePowerset_mem_of_isInnerModel hM ha ht
  have hDA := defCodeAll_mem_of_isInnerModel hM ha ht
  have hWA := wCodeAll_mem_of_isInnerModel hM ha ht hWt
  let φ : Language.set.BoundedFormula M 1 :=
    isNextOrderMemF (Term.var (Sum.inl ⟨t, ht⟩)) (Term.var (Sum.inl ⟨Wt, hWt⟩))
      (Term.var (Sum.inl ⟨relDefinablePowerset (a : ZFClass.{u}) t, ht'⟩))
      (Term.var (Sum.inl ⟨defCodeAll a t, hDA⟩))
      (Term.var (Sum.inl ⟨wCodeAll a t Wt, hWA⟩)) (lastVar 0)
  have hEq : nextWellOrder a t Wt =
      (prod (relDefinablePowerset (a : ZFClass.{u}) t)
        (relDefinablePowerset (a : ZFClass.{u}) t)).sep fun p ↦ φ.Realize Subtype.val ![p] := by
    ext p
    rw [mem_sep]
    rw [realize_isNextOrderMemF_zfSet _ _ _ _ _ _ Subtype.val ![p] a rfl rfl rfl]
    have hlv : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![p]) = p := rfl
    rw [hlv]
    refine ⟨fun hp ↦ ⟨?_, hp⟩, fun h ↦ h.2⟩
    obtain ⟨x, y, rfl, hx, hy, _⟩ := mem_nextWellOrder_iff.mp hp
    exact pair_mem_prod.mpr ⟨hx, hy⟩
  rw [hEq]
  exact ZFClass.IsInnerModel.sep_of_delta0 hM (hM.isRudimentaryClosed.prod_mem ht' ht')
    φ (isDelta0_isNextOrderMemF _ _ _ _ _ _)

/-! ### Bundled auxiliary witness `stageAux` and $\Delta_0$ successor-stage formula
`isNextStageF` -/

/-- Bundled auxiliary witness storing `(powSeq, termsSet, defCodeSeq, defCodeAll, wCodeSeq,
wCodeAll)` so that the successor transition in the constructible hierarchy is $\Delta_0$. -/
noncomputable def stageAux (a t Wt : ZFSet.{u}) : ZFSet.{u} :=
  pair (pair (powSeq t) (termsSet t))
    (pair (pair (defCodeSeq a t) (defCodeAll a t))
      (pair (wCodeSeq a t Wt) (wCodeAll a t Wt)))

/-- The bundled auxiliary witness `stageAux a t Wt` belongs to any inner model containing `a`,
`t`, and `Wt`. -/
lemma stageAux_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t Wt : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) (hWt : Wt ∈ M) :
    stageAux a t Wt ∈ M :=
  hM.isRudimentaryClosed.pair_mem
    (hM.isRudimentaryClosed.pair_mem
      (powSeq_mem_of_isInnerModel hM ht)
      (termsSet_mem_of_isInnerModel hM ht))
    (hM.isRudimentaryClosed.pair_mem
      (hM.isRudimentaryClosed.pair_mem
        (defCodeSeq_mem_of_isInnerModel hM ha ht)
        (defCodeAll_mem_of_isInnerModel hM ha ht))
      (hM.isRudimentaryClosed.pair_mem
        (wCodeSeq_mem_of_isInnerModel hM ha ht hWt)
        (wCodeAll_mem_of_isInnerModel hM ha ht hWt)))

/-- $\Delta_0$ formula characterizing the successor transition
`t' = relDefinablePowerset a t ∧ Wt' = nextWellOrder a t Wt ∧ aux = stageAux a t Wt`
(given `w = ZFSet.omega`). -/
def isNextStageF {n : ℕ} (a w t Wt t' Wt' aux : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair aux
    (bdExPair (liftT (lastVar n))
      (bdExPair (liftT2 (lastVar (n + 1)))
        (bdExPair (liftT (lastVar (n + 4)))
          (bdExPair (liftT2 (lastVar (n + 5)))
            (let a10 := liftT2 (liftT4 (liftT4 a))
             let w10 := liftT2 (liftT4 (liftT4 w))
             let t10 := liftT2 (liftT4 (liftT4 t))
             let Wt10 := liftT2 (liftT4 (liftT4 Wt))
             let t'10 := liftT2 (liftT4 (liftT4 t'))
             let Wt'10 := liftT2 (liftT4 (liftT4 Wt'))
             let P := liftT3 (liftT4 (lastVar (n + 2)))
             let T := liftT2 (liftT4 (lastVar (n + 3)))
             let DS := liftT3 (lastVar (n + 6))
             let DA := liftT2 (lastVar (n + 7))
             let WS := liftT (lastVar (n + 8))
             let WA := lastVar (n + 9)
             isPowSeqF P t10 w10 ⊓
             isTermsSetF T t10 w10 ⊓
             isDefCodeSeqF DS a10 t10 P T w10 w10 ⊓
             isUnionRangeF DA DS ⊓
             isWCodeSeqF WS DS t10 Wt10 T w10 w10 ⊓
             isUnionRangeF WA WS ⊓
             isRelDefPowF t'10 t10 DA ⊓
             isNextOrderF Wt'10 t10 Wt10 t'10 DA WA)))))

lemma isDelta0_isNextStageF {n : ℕ} (a w t Wt t' Wt' aux : Language.set.Term (α ⊕ Fin n)) :
    (isNextStageF a w t Wt t' Wt' aux).IsDelta0 :=
  isDelta0_bdExPair _ (isDelta0_bdExPair _ (isDelta0_bdExPair _ (isDelta0_bdExPair _
    (isDelta0_bdExPair _
      ((((((((isDelta0_isPowSeqF _ _ _).inf (isDelta0_isTermsSetF _ _ _)).inf
        (isDelta0_isDefCodeSeqF _ _ _ _ _ _ _)).inf
        (isDelta0_isUnionRangeF _ _)).inf
        (isDelta0_isWCodeSeqF _ _ _ _ _ _ _)).inf
        (isDelta0_isUnionRangeF _ _)).inf
        (isDelta0_isRelDefPowF _ _ _)).inf
        (isDelta0_isNextOrderF _ _ _ _ _ _))))))

/-- Semantic characterization of `isNextStageF` in `ZFSet.{u}` when `w` realizes `ZFSet.omega`. -/
lemma realize_isNextStageF_zfSet {n : ℕ} (a w t Wt t' Wt' aux : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isNextStageF a w t Wt t' Wt' aux).Realize v xs ↔
      t'.realize (Sum.elim v xs) =
        relDefinablePowerset ((a.realize (Sum.elim v xs) : ZFSet.{u}) : ZFClass.{u})
          (t.realize (Sum.elim v xs)) ∧
      Wt'.realize (Sum.elim v xs) =
        nextWellOrder (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs))
          (Wt.realize (Sum.elim v xs)) ∧
      aux.realize (Sum.elim v xs) =
        stageAux (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs))
          (Wt.realize (Sum.elim v xs)) := by
  simp only [isNextStageF, realize_bdExPair_zfSet, realize_inf, realize_isPowSeqF_zfSet,
    realize_lastVar, realize_liftT]
  set av := a.realize (Sum.elim v xs)
  set tv := t.realize (Sum.elim v xs)
  set Wtv := Wt.realize (Sum.elim v xs)
  set t'v := t'.realize (Sum.elim v xs)
  set Wt'v := Wt'.realize (Sum.elim v xs)
  set auxv := aux.realize (Sum.elim v xs)
  constructor
  · rintro ⟨a1, a2, haux, P, T, ha1, b1, b2, ha2, DS, DA, hb1, WS, WA, hb2,
      ⟨⟨⟨⟨⟨⟨⟨hP, hT⟩, hDS⟩, hDA⟩, hWS⟩, hWA⟩, ht'⟩, hWt'⟩⟩
    rw [hw, isPowSeq_omega_iff] at hP
    rw [realize_isTermsSetF_zfSet _ _ _ v _ (by simp only [realize_liftT, hw])] at hT
    simp only [realize_liftT, realize_lastVar] at hT
    rw [realize_isDefCodeSeqF_omega_iff _ _ _ _ _ _ _ v _
      (by simp only [realize_liftT, realize_lastVar, hP]; rfl)
      (by simp only [realize_liftT, realize_lastVar, hT])
      (by simp only [realize_liftT, hw]) (by simp only [realize_liftT, hw])] at hDS
    simp only [realize_liftT, realize_lastVar] at hDS
    rw [realize_isUnionRangeF_mkFnNat _ _ v _ (defCodeLevel av tv)
      (by simp only [realize_liftT, realize_lastVar, hDS]; rfl)] at hDA
    simp only [realize_liftT, realize_lastVar] at hDA
    rw [realize_isWCodeSeqF_omega_iff _ _ _ _ _ _ _ v _ av
      (by simp only [realize_liftT, realize_lastVar, hDS]; rfl)
      (by simp only [realize_liftT, realize_lastVar, hT])
      (by simp only [realize_liftT, hw]) (by simp only [realize_liftT, hw])] at hWS
    simp only [realize_liftT, realize_lastVar] at hWS
    rw [realize_isUnionRangeF_mkFnNat _ _ v _ (wCodeLevel av tv Wtv)
      (by simp only [realize_liftT, realize_lastVar, hWS]; rfl)] at hWA
    simp only [realize_lastVar] at hWA
    rw [realize_isRelDefPowF_zfSet _ _ _ v _ av
      (by simp only [realize_liftT, realize_lastVar, hDA]; rfl)] at ht'
    simp only [realize_liftT] at ht'
    rw [realize_isNextOrderF_zfSet _ _ _ _ _ _ v _ av
      (by simp only [realize_liftT, ht'])
      (by simp only [realize_liftT, realize_lastVar, hDA]; rfl)
      (by simp only [realize_liftT, realize_lastVar, hWA]; rfl)] at hWt'
    simp only [realize_liftT] at hWt'
    refine ⟨ht', hWt', ?_⟩
    rw [haux, ha1, ha2, hb1, hb2, hP, hT, hDS, hDA, hWS, hWA]
    rfl
  · rintro ⟨ht', hWt', haux⟩
    refine ⟨pair (powSeq tv) (termsSet tv),
      pair (pair (defCodeSeq av tv) (defCodeAll av tv))
        (pair (wCodeSeq av tv Wtv) (wCodeAll av tv Wtv)), haux,
      powSeq tv, termsSet tv, rfl,
      pair (defCodeSeq av tv) (defCodeAll av tv),
      pair (wCodeSeq av tv Wtv) (wCodeAll av tv Wtv), rfl,
      defCodeSeq av tv, defCodeAll av tv, rfl,
      wCodeSeq av tv Wtv, wCodeAll av tv Wtv, rfl, ?_⟩
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hw, isPowSeq_omega_iff]
    · rw [realize_isTermsSetF_zfSet _ _ _ v _ (by simp only [realize_liftT, hw])]
      simp only [realize_liftT, realize_lastVar]; rfl
    · rw [realize_isDefCodeSeqF_omega_iff _ _ _ _ _ _ _ v _
        (by simp only [realize_liftT, realize_lastVar]; rfl)
        (by simp only [realize_liftT, realize_lastVar]; rfl)
        (by simp only [realize_liftT, hw]) (by simp only [realize_liftT, hw])]
      simp only [realize_liftT, realize_lastVar]; rfl
    · rw [realize_isUnionRangeF_mkFnNat _ _ v _ (defCodeLevel av tv)
        (by simp only [realize_liftT, realize_lastVar]; rfl)]
      simp only [realize_liftT, realize_lastVar]; rfl
    · rw [realize_isWCodeSeqF_omega_iff _ _ _ _ _ _ _ v _ av
        (by simp only [realize_liftT, realize_lastVar]; rfl)
        (by simp only [realize_liftT, realize_lastVar]; rfl)
        (by simp only [realize_liftT, hw]) (by simp only [realize_liftT, hw])]
      simp only [realize_liftT, realize_lastVar]; rfl
    · rw [realize_isUnionRangeF_mkFnNat _ _ v _ (wCodeLevel av tv Wtv)
        (by simp only [realize_liftT, realize_lastVar]; rfl)]
      simp only [realize_lastVar]; rfl
    · rw [realize_isRelDefPowF_zfSet _ _ _ v _ av
        (by simp only [realize_liftT, realize_lastVar]; rfl)]
      simp only [realize_liftT]; exact ht'
    · rw [realize_isNextOrderF_zfSet _ _ _ _ _ _ v _ av
        (by simp only [realize_liftT]; exact ht')
        (by simp only [realize_liftT, realize_lastVar]; rfl)
        (by simp only [realize_liftT, realize_lastVar]; rfl)]
      simp only [realize_liftT]; exact hWt'

end OrderDelta0

end ZFSet

end
