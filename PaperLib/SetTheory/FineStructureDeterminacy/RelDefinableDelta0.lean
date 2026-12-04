module

public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelDelta0

/-!
# $\Delta_0$ Formulas for Relative Definability Codes

This module builds $\Delta_0$ `Language.set` formulas and inner-model membership theorems for:
1. `defCodeBase a t` (`isDefCodeBaseMemF`, `isDefCodeBaseF`, `defCodeBase_mem_of_isInnerModel`),
2. `defCodeStep t D` (`isDefCodeStepMemF`, `isDefCodeStepF`, `defCodeStep_mem_of_isInnerModel`),
3. `defCodeSeq a t` and `defCodeAll a t` (`isDefCodeSeqF`, `defCodeSeq_mem_of_isInnerModel`,
   `defCodeAll_mem_of_isInnerModel`),
4. `relDefinablePowerset (a : ZFClass) t` (`isRelDefPowMemF`, `isRelDefPowF`,
   `relDefinablePowerset_mem_of_isInnerModel`).

## Main declarations
* `ZFSet.isDefCodeBaseMemF`, `ZFSet.isDefCodeBaseF`, `ZFSet.defCodeBase_mem_of_isInnerModel`.
* `ZFSet.isDefCodeStepMemF`, `ZFSet.isDefCodeStepF`, `ZFSet.defCodeStep_mem_of_isInnerModel`.
* `ZFSet.isDefCodeSeqF`, `ZFSet.defCodeLevel_mem_of_isInnerModel`,
  `ZFSet.defCodeSeq_mem_of_isInnerModel`, `ZFSet.defCodeAll_mem_of_isInnerModel`.
* `ZFSet.isRelDefPowMemF`, `ZFSet.isRelDefPowF`, `ZFSet.relDefinablePowerset_mem_of_isInnerModel`.
-/

@[expose] public section

open FirstOrder Language FirstOrder.Language.BoundedFormula

universe u

namespace ZFSet

section DefCodeDelta0

variable {α : Type*}

private lemma quad_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a b c d : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) :
    quad a b c d ∈ M :=
  hM.isRudimentaryClosed.pair_mem ha
    (hM.isRudimentaryClosed.pair_mem hb (hM.isRudimentaryClosed.pair_mem hc hd))

/-! ### $\Delta_0$ formulas for `defCodeBase a t` -/

/-- $\Delta_0$ formula characterizing `IsBaseEntry a t p` (given `P = powSeq t`, `w = omega`). -/
def isDefCodeBaseMemF {n : ℕ} (a t P w p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair p
    (bdEx (liftT2 w)
      (bdExApp (liftT3 P) (lastVar (n + 2))
        (isSubsetF (liftT2 (lastVar (n + 1))) (lastVar (n + 3)) ⊓
          bdExQuad (liftT3 (lastVar n))
            (let a8 := liftT4 (liftT4 a)
             let t8 := liftT4 (liftT4 t)
             let R8 := liftT4 (liftT2 (lastVar (n + 1)))
             let m8 := liftT4 (liftT (lastVar (n + 2)))
             let tm8 := liftT4 (lastVar (n + 3))
             let tag8 := liftT3 (lastVar (n + 4))
             let m'8 := liftT2 (lastVar (n + 5))
             let u18 := liftT (lastVar (n + 6))
             let u28 := lastVar (n + 7)
             let f0 := isNatConstF 0 tag8 ⊓ isEmptyF u18 ⊓ isEmptyF u28 ⊓ isEmptyF R8
             let f1 := isNatConstF 1 tag8 ⊓ isTermF m8 t8 u18 ⊓ isTermF m8 t8 u28 ⊓
               bdAll tm8 (((lastVar (n + 8)).bdMem (liftT R8)).iff
                 (bdEx (liftT t8)
                   (termEvalF (liftT2 m8) (liftT2 t8) (liftT (lastVar (n + 8))) (liftT2 u18)
                      (lastVar (n + 9)) ⊓
                    termEvalF (liftT2 m8) (liftT2 t8) (liftT (lastVar (n + 8))) (liftT2 u28)
                      (lastVar (n + 9)))))
             let f2 := isNatConstF 2 tag8 ⊓ isTermF m8 t8 u18 ⊓ isTermF m8 t8 u28 ⊓
               bdAll tm8 (((lastVar (n + 8)).bdMem (liftT R8)).iff
                 (bdEx (liftT t8)
                   (bdEx (liftT2 t8)
                     (termEvalF (liftT3 m8) (liftT3 t8) (liftT2 (lastVar (n + 8))) (liftT3 u18)
                        (liftT (lastVar (n + 9))) ⊓
                      termEvalF (liftT3 m8) (liftT3 t8) (liftT2 (lastVar (n + 8))) (liftT3 u28)
                        (lastVar (n + 10)) ⊓
                      (liftT (lastVar (n + 9))).bdMem (lastVar (n + 10))))))
             let f3 := isNatConstF 3 tag8 ⊓ isTermF m8 t8 u18 ⊓ isEmptyF u28 ⊓
               bdAll tm8 (((lastVar (n + 8)).bdMem (liftT R8)).iff
                 (bdEx (liftT t8)
                   (termEvalF (liftT2 m8) (liftT2 t8) (liftT (lastVar (n + 8))) (liftT2 u18)
                      (lastVar (n + 9)) ⊓
                    (lastVar (n + 9)).bdMem (liftT2 a8))))
             m'8.bdEqual m8 ⊓ (((f0 ⊔ f1) ⊔ f2) ⊔ f3)))))

lemma isDelta0_isDefCodeBaseMemF {n : ℕ} (a t P w p : Language.set.Term (α ⊕ Fin n)) :
    (isDefCodeBaseMemF a t P w p).IsDelta0 := by
  refine isDelta0_bdExPair _ (IsDelta0.bdEx _ (isDelta0_bdExApp _ _
    ((isDelta0_isSubsetF _ _).inf (isDelta0_bdExQuad _ ((IsDelta0.equal _ _).inf ?_)))))
  refine IsDelta0.sup (IsDelta0.sup (IsDelta0.sup ?_ ?_) ?_) ?_
  · exact (((isDelta0_isNatConstF 0 _).inf (isDelta0_isEmptyF _)).inf (isDelta0_isEmptyF _)).inf
      (isDelta0_isEmptyF _)
  · exact (((isDelta0_isNatConstF 1 _).inf (isDelta0_isTermF _ _ _)).inf
      (isDelta0_isTermF _ _ _)).inf
      (IsDelta0.bdAll _ ((IsDelta0.mem _ _).iff (IsDelta0.bdEx _
        ((isDelta0_termEvalF _ _ _ _ _).inf (isDelta0_termEvalF _ _ _ _ _)))))
  · exact (((isDelta0_isNatConstF 2 _).inf (isDelta0_isTermF _ _ _)).inf
      (isDelta0_isTermF _ _ _)).inf
      (IsDelta0.bdAll _ ((IsDelta0.mem _ _).iff (IsDelta0.bdEx _ (IsDelta0.bdEx _
        (((isDelta0_termEvalF _ _ _ _ _).inf (isDelta0_termEvalF _ _ _ _ _)).inf
          (IsDelta0.mem _ _))))))
  · exact (((isDelta0_isNatConstF 3 _).inf (isDelta0_isTermF _ _ _)).inf
      (isDelta0_isEmptyF _)).inf
      (IsDelta0.bdAll _ ((IsDelta0.mem _ _).iff (IsDelta0.bdEx _
        ((isDelta0_termEvalF _ _ _ _ _).inf (IsDelta0.mem _ _)))))

lemma realize_isDefCodeBaseMemF_zfSet {n : ℕ} (a t P w p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hP : P.realize (Sum.elim v xs) = powSeq (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isDefCodeBaseMemF a t P w p).Realize v xs ↔
      IsBaseEntry (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs))
        (p.realize (Sum.elim v xs)) := by
  simp only [isDefCodeBaseMemF, realize_bdExPair_zfSet, realize_bdEx, realize_bdExApp_zfSet,
    realize_inf, realize_sup, realize_iff, realize_isSubsetF_zfSet, realize_bdExQuad_zfSet,
    realize_bdEqual, realize_isNatConstF_zfSet, realize_isEmptyF_zfSet, realize_isTermF_zfSet,
    realize_bdAll, realize_termEvalF_zfSet, Term.realize_bdMem, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT, hP, hw, and_assoc]
  constructor
  · rintro ⟨c, R, hp, m, hm, tm, htm, hsub, tag, m', u1, u2, hc, rfl, hcase⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hm
    obtain rfl := pair_mem_powSeq_iff.mp htm
    refine ⟨k, c, R, hp, hsub, ?_⟩
    rcases hcase with ((⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, h1, h2, hR⟩) |
        ⟨rfl, h1, h2, hR⟩) | ⟨rfl, h1, rfl, hR⟩
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr (Or.inl ⟨u1, u2, h1, h2, hc, hR⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u1, u2, h1, h2, hc, hR⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u1, h1, hc, hR⟩))
  · rintro ⟨k, c, R, hp, hsub, hcase⟩
    refine ⟨c, R, hp, zfNat k, zfNat_mem_omega k, tuplePower _ k,
      pair_mem_powSeq_iff.mpr rfl, hsub, ?_⟩
    rcases hcase with ⟨hc, rfl⟩ | ⟨u1, u2, h1, h2, hc, hR⟩ |
        ⟨u1, u2, h1, h2, hc, hR⟩ | ⟨u1, h1, hc, hR⟩
    · exact ⟨zfNat 0, zfNat k, ∅, ∅, hc, rfl, Or.inl (Or.inl (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
    · exact ⟨zfNat 1, zfNat k, u1, u2, hc, rfl, Or.inl (Or.inl (Or.inr ⟨rfl, h1, h2, hR⟩))⟩
    · exact ⟨zfNat 2, zfNat k, u1, u2, hc, rfl, Or.inl (Or.inr ⟨rfl, h1, h2, hR⟩)⟩
    · exact ⟨zfNat 3, zfNat k, u1, ∅, hc, rfl, Or.inr ⟨rfl, h1, rfl, hR⟩⟩

/-- $\Delta_0$ formula characterizing `D = defCodeBase a t` (given `P = powSeq t`,
`T = termsSet t`, `w = omega`). -/
def isDefCodeBaseF {n : ℕ} (D a t P T w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll D (isDefCodeBaseMemF (liftT a) (liftT t) (liftT P) (liftT w) (lastVar n)) ⊓
  bdAll w (hasQuadZeroInF (liftT D) (lastVar n)) ⊓
  bdAll w
    (bdAll (liftT T)
      (bdAll (liftT2 T)
        ((isTermF (liftT2 (lastVar n)) (liftT3 t) (liftT (lastVar (n + 1))) ⊓
          isTermF (liftT2 (lastVar n)) (liftT3 t) (lastVar (n + 2))).imp
          (hasQuadInF (liftT3 D) 1 (liftT2 (lastVar n)) (liftT (lastVar (n + 1)))
              (lastVar (n + 2)) ⊓
           hasQuadInF (liftT3 D) 2 (liftT2 (lastVar n)) (liftT (lastVar (n + 1)))
              (lastVar (n + 2)))))) ⊓
  bdAll w
    (bdAll (liftT T)
      ((isTermF (liftT (lastVar n)) (liftT2 t) (lastVar (n + 1))).imp
        (hasQuadEmptyInF (liftT2 D) 3 (liftT (lastVar n)) (lastVar (n + 1)))))

lemma isDelta0_isDefCodeBaseF {n : ℕ} (D a t P T w : Language.set.Term (α ⊕ Fin n)) :
    (isDefCodeBaseF D a t P T w).IsDelta0 :=
  (((IsDelta0.bdAll _ (isDelta0_isDefCodeBaseMemF _ _ _ _ _)).inf
    (IsDelta0.bdAll _ (isDelta0_hasQuadZeroInF _ _))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ (IsDelta0.bdAll _
      (((isDelta0_isTermF _ _ _).inf (isDelta0_isTermF _ _ _)).imp
        ((isDelta0_hasQuadInF _ 1 _ _ _).inf (isDelta0_hasQuadInF _ 2 _ _ _))))))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _
      ((isDelta0_isTermF _ _ _).imp (isDelta0_hasQuadEmptyInF _ 3 _ _))))

lemma realize_isDefCodeBaseF_zfSet {n : ℕ} (D a t P T w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hP : P.realize (Sum.elim v xs) = powSeq (t.realize (Sum.elim v xs)))
    (hT : T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isDefCodeBaseF D a t P T w).Realize v xs ↔
      D.realize (Sum.elim v xs) =
        defCodeBase (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
  simp only [isDefCodeBaseF, realize_inf, realize_bdAll, realize_imp,
    realize_hasQuadZeroInF_zfSet, realize_hasQuadInF_zfSet, realize_hasQuadEmptyInF_zfSet,
    realize_isTermF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hT, hw]
  have hmem : ∀ p, (isDefCodeBaseMemF (liftT a) (liftT t) (liftT P) (liftT w) (lastVar n)).Realize
      v (Fin.snoc xs p) ↔
      IsBaseEntry (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) p := by
    intro p
    rw [realize_isDefCodeBaseMemF_zfSet _ _ _ _ _ v (Fin.snoc xs p)
      (by simp only [realize_liftT, hP]) (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hmem]
  set av := a.realize (Sum.elim v xs)
  set tv := t.realize (Sum.elim v xs)
  set Dv := D.realize (Sum.elim v xs)
  constructor
  · rintro ⟨⟨⟨hsub, h0⟩, h12⟩, h3⟩
    ext p
    refine ⟨fun hp ↦ mem_defCodeBase_iff.mpr (hsub p hp), fun hp ↦ ?_⟩
    obtain ⟨k, c, R, rfl, _, hcase⟩ := mem_defCodeBase_iff.mp hp
    have huniq : ∀ R', pair c R' ∈ Dv → pair c R ∈ Dv := fun R' hR' ↦ by
      have hR'_base : pair c R' ∈ defCodeBase av tv := mem_defCodeBase_iff.mpr (hsub _ hR')
      exact (defCodeLevel_functional (k := 0) hR'_base hp) ▸ hR'
    rcases hcase with ⟨rfl, _⟩ | ⟨u1, u2, hu1, hu2, rfl, _⟩ |
        ⟨u1, u2, hu1, hu2, rfl, _⟩ | ⟨u1, hu1, rfl, _⟩
    · obtain ⟨R', hR'⟩ := h0 (zfNat k) (zfNat_mem_omega k)
      exact huniq R' hR'
    · obtain ⟨⟨R', hR'⟩, _⟩ := h12 (zfNat k) (zfNat_mem_omega k) u1 (isTerm_mem_termsSet hu1)
        u2 (isTerm_mem_termsSet hu2) ⟨hu1, hu2⟩
      exact huniq R' hR'
    · obtain ⟨_, ⟨R', hR'⟩⟩ := h12 (zfNat k) (zfNat_mem_omega k) u1 (isTerm_mem_termsSet hu1)
        u2 (isTerm_mem_termsSet hu2) ⟨hu1, hu2⟩
      exact huniq R' hR'
    · obtain ⟨R', hR'⟩ := h3 (zfNat k) (zfNat_mem_omega k) u1 (isTerm_mem_termsSet hu1) hu1
      exact huniq R' hR'
  · intro hD
    rw [hD]
    refine ⟨⟨⟨fun p hp ↦ mem_defCodeBase_iff.mp hp, ?_⟩, ?_⟩, ?_⟩
    · intro m hm
      obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hm
      exact ⟨∅, mem_defCodeBase_iff.mpr ⟨k, _, ∅, rfl, empty_subset _, Or.inl ⟨rfl, rfl⟩⟩⟩
    · intro m hm u1 _ u2 _ ⟨hu1, hu2⟩
      obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hm
      let R1 := (tuplePower tv k).sep fun s ↦
        ∃ v ∈ tv, TermEval (zfNat.{u} k) tv s u1 v ∧ TermEval (zfNat.{u} k) tv s u2 v
      let R2 := (tuplePower tv k).sep fun s ↦
        ∃ v1 ∈ tv, ∃ v2 ∈ tv, TermEval (zfNat.{u} k) tv s u1 v1 ∧
          TermEval (zfNat.{u} k) tv s u2 v2 ∧ v1 ∈ v2
      refine ⟨⟨R1, mem_defCodeBase_iff.mpr ⟨k, _, R1, rfl, sep_subset,
          Or.inr (Or.inl ⟨u1, u2, hu1, hu2, rfl, fun s hs ↦ by simp [R1, hs]⟩)⟩⟩,
        ⟨R2, mem_defCodeBase_iff.mpr ⟨k, _, R2, rfl, sep_subset,
          Or.inr (Or.inr (Or.inl ⟨u1, u2, hu1, hu2, rfl, fun s hs ↦ by simp [R2, hs]⟩))⟩⟩⟩
    · intro m hm u1 _ hu1
      obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hm
      let R3 := (tuplePower tv k).sep fun s ↦
        ∃ v ∈ tv, TermEval (zfNat.{u} k) tv s u1 v ∧ v ∈ av
      exact ⟨R3, mem_defCodeBase_iff.mpr ⟨k, _, R3, rfl, sep_subset,
        Or.inr (Or.inr (Or.inr ⟨u1, hu1, rfl, fun s hs ↦ by simp [R3, hs]⟩))⟩⟩

/-! ### $\Delta_0$ formulas for `defCodeStep t D` -/

/-- $\Delta_0$ formula characterizing `IsStepEntry t D p` (given `P = powSeq t`, `w = omega`). -/
def isDefCodeStepMemF {n : ℕ} (D t P w p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  p.bdMem D ⊔
  bdExPair p
    (bdEx (liftT2 w)
      (bdExApp (liftT3 P) (lastVar (n + 2))
        ((bdEx (liftT4 D)
          (bdExPair (lastVar (n + 4))
            (bdEx (liftT3 (liftT4 D))
              (bdExPair (lastVar (n + 7))
                (let c10 := liftT (liftT4 (liftT4 (lastVar n)))
                 let R10 := liftT4 (liftT4 (lastVar (n + 1)))
                 let m10 := liftT3 (liftT4 (lastVar (n + 2)))
                 let tm10 := liftT2 (liftT4 (lastVar (n + 3)))
                 let c1 := liftT4 (lastVar (n + 5))
                 let R1 := liftT3 (lastVar (n + 6))
                 let c2 := liftT (lastVar (n + 8))
                 let R2 := lastVar (n + 9)
                 hasArityF c1 m10 ⊓ hasArityF c2 m10 ⊓
                 bdExQuad c10
                   (isNatConstF 4 (liftT3 (lastVar (n + 10))) ⊓
                    (liftT2 (lastVar (n + 11))).bdEqual (liftT4 m10) ⊓
                    (liftT (lastVar (n + 12))).bdEqual (liftT4 c1) ⊓
                    (lastVar (n + 13)).bdEqual (liftT4 c2)) ⊓
                 bdAll R10
                   ((((lastVar (n + 10)).bdMem (liftT tm10)) ⊓
                     ((lastVar (n + 10)).bdMem (liftT R1)).not) ⊔
                    ((lastVar (n + 10)).bdMem (liftT R2))) ⊓
                 bdAll tm10
                   (((lastVar (n + 10)).bdMem (liftT R1)).not.imp
                     ((lastVar (n + 10)).bdMem (liftT R10))) ⊓
                 bdAll R2 ((lastVar (n + 10)).bdMem (liftT R10))))))) ⊔
         (bdEx (liftT4 w)
          (isSuccF (liftT2 (lastVar (n + 2))) (lastVar (n + 4)) ⊓
           bdEx (liftT (liftT4 D))
            (bdExPair (lastVar (n + 5))
              (let t8 := liftT4 (liftT4 t)
               let c8 := liftT3 (liftT4 (lastVar n))
               let R8 := liftT2 (liftT4 (lastVar (n + 1)))
               let m8 := liftT (liftT4 (lastVar (n + 2)))
               let tm8 := liftT4 (lastVar (n + 3))
               let m'8 := liftT3 (lastVar (n + 4))
               let c1 := liftT (lastVar (n + 6))
               let R1 := lastVar (n + 7)
               hasArityF c1 m'8 ⊓
               bdExQuad c8
                 (isNatConstF 5 (liftT3 (lastVar (n + 8))) ⊓
                  (liftT2 (lastVar (n + 9))).bdEqual (liftT4 m8) ⊓
                  (liftT (lastVar (n + 10))).bdEqual (liftT4 c1) ⊓
                  isEmptyF (lastVar (n + 11))) ⊓
               isSubsetF R8 tm8 ⊓
               bdAll tm8
                 (((lastVar (n + 8)).bdMem (liftT R8)).iff
                   (bdAll (liftT t8)
                     (isInsertPairMemF (liftT2 m8) (lastVar (n + 9))
                       (liftT (lastVar (n + 8))) (liftT2 R1)))))))))))

lemma isDelta0_isDefCodeStepMemF {n : ℕ} (D t P w p : Language.set.Term (α ⊕ Fin n)) :
    (isDefCodeStepMemF D t P w p).IsDelta0 := by
  refine (IsDelta0.mem _ _).sup (isDelta0_bdExPair _ (IsDelta0.bdEx _
    (isDelta0_bdExApp _ _ (IsDelta0.sup ?_ ?_))))
  · refine IsDelta0.bdEx _ (isDelta0_bdExPair _ (IsDelta0.bdEx _ (isDelta0_bdExPair _ ?_)))
    exact (((((isDelta0_hasArityF _ _).inf (isDelta0_hasArityF _ _)).inf
      (isDelta0_bdExQuad _ ((((isDelta0_isNatConstF 4 _).inf (IsDelta0.equal _ _)).inf
        (IsDelta0.equal _ _)).inf (IsDelta0.equal _ _)))).inf
      (IsDelta0.bdAll _ (((IsDelta0.mem _ _).inf (IsDelta0.mem _ _).not).sup
        (IsDelta0.mem _ _)))).inf
      (IsDelta0.bdAll _ ((IsDelta0.mem _ _).not.imp (IsDelta0.mem _ _)))).inf
      (IsDelta0.bdAll _ (IsDelta0.mem _ _))
  · refine IsDelta0.bdEx _ ((isDelta0_isSuccF _ _).inf
      (IsDelta0.bdEx _ (isDelta0_bdExPair _ ?_)))
    exact (((isDelta0_hasArityF _ _).inf
      (isDelta0_bdExQuad _ ((((isDelta0_isNatConstF 5 _).inf (IsDelta0.equal _ _)).inf
        (IsDelta0.equal _ _)).inf (isDelta0_isEmptyF _)))).inf
      (isDelta0_isSubsetF _ _)).inf
      (IsDelta0.bdAll _ ((IsDelta0.mem _ _).iff
        (IsDelta0.bdAll _ (isDelta0_isInsertPairMemF _ _ _ _))))

lemma realize_isDefCodeStepMemF_zfSet {n : ℕ} (D t P w p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hP : P.realize (Sum.elim v xs) = powSeq (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isDefCodeStepMemF D t P w p).Realize v xs ↔
      IsStepEntry (t.realize (Sum.elim v xs)) (D.realize (Sum.elim v xs))
        (p.realize (Sum.elim v xs)) := by
  simp only [isDefCodeStepMemF, realize_sup, realize_bdExPair_zfSet, realize_bdEx,
    realize_bdExApp_zfSet, realize_inf, realize_hasArityF_zfSet, realize_bdExQuad_zfSet,
    realize_isNatConstF_zfSet, realize_bdEqual, realize_bdAll, realize_not, realize_imp,
    realize_isSuccF_zfSet, realize_isEmptyF_zfSet, realize_isSubsetF_zfSet, realize_iff,
    realize_isInsertPairMemF_zfSet, Term.realize_bdMem, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT, hP, hw]
  set tv := t.realize (Sum.elim v xs)
  set Dv := D.realize (Sum.elim v xs)
  set pv := p.realize (Sum.elim v xs)
  constructor
  · rintro (hpD | ⟨c, R, hpEq, m, hm, tm, htm, h4 | h5⟩)
    · exact Or.inl hpD
    · obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hm
      obtain rfl := pair_mem_powSeq_iff.mp htm
      rcases h4 with ⟨p1, hp1, c1, R1, rfl, p2, hp2, c2, R2, rfl,
        ⟨⟨⟨⟨⟨⟨t1, a1, b1, rfl⟩, ⟨t2, a2, b2, rfl⟩⟩,
          ⟨_, _, _, _, hc, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩⟩, hR1⟩, hR2⟩, hR3⟩⟩
      refine Or.inr (Or.inl ⟨k, t1, a1, b1, R1, t2, a2, b2, R2, hp1, hp2, ?_⟩)
      rw [hpEq, hc]
      refine congrArg (pair _) ?_
      ext s
      simp only [mem_union, mem_sdiff]
      exact ⟨hR1 s, fun h ↦ h.elim (fun ⟨hs, hns⟩ ↦ hR2 s hs hns) (hR3 s)⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hm
      obtain rfl := pair_mem_powSeq_iff.mp htm
      rcases h5 with ⟨m', _, hm', p1, hp1, c1, R1, rfl,
        ⟨⟨⟨⟨t1, a1, b1, rfl⟩, ⟨_, _, _, _, hc, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩⟩, hsub⟩, hiff⟩⟩
      have hm'_eq : m' = zfNat.{u} (k + 1) := by rw [hm', zfNat_succ]
      subst hm'_eq
      refine Or.inr (Or.inr ⟨k, t1, a1, b1, R1, hp1, ?_⟩)
      rw [hpEq, hc]
      refine congrArg (pair _) ?_
      ext s
      rw [mem_sep]
      exact ⟨fun hs ↦ ⟨hsub hs, (hiff s (hsub hs)).mp hs⟩, fun ⟨hs, hall⟩ ↦ (hiff s hs).mpr hall⟩
  · rintro (hpD | ⟨k, t1, a1, b1, R1, t2, a2, b2, R2, hp1, hp2, hpEq⟩ |
        ⟨k, t1, a1, b1, R1, hp1, hpEq⟩)
    · exact Or.inl hpD
    · refine Or.inr ⟨_, _, hpEq, zfNat k, zfNat_mem_omega k, tuplePower tv k,
        pair_mem_powSeq_iff.mpr rfl, Or.inl ?_⟩
      refine ⟨_, hp1, _, R1, rfl, _, hp2, _, R2, rfl,
        ⟨⟨⟨⟨⟨⟨t1, a1, b1, rfl⟩, ⟨t2, a2, b2, rfl⟩⟩,
          ⟨zfNat 4, zfNat k, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · intro s hs; simpa [mem_union, mem_sdiff] using hs
      · intro s hs hns; exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hs, hns⟩))
      · intro s hs; exact mem_union.mpr (Or.inr hs)
    · refine Or.inr ⟨_, _, hpEq, zfNat k, zfNat_mem_omega k, tuplePower tv k,
        pair_mem_powSeq_iff.mpr rfl, Or.inr ?_⟩
      refine ⟨zfNat (k + 1), zfNat_mem_omega (k + 1), zfNat_succ k, _, hp1, _, R1, rfl,
        ⟨⟨⟨⟨t1, a1, b1, rfl⟩, ⟨zfNat 5, zfNat k, _, ∅, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩⟩,
          sep_subset⟩, fun s hs ↦ by simp [mem_sep, hs]⟩⟩

/-- $\Delta_0$ formula characterizing `D' = defCodeStep t D` (when `defCodeStep t D` is functional,
`P = powSeq t`, `w = omega`). -/
def isDefCodeStepF {n : ℕ} (D D' t P w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll D' (isDefCodeStepMemF (liftT D) (liftT t) (liftT P) (liftT w) (lastVar n)) ⊓
  isSubsetF D D' ⊓
  bdAll w
    (bdAll (liftT D)
      (bdAllPair (lastVar (n + 1))
        (bdAll (liftT4 D)
          (bdAllPair (lastVar (n + 4))
            ((hasArityF (liftT4 (lastVar (n + 2))) (liftT2 (liftT4 (lastVar n))) ⊓
              hasArityF (liftT (lastVar (n + 5))) (liftT2 (liftT4 (lastVar n)))).imp
              (hasQuadInF (liftT3 (liftT4 D')) 4 (liftT2 (liftT4 (lastVar n)))
                (liftT4 (lastVar (n + 2))) (liftT (lastVar (n + 5))))))))) ⊓
  bdAll w
    (bdAll (liftT w)
      ((isSuccF (liftT (lastVar n)) (lastVar (n + 1))).imp
        (bdAll (liftT2 D)
          (bdAllPair (lastVar (n + 2))
            ((hasArityF (liftT (lastVar (n + 3))) (liftT3 (lastVar (n + 1)))).imp
              (hasQuadEmptyInF (liftT (liftT4 D')) 5 (liftT4 (lastVar n))
                (liftT (lastVar (n + 3)))))))))

lemma isDelta0_isDefCodeStepF {n : ℕ} (D D' t P w : Language.set.Term (α ⊕ Fin n)) :
    (isDefCodeStepF D D' t P w).IsDelta0 :=
  (((IsDelta0.bdAll _ (isDelta0_isDefCodeStepMemF _ _ _ _ _)).inf
    (isDelta0_isSubsetF _ _)).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ (isDelta0_bdAllPair _ (IsDelta0.bdAll _
      (isDelta0_bdAllPair _ (((isDelta0_hasArityF _ _).inf (isDelta0_hasArityF _ _)).imp
        (isDelta0_hasQuadInF _ 4 _ _ _)))))))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ ((isDelta0_isSuccF _ _).imp
      (IsDelta0.bdAll _ (isDelta0_bdAllPair _ ((isDelta0_hasArityF _ _).imp
        (isDelta0_hasQuadEmptyInF _ 5 _ _)))))))

lemma realize_isDefCodeStepF_zfSet {n : ℕ} (D D' t P w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hP : P.realize (Sum.elim v xs) = powSeq (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega)
    (hfunc : ∀ c R₁ R₂ : ZFSet.{u},
      pair c R₁ ∈ defCodeStep (t.realize (Sum.elim v xs)) (D.realize (Sum.elim v xs)) →
      pair c R₂ ∈ defCodeStep (t.realize (Sum.elim v xs)) (D.realize (Sum.elim v xs)) →
      R₁ = R₂) :
    (isDefCodeStepF D D' t P w).Realize v xs ↔
      D'.realize (Sum.elim v xs) =
        defCodeStep (t.realize (Sum.elim v xs)) (D.realize (Sum.elim v xs)) := by
  simp only [isDefCodeStepF, realize_inf, realize_bdAll, realize_isSubsetF_zfSet,
    realize_bdAllPair_zfSet, realize_imp, realize_hasArityF_zfSet, realize_hasQuadInF_zfSet,
    realize_isSuccF_zfSet, realize_hasQuadEmptyInF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT, hw]
  have hmem : ∀ p, (isDefCodeStepMemF (liftT D) (liftT t) (liftT P) (liftT w) (lastVar n)).Realize
      v (Fin.snoc xs p) ↔
      IsStepEntry (t.realize (Sum.elim v xs)) (D.realize (Sum.elim v xs)) p := by
    intro p
    rw [realize_isDefCodeStepMemF_zfSet _ _ _ _ _ v (Fin.snoc xs p)
      (by simp only [realize_liftT, hP]) (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hmem]
  set Dv := D.realize (Sum.elim v xs)
  set D'v := D'.realize (Sum.elim v xs)
  set tv := t.realize (Sum.elim v xs)
  constructor
  · rintro ⟨⟨⟨hsub, hDD'⟩, h4⟩, h5⟩
    ext p
    refine ⟨fun hp ↦ mem_defCodeStep_iff.mpr (hsub p hp), fun hp ↦ ?_⟩
    rcases mem_defCodeStep_iff.mp hp with hpD |
        ⟨k, t1, a1, b1, R1, t2, a2, b2, R2, hp1, hp2, rfl⟩ |
        ⟨k, t1, a1, b1, R1, hp1, rfl⟩
    · exact hDD' hpD
    · obtain ⟨R', hR'⟩ := h4 (zfNat k) (zfNat_mem_omega k) _ hp1 _ R1 rfl _ hp2 _ R2 rfl
        ⟨⟨t1, a1, b1, rfl⟩, ⟨t2, a2, b2, rfl⟩⟩
      have hR's : pair _ R' ∈ defCodeStep tv Dv := mem_defCodeStep_iff.mpr (hsub _ hR')
      exact (hfunc _ _ _ hR's hp) ▸ hR'
    · obtain ⟨R', hR'⟩ := h5 (zfNat k) (zfNat_mem_omega k) (zfNat (k + 1))
        (zfNat_mem_omega (k + 1)) (zfNat_succ k) _ hp1 _ R1 rfl ⟨t1, a1, b1, rfl⟩
      have hR's : pair _ R' ∈ defCodeStep tv Dv := mem_defCodeStep_iff.mpr (hsub _ hR')
      exact (hfunc _ _ _ hR's hp) ▸ hR'
  · intro hEq
    rw [hEq]
    refine ⟨⟨⟨fun p hp ↦ mem_defCodeStep_iff.mp hp, fun p hp ↦ mem_defCodeStep_iff.mpr (Or.inl hp)⟩,
      ?_⟩, ?_⟩
    · intro m hm p1 hp1 c1 R1 h1 p2 hp2 c2 R2 h2 ⟨⟨t1, a1, b1, hc1⟩, ⟨t2, a2, b2, hc2⟩⟩
      obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hm
      subst h1; subst h2; subst hc1; subst hc2
      exact ⟨_, mem_defCodeStep_iff.mpr
        (Or.inr (Or.inl ⟨k, t1, a1, b1, R1, t2, a2, b2, R2, hp1, hp2, rfl⟩))⟩
    · intro m hm m' _ hsucc p1 hp1 c1 R1 h1 ⟨t1, a1, b1, hc1⟩
      obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hm
      have hm' : m' = zfNat.{u} (k + 1) := by rw [hsucc, zfNat_succ]
      subst hm'; subst h1; subst hc1
      exact ⟨_, mem_defCodeStep_iff.mpr (Or.inr (Or.inr ⟨k, t1, a1, b1, R1, hp1, rfl⟩))⟩

/-! ### $\Delta_0$ formulas for `defCodeSeq a t` -/

/-- $\Delta_0$ recurrence formula characterizing `defCodeSeq a t` on domain `d` (`zfNat (m + 1)`
or `ZFSet.omega`). -/
def isDefCodeSeqF {n : ℕ} (DS a t P T w d : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isFnF DS d ⊓
  bdAll d
    ((isEmptyF (lastVar n)).imp
      (bdAllApp (liftT DS) (lastVar n)
        (isDefCodeBaseF (lastVar (n + 1)) (liftT2 a) (liftT2 t) (liftT2 P) (liftT2 T)
          (liftT2 w)))) ⊓
  bdAll d
    (bdAll (liftT d)
      ((isSuccF (liftT (lastVar n)) (lastVar (n + 1))).imp
        (bdAllApp (liftT2 DS) (liftT (lastVar n))
          (bdAllApp (liftT3 DS) (liftT (lastVar (n + 1)))
            (isDefCodeStepF (liftT (lastVar (n + 2))) (lastVar (n + 3))
              (liftT4 t) (liftT4 P) (liftT4 w))))))

lemma isDelta0_isDefCodeSeqF {n : ℕ} (DS a t P T w d : Language.set.Term (α ⊕ Fin n)) :
    (isDefCodeSeqF DS a t P T w d).IsDelta0 :=
  ((isDelta0_isFnF _ _).inf
    (IsDelta0.bdAll _ ((isDelta0_isEmptyF _).imp
      (isDelta0_bdAllApp _ _ (isDelta0_isDefCodeBaseF _ _ _ _ _ _))))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ ((isDelta0_isSuccF _ _).imp
      (isDelta0_bdAllApp _ _ (isDelta0_bdAllApp _ _ (isDelta0_isDefCodeStepF _ _ _ _ _))))))

/-- Semantic characterization of `isDefCodeSeqF` on `zfNat (m + 1)`. -/
lemma realize_isDefCodeSeqF_prefix_iff {n : ℕ} (DS a t P T w d : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (m : ℕ)
    (hP : P.realize (Sum.elim v xs) = powSeq (t.realize (Sum.elim v xs)))
    (hT : T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega)
    (hd : d.realize (Sum.elim v xs) = zfNat.{u} (m + 1)) :
    (isDefCodeSeqF DS a t P T w d).Realize v xs ↔
      DS.realize (Sum.elim v xs) =
        mkFnPrefix (m + 1) (defCodeLevel (a.realize (Sum.elim v xs))
          (t.realize (Sum.elim v xs))) := by
  simp only [isDefCodeSeqF, realize_inf, realize_isFnF_zfSet, realize_bdAll, realize_imp,
    realize_isEmptyF_zfSet, realize_bdAllApp_zfSet, realize_isSuccF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT, hd]
  have hbase : ∀ k D,
      (isDefCodeBaseF (lastVar (n + 1)) (liftT2 a) (liftT2 t) (liftT2 P) (liftT2 T)
        (liftT2 w)).Realize v (Fin.snoc (Fin.snoc xs k) D) ↔
        D = defCodeBase (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
    intro k D
    rw [realize_isDefCodeBaseF_zfSet _ _ _ _ _ _ v _ (by simp only [realize_liftT, hP])
      (by simp only [realize_liftT, hT]) (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hbase]
  set av := a.realize (Sum.elim v xs)
  set tv := t.realize (Sum.elim v xs)
  set DSv := DS.realize (Sum.elim v xs)
  constructor
  · rintro ⟨⟨hfn, h0⟩, hstep⟩
    have hval : ∀ k : ℕ, k < m + 1 → pair (zfNat.{u} k) (defCodeLevel av tv k) ∈ DSv := by
      intro k
      induction k with
      | zero =>
        intro hk
        obtain ⟨D, hD⟩ := hfn.2.1 (zfNat 0) (zfNat_mem_zfNat_iff.mpr hk)
        have hEq := h0 (zfNat 0) (zfNat_mem_zfNat_iff.mpr hk) zfNat_zero D hD
        change pair (zfNat 0) (defCodeBase av tv) ∈ DSv
        rwa [← hEq]
      | succ k ih =>
        intro hk1
        have hk : k < m + 1 := Nat.lt_of_succ_lt hk1
        have hDk := ih hk
        obtain ⟨D', hD'⟩ := hfn.2.1 (zfNat (k + 1)) (zfNat_mem_zfNat_iff.mpr hk1)
        have hst := hstep (zfNat k) (zfNat_mem_zfNat_iff.mpr hk)
          (zfNat (k + 1)) (zfNat_mem_zfNat_iff.mpr hk1) (zfNat_succ k) _ hDk D' hD'
        rw [realize_isDefCodeStepF_zfSet _ _ _ _ _ v _ (by simp only [realize_liftT, hP]; rfl)
          (by simp only [realize_liftT, hw]) (by
            simp only [realize_liftT, realize_lastVar]
            exact fun c R₁ R₂ h1 h2 ↦ defCodeLevel_functional (k := k + 1) h1 h2)] at hst
        simp only [realize_liftT, realize_lastVar] at hst
        change pair (zfNat (k + 1)) (defCodeStep tv (defCodeLevel av tv k)) ∈ DSv
        rw [← hst]; exact hD'
    refine hfn.ext (isFn_mkFnPrefix _ _) fun x hx y ↦ ?_
    obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hx
    rw [pair_mem_mkFnPrefix_iff]
    exact ⟨fun hy ↦ ⟨hk, hfn.unique hx hy (hval k hk)⟩, fun ⟨_, hy⟩ ↦ hy ▸ hval k hk⟩
  · intro hEq
    rw [hEq]
    refine ⟨⟨isFn_mkFnPrefix _ _, ?_⟩, ?_⟩
    · intro k hk hk0 D hD
      obtain ⟨j, _, rfl⟩ := mem_zfNat_iff.mp hk
      obtain rfl : j = 0 := zfNat_injective (hk0.trans zfNat_zero.symm)
      exact (pair_mem_mkFnPrefix_iff.mp hD).2
    · intro k hk k' hk' hsucc D hD D' hD'
      obtain ⟨j, _, rfl⟩ := mem_zfNat_iff.mp hk
      obtain ⟨j', _, rfl⟩ := mem_zfNat_iff.mp hk'
      obtain rfl : j' = j + 1 := zfNat_injective (hsucc.trans (zfNat_succ j).symm)
      obtain rfl := (pair_mem_mkFnPrefix_iff.mp hD).2
      obtain rfl := (pair_mem_mkFnPrefix_iff.mp hD').2
      rw [realize_isDefCodeStepF_zfSet _ _ _ _ _ v _ (by simp only [realize_liftT, hP]; rfl)
        (by simp only [realize_liftT, hw]) (by
          simp only [realize_liftT, realize_lastVar]
          exact fun c R₁ R₂ h1 h2 ↦ defCodeLevel_functional (k := j + 1) h1 h2)]
      simp only [realize_liftT, realize_lastVar]; rfl

/-- Semantic characterization of `isDefCodeSeqF` on `ZFSet.omega`. -/
lemma realize_isDefCodeSeqF_omega_iff {n : ℕ} (DS a t P T w d : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hP : P.realize (Sum.elim v xs) = powSeq (t.realize (Sum.elim v xs)))
    (hT : T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)))
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega)
    (hd : d.realize (Sum.elim v xs) = ZFSet.omega) :
    (isDefCodeSeqF DS a t P T w d).Realize v xs ↔
      DS.realize (Sum.elim v xs) =
        defCodeSeq (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
  simp only [isDefCodeSeqF, realize_inf, realize_isFnF_zfSet, realize_bdAll, realize_imp,
    realize_isEmptyF_zfSet, realize_bdAllApp_zfSet, realize_isSuccF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT, hd]
  have hbase : ∀ k D,
      (isDefCodeBaseF (lastVar (n + 1)) (liftT2 a) (liftT2 t) (liftT2 P) (liftT2 T)
        (liftT2 w)).Realize v (Fin.snoc (Fin.snoc xs k) D) ↔
        D = defCodeBase (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
    intro k D
    rw [realize_isDefCodeBaseF_zfSet _ _ _ _ _ _ v _ (by simp only [realize_liftT, hP])
      (by simp only [realize_liftT, hT]) (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
  simp only [hbase]
  set av := a.realize (Sum.elim v xs)
  set tv := t.realize (Sum.elim v xs)
  set DSv := DS.realize (Sum.elim v xs)
  constructor
  · rintro ⟨⟨hfn, h0⟩, hstep⟩
    have hval : ∀ k : ℕ, pair (zfNat.{u} k) (defCodeLevel av tv k) ∈ DSv := by
      intro k
      induction k with
      | zero =>
        obtain ⟨D, hD⟩ := hfn.2.1 (zfNat 0) (zfNat_mem_omega 0)
        have hEq := h0 (zfNat 0) (zfNat_mem_omega 0) zfNat_zero D hD
        change pair (zfNat 0) (defCodeBase av tv) ∈ DSv
        rwa [← hEq]
      | succ k ih =>
        obtain ⟨D', hD'⟩ := hfn.2.1 (zfNat (k + 1)) (zfNat_mem_omega (k + 1))
        have hst := hstep (zfNat k) (zfNat_mem_omega k)
          (zfNat (k + 1)) (zfNat_mem_omega (k + 1)) (zfNat_succ k) _ ih D' hD'
        rw [realize_isDefCodeStepF_zfSet _ _ _ _ _ v _ (by simp only [realize_liftT, hP]; rfl)
          (by simp only [realize_liftT, hw]) (by
            simp only [realize_liftT, realize_lastVar]
            exact fun c R₁ R₂ h1 h2 ↦ defCodeLevel_functional (k := k + 1) h1 h2)] at hst
        simp only [realize_liftT, realize_lastVar] at hst
        change pair (zfNat (k + 1)) (defCodeStep tv (defCodeLevel av tv k)) ∈ DSv
        rw [← hst]; exact hD'
    refine hfn.ext (isFn_defCodeSeq av tv) fun x hx y ↦ ?_
    obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hx
    rw [pair_mem_defCodeSeq_iff]
    exact ⟨fun hy ↦ hfn.unique hx hy (hval k), fun hy ↦ hy ▸ hval k⟩
  · intro hEq
    rw [hEq]
    refine ⟨⟨isFn_defCodeSeq av tv, ?_⟩, ?_⟩
    · intro k hk hk0 D hD
      obtain ⟨j, rfl⟩ := mem_omega_iff_exists_zfNat.mp hk
      obtain rfl : j = 0 := zfNat_injective (hk0.trans zfNat_zero.symm)
      exact pair_mem_defCodeSeq_iff.mp hD
    · intro k hk k' hk' hsucc D hD D' hD'
      obtain ⟨j, rfl⟩ := mem_omega_iff_exists_zfNat.mp hk
      obtain ⟨j', rfl⟩ := mem_omega_iff_exists_zfNat.mp hk'
      obtain rfl : j' = j + 1 := zfNat_injective (hsucc.trans (zfNat_succ j).symm)
      obtain rfl := pair_mem_defCodeSeq_iff.mp hD
      obtain rfl := pair_mem_defCodeSeq_iff.mp hD'
      rw [realize_isDefCodeStepF_zfSet _ _ _ _ _ v _ (by simp only [realize_liftT, hP]; rfl)
        (by simp only [realize_liftT, hw]) (by
          simp only [realize_liftT, realize_lastVar]
          exact fun c R₁ R₂ h1 h2 ↦ defCodeLevel_functional (k := j + 1) h1 h2)]
      simp only [realize_liftT, realize_lastVar]; rfl

/-! ### Inner-model membership of `defCodeSeq` and `defCodeAll` -/

/-- The base cylindric coding set `defCodeBase a t` belongs to any inner model containing `a`
and `t`. -/
lemma defCodeBase_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) : defCodeBase a t ∈ M := by
  have hP := powSeq_mem_of_isInnerModel hM ht
  have hsM : (defCodeBase a t : ZFClass.{u}) ⊆ M := by
    intro p hp
    obtain ⟨k, c, R, rfl, hsub, hcase⟩ := mem_defCodeBase_iff.mp hp
    have htm := tuplePower_mem_of_isInnerModel hM ht k
    have hkM := hM.isRudimentaryClosed.natCast_toZFSet_mem k
    have hqM : ∀ t0 u1 u2, u1 ∈ M → u2 ∈ M → quad (zfNat.{u} t0) (zfNat.{u} k) u1 u2 ∈ M :=
      fun t0 u1 u2 h1 h2 ↦
        quad_mem_of_isInnerModel hM (hM.isRudimentaryClosed.natCast_toZFSet_mem t0) hkM h1 h2
    have htermM : ∀ u, IsTerm (zfNat.{u} k) t u → u ∈ M := fun u hu ↦
      hM.isTransitiveClass.mem_of_mem (termsSet_mem_of_isInnerModel hM ht) (isTerm_mem_termsSet hu)
    rcases hcase with ⟨rfl, rfl⟩ | ⟨u1, u2, h1, h2, rfl, hR⟩ |
        ⟨u1, u2, h1, h2, rfl, hR⟩ | ⟨u1, h1, rfl, hR⟩
    · exact hM.isRudimentaryClosed.pair_mem
        (hqM 0 ∅ ∅ hM.isRudimentaryClosed.empty_mem hM.isRudimentaryClosed.empty_mem)
        hM.isRudimentaryClosed.empty_mem
    · have hRM : R ∈ M := by
        let φ : Language.set.BoundedFormula M 1 :=
          bdEx (Term.var (Sum.inl ⟨t, ht⟩))
            (termEvalF (Term.var (Sum.inl ⟨zfNat k, hkM⟩)) (Term.var (Sum.inl ⟨t, ht⟩))
                (liftT (lastVar 0)) (Term.var (Sum.inl ⟨u1, htermM u1 h1⟩)) (lastVar 1) ⊓
             termEvalF (Term.var (Sum.inl ⟨zfNat k, hkM⟩)) (Term.var (Sum.inl ⟨t, ht⟩))
                (liftT (lastVar 0)) (Term.var (Sum.inl ⟨u2, htermM u2 h2⟩)) (lastVar 1))
        have hEq : R = (tuplePower t k).sep fun s ↦ φ.Realize Subtype.val ![s] := by
          ext s; rw [mem_sep]
          simp only [φ, realize_bdEx, realize_inf, realize_termEvalF_zfSet, ZFSet.relMap_memSymb,
            Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT,
            Term.realize_var, Sum.elim_inl]
          exact ⟨fun hs ↦ ⟨hsub hs, (hR s (hsub hs)).mp hs⟩, fun ⟨hs, h⟩ ↦ (hR s hs).mpr h⟩
        rw [hEq]
        exact ZFClass.IsInnerModel.sep_of_delta0 hM htm φ
          (IsDelta0.bdEx _ ((isDelta0_termEvalF _ _ _ _ _).inf (isDelta0_termEvalF _ _ _ _ _)))
      exact hM.isRudimentaryClosed.pair_mem (hqM 1 u1 u2 (htermM u1 h1) (htermM u2 h2)) hRM
    · have hRM : R ∈ M := by
        let φ : Language.set.BoundedFormula M 1 :=
          bdEx (Term.var (Sum.inl ⟨t, ht⟩))
            (bdEx (Term.var (Sum.inl ⟨t, ht⟩))
              (termEvalF (Term.var (Sum.inl ⟨zfNat k, hkM⟩)) (Term.var (Sum.inl ⟨t, ht⟩))
                  (liftT2 (lastVar 0)) (Term.var (Sum.inl ⟨u1, htermM u1 h1⟩))
                  (liftT (lastVar 1)) ⊓
               termEvalF (Term.var (Sum.inl ⟨zfNat k, hkM⟩)) (Term.var (Sum.inl ⟨t, ht⟩))
                  (liftT2 (lastVar 0)) (Term.var (Sum.inl ⟨u2, htermM u2 h2⟩))
                  (lastVar 2) ⊓
               (liftT (lastVar 1)).bdMem (lastVar 2)))
        have hEq : R = (tuplePower t k).sep fun s ↦ φ.Realize Subtype.val ![s] := by
          ext s; rw [mem_sep]
          have hlv : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![s]) = s := rfl
          simp only [φ, realize_bdEx, realize_inf, realize_termEvalF_zfSet, Term.realize_bdMem,
            ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
            realize_liftT, Term.realize_var, Sum.elim_inl, hlv, and_assoc]
          exact ⟨fun hs ↦ ⟨hsub hs, (hR s (hsub hs)).mp hs⟩, fun ⟨hs, h⟩ ↦ (hR s hs).mpr h⟩
        rw [hEq]
        exact ZFClass.IsInnerModel.sep_of_delta0 hM htm φ
          (IsDelta0.bdEx _ (IsDelta0.bdEx _
            (((isDelta0_termEvalF _ _ _ _ _).inf (isDelta0_termEvalF _ _ _ _ _)).inf
              (IsDelta0.mem _ _))))
      exact hM.isRudimentaryClosed.pair_mem (hqM 2 u1 u2 (htermM u1 h1) (htermM u2 h2)) hRM
    · have hRM : R ∈ M := by
        let φ : Language.set.BoundedFormula M 1 :=
          bdEx (Term.var (Sum.inl ⟨t, ht⟩))
            (termEvalF (Term.var (Sum.inl ⟨zfNat k, hkM⟩)) (Term.var (Sum.inl ⟨t, ht⟩))
                (liftT (lastVar 0)) (Term.var (Sum.inl ⟨u1, htermM u1 h1⟩)) (lastVar 1) ⊓
             (lastVar 1).bdMem (Term.var (Sum.inl ⟨a, ha⟩)))
        have hEq : R = (tuplePower t k).sep fun s ↦ φ.Realize Subtype.val ![s] := by
          ext s; rw [mem_sep]
          simp only [φ, realize_bdEx, realize_inf, realize_termEvalF_zfSet, Term.realize_bdMem,
            ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
            realize_liftT, Term.realize_var, Sum.elim_inl]
          exact ⟨fun hs ↦ ⟨hsub hs, (hR s (hsub hs)).mp hs⟩, fun ⟨hs, h⟩ ↦ (hR s hs).mpr h⟩
        rw [hEq]
        exact ZFClass.IsInnerModel.sep_of_delta0 hM htm φ
          (IsDelta0.bdEx _ ((isDelta0_termEvalF _ _ _ _ _).inf (IsDelta0.mem _ _)))
      exact hM.isRudimentaryClosed.pair_mem
        (hqM 3 u1 ∅ (htermM u1 h1) hM.isRudimentaryClosed.empty_mem) hRM
  let φ : Language.set.BoundedFormula M 1 :=
    isDefCodeBaseMemF (Term.var (Sum.inl ⟨a, ha⟩)) (Term.var (Sum.inl ⟨t, ht⟩))
      (Term.var (Sum.inl ⟨powSeq t, hP⟩))
      (Term.var (Sum.inl ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)) (lastVar 0)
  refine ZFClass.IsInnerModel.mem_of_delta0 hM hsM φ (isDelta0_isDefCodeBaseMemF _ _ _ _ _)
    fun p ↦ ?_
  rw [realize_isDefCodeBaseMemF_zfSet _ _ _ _ _ Subtype.val ![p] rfl rfl]
  exact mem_defCodeBase_iff.symm

/-- The cylindric step `defCodeStep t D` belongs to any inner model containing `t` and `D`. -/
lemma defCodeStep_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {t D : ZFSet.{u}} (ht : t ∈ M) (hD : D ∈ M) : defCodeStep t D ∈ M := by
  have hP := powSeq_mem_of_isInnerModel hM ht
  have pair_mem_inv : ∀ {x y : ZFSet.{u}}, pair x y ∈ M → x ∈ M ∧ y ∈ M := fun {x y} hxy ↦ by
    obtain ⟨u1, hu1, hx⟩ := exists_mem_pair_mem_left x y
    obtain ⟨u2, hu2, hy⟩ := exists_mem_pair_mem_right x y
    exact ⟨hM.isTransitiveClass.mem_of_mem (hM.isTransitiveClass.mem_of_mem hxy hu1) hx,
      hM.isTransitiveClass.mem_of_mem (hM.isTransitiveClass.mem_of_mem hxy hu2) hy⟩
  have hsM : (defCodeStep t D : ZFClass.{u}) ⊆ M := by
    intro p hp
    rcases mem_defCodeStep_iff.mp hp with hpD |
        ⟨k, t1, a1, b1, R1, t2, a2, b2, R2, hp1, hp2, rfl⟩ |
        ⟨k, t1, a1, b1, R1, hp1, rfl⟩
    · exact hM.isTransitiveClass.mem_of_mem hD hpD
    · obtain ⟨hc1, hR1⟩ := pair_mem_inv (hM.isTransitiveClass.mem_of_mem hD hp1)
      obtain ⟨hc2, hR2⟩ := pair_mem_inv (hM.isTransitiveClass.mem_of_mem hD hp2)
      have htm := tuplePower_mem_of_isInnerModel hM ht k
      have hc := quad_mem_of_isInnerModel hM (hM.isRudimentaryClosed.natCast_toZFSet_mem 4)
        (hM.isRudimentaryClosed.natCast_toZFSet_mem k) hc1 hc2
      exact hM.isRudimentaryClosed.pair_mem hc
        (hM.isRudimentaryClosed.union_mem (hM.isRudimentaryClosed.sdiff_mem htm hR1) hR2)
    · obtain ⟨hc1, hR1⟩ := pair_mem_inv (hM.isTransitiveClass.mem_of_mem hD hp1)
      have htm := tuplePower_mem_of_isInnerModel hM ht k
      have hkM := hM.isRudimentaryClosed.natCast_toZFSet_mem k
      have hc := quad_mem_of_isInnerModel hM (hM.isRudimentaryClosed.natCast_toZFSet_mem 5)
        hkM hc1 hM.isRudimentaryClosed.empty_mem
      let ψ : Language.set.BoundedFormula M 1 :=
        bdAll (Term.var (Sum.inl ⟨t, ht⟩))
          (isInsertPairMemF (Term.var (Sum.inl ⟨zfNat k, hkM⟩)) (lastVar 1)
            (liftT (lastVar 0)) (Term.var (Sum.inl ⟨R1, hR1⟩)))
      have hR : ((tuplePower t k).sep fun s ↦
            ∀ y ∈ t, insert (pair (zfNat.{u} k) y) s ∈ R1) ∈ M := by
        have hEq : ((tuplePower t k).sep fun s ↦
              ∀ y ∈ t, insert (pair (zfNat.{u} k) y) s ∈ R1) =
            (tuplePower t k).sep fun s ↦ ψ.Realize Subtype.val ![s] := by
          ext s; rw [mem_sep, mem_sep]
          have hlv : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![s]) = s := rfl
          simp only [ψ, realize_bdAll, realize_isInsertPairMemF_zfSet, ZFSet.relMap_memSymb,
            Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT,
            Term.realize_var, Sum.elim_inl, hlv]
        rw [hEq]
        exact ZFClass.IsInnerModel.sep_of_delta0 hM htm ψ
          (IsDelta0.bdAll _ (isDelta0_isInsertPairMemF _ _ _ _))
      exact hM.isRudimentaryClosed.pair_mem hc hR
  let φ : Language.set.BoundedFormula M 1 :=
    isDefCodeStepMemF (Term.var (Sum.inl ⟨D, hD⟩)) (Term.var (Sum.inl ⟨t, ht⟩))
      (Term.var (Sum.inl ⟨powSeq t, hP⟩))
      (Term.var (Sum.inl ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)) (lastVar 0)
  refine ZFClass.IsInnerModel.mem_of_delta0 hM hsM φ (isDelta0_isDefCodeStepMemF _ _ _ _ _)
    fun p ↦ ?_
  rw [realize_isDefCodeStepMemF_zfSet _ _ _ _ _ Subtype.val ![p] rfl rfl]
  exact mem_defCodeStep_iff.symm

/-- Every cylindric level `defCodeLevel a t k` belongs to any inner model containing `a` and `t`.
-/
lemma defCodeLevel_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) : ∀ k : ℕ, defCodeLevel a t k ∈ M
  | 0 => defCodeBase_mem_of_isInnerModel hM ha ht
  | k + 1 => defCodeStep_mem_of_isInnerModel hM ht (defCodeLevel_mem_of_isInnerModel hM ha ht k)

/-- The `ω`-sequence `defCodeSeq a t` belongs to any inner model containing `a` and `t`. -/
lemma defCodeSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) : defCodeSeq a t ∈ M := by
  have hP := powSeq_mem_of_isInnerModel hM ht
  have hT := termsSet_mem_of_isInnerModel hM ht
  let seqF : Language.set.BoundedFormula M 2 :=
    isDefCodeSeqF (liftT (lastVar 0)) (Term.var (Sum.inl ⟨a, ha⟩)) (Term.var (Sum.inl ⟨t, ht⟩))
      (Term.var (Sum.inl ⟨powSeq t, hP⟩)) (Term.var (Sum.inl ⟨termsSet t, hT⟩))
      (Term.var (Sum.inl ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)) (lastVar 1)
  refine ZFClass.IsInnerModel.mkFnNat_mem_of_prefix_delta0 hM
    (defCodeLevel_mem_of_isInnerModel hM ha ht) seqF (isDelta0_isDefCodeSeqF _ _ _ _ _ _ _) ?_ ?_
  · intro m
    exact (realize_isDefCodeSeqF_prefix_iff _ _ _ _ _ _ _ Subtype.val _ m rfl rfl rfl rfl).mpr rfl
  · intro m F hF
    exact (realize_isDefCodeSeqF_prefix_iff _ _ _ _ _ _ _ Subtype.val _ m rfl rfl rfl rfl).mp hF

/-- The full cylindric coding union `defCodeAll a t` belongs to any inner model containing `a`
and `t`. -/
lemma defCodeAll_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) : defCodeAll a t ∈ M :=
  ZFClass.IsInnerModel.iUnion_mem_of_mkFnNat hM (defCodeSeq_mem_of_isInnerModel hM ha ht)

/-! ### $\Delta_0$ formula and inner-model membership for `relDefinablePowerset` -/

/-- `x ⊆ t` is defined by some 1-ary code in `D`. -/
def isRelDefPowMemF {n : ℕ} (t D x : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isSubsetF x t ⊓
  bdEx D
    (bdExPair (lastVar n)
      (bdExQuad (liftT (lastVar (n + 1)))
        (isNatConstF 1 (liftT2 (lastVar (n + 4)))) ⊓
       bdAll (liftT3 t)
         (((lastVar (n + 3)).bdMem (liftT4 x)).iff
           (isSingletonPairEmptyMemF (lastVar (n + 3)) (liftT (lastVar (n + 2)))))))

lemma isDelta0_isRelDefPowMemF {n : ℕ} (t D x : Language.set.Term (α ⊕ Fin n)) :
    (isRelDefPowMemF t D x).IsDelta0 :=
  (isDelta0_isSubsetF _ _).inf
    (IsDelta0.bdEx _ (isDelta0_bdExPair _
      ((isDelta0_bdExQuad _ (isDelta0_isNatConstF 1 _)).inf
        (IsDelta0.bdAll _ ((IsDelta0.mem _ _).iff (isDelta0_isSingletonPairEmptyMemF _ _))))))

@[simp] lemma realize_isRelDefPowMemF_zfSet {n : ℕ} (t D x : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isRelDefPowMemF t D x).Realize v xs ↔
      x.realize (Sum.elim v xs) ⊆ t.realize (Sum.elim v xs) ∧
      ∃ tag a1 a2 R : ZFSet.{u},
        pair (quad tag (zfNat.{u} 1) a1 a2) R ∈ D.realize (Sum.elim v xs) ∧
        ∀ z ∈ t.realize (Sum.elim v xs), z ∈ x.realize (Sum.elim v xs) ↔ {pair ∅ z} ∈ R := by
  simp only [isRelDefPowMemF, realize_inf, realize_isSubsetF_zfSet, realize_bdEx,
    realize_bdExPair_zfSet, realize_bdExQuad_zfSet, realize_isNatConstF_zfSet, realize_bdAll,
    realize_iff, realize_isSingletonPairEmptyMemF_zfSet, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
    realize_liftT]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨p, hp, c, R, rfl, ⟨tag, m, a1, a2, rfl, rfl⟩, hdef⟩
    exact ⟨tag, a1, a2, R, hp, hdef⟩
  · rintro ⟨tag, a1, a2, R, hR, hdef⟩
    exact ⟨pair _ R, hR, _, R, rfl, ⟨tag, zfNat 1, a1, a2, rfl, rfl⟩, hdef⟩

/-- $\Delta_0$ formula characterizing `t' = relDefinablePowerset (a : ZFClass) t` (given
`D = defCodeAll a t`). -/
def isRelDefPowF {n : ℕ} (t' t D : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll t' (isRelDefPowMemF (liftT t) (liftT D) (lastVar n)) ⊓
  bdAll D
    (bdAllPair (lastVar n)
      ((bdExQuad (liftT (lastVar (n + 1))) (isNatConstF 1 (liftT2 (lastVar (n + 4))))).imp
        (bdEx (liftT3 t')
          (bdAll (liftT4 t)
            (((lastVar (n + 4)).bdMem (liftT (lastVar (n + 3)))).iff
              (isSingletonPairEmptyMemF (lastVar (n + 4)) (liftT2 (lastVar (n + 2)))))))))

lemma isDelta0_isRelDefPowF {n : ℕ} (t' t D : Language.set.Term (α ⊕ Fin n)) :
    (isRelDefPowF t' t D).IsDelta0 :=
  (IsDelta0.bdAll _ (isDelta0_isRelDefPowMemF _ _ _)).inf
    (IsDelta0.bdAll _ (isDelta0_bdAllPair _
      ((isDelta0_bdExQuad _ (isDelta0_isNatConstF 1 _)).imp
        (IsDelta0.bdEx _ (IsDelta0.bdAll _
          ((IsDelta0.mem _ _).iff (isDelta0_isSingletonPairEmptyMemF _ _)))))))

lemma realize_isRelDefPowF_zfSet {n : ℕ} (t' t D : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u})
    (hD : D.realize (Sum.elim v xs) = defCodeAll a (t.realize (Sum.elim v xs))) :
    (isRelDefPowF t' t D).Realize v xs ↔
      t'.realize (Sum.elim v xs) =
        relDefinablePowerset (a : ZFClass.{u}) (t.realize (Sum.elim v xs)) := by
  simp only [isRelDefPowF, realize_inf, realize_bdAll, realize_isRelDefPowMemF_zfSet,
    realize_bdAllPair_zfSet, realize_imp, realize_bdExQuad_zfSet, realize_isNatConstF_zfSet,
    realize_bdEx, realize_iff, realize_isSingletonPairEmptyMemF_zfSet, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
    realize_liftT, hD]
  set tv := t.realize (Sum.elim v xs)
  set t'v := t'.realize (Sum.elim v xs)
  constructor
  · rintro ⟨h1, h2⟩
    ext x
    rw [mem_relDefinablePowerset_iff_exists_defCodeAll]
    constructor
    · exact h1 x
    · rintro ⟨hxsub, tag, a1, a2, R, hR, hdef⟩
      obtain ⟨x', hx', hx'def⟩ := h2 (pair _ R) hR _ R rfl ⟨tag, zfNat 1, a1, a2, rfl, rfl⟩
      have hx'sub : x' ⊆ tv := (h1 x' hx').1
      have hEq : x' = x := by
        ext z
        constructor
        · intro hz; exact (hdef z (hx'sub hz)).mpr ((hx'def z (hx'sub hz)).mp hz)
        · intro hz; exact (hx'def z (hxsub hz)).mpr ((hdef z (hxsub hz)).mp hz)
      exact hEq ▸ hx'
  · intro ht'
    rw [ht']
    refine ⟨fun x hx ↦ mem_relDefinablePowerset_iff_exists_defCodeAll.mp hx, ?_⟩
    rintro p hp c R rfl ⟨tag, m, a1, a2, rfl, rfl⟩
    let x := tv.sep fun z ↦ {pair ∅ z} ∈ R
    have hxmem : x ∈ relDefinablePowerset (a : ZFClass.{u}) tv :=
      mem_relDefinablePowerset_iff_exists_defCodeAll.mpr
        ⟨sep_subset, tag, a1, a2, R, hp, fun z hz ↦ by simp [x, hz]⟩
    exact ⟨x, hxmem, fun z hz ↦ by simp [x, hz]⟩

/-- The relativized definable powerset `relDefinablePowerset (a : ZFClass) t` belongs to any
inner model containing `a` and `t`. -/
lemma relDefinablePowerset_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a t : ZFSet.{u}} (ha : a ∈ M) (ht : t ∈ M) :
    relDefinablePowerset (a : ZFClass.{u}) t ∈ M := by
  have hD := defCodeAll_mem_of_isInnerModel hM ha ht
  have hsM : (relDefinablePowerset (a : ZFClass.{u}) t : ZFClass.{u}) ⊆ M := by
    intro x hx
    obtain ⟨hxsub, tag, a1, a2, R, hR, hdef⟩ :=
      mem_relDefinablePowerset_iff_exists_defCodeAll.mp hx
    have hpM := hM.isTransitiveClass.mem_of_mem hD hR
    obtain ⟨u, hu, hRu⟩ := exists_mem_pair_mem_right (quad tag (zfNat 1) a1 a2) R
    have hRM : R ∈ M :=
      hM.isTransitiveClass.mem_of_mem (hM.isTransitiveClass.mem_of_mem hpM hu) hRu
    let ψ : Language.set.BoundedFormula M 1 :=
      isSingletonPairEmptyMemF (lastVar 0) (Term.var (Sum.inl ⟨R, hRM⟩))
    have hEq : x = t.sep fun z ↦ ψ.Realize Subtype.val ![z] := by
      ext z; rw [mem_sep]
      simp only [ψ, realize_isSingletonPairEmptyMemF_zfSet, Term.realize_var, Sum.elim_inl]
      exact ⟨fun hz ↦ ⟨hxsub hz, (hdef z (hxsub hz)).mp hz⟩, fun ⟨hz, h⟩ ↦ (hdef z hz).mpr h⟩
    rw [hEq]
    exact ZFClass.IsInnerModel.sep_of_delta0 hM ht ψ (isDelta0_isSingletonPairEmptyMemF _ _)
  let φ : Language.set.BoundedFormula M 1 :=
    isRelDefPowMemF (Term.var (Sum.inl ⟨t, ht⟩)) (Term.var (Sum.inl ⟨defCodeAll a t, hD⟩))
      (lastVar 0)
  refine ZFClass.IsInnerModel.mem_of_delta0 hM hsM φ (isDelta0_isRelDefPowMemF _ _ _) fun x ↦ ?_
  rw [realize_isRelDefPowMemF_zfSet]
  exact mem_relDefinablePowerset_iff_exists_defCodeAll.symm

end DefCodeDelta0

end ZFSet

end
