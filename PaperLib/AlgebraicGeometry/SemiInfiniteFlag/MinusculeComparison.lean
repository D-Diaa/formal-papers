module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.MinusculeWalk

import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic

/-!
# Comparison of KNOS and Alcove-Path Decorated Walk Sums

Establishes the term-by-term identification between the Kouno–Naito–Orr–Sagaki combinatorial
minuscule sum `knosWalkSum` and the alcove-path walk sum `walkSum` along `minusculeAlcovePath`

1. **Walk bijection**: canonical equivalence `knosDecoratedWalkEquiv` identifying
   `KNOSDecoratedWalk P b ωx ωy w` with `DecoratedWalk P b (minusculeAlcovePath P b ωx ωy) w`,
   preserving signs, quantum weights, and $q$-degrees.
2. **Sum equality**: `knosWalkSum_eq_walkSum` proves term-by-term equality in `SemiInfKGroup P`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.knosDecoratedWalkEquiv`
* `RootPairing.SemiInfiniteFlag.knosWalkSum_eq_walkSum`
-/

public section

namespace RootPairing.SemiInfiniteFlag


/-! ### 4. KNOS formula, walk identification, and minuscule inverse $K$-Chevalley theorem -/

section KNOSComparison

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

section KNOSDefs

variable (ωx ωy : List b.support) (ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup)

private noncomputable def knosToPathIdx :
    Fin (knosRootSeq P b ωx ωy).length ≃ Fin (minusculeAlcovePath P b ωx ωy).length :=
  finCongr (by simp)

private noncomputable def knosToPathVert :
    Fin ((knosRootSeq P b ωx ωy).length + 1) ≃ Fin ((minusculeAlcovePath P b ωx ωy).length + 1) :=
  finCongr (by simp)

private lemma knosToPathVert_symm_castSucc (t : Fin (knosRootSeq P b ωx ωy).length) :
    (knosToPathVert P b ωx ωy).symm (knosToPathIdx P b ωx ωy t).castSucc = t.castSucc := Fin.ext rfl

private lemma knosToPathVert_symm_succ (t : Fin (knosRootSeq P b ωx ωy).length) :
    (knosToPathVert P b ωx ωy).symm (knosToPathIdx P b ωx ωy t).succ = t.succ := Fin.ext rfl

private lemma getElem_path_eq_knos_or_neg (t : Fin (knosRootSeq P b ωx ωy).length) :
    (t.1 < ωx.length → (minusculeAlcovePath P b ωx ωy)[knosToPathIdx P b ωx ωy t] =
      negRoot P ((knosRootSeq P b ωx ωy)[t])) ∧
    (ωx.length ≤ t.1 → (minusculeAlcovePath P b ωx ωy)[knosToPathIdx P b ωx ωy t] =
      (knosRootSeq P b ωx ωy)[t]) :=
  ⟨fun h ↦ by simpa [knosToPathIdx] using getElem_minusculeAlcovePath_left P b ωx ωy h,
   fun h ↦ by simpa [knosToPathIdx] using
     getElem_minusculeAlcovePath_right P b ωx ωy h (by simpa using t.2)⟩

private lemma isQuantumWalk_knos_iff_path (w : P.weylGroup) :
    IsQuantumWalk P b (knosRootSeq P b ωx ωy) w ws ↔
      IsQuantumWalk P b (minusculeAlcovePath P b ωx ωy) w
        (ws ∘ (knosToPathVert P b ωx ωy).symm) := by
  set ws' := ws ∘ (knosToPathVert P b ωx ωy).symm; set f := knosToPathIdx P b ωx ωy
  rw [isQuantumWalk_def, isQuantumWalk_def]
  have hstep : ∀ t : Fin (knosRootSeq P b ωx ωy).length,
      (ws t.succ = ws t.castSucc ∨
        ws t.succ = RootPairing.weylGroup.ofIdx P (knosRootSeq P b ωx ωy)[t] * ws t.castSucc ∧
          TauCeti.QBGEdge P b (ws t.castSucc) (TauCeti.posRootAbs P b
            (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t]))) ↔
      (ws' (f t).succ = ws' (f t).castSucc ∨
        ws' (f t).succ = RootPairing.weylGroup.ofIdx P (minusculeAlcovePath P b ωx ωy)[f t] *
            ws' (f t).castSucc ∧
          TauCeti.QBGEdge P b (ws' (f t).castSucc) (TauCeti.posRootAbs P b
            (P.weylGroupToPerm (ws' (f t).castSucc)⁻¹
              (minusculeAlcovePath P b ωx ωy)[f t]))) := fun t ↦ by
    simp only [ws', f, Function.comp_apply, knosToPathVert_symm_castSucc, knosToPathVert_symm_succ]
    by_cases h1 : t.1 < ωx.length
    · rw [(getElem_path_eq_knos_or_neg P b ωx ωy t).1 h1, ofIdx_negRoot,
        weylGroupToPerm_negRoot, posRootAbs_negRoot]
    · rw [(getElem_path_eq_knos_or_neg P b ωx ωy t).2 (by omega)]
  exact and_congr (by simp [ws', knosToPathVert])
    ⟨fun h t ↦ by simpa using (hstep (f.symm t)).mp (h _), fun h t ↦ (hstep t).mpr (h _)⟩

private lemma mem_knosStaySet_iff_mem_staySimpleSet (t : Fin (knosRootSeq P b ωx ωy).length) :
    t ∈ knosStaySet P b ωx ωy ws ↔ knosToPathIdx P b ωx ωy t ∈
      staySimpleSet P b (minusculeAlcovePath P b ωx ωy) (ws ∘ (knosToPathVert P b ωx ωy).symm) := by
  rw [mem_knosStaySet, mem_knosStayNegSet, mem_knosStayPosSet, mem_staySimpleSet]
  simp only [Function.comp_apply, knosToPathVert_symm_castSucc, knosToPathVert_symm_succ]
  by_cases h1 : t.1 < ωx.length
  · rw [(getElem_path_eq_knos_or_neg P b ωx ωy t).1 h1, weylGroupToPerm_negRoot, negRoot_negRoot]
    simp only [h1, true_and, show ¬(ωx.length ≤ t.1) by omega, false_and, or_false]
    exact and_congr_right fun h ↦ by rw [h]
  · rw [(getElem_path_eq_knos_or_neg P b ωx ωy t).2 (by omega)]
    simp only [h1, false_and, show ωx.length ≤ t.1 by omega, true_and, false_or]
    exact and_congr_right fun h ↦ by rw [h]

/-- Canonical bijection between KNOS decorated walks along `knosRootSeq` and decorated walks along
`minusculeAlcovePath`. -/
noncomputable def knosDecoratedWalkEquiv (w : P.weylGroup) :
    KNOSDecoratedWalk P b ωx ωy w ≃ DecoratedWalk P b (minusculeAlcovePath P b ωx ωy) w where
  toFun d :=
    ⟨(d.1.1 ∘ (knosToPathVert P b ωx ωy).symm, d.1.2 ∘ (knosToPathIdx P b ωx ωy).symm),
      (isDecoratedWalk_iff P b _ w _ _).mpr ⟨(isQuantumWalk_knos_iff_path P b ωx ωy d.1.1 w).mp
        d.2.1, fun _ ht ↦ d.2.2 _ fun hm ↦ ht (by
          simpa using (mem_knosStaySet_iff_mem_staySimpleSet P b ωx ωy d.1.1 _).mp hm)⟩⟩
  invFun d :=
    ⟨(d.1.1 ∘ knosToPathVert P b ωx ωy, d.1.2 ∘ knosToPathIdx P b ωx ωy),
      ⟨(isQuantumWalk_knos_iff_path P b ωx ωy _ w).mpr (by
          convert ((isDecoratedWalk_iff P b _ w _ _).mp d.2).1 using 1; ext; simp),
        fun t ht ↦ ((isDecoratedWalk_iff P b _ w _ _).mp d.2).2 (knosToPathIdx P b ωx ωy t)
          fun hm ↦ ht ((mem_knosStaySet_iff_mem_staySimpleSet P b ωx ωy _ t).mpr (by
            convert hm using 1; ext; simp))⟩⟩
  left_inv _ := Subtype.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
  right_inv _ := Subtype.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))

private lemma knosSign_eq_walkSign (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    (bb : Fin (knosRootSeq P b ωx ωy).length → Bool) :
    knosSign P b ωx ωy ws bb = walkSign P b (minusculeAlcovePath P b ωx ωy)
      (ws ∘ (knosToPathVert P b ωx ωy).symm) (bb ∘ (knosToPathIdx P b ωx ωy).symm) := by
  have hbij : ∀ (p : Fin (knosRootSeq P b ωx ωy).length → Prop)
      (q : Fin (minusculeAlcovePath P b ωx ωy).length → Prop),
      (∀ t, p t ↔ q (knosToPathIdx P b ωx ωy t)) →
      (∏ _t ∈ @Finset.filter _ p (Classical.decPred _) Finset.univ, (-1 : ℤ)) =
        ∏ _t ∈ @Finset.filter _ q (Classical.decPred _) Finset.univ, (-1 : ℤ) := fun p q hpq ↦
    Finset.prod_bij (fun t _ ↦ knosToPathIdx P b ωx ωy t)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact (hpq t).mp ht)
      (fun _ _ _ _ h ↦ (knosToPathIdx P b ωx ωy).injective h)
      (fun t ht ↦ ⟨(knosToPathIdx P b ωx ωy).symm t, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact (hpq _).mpr (by simpa using ht), by simp⟩) (fun _ _ ↦ rfl)
  rw [knosSign_def, walkSign_def, hbij _ _ fun t ↦ ?_, hbij _ _ fun t ↦ ?_]
  · congr 1; exact Finset.prod_bij (fun t _ ↦ knosToPathIdx P b ωx ωy t)
      (fun t ht ↦ (mem_knosStaySet_iff_mem_staySimpleSet P b ωx ωy ws t).mp ht)
      (fun _ _ _ _ h ↦ (knosToPathIdx P b ωx ωy).injective h)
      (fun t ht ↦ ⟨(knosToPathIdx P b ωx ωy).symm t,
        (mem_knosStaySet_iff_mem_staySimpleSet P b ωx ωy ws _).mpr (by simpa using ht), by simp⟩)
      (fun _ _ ↦ by simp)
  · simp only [Function.comp_apply, knosToPathVert_symm_castSucc, knosToPathVert_symm_succ,
      Fin.getElem_fin, isPos_getElem_minusculeAlcovePath_iff P b hωx_red hωy_red]; rfl
  · simp only [Function.comp_apply, knosToPathVert_symm_castSucc, knosToPathVert_symm_succ,
      Fin.getElem_fin, isPos_getElem_minusculeAlcovePath_iff P b hωx_red hωy_red, not_le]; rfl

end KNOSDefs

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma posRootAbs_of_not_isPos (j : ι) (hj : ¬ b.IsPos j) :
    TauCeti.posRootAbs P b j = negRoot P j := by
  rw [← posRootAbs_negRoot P b j,
    TauCeti.posRootAbs_of_isPos P b ((isPos_negRoot_iff P b j).mpr hj)]

private lemma not_isPos_of_mem_downStepSet {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    {t : Fin Γ.length} (ht : t ∈ downStepSet P b Γ ws) {η : ι} (hη_pos : b.IsPos η)
    (habs : Γ[t] = η ∨ Γ[t] = negRoot P η) :
    ¬ b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ η) := by
  have hnot := TauCeti.IsQuantumEdge.not_isPos_weylGroupToPerm P b
    ((mem_downStepSet_iff_isQuantumEdge P b hws).mp ht).2
  rw [show TauCeti.posRootAbs P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) =
      TauCeti.posRootAbs P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ η) by
    rcases habs with h | h
    · rw [h]
    · rw [h, weylGroupToPerm_negRoot, posRootAbs_negRoot]] at hnot
  intro hpos
  rw [TauCeti.posRootAbs_of_isPos P b hpos, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, Equiv.Perm.one_apply] at hnot; exact hnot hη_pos

section KNOSStats

variable (ωx ωy : List b.support) (ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup)
  (bb : Fin (knosRootSeq P b ωx ωy).length → Bool)

private lemma neg_longestElement_smul_knosWtStep
    (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    {w : P.weylGroup} (hws : IsQuantumWalk P b (knosRootSeq P b ωx ωy) w ws)
    (t : Fin (knosRootSeq P b ωx ωy).length) :
    -(TauCeti.longestElement P b • knosWtStep P b ωx ωy ws bb t) =
      qwtStep P b (minusculeAlcovePath P b ωx ωy)
        (ws ∘ (knosToPathVert P b ωx ωy).symm) (bb ∘ (knosToPathIdx P b ωx ωy).symm)
        (knosToPathIdx P b ωx ωy t) := by
  set ws' := ws ∘ (knosToPathVert P b ωx ωy).symm; set t' := knosToPathIdx P b ωx ωy t
  have hdown_iff : t ∈ downStepSet P b (knosRootSeq P b ωx ωy) ws ↔
      t' ∈ downStepSet P b (minusculeAlcovePath P b ωx ωy) ws' := by
    rw [mem_downStepSet, mem_downStepSet]
    simp [ws', t', knosToPathVert_symm_castSucc, knosToPathVert_symm_succ]
  have hstay_iff := mem_knosStaySet_iff_mem_staySimpleSet P b ωx ωy ws t
  rw [knosWtStep_def, qwtStep_def]; by_cases hneg : t ∈ knosStayNegSet P b ωx ωy ws
  · have hstay := hstay_iff.mp ((mem_knosStaySet P b).mpr (Or.inl hneg))
    have hnd := Finset.disjoint_right.mp (disjoint_downStepSet_staySimpleSet P b _ ws') hstay
    simp only [hneg, ↓reduceIte, hnd, hstay, true_and, ws', t', Function.comp_apply,
      Equiv.symm_apply_apply, knosToPathVert_symm_succ,
      (getElem_path_eq_knos_or_neg P b ωx ωy t).1 ((mem_knosStayNegSet P b).mp hneg).1,
      weylGroupToPerm_negRoot, negRoot_negRoot, ((mem_knosStayNegSet P b).mp hneg).2.1]
    cases bb t <;> simp [TauCeti.smul_smul_longestElement]
  · by_cases hpos : t ∈ knosStayPosSet P b ωx ωy ws
    · have hstay := hstay_iff.mp ((mem_knosStaySet P b).mpr (Or.inr hpos))
      have hnd := Finset.disjoint_right.mp (disjoint_downStepSet_staySimpleSet P b _ ws') hstay
      simp only [hneg, hpos, ↓reduceIte, hnd, hstay, true_and, ws', t', Function.comp_apply,
        Equiv.symm_apply_apply, knosToPathVert_symm_succ,
        (getElem_path_eq_knos_or_neg P b ωx ωy t).2 ((mem_knosStayPosSet P b).mp hpos).1,
        root_negRoot, ((mem_knosStayPosSet P b).mp hpos).2.1]
      cases bb t <;> simp [TauCeti.smul_smul_longestElement]
    · have hnstay : t' ∉ staySimpleSet P b _ ws' := fun hs ↦ by
        rcases (mem_knosStaySet P b).mp (hstay_iff.mpr hs) with h | h <;> contradiction
      simp only [hneg, hpos, ↓reduceIte, hnstay, false_and]
      by_cases hd : t ∈ downStepSet P b (knosRootSeq P b ωx ωy) ws
      · simp only [hd, hdown_iff.mp hd, ↓reduceIte, TauCeti.smul_smul_longestElement, ws', t',
          Function.comp_apply, knosToPathVert_symm_succ]
        have hnot_pos := not_isPos_of_mem_downStepSet P b hws hd
          (isPos_getElem_knosRootSeq P b hωx_red hωy_red t.2) (Or.inl rfl)
        have hsucc := (mem_stepSet_iff_eq_ofIdx_mul P b hws).mp
          (downStepSet_subset_stepSet P b _ ws hd)
        have hperm : TauCeti.posRootAbs P b
              (P.weylGroupToPerm (ws t.succ)⁻¹ (minusculeAlcovePath P b ωx ωy)[t']) =
            TauCeti.posRootAbs P b (P.weylGroupToPerm (ws t.succ)⁻¹ (knosRootSeq P b ωx ωy)[t]) :=
          if h1 : t.1 < ωx.length then by
            rw [(getElem_path_eq_knos_or_neg P b ωx ωy t).1 h1, weylGroupToPerm_negRoot,
              posRootAbs_negRoot]
          else by rw [(getElem_path_eq_knos_or_neg P b ωx ωy t).2 (by omega)]
        rw [hperm, hsucc, weylGroupToPerm_inv_ofIdx_mul, posRootAbs_negRoot, Fin.getElem_fin,
          posRootAbs_of_not_isPos P b _ hnot_pos, root_negRoot]
      · simp [hd, mt hdown_iff.mpr hd]

private lemma neg_longestElement_smul_knosWtPrefix
    (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    {w : P.weylGroup} (hws : IsQuantumWalk P b (knosRootSeq P b ωx ωy) w ws) (k : ℕ) :
    -(TauCeti.longestElement P b • knosWtPrefix P b ωx ωy ws bb k) =
      qwtPrefix P b (minusculeAlcovePath P b ωx ωy)
        (ws ∘ (knosToPathVert P b ωx ωy).symm) (bb ∘ (knosToPathIdx P b ωx ωy).symm) k := by
  rw [knosWtPrefix_def, qwtPrefix_def, Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_bij (fun t _ ↦ knosToPathIdx P b ωx ωy t)
    (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                   simpa [knosToPathIdx])
    (fun _ _ _ _ h ↦ (knosToPathIdx P b ωx ωy).injective h)
    (fun t ht ↦ ⟨(knosToPathIdx P b ωx ωy).symm t, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; simpa [knosToPathIdx],
      by simp⟩)
    (fun t _ ↦ neg_longestElement_smul_knosWtStep P b ωx ωy ws bb hωx_red hωy_red hws t)

end KNOSStats

variable [P.IsRootSystem]

private lemma rootToCorootEquiv_qwtPrefix (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) (k : ℕ) :
    rootToCorootEquiv P b (qwtPrefix P b Γ ws bb k) = qwtCorootPrefix P b Γ ws bb k := by
  rw [qwtPrefix_def, qwtCorootPrefix_def, map_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [qwtStep_def, qwtCorootStep_def]; by_cases hd : u ∈ downStepSet P b Γ ws
  · simp only [hd, ↓reduceIte]; exact rootToCorootEquiv_root P b hcomm _
  · by_cases hs : u ∈ staySimpleSet P b Γ ws
    · cases bb u <;> simp [hd, hs, rootToCorootEquiv_root P b hcomm]
    · simp [hd, hs]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] in
private lemma intPairing_sum_left {α : Type*} (s : Finset α) (f : α → M)
    (hf : ∀ t ∈ s, f t ∈ P.weightLattice) {y : N} (hy : y ∈ P.corootSpan ℤ) :
    intPairing P (∑ t ∈ s, f t) y = ∑ t ∈ s, intPairing P (f t) y := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, intPairing_add_left P
      (hf a (Finset.mem_insert_self a s))
      (Submodule.sum_mem _ fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)) hy,
      ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] in
private lemma intPairing_sum_right {α : Type*} (s : Finset α) (g : α → N)
    (hg : ∀ u ∈ s, g u ∈ P.corootSpan ℤ) {x : M} (hx : x ∈ P.weightLattice) :
    intPairing P x (∑ u ∈ s, g u) = ∑ u ∈ s, intPairing P x (g u) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, intPairing_add_right P hx
      (hg a (Finset.mem_insert_self a s))
      (Submodule.sum_mem _ fun u hu ↦ hg u (Finset.mem_insert_of_mem hu)),
      ih fun u hu ↦ hg u (Finset.mem_insert_of_mem hu)]

section MinusculeProp

variable [Nonempty ι] [P.IsIrreducible] [Archimedean R]

omit [P.IsRootSystem] [P.IsIrreducible] [Archimedean R] in
private lemma walkWt_and_walkDeg'_of_stepLevels {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ : List ι} {a : ℕ} (ha : a ≤ Γ.length)
    (hpos : ∀ t : Fin Γ.length, b.IsPos Γ[t] ↔ a ≤ t.1)
    (hcor : ∀ t : Fin Γ.length, AlcovePath.corootInt P Γ[t] lam = 1)
    (hlev : ∀ t : Fin Γ.length, t.1 < a → (AlcovePath.alcoveStepLevels P b Γ)[t.1]'(by simp) = 0)
    (hcolev : ∀ t : Fin Γ.length,
      (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp) = if t.1 < a then 1 else 0)
    {w : P.weylGroup} {ws : Fin (Γ.length + 1) → P.weylGroup}
    (hws : IsQuantumWalk P b Γ w ws) (bb : Fin Γ.length → Bool) :
    walkWt P b lam Γ ws = (ws ⟨a, Nat.lt_succ_of_le ha⟩)⁻¹ • lam ∧
    walkDeg' P b lam Γ ws bb =
      intPairing P ((ws ⟨a, Nat.lt_succ_of_le ha⟩)⁻¹ • lam) (qwtCorootPrefix P b Γ ws bb a) := by
  have hrHat : ∀ r (hr : r ≤ a), rHat P b Γ ws r lam = (ws ⟨r, by omega⟩)⁻¹ • lam := fun r hr ↦ by
    rw [rHat_apply_eq P b hws (by omega) lam, Finset.sum_eq_zero fun t ht ↦ by
      rw [hlev t (lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hr), Int.cast_zero, zero_smul]]
    exact add_zero _
  have hwt0 : ∀ t : Fin Γ.length, a ≤ t.1 → wtStep P b lam Γ ws t = 0 := fun t ht ↦ by
    rw [wtStep_eq P b hws hlam t]; split_ifs
    · rw [hcolev t, ite_eq_right (by omega), neg_zero, zero_smul]
    · rfl
  have htel : ∀ u r, u ≤ r → r ≤ a →
      ∑ t ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun t ↦ u ≤ t.1 ∧ t.1 < r),
        wtStep P b lam Γ ws t = rHat P b Γ ws r lam - rHat P b Γ ws u lam := by
    intro u r hur hr; induction r with
    | zero => simp [show u = 0 by omega]
    | succ r ih =>
      by_cases hru : u ≤ r
      · have hr' : r < Γ.length := by omega
        rw [show (Finset.univ : Finset (Fin Γ.length)).filter (fun t ↦ u ≤ t.1 ∧ t.1 < r + 1) =
            insert ⟨r, hr'⟩ ((Finset.univ : Finset (Fin Γ.length)).filter
              (fun t ↦ u ≤ t.1 ∧ t.1 < r)) by ext t; simp [Fin.ext_iff]; omega,
          Finset.sum_insert (by simp), ih hru (Nat.le_of_lt hr), wtStep_def]; abel
      · rw [show (Finset.univ : Finset (Fin Γ.length)).filter
            (fun t ↦ u ≤ t.1 ∧ t.1 < r + 1) = ∅ by ext t; simp; omega,
          Finset.sum_empty, show r + 1 = u by omega, sub_self]
  have htail : ∀ u, ∑ t ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun t ↦ u ≤ t.1),
        wtStep P b lam Γ ws t =
      if hu : u < a then (ws ⟨a, Nat.lt_succ_of_le ha⟩)⁻¹ • lam - (ws ⟨u, by omega⟩)⁻¹ • lam
      else 0 := fun u ↦ by
    split_ifs with hu
    · rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin Γ.length)).filter
          (fun t ↦ u ≤ t.1 ∧ t.1 < a)) (fun _ ht ↦ by simp_all) (fun t ht hnot ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hnot
          exact hwt0 t (by omega)),
        htel u a (Nat.le_of_lt hu) le_rfl, hrHat a le_rfl, hrHat u (Nat.le_of_lt hu)]
    · exact Finset.sum_eq_zero fun t ht ↦ hwt0 t (by have := (Finset.mem_filter.mp ht).2; omega)
  refine ⟨?_, ?_⟩
  · have h0 := htail 0
    rw [Finset.filter_true_of_mem (fun _ _ ↦ Nat.zero_le _)] at h0
    rw [walkWt_eq_sum, h0]; split_ifs with ha0
    · rw [show (⟨0, _⟩ : Fin (Γ.length + 1)) = 0 from rfl]; abel
    · obtain rfl : a = 0 := by omega
      rw [show (⟨0, _⟩ : Fin (Γ.length + 1)) = 0 from rfl, add_zero]
  · have hswap : ∑ t : Fin Γ.length,
          intPairing P (wtStep P b lam Γ ws t) (qwtCorootPrefix P b Γ ws bb (t.1 + 1)) =
        ∑ u : Fin Γ.length,
          intPairing P (∑ t ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun t ↦ u.1 ≤ t.1),
              wtStep P b lam Γ ws t) (qwtCorootStep P b Γ ws bb u) := by
      have h1 : ∀ t : Fin Γ.length,
          intPairing P (wtStep P b lam Γ ws t) (qwtCorootPrefix P b Γ ws bb (t.1 + 1)) =
          ∑ u : Fin Γ.length, if u.1 ≤ t.1 then
            intPairing P (wtStep P b lam Γ ws t) (qwtCorootStep P b Γ ws bb u) else 0 := fun t ↦ by
        rw [qwtCorootPrefix_def, intPairing_sum_right P _ _
          (fun u _ ↦ qwtCorootStep_mem_corootSpan P b Γ ws bb u)
          (P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hws hlam t)), ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter, intPairing_sum_left P _ _
        (fun t _ ↦ P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hws hlam t))
        (qwtCorootStep_mem_corootSpan P b Γ ws bb u)]
    rw [walkDeg'_def, hswap, qwtCorootPrefix_def, intPairing_sum_right P _ _
      (fun u _ ↦ qwtCorootStep_mem_corootSpan P b Γ ws bb u)
      (P.weylGroup_smul_mem_weightLattice _ hlam)]
    have hterm : ∀ u : Fin Γ.length,
        intPairing P (∑ t ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun t ↦ u.1 ≤ t.1),
            wtStep P b lam Γ ws t) (qwtCorootStep P b Γ ws bb u) =
        (if u.1 < a then intPairing P ((ws ⟨a, Nat.lt_succ_of_le ha⟩)⁻¹ • lam)
            (qwtCorootStep P b Γ ws bb u) else 0) +
        (if u ∈ downStepSet P b Γ ws then
          rootSign P b Γ[u] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[u.1]'(by simp) else 0) +
        (if u ∈ staySimpleSet P b Γ ws then
          if bb u then (AlcovePath.alcoveStepCoLevels P b lam Γ)[u.1]'(by simp) else 0 else 0) :=
      fun u ↦ by
        rw [htail u.1, hcolev u]; by_cases hu : u.1 < a
        · have hneg_u : ¬ b.IsPos Γ[u] := by rw [hpos u]; omega
          have hcor1 : intPairing P lam (P.coroot Γ[u]) = 1 :=
            (intPairing_coroot_eq_corootInt P hlam Γ[u]).trans (hcor u)
          simp only [hu, ↓reduceDIte, ↓reduceIte, rootSign_of_isNeg P b hneg_u, mul_one,
            show (⟨u.1, _⟩ : Fin (Γ.length + 1)) = u.castSucc from Fin.ext rfl,
            intPairing_sub_left P (P.weylGroup_smul_mem_weightLattice _ hlam)
              (P.weylGroup_smul_mem_weightLattice _ hlam)
              (qwtCorootStep_mem_corootSpan P b Γ ws bb u)]
          rw [qwtCorootStep_def]; by_cases hd : u ∈ downStepSet P b Γ ws
          · have hns := Finset.disjoint_left.mp (disjoint_downStepSet_staySimpleSet P b Γ ws) hd
            have hsucc := (mem_stepSet_iff_eq_ofIdx_mul P b hws).mp
              (downStepSet_subset_stepSet P b Γ ws hd)
            have hnot_pos := not_isPos_of_mem_downStepSet P b hws hd
              ((isPos_negRoot_iff P b _).mpr hneg_u) (Or.inr (negRoot_negRoot P _).symm)
            simp only [hd, hns, ↓reduceIte, add_zero]
            rw [hsucc, weylGroupToPerm_inv_ofIdx_mul, ← weylGroupToPerm_negRoot,
              posRootAbs_of_not_isPos P b _ hnot_pos, weylGroupToPerm_negRoot, negRoot_negRoot,
              intPairing_weylGroup_smul, hcor1]; ring
          · by_cases hs : u ∈ staySimpleSet P b Γ ws
            · simp only [hd, hs, ↓reduceIte, true_and, add_zero]
              cases bb u
              · simp
              · simp only [↓reduceIte, ((mem_staySimpleSet P b).mp hs).1, coroot_negRoot,
                  intPairing_neg_right P (P.weylGroup_smul_mem_weightLattice _ hlam)
                    (Submodule.subset_span ⟨_, rfl⟩), intPairing_weylGroup_smul, hcor1]; ring
            · simp [hd, hs]
        · simp [hu]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_filter]; ring

/-- **KNOS-to-DecoratedWalk identification**: for any nonzero minuscule weight `λ` and reduced
words `ωx, ωy`, `knosWalkSum` agrees identically with `walkSum` along
`minusculeAlcovePath P b ωx ωy`. -/
theorem knosWalkSum_eq_walkSum (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup}
    (hx_smul : x • b.fundamentalWeightBasis k = lam)
    (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
    (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k}) {ωx ωy : List b.support}
    (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωx_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωx = x)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y) (w : P.weylGroup) :
    knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w =
      walkSum P b lam hmin.mem_weightLattice (minusculeAlcovePath P b ωx ωy) w := by
  have hlev := alcoveStepLevels_minusculeAlcovePath P b hmin hx_smul hx_min hyx
    hωx_red hωx_prod hωy_red hωy_prod
  have hcolev := alcoveStepCoLevels_minusculeAlcovePath P b hmin hx_smul hx_min hyx
    hωx_red hωx_prod hωy_red hωy_prod
  rw [knosWalkSum_def, walkSum_def]
  refine Fintype.sum_equiv (knosDecoratedWalkEquiv P b ωx ωy w) _ _ fun d ↦ ?_
  set e := knosDecoratedWalkEquiv P b ωx ωy w d
  have hqwt_pref : ∀ r, -(TauCeti.longestElement P b • knosWtPrefix P b ωx ωy d.1.1 d.1.2 r) =
      qwtPrefix P b (minusculeAlcovePath P b ωx ωy) e.1.1 e.1.2 r :=
    neg_longestElement_smul_knosWtPrefix P b ωx ωy d.1.1 d.1.2 hωx_red hωy_red d.2.1
  have hqwt : -(TauCeti.longestElement P b • knosWt P b ωx ωy d.1.1 d.1.2) =
      qwt P b (minusculeAlcovePath P b ωx ωy) e.1.1 e.1.2 := by
    rw [knosWt_def, qwt_def]; convert hqwt_pref (ωx.length + ωy.length) using 1 <;> simp
  have hqwtC : rootToCorootEquiv P b (-(TauCeti.longestElement P b •
        knosWt P b ωx ωy d.1.1 d.1.2)) =
      qwtCoroot P b (minusculeAlcovePath P b ωx ωy) e.1.1 e.1.2 := by
    rw [hqwt, qwt_def, qwtCoroot_def, rootToCorootEquiv_qwtPrefix P b hcomm]
  obtain ⟨hwt', hdeg'⟩ := walkWt_and_walkDeg'_of_stepLevels P b hmin.mem_weightLattice
    (a := ωx.length) (by simp)
    (fun t ↦ isPos_getElem_minusculeAlcovePath_iff P b hωx_red hωy_red t.2)
    (fun t ↦ corootInt_minusculeAlcovePath_eq_one P b hmin hx_smul hx_min hyx
      hωx_red hωx_prod hωy_red hωy_prod t.2)
    (fun _ ht ↦ by simp only [hlev]; rw [List.getElem_append_left (by simp [ht])]; simp)
    (fun _ ↦ by
      simp only [hcolev]; split_ifs with ht
      · rw [List.getElem_append_left (by simp [ht])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp)
    ((isDecoratedWalk_iff P b _ w _ _).mp e.2).1 e.1.2
  have hwa : e.1.1 ⟨ωx.length, by simp⟩ = d.1.1 ⟨ωx.length, by simp⟩ := congrArg d.1.1 (Fin.ext rfl)
  have hdeg : knosDeg P b ωx ωy d.1.1 d.1.2 lam =
      walkDeg P b lam (minusculeAlcovePath P b ωx ωy) e.1.1 e.1.2 := by
    rw [knosDeg_eq_half_intForm_add P b ωx ωy d.1.1 d.1.2 hcomm, walkDeg_def, hdeg', hwa]
    have hkw := knosWt_mem_rootSpan P b ωx ωy d.1.1 d.1.2
    have hsm := weylGroup_smul_mem_rootSpan P (TauCeti.longestElement P b) hkw
    have hp := knosWtPrefix_mem_rootSpan P b ωx ωy d.1.1 d.1.2 ωx.length
    have hlw := P.weylGroup_smul_mem_weightLattice (TauCeti.longestElement P b)
      (P.weylGroup_smul_mem_weightLattice (d.1.1 ⟨ωx.length, by simp⟩)⁻¹ hmin.mem_weightLattice)
    rw [← intForm_weylGroup_smul P b hcomm (TauCeti.longestElement P b)
        (P.rootSpan_le_weightLattice hkw) hkw,
      ← neg_neg (TauCeti.longestElement P b • knosWt P b ωx ωy d.1.1 d.1.2),
      intForm_neg_left P b (neg_mem (P.rootSpan_le_weightLattice hsm)) (neg_mem (neg_mem hsm)),
      intForm_neg_right P b (neg_mem (P.rootSpan_le_weightLattice hsm)) (neg_mem hsm), neg_neg,
      intForm_def, hqwtC, hqwt, intForm_neg_left P b hlw hp, ← intForm_neg_right P b hlw hp,
      ← intForm_weylGroup_smul P b hcomm (TauCeti.longestElement P b) hlw (neg_mem hp),
      TauCeti.smul_smul_longestElement, smul_neg, hqwt_pref ωx.length, intForm_def,
      rootToCorootEquiv_qwtPrefix P b hcomm]
  have hend : walkEnd P d.1.1 = walkEnd P e.1.1 := by
    rw [walkEnd_def, walkEnd_def]; exact (congrArg d.1.1 (Fin.ext (by simp [knosToPathVert]))).symm
  have hwt_slot : -(TauCeti.longestElement P b • (d.1.1 ⟨ωx.length, by simp⟩)⁻¹ • lam) +
        knosWt P b ωx ωy d.1.1 d.1.2 =
      -(TauCeti.longestElement P b • walkWt P b lam (minusculeAlcovePath P b ωx ωy) e.1.1) -
        TauCeti.longestElement P b • qwt P b (minusculeAlcovePath P b ωx ωy) e.1.1 e.1.2 := by
    rw [hwt', hwa, ← hqwt, smul_neg, TauCeti.smul_smul_longestElement, sub_neg_eq_add]
  rw [knosWalkTerm_def, walkTerm_def, knosSign_eq_walkSign P b ωx ωy d.1.1 hωx_red hωy_red d.1.2,
    hdeg, hend]
  exact congrArg _ (congrArg₂ (schubertLineBundle P (walkEnd P e.1.1)) (Subtype.ext hqwtC)
    (Subtype.ext hwt_slot))

end MinusculeProp
end KNOSComparison
end RootPairing.SemiInfiniteFlag
