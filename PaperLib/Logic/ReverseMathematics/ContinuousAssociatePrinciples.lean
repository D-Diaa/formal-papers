/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.ContinuousAssociateModel
public import PaperLib.Logic.ReverseMathematics.Sigma1Separation

import PaperLib.Logic.ReverseMathematics.ContinuousAssociateCombinators
import Mathlib.Tactic.FinCases

/-!
# Higher-Order Principles in Kohlenbach's Continuous Associate Model $\mathsf{ECF}(\mathcal{S})$

This module proves that Kohlenbach's continuous associate model `TypeStructure.ecf hRCA` over any
`ExpArith` model $(M_0, \mathcal{S})$ of $\mathsf{RCA}_0$ satisfies quantifier-free choice,
$\mathsf{RCA}_0^\omega$, and uniform continuity principles under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on `ecf_hasCombinators` and `ecf_hasArithOps`:
- quantifier-free choice (`PaperLib.TypeStructure.ecf_modelsQFAC10`) using extensional
  minimal-query search over canonical type-$1$ associates;
- full realization of Kohlenbach's $\mathsf{RCA}_0^\omega$
  (`PaperLib.TypeStructure.ecf_isRCA0Omega`);
- uniform modulus of continuity (`PaperLib.TypeStructure.ecf_modelsMUC`) over any model of
  $\mathsf{WKL}_0$, yielding a semantic proof of Kohlenbach's conservation theorem
  (`PaperLib.TypeStructure.kohlenbach_muc_conservative_over_wkl0_proved`).

## Main results

* `PaperLib.TypeStructure.ecf_modelsQFAC10`: quantifier-free choice $\mathsf{QF\text{-}AC}^{1,0}$
  in `ecf hRCA` over any model of $\mathsf{RCA}_0$.
* `PaperLib.TypeStructure.ecf_isRCA0Omega`: realization of $\mathsf{RCA}_0^\omega$ in `ecf hRCA`
  over any model of $\mathsf{RCA}_0$.
* `PaperLib.TypeStructure.ecf_modelsMUC`: uniform modulus of continuity ($\mathsf{MUC}$) in
  `ecf hWKL.1` over any model of $\mathsf{WKL}_0$.
* `PaperLib.TypeStructure.kohlenbach_muc_conservative_over_wkl0_proved`:
  $\mathcal{L}_2$-conservation of $\mathsf{RCA}_0^\omega + \mathsf{MUC}$ over $\mathsf{WKL}_0$.

## References

* U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001*
  (Lecture Notes in Logic 21), Association for Symbolic Logic, 2005, pp. 281--295,
  Proposition 3.15.
* U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and their Use in Mathematics* (2008),
  Springer Monographs in Mathematics, Ch. 3 and Ch. 10, doi:10.1007/978-3-540-77533-1,
  ISBN 978-3-540-77532-4.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed. (2009), Perspectives in Logic,
  Cambridge University Press, Ch. II and Ch. IV, doi:10.1017/cbo9780511581007,
  ISBN 978-0-521-88439-6.

## Tags

reverse mathematics, continuous associates, higher-order arithmetic, uniform continuity,
conservation
-/

public section

section
open TypeStructure
open ExpArith

namespace PaperLib.TypeStructure

open scoped SimpleType
open PaperLib.ExpArith hiding mem_funGraph_mPair_iff
open L2Formula (bdExLe bdExLt bdAllLe bdAllLt holds_bdExLe holds_bdExLt holds_bdAllLe
  holds_bdAllLt holds_and holds_or holds_not holds_imp holds_eq holds_lt holds_renameVars)
open L2Term (eval_add eval_mul eval_one eval_zero eval_exp2)

private theorem snoc_mk_lt {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {i : ℕ} {h : i < m + 1}
    (hi : i < m) : Fin.snoc (α := fun _ ↦ α) v x ⟨i, h⟩ = v ⟨i, hi⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ α) x v ⟨i, hi⟩

private theorem snoc_mk_last {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {h : m < m + 1} :
    Fin.snoc (α := fun _ ↦ α) v x ⟨m, h⟩ = x := Fin.snoc_last (α := fun _ ↦ α) x v

section SyntacticHelpers

variable {M₀ : Type} [ExpArith M₀]

private def fv {n : ℕ} (i : ℕ) (h : i < n := by omega) : L2Term n := .var ⟨i, h⟩

private theorem eval_fv {n : ℕ} (i : ℕ) (h : i < n) (v : Fin n → M₀) :
    (fv i h).eval v = v ⟨i, h⟩ := rfl

private theorem eval_vec1 {n : ℕ} (t : L2Term n) (v : Fin n → M₀) :
    (fun i : Fin 1 ↦ (![t] i).eval v) = ![t.eval v] := by ext i; fin_cases i; rfl

private theorem eval_vec2 {n : ℕ} (t₁ t₂ : L2Term n) (v : Fin n → M₀) :
    (fun i : Fin 2 ↦ (![t₁, t₂] i).eval v) = ![t₁.eval v, t₂.eval v] := by
  ext i; fin_cases i <;> rfl

private def map₂ {n : ℕ} (a b : ℕ) (ha : a < n := by omega) (hb : b < n := by omega) :
    Fin 2 → Fin n := ![⟨a, ha⟩, ⟨b, hb⟩]

private def map₃ {n : ℕ} (a b c : ℕ) (ha : a < n := by omega) (hb : b < n := by omega)
    (hc : c < n := by omega) : Fin 3 → Fin n := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]

private def map₄ {n : ℕ} (a b c d : ℕ) (ha : a < n := by omega) (hb : b < n := by omega)
    (hc : c < n := by omega) (hd : d < n := by omega) : Fin 4 → Fin n :=
  ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]

private def map₅ {n : ℕ} (a b c d e : ℕ) (ha : a < n := by omega) (hb : b < n := by omega)
    (hc : c < n := by omega) (hd : d < n := by omega) (he : e < n := by omega) : Fin 5 → Fin n :=
  ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩]

private theorem comp_map₂ {α : Type*} {n : ℕ} (v : Fin n → α) (a b : ℕ) (ha : a < n) (hb : b < n) :
    v ∘ map₂ a b ha hb = ![v ⟨a, ha⟩, v ⟨b, hb⟩] := by ext i; fin_cases i <;> rfl

private theorem comp_map₃ {α : Type*} {n : ℕ} (v : Fin n → α) (a b c : ℕ) (ha : a < n) (hb : b < n)
    (hc : c < n) : v ∘ map₃ a b c ha hb hc = ![v ⟨a, ha⟩, v ⟨b, hb⟩, v ⟨c, hc⟩] := by
  ext i; fin_cases i <;> rfl

private theorem comp_map₄ {α : Type*} {n : ℕ} (v : Fin n → α) (a b c d : ℕ) (ha : a < n)
    (hb : b < n) (hc : c < n) (hd : d < n) : v ∘ map₄ a b c d ha hb hc hd =
      ![v ⟨a, ha⟩, v ⟨b, hb⟩, v ⟨c, hc⟩, v ⟨d, hd⟩] := by ext i; fin_cases i <;> rfl

private theorem comp_map₅ {α : Type*} {n : ℕ} (v : Fin n → α) (a b c d e : ℕ) (ha : a < n)
    (hb : b < n) (hc : c < n) (hd : d < n) (he : e < n) : v ∘ map₅ a b c d e ha hb hc hd he =
      ![v ⟨a, ha⟩, v ⟨b, hb⟩, v ⟨c, hc⟩, v ⟨d, hd⟩, v ⟨e, he⟩] := by ext i; fin_cases i <;> rfl

private theorem vec1_eq_snoc {α : Type*} (a : α) :
    ![a] = Fin.snoc Fin.elim0 a := by ext i; fin_cases i; rfl

private theorem vec2_eq_snoc {α : Type*} (a b : α) :
    ![a, b] = Fin.snoc (Fin.snoc Fin.elim0 a) b := by ext i; fin_cases i <;> rfl

private theorem vec3_eq_snoc {α : Type*} (a b c : α) :
    ![a, b, c] = Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c := by ext i; fin_cases i <;> rfl

private theorem vec4_eq_snoc {α : Type*} (a b c d : α) : ![a, b, c, d] =
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d := by ext i; fin_cases i <;> rfl

private theorem vec5_eq_snoc {α : Type*} (a b c d e : α) : ![a, b, c, d, e] = Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e := by
  ext i; fin_cases i <;> rfl

end SyntacticHelpers

section QFAC10

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

private noncomputable def qfacQuery (q qx : M₀) : Prop :=
  qx = packCall (mUnpair1 qx) ![prefCode (fun _ ↦ prefAt (mUnpair1 (mUnpair2 q)) 0) (mUnpair1 qx)]

private def qfacQueryF : L2Formula 2 0 :=
  bdExLe (fv 1) (bdExLe (fv 1) (bdExLe (fv 0) (bdExLe (fv 4) (bdExLe (fv 5)
    (.and (mUnpair1EqFormula (fv 1) (fv 2)) (.and (packCallEqFormula (fv 2) ![fv 3] (fv 1))
      (.and (mUnpair2EqFormula (fv 0) (fv 4)) (.and (mUnpair1EqFormula (fv 4) (fv 5))
        (.and (prefAtEqFormula (fv 5) .zero (fv 6))
          (isConstPrefCodeFormula (fv 6) (fv 2) (fv 3)))))))))))

private theorem isSigma0_qfacQueryF : qfacQueryF.IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_mUnpair1EqFormula _ _)
    (.and (isSigma0_packCallEqFormula _ _ _) (.and (isSigma0_mUnpair2EqFormula _ _)
      (.and (isSigma0_mUnpair1EqFormula _ _) (.and (isSigma0_prefAtEqFormula _ _ _)
        (isSigma0_isConstPrefCodeFormula _ _ _))))))))))

private theorem holds_qfacQueryF_iff (hRCA : ModelsRCA0 M₀ 𝒮) (q qx : M₀) :
    qfacQueryF.Holds (Fin.snoc (Fin.snoc Fin.elim0 q) qx) Fin.elim0 ↔ qfacQuery q qx := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  simp only [qfacQueryF, qfacQuery, holds_bdExLe, holds_and, holds_mUnpair1EqFormula_iff hI0,
    holds_packCallEqFormula_iff hI0, holds_mUnpair2EqFormula_iff hI0, holds_prefAtEqFormula_iff hI0,
    holds_isConstPrefCodeFormula_iff hI0, eval_vec1, eval_fv, eval_zero]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, rfl, hpk, rfl, rfl, rfl, hpref⟩ ↦
      hpk.symm.trans (by rw [prefCode_eq_of_isPrefCode hI0 hpref]), fun hpk ↦ ?_⟩
  let u := prefCode (fun _ ↦ prefAt (mUnpair1 (mUnpair2 q)) 0) (mUnpair1 qx)
  exact ⟨mUnpair1 qx, mUnpair1_le_self hI0 qx, u,
    le_trans (arg_le_packCall hI0 (mUnpair1 qx) ![u] 0) hpk.symm.le, mUnpair2 q,
    mUnpair2_le_self hI0 q, mUnpair1 (mUnpair2 q), mUnpair1_le_self hI0 _,
    prefAt (mUnpair1 (mUnpair2 q)) 0, prefAt_le_self hI0 _ _, rfl, hpk.symm, rfl, rfl, rfl,
    prefCode_spec hRCA (isCodedFun_const hRCA.1 _) (mUnpair1 qx)⟩

private noncomputable def qfacRes (L u_f q y : M₀) : Prop :=
  (mUnpair1 q = 0 ∧ y = 0) ∨ (mUnpair1 q ≠ 0 ∧ ∃ qx < L, qfacQuery q qx ∧ 0 < y ∧ prefAt u_f qx = y)

private def qfacResF : L2Formula 4 0 :=
  .or (.and (mUnpair1EqFormula (fv 2) .zero) (.eq (fv 3) .zero))
    (.and (mUnpair1EqFormula (fv 2) .zero).not (bdExLt (fv 0) (.and (qfacQueryF.renameVars
      (map₂ 2 4)) (.and (.lt .zero (fv 3)) (prefAtEqFormula (fv 1) (fv 4) (fv 3))))))

private theorem isSigma0_qfacResF : qfacResF.IsSigma0 :=
  .or (.and (isSigma0_mUnpair1EqFormula _ _) (.eq _ _)) (.and (isSigma0_mUnpair1EqFormula _ _).not
    (.bdExLt _ (.and (isSigma0_qfacQueryF.renameVars _)
      (.and (.lt _ _) (isSigma0_prefAtEqFormula _ _ _)))))

private theorem holds_qfacResF_iff (hRCA : ModelsRCA0 M₀ 𝒮) (L u_f q y : M₀) :
    qfacResF.Holds ![L, u_f, q, y] Fin.elim0 ↔ qfacRes L u_f q y := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1; rw [vec4_eq_snoc L u_f q y]
  simp only [qfacResF, qfacRes, holds_or, holds_and, holds_not, holds_eq, holds_lt, holds_bdExLt,
    holds_renameVars, holds_mUnpair1EqFormula_iff hI0, holds_prefAtEqFormula_iff hI0, eval_fv,
    eval_zero, comp_map₂]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  simp only [vec2_eq_snoc, holds_qfacQueryF_iff hRCA]

private noncomputable def qfacCond (α_P : M₀ → M₀) (p w : M₀) : Prop :=
  let L := mUnpair1 p; let u_f := mUnpair1 (mUnpair2 p); let L' := mUnpair1 w; let n := mUnpair2 w
  (∀ w' ≤ w, ∀ q < mUnpair1 w', ∃ y ≤ u_f, qfacRes L u_f q y) ∧
    ∃ uc ≤ pairBound u_f (exp2 (u_f * L')), ∃ un ≤ pairBound n (exp2 (n * L')),
      RelPrefCode u_f (qfacRes L u_f) L' uc ∧ IsPrefCode (fun _ ↦ n) L' un ∧
        α_P (packCall L' ![uc, un]) = 1

private def qfacInnerF : L2Formula 5 1 :=
  let stepF : L2Formula 9 1 := (qfacResF.mapParams Fin.elim0).renameVars (map₄ 1 2 7 8)
  .and (bdAllLe (fv 0) (bdExLe (fv 5) (.and (mUnpair1EqFormula (fv 5) (fv 6))
      (bdAllLt (fv 6) (bdExLe (fv 2) stepF)))))
    (bdExLe (pairBoundTerm (fv 2) (.exp2 (.mul (fv 2) (fv 3))))
      (bdExLe (pairBoundTerm (fv 4) (.exp2 (.mul (fv 4) (fv 3))))
        (.and (isRelPrefCodeFormula (fv 2) stepF (fv 3) (fv 5))
          (.and (isConstPrefCodeFormula (fv 4) (fv 3) (fv 6)) (bdExLe
            (pairBoundTerm (fv 3) (pairBoundTerm (fv 5) (pairBoundTerm (fv 6) .zero)))
            (.and (packCallEqFormula (fv 3) ![fv 5, fv 6] (fv 7))
              (mPairMemFormula 0 (fv 7) .one)))))))

private theorem isSigma0_qfacInnerF : qfacInnerF.IsSigma0 :=
  .and (.bdAllLe _ (.bdExLe _ (.and (isSigma0_mUnpair1EqFormula _ _)
      (.bdAllLt _ (.bdExLe _ ((isSigma0_qfacResF.mapParams _).renameVars _))))))
    (.bdExLe _ (.bdExLe _ (.and (isSigma0_isRelPrefCodeFormula _
        ((isSigma0_qfacResF.mapParams _).renameVars _) _ _)
      (.and (isSigma0_isConstPrefCodeFormula _ _ _)
        (.bdExLe _ (.and (isSigma0_packCallEqFormula _ _ _) (isSigma0_mPairMemFormula _ _ _)))))))

private def qfacCondF : L2Formula 2 1 :=
  withUnpair (fv 0) (withUnpair (fv 3) (withUnpair (fv 1) (qfacInnerF.renameVars (map₅ 1 2 4 6 7))))

private theorem isSigma0_qfacCondF : qfacCondF.IsSigma0 :=
  isSigma0_withUnpair _ (isSigma0_withUnpair _ (isSigma0_withUnpair _
    (isSigma0_qfacInnerF.renameVars _)))

private theorem holds_qfacCondF_iff (hRCA : ModelsRCA0 M₀ 𝒮) (α_P : M₀ → M₀) (p w : M₀) :
    qfacCondF.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) w) ![funGraph α_P] ↔ qfacCond α_P p w := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  have hinner (w₀ L u_f L' n : M₀) : qfacInnerF.Holds ![w₀, L, u_f, L', n] ![funGraph α_P] ↔
      (∀ w' ≤ w₀, ∀ q < mUnpair1 w', ∃ y ≤ u_f, qfacRes L u_f q y) ∧
        ∃ uc ≤ pairBound u_f (exp2 (u_f * L')), ∃ un ≤ pairBound n (exp2 (n * L')),
          RelPrefCode u_f (qfacRes L u_f) L' uc ∧ IsPrefCode (fun _ ↦ n) L' un ∧
            α_P (packCall L' ![uc, un]) = 1 := by
    rw [vec5_eq_snoc w₀ L u_f L' n]; simp only [qfacInnerF, holds_and, holds_bdAllLe,
      holds_bdExLe, holds_bdAllLt, holds_mUnpair1EqFormula_iff hI0,
      holds_isConstPrefCodeFormula_iff hI0, holds_packCallEqFormula_iff hI0,
      holds_mPairMemFormula_iff hI0, eval_pairBoundTerm, eval_exp2, eval_mul, eval_zero, eval_one,
      eval_vec2, eval_fv]
    have hs : ∀ a b c y, ((qfacResF.mapParams Fin.elim0).renameVars (map₄ 1 2 7 8)).Holds
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc Fin.elim0 w₀) L) u_f) L') n) a) b) c) y) ![funGraph α_P] ↔
        qfacRes L u_f c y := fun _ _ c y ↦ by
      rw [holds_renameVars, comp_map₄, holds_mapParams0]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      exact holds_qfacResF_iff hRCA L u_f c y
    refine and_congr ?_ ?_
    · simp only [hs]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      exact ⟨fun h w' hw' ↦ let ⟨_, _, hL'', hq⟩ := h w' hw'; hL'' ▸ hq,
        fun h w' hw' ↦ ⟨mUnpair1 w', mUnpair1_le_self hI0 w', rfl, h w' hw'⟩⟩
    · refine exists_congr fun uc ↦ and_congr
        (by simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last])
        (exists_congr fun un ↦ and_congr
          (by simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]) ?_)
      rw [holds_isRelPrefCodeFormula_iff hI0]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      simp only [hs, Matrix.cons_val_zero, mem_funGraph_mPair_iff hI0]
      exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨_, _, rfl, hp⟩ ↦ hp,
        fun hp ↦ ⟨packCall L' ![uc, un], packCall2_le_pairBound hI0 L' uc un, rfl, hp⟩⟩)
  simp only [qfacCondF, holds_withUnpair_iff hI0, holds_renameVars, eval_fv, comp_map₅]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  exact hinner _ _ _ _ _

private noncomputable def qfacAssoc (α_P : M₀ → M₀) : ObjRep M₀ ((.base ⇒ .base) ⇒ .base) :=
  fun p ↦ minBelowSearch (qfacCond α_P p) (mUnpair1 p) (fun w ↦ mUnpair2 w + 1)

private theorem isCodedFun_qfacAssoc (hRCA : ModelsRCA0 M₀ 𝒮) {α_P : M₀ → M₀}
    (hP : IsCodedFun M₀ 𝒮 α_P) : IsCodedFun M₀ 𝒮 (qfacAssoc α_P) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let valF : L2Formula 3 1 :=
    bdExLe (fv 1) (.and (mUnpair2EqFormula (fv 1) (fv 3)) (.eq (fv 2) (.add (fv 3) .one)))
  refine isCodedFun_minBelowSearch_mUnpair1 hRCA qfacCondF isSigma0_qfacCondF valF
    (.bdExLe _ (.and (isSigma0_mUnpair2EqFormula _ _) (.eq _ _))) ![funGraph α_P]
    (fun j ↦ by fin_cases j; exact hP) (qfacCond α_P) (holds_qfacCondF_iff hRCA α_P)
    (fun _ w ↦ mUnpair2 w + 1) fun p w y ↦ ?_
  simp only [valF, holds_bdExLe, holds_and, holds_mUnpair2EqFormula_iff hI0, holds_eq, eval_add,
    eval_one, eval_fv]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  exact ⟨fun ⟨_, _, rfl, h⟩ ↦ h.symm, fun h ↦ ⟨mUnpair2 w, mUnpair2_le_self hI0 w, rfl, h.symm⟩⟩

private theorem qfacRes_eq_canonAssoc (hRCA : ModelsRCA0 M₀ 𝒮) {α_f : M₀ → M₀}
    (hα_f : AssocRel hRCA (.base ⇒ .base) α_f α_f) {L q y : M₀}
    (hres : qfacRes L (prefCode α_f L) q y) :
    y = canonAssoc (fun x ↦ evalAssocBase α_f (fun _ ↦ x)) q := by
  rcases hres with ⟨h0, rfl⟩ | ⟨hne, qx, hqxL, hqx, hy, hval⟩
  · classical simp [canonAssoc_def, h0]
  · rw [prefAt_prefCode hRCA hα_f.isCodedFun.1 hqxL] at hval
    let x₀ : M₀ := prefAt (mUnpair1 (mUnpair2 q)) 0
    have hu := hα_f.2.2 (x₀ : ObjRep M₀ .base) (x₀ : ObjRep M₀ .base) rfl
    have hpos : 0 < α_f (packCall (mUnpair1 qx) ![prefCode (streamRep (σ := .base) x₀)
        (mUnpair1 qx)]) := by rw [streamRep_base]; dsimp only [x₀]; rw [← hqx, hval]; exact hy
    have hev := evalAssocBase_eq_of_pos hu.1 hpos
    rw [streamRep_base] at hev; dsimp only [x₀] at hev; rw [← hqx, hval] at hev
    classical rw [canonAssoc_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; exact hev.symm

private theorem qfacRes_lt_exp2 (hI0 : ModelsISigma 0 M₀ 𝒮) {L u q y : M₀}
    (hr : qfacRes L u q y) : y < exp2 u := by
  rcases hr with ⟨_, rfl⟩ | ⟨_, qx, _, _, _, rfl⟩
  · exact exp2_pos _
  · exact lt_of_lt_of_le (prefAt_lt hI0 _ qx) (exp2_mono (mUnpair1_le_self hI0 _))

private theorem qfac_witness_bound (hRCA : ModelsRCA0 M₀ 𝒮) {α_f : M₀ → M₀}
    (hα_f : AssocRel hRCA (.base ⇒ .base) α_f α_f) (w₀ : M₀) : ∃ L : M₀, w₀ < L ∧ ∀ q < w₀,
      mUnpair1 q = 0 ∨ (mUnpair1 q ≠ 0 ∧ ∃ qx < L, qfacQuery q qx ∧ 0 < α_f qx) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let qwitF : L2Formula 2 1 := .or (.and (mUnpair1EqFormula (fv 0) .zero) (.eq (fv 1) .zero))
    (.and (mUnpair1EqFormula (fv 0) .zero).not (bdExLt (fv 1) (bdExLe (fv 1) (.and
      ((qfacQueryF.mapParams Fin.elim0).renameVars (map₂ 0 2))
        (.and (.lt .zero (fv 3)) (mPairMemFormula 0 (fv 2) (fv 3)))))))
  have hiff (q a : M₀) : qwitF.Holds (Fin.snoc (Fin.snoc Fin.elim0 q) a) ![funGraph α_f] ↔
      (mUnpair1 q = 0 ∧ a = 0) ∨
        (mUnpair1 q ≠ 0 ∧ ∃ qx < a, qfacQuery q qx ∧ 0 < α_f qx ∧ α_f qx ≤ a) := by
    simp only [qwitF, holds_or, holds_and, holds_not, holds_eq, holds_lt, holds_bdExLt,
      holds_bdExLe, holds_renameVars, holds_mUnpair1EqFormula_iff hI0,
      holds_mPairMemFormula_iff hI0, Matrix.cons_val_zero, mem_funGraph_mPair_iff hI0, eval_fv,
      eval_zero, comp_map₂, holds_mapParams0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    simp only [vec2_eq_snoc, holds_qfacQueryF_iff hRCA]
    exact or_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨qx, hqx, _, hva, hqu, hp, hm⟩ ↦
        ⟨qx, hqx, hqu, hm ▸ hp, hm ▸ hva⟩,
      fun ⟨qx, hqx, hqu, hp, hva⟩ ↦ ⟨qx, hqx, α_f qx, hva, hqu, hp, rfl⟩⟩)
  obtain ⟨B, hB⟩ := ModelsISigma.modelsBSigma_one hI0 hRCA.2 qwitF (L2Formula.IsSigma.of_isSigma0
    (.or (.and (isSigma0_mUnpair1EqFormula _ _) (.eq _ _)) (.and (isSigma0_mUnpair1EqFormula
      _ _).not (.bdExLt _ (.bdExLe _ (.and ((isSigma0_qfacQueryF.mapParams _).renameVars _)
        (.and (.lt _ _) (isSigma0_mPairMemFormula _ _ _)))))))) Fin.elim0 ![funGraph α_f]
    (fun j ↦ by fin_cases j; exact hα_f.isCodedFun.1) w₀ fun q _ ↦ by
      by_cases h0 : mUnpair1 q = 0
      · exact ⟨0, (hiff q 0).mpr (Or.inl ⟨h0, rfl⟩)⟩
      · obtain ⟨Lx, hLx⟩ := (hα_f.2.2 _ _ rfl).1.1
        let qx := packCall Lx ![prefCode (fun _ ↦ prefAt (mUnpair1 (mUnpair2 q)) 0) Lx]
        exact ⟨qx + α_f qx + 1, (hiff q _).mpr (Or.inr ⟨h0, qx, lt_of_le_of_lt le_self_add
          (ExpArith.lt_add_one _), by dsimp only [qfacQuery, qx]; rw [mUnpair1_packCall hI0],
          hLx, le_trans le_add_self (le_of_lt (ExpArith.lt_add_one _))⟩)⟩
  refine ⟨w₀ + B + 1, lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _), fun q hq ↦ ?_⟩
  obtain ⟨a, haB, ha⟩ := hB q hq; rcases (hiff q a).mp ha with ⟨h0, _⟩ | ⟨hne, qx, hqa, hqu, hp, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hne, qx, lt_of_lt_of_le (lt_trans hqa haB)
      (le_of_lt (lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _))), hqu, hp⟩

private theorem finCons_vec1 {α : Type*} (a b : α) : Fin.cons a ![b] = ![a, b] := by
  ext i; fin_cases i <;> rfl

private theorem qfacCond_mk (hRCA : ModelsRCA0 M₀ 𝒮) (α_P : M₀ → M₀) {α_f : M₀ → M₀}
    (hα_f : AssocRel hRCA (.base ⇒ .base) α_f α_f) {L w : M₀}
    (hall : ∀ w' ≤ w, ∀ q < mUnpair1 w', ∃ y ≤ prefCode α_f L, qfacRes L (prefCode α_f L) q y)
    (hval : α_P (packCall (mUnpair1 w) ![prefCode (canonAssoc fun x ↦ evalAssocBase α_f (fun _ ↦ x))
      (mUnpair1 w), prefCode (fun _ ↦ mUnpair2 w) (mUnpair1 w)]) = 1) :
    qfacCond α_P (packCall L ![prefCode α_f L]) w := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  dsimp only [qfacCond]
  rw [(packCall1_unpair hI0 L _).1, (packCall1_unpair hI0 L _).2]
  let g : M₀ → M₀ := fun x ↦ evalAssocBase α_f (fun _ ↦ x)
  have hgc := isCodedFun_evalAssocBase_const hRCA hα_f
  have hbd : ∀ i < mUnpair1 w, canonAssoc g i < exp2 (prefCode α_f L) := fun i hi ↦ by
    obtain ⟨y, _, hy⟩ := hall w le_rfl i hi
    rw [← qfacRes_eq_canonAssoc hRCA hα_f hy]; exact qfacRes_lt_exp2 hI0 hy
  exact ⟨hall, prefCode (canonAssoc g) (mUnpair1 w),
    (prefCode_le_pairBound hRCA (isCodedFun_canonAssoc hRCA hgc) hbd).2.2,
    prefCode (fun _ ↦ mUnpair2 w) (mUnpair1 w),
    (prefCode_le_pairBound hRCA (isCodedFun_const hRCA.1 _) fun _ _ ↦ ExpArith.lt_exp2 _).2.2,
    (relPrefCode_iff_isPrefCode (hall w le_rfl)
      fun _ _ _ hr ↦ qfacRes_eq_canonAssoc hRCA hα_f hr).mpr
      (prefCode_spec hRCA (isCodedFun_canonAssoc hRCA hgc) _),
    prefCode_spec hRCA (isCodedFun_const hRCA.1 _) _, hval⟩

private theorem qfacCond_sound (hRCA : ModelsRCA0 M₀ 𝒮) {α_P : M₀ → M₀}
    (hα_P : AssocRel hRCA ((.base ⇒ .base) ⇒ .base ⇒ .base) α_P α_P)
    {α_f : M₀ → M₀} (hα_f : AssocRel hRCA (.base ⇒ .base) α_f α_f) {L w : M₀}
    (hw : qfacCond α_P (packCall L ![prefCode α_f L]) w) :
    α_P (packCall (mUnpair1 w) ![prefCode (canonAssoc fun x ↦ evalAssocBase α_f (fun _ ↦ x))
      (mUnpair1 w), prefCode (fun _ ↦ mUnpair2 w) (mUnpair1 w)]) = 1 ∧
      evalAssocBase (appRep (σ := .base ⇒ .base) (τ := .base ⇒ .base) α_P α_f)
        (fun _ ↦ mUnpair2 w) = 0 := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  dsimp only [qfacCond] at hw
  rw [(packCall1_unpair hI0 L _).1, (packCall1_unpair hI0 L _).2] at hw
  obtain ⟨hall, uc, _, un, _, hrel, hconst, hval⟩ := hw
  let g : M₀ → M₀ := fun x ↦ evalAssocBase α_f (fun _ ↦ x)
  have huc := (prefCode_eq_of_isPrefCode hI0 ((relPrefCode_iff_isPrefCode (hall w le_rfl)
    fun _ _ _ hr ↦ qfacRes_eq_canonAssoc hRCA hα_f hr).mp hrel)).symm
  rw [huc, (prefCode_eq_of_isPrefCode hI0 hconst).symm] at hval
  refine ⟨hval, ?_⟩
  have hg := isCodedFun_evalAssocBase_const hRCA hα_f
  have hc := assocRel_canonAssoc hRCA hg
  let cg : ObjRep M₀ (.base ⇒ .base) := canonAssoc g
  let nw : M₀ := mUnpair2 w
  have hrel_c : AssocRel hRCA (.base ⇒ .base) α_f cg := ⟨hα_f.isCodedFun.1, hc.isCodedFun.1,
    fun x₁ x₂ hx ↦ hx ▸ ⟨(hα_f.2.2 x₁ x₁ rfl).1, (hc.2.2 x₁ x₁ rfl).1,
      (ecf_evalNat1_canonAssoc hRCA hg x₁).symm.trans (ecf_evalNat1_mk hRCA cg hc x₁)⟩⟩
  have heq_f : evalAssocBase (appRep (σ := .base ⇒ .base) (τ := .base ⇒ .base) α_P α_f)
      (fun _ ↦ nw) = evalAssocBase (appRep (σ := .base ⇒ .base) (τ := .base ⇒ .base) α_P cg)
      (fun _ ↦ nw) := ((hα_P.2.2 _ _ hrel_c).2.2 nw nw rfl).2.2
  have hev := evalAssocBase_eq_of_pos ((hα_P.2.2 cg cg hc).2.2 nw nw rfl).1 (by
    rw [appRep_arrow_apply hI0, streamRep_arrow, finCons_vec1, streamRep_base]
    exact hval ▸ zero_lt_one)
  rw [appRep_arrow_apply hI0, streamRep_arrow, finCons_vec1, streamRep_base] at hev
  dsimp only [cg, nw] at hev; rw [hval] at hev
  exact heq_f.trans (add_right_cancel' (hev.trans (zero_add 1).symm))

private theorem qfacCond_transfer (hRCA : ModelsRCA0 M₀ 𝒮) {α_P : M₀ → M₀}
    (hα_P : AssocRel hRCA ((.base ⇒ .base) ⇒ .base ⇒ .base) α_P α_P)
    {αbig αsmall : M₀ → M₀} (hbig : AssocRel hRCA (.base ⇒ .base) αbig αbig)
    (hsmall : AssocRel hRCA (.base ⇒ .base) αsmall αsmall)
    (hg_eq : ∀ x, evalAssocBase αbig (fun _ ↦ x) = evalAssocBase αsmall (fun _ ↦ x))
    {Lbig Lsmall wbig w : M₀} (hw_le : w ≤ wbig)
    (hwbig : qfacCond α_P (packCall Lbig ![prefCode αbig Lbig]) wbig)
    (hws : qfacCond α_P (packCall Lsmall ![prefCode αsmall Lsmall]) w) :
    qfacCond α_P (packCall Lbig ![prefCode αbig Lbig]) w := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  have hval := (qfacCond_sound hRCA hα_P hsmall hws).1
  rw [show (fun x ↦ evalAssocBase αsmall (fun _ ↦ x)) =
    (fun x ↦ evalAssocBase αbig (fun _ ↦ x)) from funext fun x ↦ (hg_eq x).symm] at hval
  dsimp only [qfacCond] at hwbig
  rw [(packCall1_unpair hI0 Lbig _).1, (packCall1_unpair hI0 Lbig _).2] at hwbig
  exact qfacCond_mk hRCA α_P hbig (fun w' hw' ↦ hwbig.1 w' (le_trans hw' hw_le)) hval

private theorem qfacAssoc_pc_ext (hRCA : ModelsRCA0 M₀ 𝒮) {α_P : M₀ → M₀}
    (hα_P : AssocRel hRCA ((.base ⇒ .base) ⇒ .base ⇒ .base) α_P α_P)
    {α₁ α₂ : M₀ → M₀} (h₁ : AssocRel hRCA (.base ⇒ .base) α₁ α₁)
    (h₂ : AssocRel hRCA (.base ⇒ .base) α₂ α₂) (hrel : AssocRel hRCA (.base ⇒ .base) α₁ α₂)
    (L₁ L₂ : M₀) (hL₁ : 0 < qfacAssoc α_P (packCall L₁ ![prefCode α₁ L₁]))
    (hL₂ : 0 < qfacAssoc α_P (packCall L₂ ![prefCode α₂ L₂])) :
    qfacAssoc α_P (packCall L₁ ![prefCode α₁ L₁]) =
      qfacAssoc α_P (packCall L₂ ![prefCode α₂ L₂]) := by
  have hg_eq : ∀ x, evalAssocBase α₁ (fun _ ↦ x) = evalAssocBase α₂ (fun _ ↦ x) :=
    fun x ↦ (hrel.2.2 x x rfl).2.2
  obtain ⟨w₁, _, hw₁, hmin₁, hv₁⟩ := minBelowSearch_pos_spec hL₁
  obtain ⟨w₂, _, hw₂, hmin₂, hv₂⟩ := minBelowSearch_pos_spec hL₂
  have hw_eq : w₁ = w₂ := by
    rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
    · exact absurd (qfacCond_transfer hRCA hα_P h₂ h₁ (fun x ↦ (hg_eq x).symm) hlt.le hw₂ hw₁)
        (hmin₂ w₁ hlt)
    · rfl
    · exact absurd (qfacCond_transfer hRCA hα_P h₁ h₂ hg_eq hgt.le hw₁ hw₂) (hmin₁ w₂ hgt)
  change minBelowSearch _ _ _ = minBelowSearch _ _ _
  rw [hv₁, hv₂, hw_eq]

private theorem qfacAssoc_exists_wit (hRCA : ModelsRCA0 M₀ 𝒮) {α_P : M₀ → M₀}
    (hα_P : AssocRel hRCA ((.base ⇒ .base) ⇒ .base ⇒ .base) α_P α_P)
    (htot : ∀ f : (ecf hRCA).carrier (.base ⇒ .base),
      ∃ n : (ecf hRCA).natCarrier, (ecf hRCA).evalNat1 ((ecf hRCA).app ⟦⟨α_P, hα_P⟩⟧ f) n = 0)
    {α_f : M₀ → M₀} (hα_f : AssocRel hRCA (.base ⇒ .base) α_f α_f) :
    ∃ L, 0 < qfacAssoc α_P (packCall L ![prefCode α_f L]) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let g : M₀ → M₀ := fun x ↦ evalAssocBase α_f (fun _ ↦ x)
  have hg := isCodedFun_evalAssocBase_const hRCA hα_f
  have hc := assocRel_canonAssoc hRCA hg
  let cg : ObjRep M₀ (.base ⇒ .base) := canonAssoc g
  obtain ⟨n, hn⟩ := htot ⟦⟨cg, hc⟩⟧
  let n₀ : M₀ := n
  have hn_eval : evalAssocBase (appRep (σ := .base ⇒ .base) (τ := .base ⇒ .base) α_P cg)
      (fun _ ↦ n₀) = 0 :=
    (ecf_evalNat1_mk hRCA _ (hα_P.appRep hc) n₀).symm.trans
      ((congrArg (fun t ↦ (ecf hRCA).evalNat1 t n₀)
        (ecf_app_mk hRCA (α_P : ObjRep M₀ ((.base ⇒ .base) ⇒ .base ⇒ .base)) hα_P cg hc)).symm.trans
        hn)
  have hu := ((hα_P.2.2 cg cg hc).2.2 n₀ n₀ rfl).1
  obtain ⟨L', hL'⟩ := hu.1
  have hev := evalAssocBase_eq_of_pos hu hL'
  change evalAssocBase (appRep (σ := .base ⇒ .base) (τ := .base ⇒ .base) α_P cg)
    (fun _ ↦ n₀) + 1 = _ at hev
  rw [hn_eval, zero_add, appRep_arrow_apply hI0, streamRep_arrow, finCons_vec1] at hev
  let w₀ : M₀ := mPair L' n₀
  obtain ⟨L, hw₀L, hresB⟩ := qfac_witness_bound hRCA hα_f w₀
  have hcond_w₀ : qfacCond α_P (packCall L ![prefCode α_f L]) w₀ := qfacCond_mk hRCA α_P hα_f
    (fun w' hw' q hq ↦ by
      rcases hresB q (lt_of_lt_of_le (lt_of_lt_of_le hq (mUnpair1_le_self hI0 w')) hw') with
        h0 | ⟨hne, qx, hqxL, hqu, hpos⟩
      · exact ⟨0, zero_le, Or.inl ⟨h0, rfl⟩⟩
      · exact ⟨prefAt (prefCode α_f L) qx, prefAt_le_self hI0 _ qx, Or.inr ⟨hne, qx, hqxL,
          hqu, by rw [prefAt_prefCode hRCA hα_f.isCodedFun.1 hqxL]; exact ⟨hpos, rfl⟩⟩⟩)
    (by dsimp only [w₀]; rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact hev.symm)
  obtain ⟨w, hwL, hw, hmin⟩ := minBelowSearch_exists_least hI0 qfacCondF isSigma0_qfacCondF
    (Fin.snoc Fin.elim0 (packCall L ![prefCode α_f L])) ![funGraph α_P]
    (fun j ↦ by fin_cases j; exact hα_P.isCodedFun.1) (holds_qfacCondF_iff hRCA α_P _)
    (B := mUnpair1 (packCall L ![prefCode α_f L]))
    ⟨w₀, by rw [mUnpair1_packCall hI0]; exact hw₀L, hcond_w₀⟩
  refine ⟨L, ?_⟩
  change 0 < minBelowSearch (qfacCond α_P _) _ _
  rw [minBelowSearch_eq_val hwL hw hmin]
  exact zero_lt_add_one _

end QFAC10

/-- Kohlenbach's continuous associate model `ecf hRCA` satisfies quantifier-free choice
$\mathsf{QF\text{-}AC}^{1,0}$ over any model of $\mathsf{RCA}_0$. -/
theorem ecf_modelsQFAC10 {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮) :
    (ecf hRCA).ModelsQFAC10 := by
  intro P htot
  induction P using Quotient.ind with | _ P₀ =>
    rcases P₀ with ⟨(α_P : M₀ → M₀), hα_P⟩
    -- Step 1: Verify `qfacAssoc α_P` is coded and extensional via prefix-query search.
    have hcod_Y := isCodedFun_qfacAssoc hRCA hα_P.isCodedFun.1
    have hY_rel := assocRel_of_pc_ext (σ₁ := .base) (σ₂ := .base) hRCA hcod_Y
      (fun hα_f ↦ qfacAssoc_exists_wit hRCA hα_P htot hα_f)
      (fun h₁ h₂ hrel L₁ L₂ hL₁ hL₂ ↦ qfacAssoc_pc_ext hRCA hα_P h₁ h₂ hrel L₁ L₂ hL₁ hL₂)
    -- Step 2: Evaluate `[qfacAssoc α_P]` on each `f` and extract the witnessing value.
    refine ⟨⟦⟨qfacAssoc α_P, hY_rel⟩⟧, fun f ↦ ?_⟩
    induction f using Quotient.ind with | _ f₀ =>
      rcases f₀ with ⟨α_f, hα_f⟩
      obtain ⟨L, hL⟩ := qfacAssoc_exists_wit hRCA hα_P htot hα_f
      have hu := (hY_rel.2.2 α_f α_f hα_f).1
      rw [streamRep_arrow] at hu
      obtain ⟨w, _, hw, _, hvw⟩ := minBelowSearch_pos_spec
        (show (0 : M₀) < minBelowSearch (qfacCond α_P (packCall L ![prefCode α_f L])) _ _ from hL)
      have hev_Y : (ecf hRCA).toNat ((ecf hRCA).app ⟦⟨qfacAssoc α_P, hY_rel⟩⟧ ⟦⟨α_f, hα_f⟩⟧) =
          mUnpair2 w := by
        have h1 : (ecf hRCA).toNat ((ecf hRCA).app ⟦⟨qfacAssoc α_P, hY_rel⟩⟧ ⟦⟨α_f, hα_f⟩⟧) =
            evalAssocBase (qfacAssoc α_P) α_f :=
          ecf_evalApp2_mk hRCA (qfacAssoc α_P) hY_rel α_f hα_f
        refine h1.trans (add_right_cancel' (c := 1) ?_)
        exact (evalAssocBase_eq_of_pos hu hL).trans hvw
      have hev_P : (ecf hRCA).evalNat1 ((ecf hRCA).app ⟦⟨α_P, hα_P⟩⟧ ⟦⟨α_f, hα_f⟩⟧) (mUnpair2 w) =
          evalAssocBase (appRep (σ := .base ⇒ .base) (τ := .base ⇒ .base) α_P α_f)
            (fun _ ↦ mUnpair2 w) :=
        (congrArg (fun t ↦ (ecf hRCA).evalNat1 t (mUnpair2 w))
          (ecf_app_mk hRCA (α_P : ObjRep M₀ ((.base ⇒ .base) ⇒ .base ⇒ .base)) hα_P
            (α_f : ObjRep M₀ (.base ⇒ .base)) hα_f)).trans
          (ecf_evalNat1_mk hRCA _ (hα_P.appRep hα_f) (mUnpair2 w))
      exact (congrArg ((ecf hRCA).evalNat1 ((ecf hRCA).app ⟦⟨α_P, hα_P⟩⟧ ⟦⟨α_f, hα_f⟩⟧))
        hev_Y).trans (hev_P.trans (qfacCond_sound hRCA hα_P hα_f hw).2)

/-- Kohlenbach's continuous associate model `ecf hRCA` satisfies all axioms of
$\mathsf{RCA}_0^\omega$ (`IsRCA0Omega`) over any model of $\mathsf{RCA}_0$. -/
theorem ecf_isRCA0Omega {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮) :
    (ecf hRCA).IsRCA0Omega :=
  ⟨ecf_hasCombinators hRCA, ecf_hasArithOps hRCA, ecf_modelsQFIA hRCA, ecf_modelsQFAC10 hRCA,
    by rw [ecf_omegaModel hRCA]; exact hRCA.2⟩

section MUCAndConservation

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

private theorem two_lt_exp2_two : (2 : M₀) < exp2 2 := by
  rw [show exp2 (2 : M₀) = 2 + 2 by
    nth_rw 1 [← one_add_one_eq_two]; rw [exp2_succ_eq_two_mul, exp2_one, two_mul]]
  exact lt_add_of_pos_right 2 ExpArith.two_pos

private theorem canonAssoc_seqAt_le_two (hI0 : ModelsISigma 0 M₀ 𝒮) (b q : M₀) :
    canonAssoc (seqAt 1 b) q ≤ 2 := by
  classical rw [canonAssoc_def]; split_ifs
  · exact zero_le
  · have hlt : seqAt (1 : M₀) b (prefAt (mUnpair1 (mUnpair2 q)) 0) < 1 + 1 := by
      rw [one_add_one_eq_two, ← exp2_one]; exact seqAt_lt hI0 1 b _
    rw [← one_add_one_eq_two]; exact add_le_add (lt_add_one_iff.mp hlt) le_rfl

private noncomputable def canonBinStep (b q y : M₀) : Prop := (mUnpair1 q = 0 ∧ y = 0) ∨
  (mUnpair1 q ≠ 0 ∧ y = seqAt 1 b (prefAt (mUnpair1 (mUnpair2 q)) 0) + 1)

private theorem canonBinStep_iff (b q y : M₀) :
    canonBinStep b q y ↔ canonAssoc (seqAt 1 b) q = y := by
  classical rw [canonBinStep, canonAssoc_def]; split_ifs with h0
  · exact ⟨fun h ↦ h.elim (fun ⟨_, he⟩ ↦ he.symm) (fun hc ↦ absurd h0 hc.1),
      fun hy ↦ Or.inl ⟨h0, hy.symm⟩⟩
  · exact ⟨fun h ↦ h.elim (fun hc ↦ absurd hc.1 h0) (fun ⟨_, he⟩ ↦ he.symm),
      fun hy ↦ Or.inr ⟨h0, hy.symm⟩⟩

private def canonBinStepF : L2Formula 3 0 :=
  .or (.and (mUnpair1EqFormula (fv 1) .zero) (.eq (fv 2) .zero))
    (.and (mUnpair1EqFormula (fv 1) .zero).not (bdExLe (fv 1) (bdExLe (fv 3) (bdExLe (fv 4)
      (bdExLe (fv 0) (.and (mUnpair2EqFormula (fv 1) (fv 3)) (.and (mUnpair1EqFormula (fv 3) (fv 4))
        (.and (prefAtEqFormula (fv 4) .zero (fv 5)) (.and (seqAtEqFormula .one (fv 0) (fv 5) (fv 6))
          (.eq (fv 2) (.add (fv 6) .one)))))))))))

private theorem holds_canonBinStepF_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (b q y : M₀) :
    canonBinStepF.Holds ![b, q, y] Fin.elim0 ↔ canonBinStep b q y := by
  rw [vec3_eq_snoc b q y]; simp only [canonBinStepF, canonBinStep, holds_or, holds_and, holds_not,
    holds_eq, holds_bdExLe, holds_mUnpair1EqFormula_iff hI0, holds_mUnpair2EqFormula_iff hI0,
    holds_prefAtEqFormula_iff hI0, holds_seqAtEqFormula_iff hI0, eval_fv, eval_zero, eval_one,
    eval_add]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  exact or_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h⟩ ↦
    h, fun hy ↦ ⟨mUnpair2 q, mUnpair2_le_self hI0 q, mUnpair1 (mUnpair2 q), mUnpair1_le_self hI0 _,
    prefAt (mUnpair1 (mUnpair2 q)) 0, prefAt_le_self hI0 _ _,
    seqAt 1 b (prefAt (mUnpair1 (mUnpair2 q)) 0),
    seqAt_le (hI0 := hI0) _ _ _, rfl, rfl, rfl, rfl, hy⟩⟩)

private theorem isSigma0_canonBinStepF : canonBinStepF.IsSigma0 :=
  .or (.and (isSigma0_mUnpair1EqFormula _ _) (.eq _ _)) (.and (isSigma0_mUnpair1EqFormula _ _).not
    (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_mUnpair2EqFormula _ _)
      (.and (isSigma0_mUnpair1EqFormula _ _) (.and (isSigma0_prefAtEqFormula _ _ _)
        (.and (isSigma0_seqAtEqFormula _ _ _ _) (.eq _ _))))))))))

private def canonBinPrefF : L2Formula 3 0 :=
  isRelPrefCodeFormula (.add .one .one) (canonBinStepF.renameVars (map₃ 0 3 4)) (fv 1) (fv 2)

private theorem isSigma0_canonBinPrefF : canonBinPrefF.IsSigma0 :=
  isSigma0_isRelPrefCodeFormula _ (isSigma0_canonBinStepF.renameVars _) _ _

private theorem holds_canonBinPrefF_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (b k u : M₀) :
    canonBinPrefF.Holds ![b, k, u] Fin.elim0 ↔ IsPrefCode (canonAssoc (seqAt 1 b)) k u := by
  rw [vec3_eq_snoc b k u, canonBinPrefF, holds_isRelPrefCodeFormula_iff hI0]
  simp only [eval_add, eval_one, eval_fv, one_add_one_eq_two, holds_renameVars, comp_map₃]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine relPrefCode_iff_isPrefCode (fun q _ ↦ ⟨canonAssoc (seqAt 1 b) q,
    canonAssoc_seqAt_le_two hI0 b q, (holds_canonBinStepF_iff hI0 _ _ _).mpr
      ((canonBinStep_iff _ _ _).mpr rfl)⟩) fun q _ y h ↦ ?_
  rw [holds_canonBinStepF_iff hI0, canonBinStep_iff] at h; exact h.symm

private noncomputable def mucEvalRel (L u_F b M y : M₀) : Prop :=
  ∃ k ≤ M, ∃ u ≤ pairBound 2 (exp2 (2 * k)), ∃ q < L,
    IsPrefCode (canonAssoc (seqAt 1 b)) k u ∧ q = packCall k ![u] ∧ prefAt u_F q = y + 1

private def mucEvalF : L2Formula 5 0 :=
  bdExLe (fv 3) (bdExLe (pairBoundTerm (.add .one .one) (.exp2 (.mul (.add .one .one) (fv 5))))
    (bdExLt (fv 0) (.and (canonBinPrefF.renameVars (map₃ 2 5 6))
      (.and (packCallEqFormula (fv 5) ![fv 6] (fv 7))
        (prefAtEqFormula (fv 1) (fv 7) (.add (fv 4) .one))))))

private theorem isSigma0_mucEvalF : mucEvalF.IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.bdExLt _ (.and (isSigma0_canonBinPrefF.renameVars _)
    (.and (isSigma0_packCallEqFormula _ _ _) (isSigma0_prefAtEqFormula _ _ _)))))

private theorem holds_mucEvalF_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (L u_F b M y : M₀) :
    mucEvalF.Holds ![L, u_F, b, M, y] Fin.elim0 ↔ mucEvalRel L u_F b M y := by
  rw [vec5_eq_snoc L u_F b M y]; simp only [mucEvalF, mucEvalRel, holds_bdExLe, holds_bdExLt,
    holds_and, holds_renameVars, holds_packCallEqFormula_iff hI0, holds_prefAtEqFormula_iff hI0,
    eval_pairBoundTerm, eval_exp2, eval_mul, eval_add, eval_one, one_add_one_eq_two, eval_vec1,
    eval_fv, comp_map₃, holds_canonBinPrefF_iff hI0]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  exact exists_congr fun _ ↦ and_congr Iff.rfl (exists_congr fun _ ↦ and_congr Iff.rfl
    (exists_congr fun _ ↦ and_congr Iff.rfl (and_congr Iff.rfl (and_congr eq_comm Iff.rfl))))

private noncomputable def mucSettled (p M : M₀) : Prop := M < mUnpair1 p ∧
  ∀ b < exp2 M, ∃ y ≤ mUnpair1 (mUnpair2 p), mucEvalRel (mUnpair1 p) (mUnpair1 (mUnpair2 p)) b M y

private def mucSettledF : L2Formula 2 0 :=
  withUnpair (fv 0) (withUnpair (fv 3) (.and (.lt (fv 1) (fv 2))
    (bdAllLt (.exp2 (fv 1)) (bdExLe (fv 4) (mucEvalF.renameVars (map₅ 2 4 6 1 7))))))

private theorem isSigma0_mucSettledF : mucSettledF.IsSigma0 :=
  isSigma0_withUnpair _ (isSigma0_withUnpair _ (.and (.lt _ _)
    (.bdAllLt _ (.bdExLe _ (isSigma0_mucEvalF.renameVars _)))))

private theorem holds_mucSettledF_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (p M : M₀) :
    mucSettledF.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) M) Fin.elim0 ↔ mucSettled p M := by
  simp only [mucSettledF, mucSettled, holds_withUnpair_iff hI0, holds_and, holds_lt,
    holds_bdAllLt, holds_bdExLe, holds_renameVars, eval_exp2, eval_fv, comp_map₅,
    holds_mucEvalF_iff hI0]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]

private noncomputable def mucModCond (p M N : M₀) : Prop :=
  ∀ b₁ < exp2 M, ∀ b₂ < exp2 M, seqPrefix 1 b₁ N = seqPrefix 1 b₂ N →
    ∀ y₁ ≤ mUnpair1 (mUnpair2 p), mucEvalRel (mUnpair1 p) (mUnpair1 (mUnpair2 p)) b₁ M y₁ →
    ∀ y₂ ≤ mUnpair1 (mUnpair2 p), mucEvalRel (mUnpair1 p) (mUnpair1 (mUnpair2 p)) b₂ M y₂ → y₁ = y₂

private def mucModCondF : L2Formula 3 0 :=
  let hPref := bdExLe (.exp2 (.mul .one (fv 2))) (.and
    (seqPrefixEqFormula .one (fv 7) (fv 2) (fv 9)) (seqPrefixEqFormula .one (fv 8) (fv 2) (fv 9)))
  withUnpair (fv 0) (withUnpair (fv 4) (bdAllLt (.exp2 (fv 1)) (bdAllLt (.exp2 (fv 1)) (.imp hPref
    (bdAllLe (fv 5) (.imp (mucEvalF.renameVars (map₅ 3 5 7 1 9)) (bdAllLe (fv 5)
      (.imp (mucEvalF.renameVars (map₅ 3 5 8 1 10)) (.eq (fv 9) (fv 10))))))))))

private theorem isSigma0_mucModCondF : mucModCondF.IsSigma0 :=
  isSigma0_withUnpair _ (isSigma0_withUnpair _ (.bdAllLt _ (.bdAllLt _ (.imp (.bdExLe _
    (.and (isSigma0_seqPrefixEqFormula _ _ _ _) (isSigma0_seqPrefixEqFormula _ _ _ _)))
      (.bdAllLe _ (.imp (isSigma0_mucEvalF.renameVars _) (.bdAllLe _
        (.imp (isSigma0_mucEvalF.renameVars _) (.eq _ _)))))))))

private theorem holds_mucModCondF_iff (hI0 : ModelsISigma 0 M₀ 𝒮) (p M N : M₀) :
    mucModCondF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) M) N) Fin.elim0 ↔
      mucModCond p M N := by
  simp only [mucModCondF, mucModCond, holds_withUnpair_iff hI0, holds_bdAllLt, holds_imp,
    holds_bdExLe, holds_and, holds_bdAllLe, holds_renameVars, holds_eq,
    holds_seqPrefixEqFormula_iff hI0, eval_exp2, eval_mul, eval_one, eval_fv, comp_map₅,
    holds_mucEvalF_iff hI0]; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  have hpref (b₁ b₂ : M₀) : (∃ x ≤ exp2 (1 * N), seqPrefix 1 b₁ N = x ∧ seqPrefix 1 b₂ N = x) ↔
      seqPrefix 1 b₁ N = seqPrefix 1 b₂ N :=
    ⟨fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦ ⟨_, (seqPrefix_lt hI0 1 b₁ N).le, rfl, h.symm⟩⟩
  simp only [hpref]

private theorem mucMod_min_exists (hI0 : ModelsISigma 0 M₀ 𝒮) (p M : M₀) (hM : mucModCond p M M) :
    ∃ N < M + 1, mucModCond p M N ∧ ∀ N' < N, ¬ mucModCond p M N' :=
  minBelowSearch_exists_least hI0 mucModCondF isSigma0_mucModCondF
    (Fin.snoc (Fin.snoc Fin.elim0 p) M) Fin.elim0 (fun j ↦ Fin.elim0 j)
    (holds_mucModCondF_iff hI0 p M) ⟨M, ExpArith.lt_add_one M, hM⟩

private noncomputable def mucAssoc : ObjRep M₀ (((.base ⇒ .base) ⇒ .base) ⇒ .base) :=
  fun p ↦ minBelowSearch (mucSettled p) (mUnpair1 p)
    (fun M ↦ minBelowSearch (mucModCond p M) (M + 1) (fun N ↦ N + 1))

private theorem isCodedFun_mucAssoc (hRCA : ModelsRCA0 M₀ 𝒮) :
    IsCodedFun M₀ 𝒮 (mucAssoc (M₀ := M₀)) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let valF : L2Formula 3 0 :=
    minBelowSearchFormula (.add (fv 1) .one) mucModCondF (.eq (fv 3) (.add (fv 2) .one))
  refine isCodedFun_minBelowSearch_mUnpair1 hRCA mucSettledF isSigma0_mucSettledF valF
    (isSigma0_minBelowSearchFormula _ isSigma0_mucModCondF (.eq _ _)) Fin.elim0
    (fun j ↦ Fin.elim0 j) mucSettled (holds_mucSettledF_iff hI0)
    (fun p M ↦ minBelowSearch (mucModCond p M) (M + 1) (fun N ↦ N + 1)) fun p M y ↦ ?_
  have hev_b : ((fv 1 (n := 2)).add .one).eval (Fin.snoc (Fin.snoc Fin.elim0 p) M) = M + 1 := by
    simp only [eval_add, eval_one, eval_fv, snoc_mk_last]
  rw [← hev_b]; exact holds_minBelowSearchFormula_iff hI0 (.add (fv 1) .one) mucModCondF
    isSigma0_mucModCondF (.eq (fv 3) (.add (fv 2) .one)) (Fin.snoc (Fin.snoc Fin.elim0 p) M)
    Fin.elim0 (fun j ↦ Fin.elim0 j) (holds_mucModCondF_iff hI0 p M) (fun N y' ↦ by
      simp only [holds_eq, eval_fv, eval_add, eval_one]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]; exact eq_comm) y

private theorem prefCode_canonAssoc_agree (hRCA : ModelsRCA0 M₀ 𝒮) {f₁ f₂ : M₀ → M₀}
    (hf₁ : IsCodedFun M₀ 𝒮 f₁) (hf₂ : IsCodedFun M₀ 𝒮 f₂) {k : M₀}
    (hagree : ∀ i < k, f₁ i = f₂ i) : prefCode (canonAssoc f₁) k = prefCode (canonAssoc f₂) k := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  refine prefCode_congr hRCA (isCodedFun_canonAssoc hRCA hf₁) (isCodedFun_canonAssoc hRCA hf₂)
    fun q hq ↦ ?_
  classical rw [canonAssoc_def, canonAssoc_def]; split_ifs
  · rfl
  · rw [hagree _ (lt_of_le_of_lt (le_trans (prefAt_le_self hI0 _ 0)
      (le_trans (mUnpair1_le_self hI0 _) (mUnpair2_le_self hI0 q))) hq)]

private theorem isCodedFun_seqAt_one (hRCA : ModelsRCA0 M₀ 𝒮) (b : M₀) :
    IsCodedFun M₀ 𝒮 (seqAt 1 b) := by
  refine hRCA.1.isCodedFun_of_isSigma0 (seqAtEqFormula .one (fv 0) (fv 1) (fv 2))
    (isSigma0_seqAtEqFormula _ _ _ _) ![b] Fin.elim0 (fun j ↦ Fin.elim0 j) (seqAt 1 b)
    fun x y ↦ ?_
  have hv : Fin.snoc (Fin.snoc ![b] x) y = ![b, x, y] := by ext i; fin_cases i <;> rfl
  rw [hv, vec3_eq_snoc b x y, holds_seqAtEqFormula_iff hRCA.1.1]; rfl

private theorem muc_wkl_settled_bound (hWKL : ModelsWKL0 M₀ 𝒮) {α_F : M₀ → M₀}
    (hα_F : AssocRel hWKL.1 ((.base ⇒ .base) ⇒ .base) α_F α_F) :
    ∃ M L : M₀, mucSettled (packCall L ![prefCode α_F L]) M := by
  have hRCA : ModelsRCA0 M₀ 𝒮 := hWKL.1; have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let cs : M₀ → M₀ → M₀ := fun b ↦ canonAssoc (seqAt 1 b)
  let treeF : L2Formula 1 1 := withUnpair (fv 0) (.and (.lt (fv 2) (.exp2 (.mul .one (fv 1))))
    (bdAllLe (fv 1) (bdExLe (pairBoundTerm (.add .one .one) (.exp2 (.mul (.add .one .one) (fv 3))))
      (bdExLe (pairBoundTerm (fv 3) (pairBoundTerm (fv 4) .zero))
        (.and ((canonBinPrefF.mapParams Fin.elim0).renameVars (map₃ 2 3 4))
          (.and (packCallEqFormula (fv 3) ![fv 4] (fv 5)) (mPairMemFormula 0 (fv 5) .zero)))))))
  let T : Set M₀ := {p : M₀ | treeF.Holds (Fin.snoc Fin.elim0 p) ![funGraph α_F]}
  have hT_mem := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 treeF
    (isSigma0_withUnpair _ (.and (.lt _ _) (.bdAllLe _ (.bdExLe _ (.bdExLe _
      (.and ((isSigma0_canonBinPrefF.mapParams _).renameVars _)
        (.and (isSigma0_packCallEqFormula _ _ _) (isSigma0_mPairMemFormula _ _ _))))))))
    Fin.elim0 ![funGraph α_F] (fun j ↦ by fin_cases j; exact hα_F.isCodedFun.1)
  have hT_iff (p : M₀) : p ∈ T ↔ IsCodedSeqM 2 1 p ∧ ∀ k ≤ mUnpair1 p,
      α_F (packCall k ![prefCode (cs (mUnpair2 p)) k]) = 0 := by
    change treeF.Holds (Fin.snoc Fin.elim0 p) ![funGraph α_F] ↔ _
    simp only [treeF, holds_withUnpair_iff hI0, holds_and, holds_lt, holds_bdAllLe, holds_bdExLe,
      holds_packCallEqFormula_iff hI0, holds_mPairMemFormula_iff hI0, mem_funGraph_mPair_iff hI0,
      eval_pairBoundTerm, eval_exp2, eval_mul, eval_add, eval_one, eval_zero, one_add_one_eq_two,
      eval_vec1, eval_fv, holds_renameVars, comp_map₃, holds_mapParams0, Matrix.cons_val_zero]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    simp only [holds_canonBinPrefF_iff hI0]; constructor
    · rintro ⟨hlt, hall⟩; refine ⟨mPair_mUnpair hI0 p ▸
        isCodedSeqM_mPair_binary hI0 (by simpa using hlt), fun k hk ↦ ?_⟩
      obtain ⟨u, _, q, _, hpref, rfl, hval⟩ := hall k hk; rwa [prefCode_eq_of_isPrefCode hI0 hpref]
    · rintro ⟨hcs, hall⟩; rw [isCodedSeqM_iff] at hcs
      refine ⟨by simpa only [one_mul] using hcs.1, fun k hk ↦ ?_⟩
      have hc := isCodedFun_canonAssoc hRCA (isCodedFun_seqAt_one hRCA (mUnpair2 p))
      have hbd : ∀ i < k, cs (mUnpair2 p) i < exp2 (2 : M₀) := fun i _ ↦
        lt_of_le_of_lt (canonAssoc_seqAt_le_two hI0 _ i) two_lt_exp2_two
      exact ⟨prefCode (cs (mUnpair2 p)) k, (prefCode_le_pairBound hRCA hc hbd).2.2,
        packCall k ![prefCode (cs (mUnpair2 p)) k], packCall1_le_pairBound hI0 k _,
        prefCode_spec hRCA hc k, rfl, hall k hk⟩
  have hpref_closed :
      ∀ p₁ p₂, IsCodedSeqM (2 : M₀) 1 p₁ → p₂ ∈ T → IsSeqPrefixM 1 p₁ p₂ → p₁ ∈ T := by
    intro p₁ p₂ hp₁ hp₂ hpre; obtain ⟨_, hp₂_val⟩ := (hT_iff p₂).mp hp₂
    refine (hT_iff p₁).mpr ⟨hp₁, fun k hk ↦ ?_⟩
    rw [prefCode_canonAssoc_agree hRCA (isCodedFun_seqAt_one hRCA _) (isCodedFun_seqAt_one hRCA _)
      fun i hi ↦ hpre.2 i (lt_of_lt_of_le hi hk)]; exact hp₂_val k (le_trans hk hpre.1)
  have hex_M : ∃ M : M₀, ∀ p ∈ T, mUnpair1 p < M := by
    by_contra hno; push Not at hno
    obtain ⟨f, hf, _, hbr⟩ := hWKL.2 T ⟨hT_mem, fun p hp ↦ ((hT_iff p).mp hp).1, hpref_closed, hno⟩
    obtain ⟨L₀, hL₀⟩ := (hα_F.2.2 _ _ (assocRel_canonAssoc hRCA hf)).1.1
    change 0 < α_F (packCall L₀ ![prefCode (canonAssoc f) L₀]) at hL₀
    obtain ⟨b, _, hag, hm⟩ := hbr L₀
    have h0 : α_F (packCall L₀ ![prefCode (cs b) L₀]) = 0 := by
      have hm' := ((hT_iff (mPair L₀ b)).mp hm).2 L₀ (by rw [mUnpair1_mPair hI0])
      rwa [mUnpair2_mPair hI0] at hm'
    rw [← prefCode_canonAssoc_agree hRCA (isCodedFun_seqAt_one hRCA b) hf hag, h0] at hL₀
    exact (lt_irrefl 0) hL₀
  obtain ⟨M, hM⟩ := hex_M
  have hsettled_M : ∀ b < exp2 M, ∃ k ≤ M, 0 < α_F (packCall k ![prefCode (cs b) k]) := by
    intro b hb; have hne : ¬ ∀ k ≤ M, α_F (packCall k ![prefCode (cs b) k]) = 0 := fun hall ↦
      (lt_irrefl M) (by simpa only [mUnpair1_mPair hI0] using hM _ ((hT_iff (mPair M b)).mpr
        ⟨isCodedSeqM_mPair_binary hI0 hb, fun k hk ↦ by
          rw [mUnpair1_mPair hI0] at hk; rw [mUnpair2_mPair hI0]; exact hall k hk⟩))
    push Not at hne; obtain ⟨k, hkM, hne0⟩ := hne
    exact ⟨k, hkM, lt_of_le_of_ne zero_le (Ne.symm hne0)⟩
  let witF : L2Formula 3 1 := bdExLe (fv 0) (bdExLe (pairBoundTerm (.add .one .one)
    (.exp2 (.mul (.add .one .one) (fv 3)))) (bdExLt (fv 2) (bdExLe (fv 2) (.and
      ((canonBinPrefF.mapParams Fin.elim0).renameVars (map₃ 1 3 4))
      (.and (packCallEqFormula (fv 3) ![fv 4] (fv 5))
        (.and (.lt .zero (fv 6)) (mPairMemFormula 0 (fv 5) (fv 6))))))))
  have hwit_iff (b a : M₀) :
      witF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 M) b) a) ![funGraph α_F] ↔
        ∃ k ≤ M, ∃ u ≤ pairBound 2 (exp2 (2 * k)), ∃ q < a, IsPrefCode (cs b) k u ∧
          q = packCall k ![u] ∧ 0 < α_F q ∧ α_F q ≤ a := by
    simp only [witF, holds_bdExLe, holds_bdExLt, holds_and, holds_lt,
      holds_packCallEqFormula_iff hI0, holds_mPairMemFormula_iff hI0, mem_funGraph_mPair_iff hI0,
      eval_pairBoundTerm, eval_exp2, eval_mul, eval_add, eval_one, eval_zero, one_add_one_eq_two,
      eval_vec1, eval_fv, holds_renameVars, comp_map₃, holds_mapParams0, Matrix.cons_val_zero]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    simp only [holds_canonBinPrefF_iff hI0]
    exact ⟨fun ⟨k, hk, u, hu, q, hq, _, hva, hpr, hpk, hpos, hv⟩ ↦
        ⟨k, hk, u, hu, q, hq, hpr, hpk.symm, hv ▸ hpos, hv ▸ hva⟩,
      fun ⟨k, hk, u, hu, q, hq, hpr, hpk, hpos, hva⟩ ↦
        ⟨k, hk, u, hu, q, hq, α_F q, hva, hpr, hpk.symm, hpos, rfl⟩⟩
  obtain ⟨B, hB⟩ := ModelsISigma.modelsBSigma_one hI0 hRCA.2 witF (L2Formula.IsSigma.of_isSigma0
    (.bdExLe _ (.bdExLe _ (.bdExLt _ (.bdExLe _ (.and ((isSigma0_canonBinPrefF.mapParams
      _).renameVars _) (.and (isSigma0_packCallEqFormula _ _ _) (.and (.lt _ _)
        (isSigma0_mPairMemFormula _ _ _)))))))))
    ![M] ![funGraph α_F] (fun j ↦ by fin_cases j; exact hα_F.isCodedFun.1) (exp2 M) fun b hb ↦ by
      obtain ⟨k, hkM, hpos⟩ := hsettled_M b hb; let u := prefCode (cs b) k; let q := packCall k ![u]
      have hcb : ∀ i < k, cs b i < exp2 (2 : M₀) := fun i _ ↦
        lt_of_le_of_lt (canonAssoc_seqAt_le_two hI0 _ i) two_lt_exp2_two
      have hc := isCodedFun_canonAssoc hRCA (isCodedFun_seqAt_one hRCA b)
      refine ⟨q + α_F q + 1, ?_⟩; rw [vec1_eq_snoc, hwit_iff]
      exact ⟨k, hkM, u, (prefCode_le_pairBound hRCA hc hcb).2.2, q,
        lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _), prefCode_spec hRCA hc k, rfl,
        hpos, le_trans le_add_self (le_of_lt (ExpArith.lt_add_one _))⟩
  let L := M + B + 1; refine ⟨M, L, ?_⟩; dsimp only [mucSettled]
  rw [(packCall1_unpair hI0 L _).1, (packCall1_unpair hI0 L _).2]
  refine ⟨lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _), fun b hb ↦ ?_⟩
  obtain ⟨a, haB, ha⟩ := hB b hb; rw [vec1_eq_snoc, hwit_iff] at ha
  obtain ⟨k, hkM, u, hu, q, hqa, hpr, hpk, hpos, _⟩ := ha
  have hqL : q < L := lt_of_lt_of_le (lt_trans hqa haB)
    (le_of_lt (lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)))
  rw [← prefAt_prefCode hRCA hα_F.isCodedFun.1 hqL] at hpos
  exact ⟨subM (prefAt (prefCode α_F L) q) 1, le_trans (subM_le _ 1) (prefAt_le_self hI0 _ q),
    k, hkM, u, hu, q, hqL, hpr, hpk, (by simpa using subM_add_cancel (add_one_le_iff.mpr hpos) :
      subM (prefAt (prefCode α_F L) q) 1 + 1 = prefAt (prefCode α_F L) q).symm⟩

private noncomputable def isBinModulus (hRCA : ModelsRCA0 M₀ 𝒮)
    (F : (ecf hRCA).carrier ((.base ⇒ .base) ⇒ .base)) (N : M₀) : Prop :=
  ∀ f g, (ecf hRCA).IsBinSeq f → (ecf hRCA).IsBinSeq g →
    (∀ i < N, (ecf hRCA).evalNat1 f i = (ecf hRCA).evalNat1 g i) →
    (ecf hRCA).app F f = (ecf hRCA).app F g

private theorem muc_isBinModulus_of_settled (hRCA : ModelsRCA0 M₀ 𝒮) {α_F : M₀ → M₀}
    (hα_F : AssocRel hRCA ((.base ⇒ .base) ⇒ .base) α_F α_F) {L M : M₀}
    (hset : mucSettled (packCall L ![prefCode α_F L]) M) :
    isBinModulus hRCA ⟦⟨α_F, hα_F⟩⟧ M ∧
      ∀ N ≤ M, mucModCond (packCall L ![prefCode α_F L]) M N ↔
        isBinModulus hRCA ⟦⟨α_F, hα_F⟩⟧ N := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  dsimp only [mucSettled] at hset
  rw [(packCall1_unpair hI0 L _).1, (packCall1_unpair hI0 L _).2] at hset
  let fb (b : M₀) : (ecf hRCA).carrier (.base ⇒ .base) :=
    ⟦⟨canonAssoc (seqAt 1 b), assocRel_canonAssoc hRCA (isCodedFun_seqAt_one hRCA b)⟩⟧
  have hfb_bin : ∀ b, (ecf hRCA).IsBinSeq (fb b) := fun b ↦
    (isBinSeq_iff _).mpr fun x ↦ by
      change (ecf hRCA).evalNat1 ⟦⟨canonAssoc (seqAt 1 b), _⟩⟧ x ≤ 1
      rw [ecf_evalNat1_canonAssoc hRCA (isCodedFun_seqAt_one hRCA b) x]
      exact lt_add_one_iff.mp (by rw [one_add_one_eq_two, ← exp2_one]; exact seqAt_lt hI0 1 b x)
  have hfb_val : ∀ {b y : M₀}, mucEvalRel L (prefCode α_F L) b M y →
      (ecf hRCA).evalApp2 ⟦⟨α_F, hα_F⟩⟧ (fb b) = y := by
    rintro b y ⟨k, _, u, _, q, hqL, hpr, hpk, hpy⟩
    dsimp only [fb]; rw [ecf_evalApp2_mk]
    rw [prefAt_prefCode hRCA hα_F.isCodedFun.1 hqL, hpk, (prefCode_eq_of_isPrefCode hI0 hpr).symm]
      at hpy
    have hpos : 0 < α_F (packCall k ![prefCode (canonAssoc (seqAt 1 b)) k]) :=
      hpy ▸ zero_lt_add_one _
    exact add_right_cancel' ((evalAssocBase_eq_of_pos ((hα_F.2.2 _ _ (assocRel_canonAssoc hRCA
      (isCodedFun_seqAt_one hRCA b))).1) hpos).trans hpy)
  have hf_eq_fb : ∀ f, (ecf hRCA).IsBinSeq f → ∃ b < exp2 M,
      (∀ i < M, (ecf hRCA).evalNat1 f i = seqAt 1 b i) ∧
        (ecf hRCA).app ⟦⟨α_F, hα_F⟩⟧ f = (ecf hRCA).app ⟦⟨α_F, hα_F⟩⟧ (fb b) := by
    intro f hf_bin; induction f using Quotient.ind with | _ f₀ =>
      rcases f₀ with ⟨α_f, hα_f⟩; let g : M₀ → M₀ := fun x ↦ evalAssocBase α_f (fun _ ↦ x)
      have hg := isCodedFun_evalAssocBase_const hRCA hα_f
      have hbin_g : PaperLib.ExpArith.IsBinSeq g := fun i ↦ by
        have hbin_i := (isBinSeq_iff _).mp hf_bin i
        exact le_of_eq_of_le (ecf_evalNat1_mk hRCA α_f hα_f i).symm hbin_i
      obtain ⟨b, hbM, hag, _⟩ := exists_binPrefCode_eq_prefCode_of_isBinSeq hI0 hg hbin_g M
      have hfg : (⟦⟨α_f, hα_f⟩⟧ : (ecf hRCA).carrier (.base ⇒ .base)) =
          ⟦⟨canonAssoc g, assocRel_canonAssoc hRCA hg⟩⟧ := (ecf hRCA).ext_evalNat1 fun x ↦
        (ecf_evalNat1_mk hRCA α_f hα_f x).trans (ecf_evalNat1_canonAssoc hRCA hg x).symm
      refine ⟨b, hbM, fun i hi ↦ (ecf_evalNat1_mk hRCA α_f hα_f i).trans (hag i hi).symm, ?_⟩
      · rw [hfg]; apply (ecf hRCA).toNat_inj.mp
        change (ecf hRCA).evalApp2 ⟦⟨α_F, hα_F⟩⟧ ⟦⟨canonAssoc g, _⟩⟧ =
          (ecf hRCA).evalApp2 ⟦⟨α_F, hα_F⟩⟧ (fb b)
        obtain ⟨y, _, hy⟩ := hset.2 b hbM; rw [hfb_val hy]
        rcases hy with ⟨k, hkM, u, _, q, hqL, hpr, hpk, hpy⟩
        have hu_eq : u = prefCode (canonAssoc g) k := by
          rw [← prefCode_eq_of_isPrefCode hI0 hpr]
          exact (prefCode_canonAssoc_agree hRCA hg (isCodedFun_seqAt_one hRCA b)
            fun i hi ↦ (hag i (lt_of_lt_of_le hi hkM)).symm).symm
        rw [prefAt_prefCode hRCA hα_F.isCodedFun.1 hqL, hpk, hu_eq] at hpy
        have hpos : 0 < α_F (packCall k ![prefCode (canonAssoc g) k]) := hpy ▸ zero_lt_add_one _
        rw [ecf_evalApp2_mk]; exact add_right_cancel' ((evalAssocBase_eq_of_pos
          ((hα_F.2.2 _ _ (assocRel_canonAssoc hRCA hg)).1) hpos).trans hpy)
  have hM_mod : isBinModulus hRCA ⟦⟨α_F, hα_F⟩⟧ M := by
    intro f₁ f₂ hf₁ hf₂ hagr; obtain ⟨b₁, hb₁M, hag₁, heq₁⟩ := hf_eq_fb f₁ hf₁
    obtain ⟨b₂, hb₂M, hag₂, heq₂⟩ := hf_eq_fb f₂ hf₂
    have hb_eq : b₁ = b₂ := seqAt_ext hI0 ((one_mul M).symm ▸ hb₁M) ((one_mul M).symm ▸ hb₂M)
      fun i hi ↦ by rw [← hag₁ i hi, hagr i hi, hag₂ i hi]
    rw [heq₁, heq₂, hb_eq]
  refine ⟨hM_mod, fun N hNM ↦ ?_⟩; dsimp only [mucModCond]
  rw [(packCall1_unpair hI0 L _).1, (packCall1_unpair hI0 L _).2]; constructor
  · intro hcond f₁ f₂ hf₁ hf₂ hagr; obtain ⟨b₁, hb₁M, hag₁, heq₁⟩ := hf_eq_fb f₁ hf₁
    obtain ⟨b₂, hb₂M, hag₂, heq₂⟩ := hf_eq_fb f₂ hf₂
    have hsp := seqAt_ext hI0 (seqPrefix_lt hI0 1 b₁ N) (seqPrefix_lt hI0 1 b₂ N) fun i hi ↦ by
      rw [seqAt_seqPrefix hI0 hi, seqAt_seqPrefix hI0 hi,
        ← hag₁ i (lt_of_lt_of_le hi hNM), hagr i hi, hag₂ i (lt_of_lt_of_le hi hNM)]
    obtain ⟨y₁, hy₁_le, hy₁⟩ := hset.2 b₁ hb₁M; obtain ⟨y₂, hy₂_le, hy₂⟩ := hset.2 b₂ hb₂M
    rw [heq₁, heq₂]; apply (ecf hRCA).toNat_inj.mp
    change (ecf hRCA).evalApp2 ⟦⟨α_F, hα_F⟩⟧ (fb b₁) = (ecf hRCA).evalApp2 ⟦⟨α_F, hα_F⟩⟧ (fb b₂)
    rw [hfb_val hy₁, hfb_val hy₂]; exact hcond b₁ hb₁M b₂ hb₂M hsp y₁ hy₁_le hy₁ y₂ hy₂_le hy₂
  · intro hmod b₁ _ b₂ _ hsp y₁ _ hy₁ y₂ _ hy₂
    have hfb_eq := hmod (fb b₁) (fb b₂) (hfb_bin b₁) (hfb_bin b₂) fun i hi ↦ by
      dsimp only [fb]; rw [ecf_evalNat1_canonAssoc hRCA (isCodedFun_seqAt_one hRCA b₁),
        ecf_evalNat1_canonAssoc hRCA (isCodedFun_seqAt_one hRCA b₂),
        ← seqAt_seqPrefix hI0 hi (c := b₁), hsp, seqAt_seqPrefix hI0 hi]
    have hev_eq : (ecf hRCA).evalApp2 ⟦⟨α_F, hα_F⟩⟧ (fb b₁) =
        (ecf hRCA).evalApp2 ⟦⟨α_F, hα_F⟩⟧ (fb b₂) := congrArg (ecf hRCA).toNat hfb_eq
    rw [← hfb_val hy₁, ← hfb_val hy₂, hev_eq]

private theorem mucAssoc_pc_ext (hRCA : ModelsRCA0 M₀ 𝒮)
    {α₁ α₂ : M₀ → M₀} (h₁ : AssocRel hRCA ((.base ⇒ .base) ⇒ .base) α₁ α₁)
    (h₂ : AssocRel hRCA ((.base ⇒ .base) ⇒ .base) α₂ α₂)
    (hrel : AssocRel hRCA ((.base ⇒ .base) ⇒ .base) α₁ α₂)
    (L₁ L₂ : M₀) (hL₁ : 0 < mucAssoc (packCall L₁ ![prefCode α₁ L₁]))
    (hL₂ : 0 < mucAssoc (packCall L₂ ![prefCode α₂ L₂])) :
    mucAssoc (packCall L₁ ![prefCode α₁ L₁]) = mucAssoc (packCall L₂ ![prefCode α₂ L₂]) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  change 0 < minBelowSearch _ _ _ at hL₁ hL₂
  obtain ⟨M₁, _, hM₁, _, hv₁⟩ := minBelowSearch_pos_spec hL₁
  obtain ⟨M₂, _, hM₂, _, hv₂⟩ := minBelowSearch_pos_spec hL₂
  have hF : (⟦⟨α₁, h₁⟩⟧ : (ecf hRCA).carrier ((.base ⇒ .base) ⇒ .base)) = ⟦⟨α₂, h₂⟩⟧ :=
    Quotient.sound hrel
  obtain ⟨hM₁_mod, hiff₁⟩ := muc_isBinModulus_of_settled hRCA h₁ hM₁
  obtain ⟨hM₂_mod, hiff₂⟩ := muc_isBinModulus_of_settled hRCA h₂ hM₂
  obtain ⟨N₁, hN₁M, hN₁, hmin₁⟩ := mucMod_min_exists hI0 _ M₁ ((hiff₁ M₁ le_rfl).mpr hM₁_mod)
  obtain ⟨N₂, hN₂M, hN₂, hmin₂⟩ := mucMod_min_exists hI0 _ M₂ ((hiff₂ M₂ le_rfl).mpr hM₂_mod)
  have hN₁le := lt_add_one_iff.mp hN₁M; have hN₂le := lt_add_one_iff.mp hN₂M
  have hN₁_mod := (hiff₁ N₁ hN₁le).mp hN₁; have hN₂_mod := hF ▸ (hiff₂ N₂ hN₂le).mp hN₂
  have hN₁le₂ := not_lt.mp fun hlt ↦
    hmin₁ M₂ hlt ((hiff₁ M₂ (le_trans hlt.le hN₁le)).mpr (hF ▸ hM₂_mod))
  have hN₂le₁ := not_lt.mp fun hlt ↦
    hmin₂ M₁ hlt ((hiff₂ M₁ (le_trans hlt.le hN₂le)).mpr (hF ▸ hM₁_mod))
  have hN₁_eq₂ : N₁ = N₂ := le_antisymm
    (not_lt.mp fun hlt ↦ hmin₁ N₂ hlt ((hiff₁ N₂ hN₂le₁).mpr hN₂_mod))
    (not_lt.mp fun hlt ↦ hmin₂ N₁ hlt ((hiff₂ N₁ hN₁le₂).mpr (hF ▸ hN₁_mod)))
  change minBelowSearch _ _ _ = minBelowSearch _ _ _
  rw [hv₁, hv₂, minBelowSearch_eq_val hN₁M hN₁ hmin₁,
    minBelowSearch_eq_val hN₂M hN₂ hmin₂, hN₁_eq₂]

private theorem mucAssoc_exists_wit (hWKL : ModelsWKL0 M₀ 𝒮) {α_F : M₀ → M₀}
    (hα_F : AssocRel hWKL.1 ((.base ⇒ .base) ⇒ .base) α_F α_F) :
    ∃ L, 0 < mucAssoc (packCall L ![prefCode α_F L]) := by
  have hRCA : ModelsRCA0 M₀ 𝒮 := hWKL.1
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  obtain ⟨M, L, hset⟩ := muc_wkl_settled_bound hWKL hα_F
  obtain ⟨M', hM'L, hM', hminM'⟩ := minBelowSearch_exists_least hI0 mucSettledF
    isSigma0_mucSettledF (Fin.snoc Fin.elim0 (packCall L ![prefCode α_F L])) Fin.elim0
    (fun j ↦ Fin.elim0 j) (holds_mucSettledF_iff hI0 _)
    (B := mUnpair1 (packCall L ![prefCode α_F L])) ⟨M, hset.1, hset⟩
  obtain ⟨hM'_mod, hiff'⟩ := muc_isBinModulus_of_settled hRCA hα_F hM'
  obtain ⟨N', hN'M', hN', hminN'⟩ := mucMod_min_exists hI0 _ M' ((hiff' M' le_rfl).mpr hM'_mod)
  refine ⟨L, ?_⟩
  change 0 < minBelowSearch _ _ _
  rw [minBelowSearch_eq_val hM'L hM' hminM', minBelowSearch_eq_val hN'M' hN' hminN']
  exact zero_lt_add_one _

end MUCAndConservation

/-- Kohlenbach's continuous associate model `ecf hWKL.1` satisfies the uniform modulus of
continuity principle $\mathsf{MUC}$ (`ModelsMUC`) over any model of $\mathsf{WKL}_0$. -/
theorem ecf_modelsMUC {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hWKL : ModelsWKL0 M₀ 𝒮) :
    (ecf hWKL.1).ModelsMUC := by
  have hRCA : ModelsRCA0 M₀ 𝒮 := hWKL.1; have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  -- Step 1: Verify `mucAssoc` is coded and extensional via settled modulus search.
  have hcod_MUC : IsCodedFun M₀ 𝒮 (mucAssoc (M₀ := M₀)) := isCodedFun_mucAssoc hRCA
  have hMUC_rel := assocRel_of_pc_ext (σ₁ := .base ⇒ .base) (σ₂ := .base) hRCA hcod_MUC
    (fun hα_F ↦ mucAssoc_exists_wit hWKL hα_F)
    (fun h₁ h₂ hrel L₁ L₂ hL₁ hL₂ ↦ mucAssoc_pc_ext hRCA h₁ h₂ hrel L₁ L₂ hL₁ hL₂)
  -- Step 2: Evaluate `[mucAssoc]` on each `F` and transfer `mucModCond` to `isBinModulus`.
  refine ⟨⟦⟨mucAssoc, hMUC_rel⟩⟧, fun F f g hf hg hagr ↦ ?_⟩
  induction F using Quotient.ind with | _ F₀ =>
    rcases F₀ with ⟨α_F, hα_F⟩
    obtain ⟨L, hL⟩ := mucAssoc_exists_wit hWKL hα_F
    have hu := (hMUC_rel.2.2 α_F α_F hα_F).1; rw [streamRep_arrow] at hu
    obtain ⟨M, _, hM, _, hvM⟩ := minBelowSearch_pos_spec
      (show (0 : M₀) < minBelowSearch (mucSettled (packCall L ![prefCode α_F L])) _ _ from hL)
    obtain ⟨hM_mod, hiff⟩ := muc_isBinModulus_of_settled hRCA hα_F hM
    obtain ⟨N, hNM, hN, hminN⟩ := mucMod_min_exists hI0 _ M ((hiff M le_rfl).mpr hM_mod)
    have hev_MUC : (ecf hRCA).toNat ((ecf hRCA).app ⟦⟨mucAssoc, hMUC_rel⟩⟧ ⟦⟨α_F, hα_F⟩⟧) = N := by
      change evalAssocBase mucAssoc (α_F : M₀ → M₀) = N; apply add_right_cancel' (c := 1)
      exact (evalAssocBase_eq_of_pos hu hL).trans (hvM.trans (minBelowSearch_eq_val hNM hN hminN))
    rw [hev_MUC] at hagr; exact (hiff N (lt_add_one_iff.mp hNM)).mp hN f g hf hg hagr

/-- Kohlenbach's conservation theorem: every $\mathcal{L}_2$ sentence valid in all models of
$\mathsf{RCA}_0^\omega + \mathsf{MUC}$ holds in the second-order part $\mathcal{S}$ of any model
$(M_0, \mathcal{S}) \models \mathsf{WKL}_0$. -/
theorem kohlenbach_muc_conservative_over_wkl0_proved :
    ∀ {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}, ModelsWKL0 M₀ 𝒮 →
      ∀ φ : L2FullFormula 0 0,
        (∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsMUC →
          φ.Holds M.omegaModel Fin.elim0 Fin.elim0) →
        φ.Holds 𝒮 Fin.elim0 Fin.elim0 := by
  intro M₀ _ 𝒮 hWKL φ hvalid; rw [← ecf_omegaModel hWKL.1]
  exact hvalid (ecf hWKL.1) (ecf_isRCA0Omega hWKL.1) (ecf_modelsMUC hWKL)

end PaperLib.TypeStructure

end
