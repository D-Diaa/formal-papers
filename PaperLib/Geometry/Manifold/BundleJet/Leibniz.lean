/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Leibniz Rule and Faà di Bruno Pullback Operators for Higher Jets

This module proves the exact set-partition Leibniz formula
`PaperLib.Manifold.iteratedFDerivWithin_clm_apply` for
`iteratedFDerivWithin 𝕜 k (fun y ↦ A y (h y)) s z`, together with the continuous linear operators
`PaperLib.Manifold.taylorPullbackCLM` and `PaperLib.Manifold.jetPullbackAmbient` combining the
Faà di Bruno and Leibniz formulas into `PaperLib.Manifold.iteratedFDerivWithin_clm_apply_comp`,
entirely under standard Lean axioms.

## Main definitions

* `PaperLib.Manifold.leibnizApply`: single set-partition Leibniz term pairing `P` on `t` and `Q`
  on `tᶜ`.
* `PaperLib.Manifold.leibnizApplyL`: continuous bilinear bundling of `leibnizApply`.
* `PaperLib.Manifold.taylorPullbackCLM`: order-`≤ m` Faà di Bruno pullback operator on ambient
  jets.
* `PaperLib.Manifold.jetPullbackAmbient`: combined Leibniz and Faà di Bruno jet pullback operator
  along a linear transition family and base coordinate map.

## Main results

* `PaperLib.Manifold.norm_leibnizApply_le`: operator-norm bound
  `‖leibnizApply t P Q‖ ≤ ‖P‖ * ‖Q‖`.
* `PaperLib.Manifold.iteratedFDerivWithin_clm_apply`: exact set-partition Leibniz formula for
  `iteratedFDerivWithin 𝕜 k (fun y ↦ A y (h y)) s z`.
* `PaperLib.Manifold.taylorPullbackCLM_zero`, `PaperLib.Manifold.taylorPullbackCLM_pos`: zeroth-
  and positive-order evaluation formulas for `taylorPullbackCLM`.
* `PaperLib.Manifold.contDiffOn_taylorPullbackCLM`,
  `PaperLib.Manifold.contDiffOn_jetPullbackAmbient`: `C^n` smoothness of the Taylor and ambient
  jet pullback operators in the jet parameters.
* `PaperLib.Manifold.iteratedFDerivWithin_clm_apply_comp`: exact Leibniz + Faà di Bruno jet
  formula for `z ↦ A z (h (τ z))`.

## References

* D. J. Saunders, *The Geometry of Jet Bundles* (1989), Cambridge University Press,
  doi:10.1017/cbo9780511526411.
* I. Kolář, P. W. Michor, and J. Slovák, *Natural Operations in Differential Geometry* (1993),
  Springer-Verlag, Berlin, doi:10.1007/978-3-662-02950-3.
* A. Schmeding, *An Introduction to Infinite-Dimensional Differential Geometry* (2022),
  Cambridge University Press, doi:10.1017/9781009091251.

## Tags

jet bundle, Leibniz rule, Faà di Bruno formula, iterated Fréchet derivative, multilinear map
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Nat

attribute [local instance 1001]
  NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

namespace PaperLib.Manifold

section LeibnizAndCoordOps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private theorem complCardFin {k : ℕ} (t : Finset (Fin k)) : tᶜ.card = k - t.card := by
  rw [Finset.card_compl, Fintype.card_fin]

/-- Single Leibniz term for `t ⊆ Fin k`, pairing `P : E [×#t]→L[𝕜] (F →L[𝕜] G)` with
`Q : E [×k - #t]→L[𝕜] F` on the complementary slots in increasing order. -/
def leibnizApply {k : ℕ} (t : Finset (Fin k))
    (P : E [×t.card]→L[𝕜] (F →L[𝕜] G)) (Q : E [×k - t.card]→L[𝕜] F) : E [×k]→L[𝕜] G :=
  MultilinearMap.mkContinuous
    (MultilinearMap.mk'
      (fun v ↦ P (v ∘ t.orderEmbOfFin rfl)
        (Q (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))))
      (fun v i x y ↦ by
        by_cases hi : i ∈ t
        · obtain ⟨j, hj⟩ : ∃ j : Fin t.card, t.orderEmbOfFin rfl j = i := by
            have hmem : i ∈ range (t.orderEmbOfFin rfl) := by simp [hi]
            exact hmem
          have hic :
              i ∉ range (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) := by
            simp [hi]
          have hcomp1 : (Function.update v i (x + y)) ∘ t.orderEmbOfFin rfl =
              Function.update (v ∘ t.orderEmbOfFin rfl) j (x + y) := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _ (t.orderEmbOfFin rfl).injective _ _
          have hcomp2 : (Function.update v i x) ∘ t.orderEmbOfFin rfl =
              Function.update (v ∘ t.orderEmbOfFin rfl) j x := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _ (t.orderEmbOfFin rfl).injective _ _
          have hcomp3 : (Function.update v i y) ∘ t.orderEmbOfFin rfl =
              Function.update (v ∘ t.orderEmbOfFin rfl) j y := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _ (t.orderEmbOfFin rfl).injective _ _
          have hnot1 : (Function.update v i (x + y)) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) :=
            Function.update_comp_eq_of_notMem_range _ _ hic
          have hnot2 : (Function.update v i x) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) :=
            Function.update_comp_eq_of_notMem_range _ _ hic
          have hnot3 : (Function.update v i y) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) :=
            Function.update_comp_eq_of_notMem_range _ _ hic
          rw [hcomp1, hcomp2, hcomp3, hnot1, hnot2, hnot3, P.map_update_add, add_apply]
        · have hic : i ∈ tᶜ := Finset.mem_compl.mpr hi
          obtain ⟨j, hj⟩ : ∃ j : Fin (k - t.card),
              tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j = i := by
            have hmem :
                i ∈ range (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) := by
              simp [hi]
            exact hmem
          have hin : i ∉ range (t.orderEmbOfFin rfl) := by simp [hi]
          have hcomp1 : (Function.update v i (x + y)) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              Function.update
                (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
                j (x + y) := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _
              (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])).injective _ _
          have hcomp2 : (Function.update v i x) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              Function.update
                (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) j x := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _
              (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])).injective _ _
          have hcomp3 : (Function.update v i y) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              Function.update
                (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) j y := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _
              (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])).injective _ _
          have hnot1 : (Function.update v i (x + y)) ∘ t.orderEmbOfFin rfl =
              v ∘ t.orderEmbOfFin rfl :=
            Function.update_comp_eq_of_notMem_range _ _ hin
          have hnot2 : (Function.update v i x) ∘ t.orderEmbOfFin rfl =
              v ∘ t.orderEmbOfFin rfl :=
            Function.update_comp_eq_of_notMem_range _ _ hin
          have hnot3 : (Function.update v i y) ∘ t.orderEmbOfFin rfl =
              v ∘ t.orderEmbOfFin rfl :=
            Function.update_comp_eq_of_notMem_range _ _ hin
          rw [hcomp1, hcomp2, hcomp3, hnot1, hnot2, hnot3, Q.map_update_add, map_add])
      (fun v i c x ↦ by
        by_cases hi : i ∈ t
        · obtain ⟨j, hj⟩ : ∃ j : Fin t.card, t.orderEmbOfFin rfl j = i := by
            have hmem : i ∈ range (t.orderEmbOfFin rfl) := by simp [hi]
            exact hmem
          have hic :
              i ∉ range (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) := by
            simp [hi]
          have hcomp1 : (Function.update v i (c • x)) ∘ t.orderEmbOfFin rfl =
              Function.update (v ∘ t.orderEmbOfFin rfl) j (c • x) := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _ (t.orderEmbOfFin rfl).injective _ _
          have hcomp2 : (Function.update v i x) ∘ t.orderEmbOfFin rfl =
              Function.update (v ∘ t.orderEmbOfFin rfl) j x := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _ (t.orderEmbOfFin rfl).injective _ _
          have hnot1 : (Function.update v i (c • x)) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) :=
            Function.update_comp_eq_of_notMem_range _ _ hic
          have hnot2 : (Function.update v i x) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) :=
            Function.update_comp_eq_of_notMem_range _ _ hic
          rw [hcomp1, hcomp2, hnot1, hnot2, P.map_update_smul, smul_apply, RingHom.id_apply]
        · have hic : i ∈ tᶜ := Finset.mem_compl.mpr hi
          obtain ⟨j, hj⟩ : ∃ j : Fin (k - t.card),
              tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j = i := by
            have hmem :
                i ∈ range (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) := by
              simp [hi]
            exact hmem
          have hin : i ∉ range (t.orderEmbOfFin rfl) := by simp [hi]
          have hcomp1 : (Function.update v i (c • x)) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              Function.update
                (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
                j (c • x) := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _
              (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])).injective _ _
          have hcomp2 : (Function.update v i x) ∘
                tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) =
              Function.update
                (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) j x := by
            rw [← hj]
            exact Function.update_comp_eq_of_injective _
              (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])).injective _ _
          have hnot1 : (Function.update v i (c • x)) ∘ t.orderEmbOfFin rfl =
              v ∘ t.orderEmbOfFin rfl :=
            Function.update_comp_eq_of_notMem_range _ _ hin
          have hnot2 : (Function.update v i x) ∘ t.orderEmbOfFin rfl =
              v ∘ t.orderEmbOfFin rfl :=
            Function.update_comp_eq_of_notMem_range _ _ hin
          rw [hcomp1, hcomp2, hnot1, hnot2, Q.map_update_smul, map_smul, RingHom.id_apply]))
    (‖P‖ * ‖Q‖)
    fun v ↦ by
      have h1 : ∏ i : Fin t.card, ‖v (t.orderEmbOfFin rfl i)‖ = ∏ i ∈ t, ‖v i‖ := by
        rw [← Finset.prod_coe_sort t (fun i ↦ ‖v i‖)]
        exact Fintype.prod_equiv (t.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl
      have h2 : ∏ j : Fin (k - t.card),
            ‖v (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j)‖ =
          ∏ i ∈ tᶜ, ‖v i‖ := by
        rw [← Finset.prod_coe_sort tᶜ (fun i ↦ ‖v i‖)]
        exact Fintype.prod_equiv
          (tᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])).toEquiv _ _ fun _ ↦ rfl
      have hprod : (∏ i : Fin t.card, ‖v (t.orderEmbOfFin rfl i)‖) *
          (∏ j : Fin (k - t.card),
            ‖v (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j)‖) =
          ∏ i : Fin k, ‖v i‖ := by
        rw [h1, h2, Finset.prod_mul_prod_compl]
      calc ‖P (v ∘ t.orderEmbOfFin rfl)
              (Q (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])))‖
          ≤ ‖P (v ∘ t.orderEmbOfFin rfl)‖ *
              ‖Q (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖P‖ * ∏ i, ‖v (t.orderEmbOfFin rfl i)‖) *
              (‖Q‖ * ∏ j,
                ‖v (tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j)‖) := by
            gcongr
            · exact P.le_opNorm _
            · exact Q.le_opNorm _
        _ = ‖P‖ * ‖Q‖ * ∏ i : Fin k, ‖v i‖ := by
            rw [← hprod]
            ring

/-- Evaluation of `leibnizApply t P Q` at a tuple of vectors `v`. -/
@[simp, grind =]
theorem leibnizApply_apply {k : ℕ} (t : Finset (Fin k))
    (P : E [×t.card]→L[𝕜] (F →L[𝕜] G)) (Q : E [×k - t.card]→L[𝕜] F) (v : Fin k → E) :
    leibnizApply t P Q v =
      P (v ∘ t.orderEmbOfFin rfl)
        (Q (v ∘ tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))) := by
  rfl

/-- Operator-norm bound `‖leibnizApply t P Q‖ ≤ ‖P‖ * ‖Q‖`. -/
theorem norm_leibnizApply_le {k : ℕ} (t : Finset (Fin k))
    (P : E [×t.card]→L[𝕜] (F →L[𝕜] G)) (Q : E [×k - t.card]→L[𝕜] F) :
    ‖leibnizApply t P Q‖ ≤ ‖P‖ * ‖Q‖ :=
  MultilinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg P) (norm_nonneg Q)) _

variable (𝕜 E F G) in
/-- Continuous bilinear bundling of `leibnizApply t`. -/
def leibnizApplyL {k : ℕ} (t : Finset (Fin k)) :
    (E [×t.card]→L[𝕜] (F →L[𝕜] G)) →L[𝕜] (E [×k - t.card]→L[𝕜] F) →L[𝕜] (E [×k]→L[𝕜] G) :=
  LinearMap.mkContinuous₂
    { toFun := fun P ↦
        { toFun := leibnizApply t P
          map_add' := fun Q₁ Q₂ ↦ by ext v; simp
          map_smul' := fun c Q ↦ by ext v; simp }
      map_add' := fun P₁ P₂ ↦ by ext Q v; simp
      map_smul' := fun c P ↦ by ext Q v; simp }
    1
    fun P Q ↦ by simpa using norm_leibnizApply_le t P Q

/-- Evaluation of `leibnizApplyL 𝕜 E F G t P Q` reduces to `leibnizApply t P Q`. -/
@[simp, grind =]
theorem leibnizApplyL_apply {k : ℕ} (t : Finset (Fin k))
    (P : E [×t.card]→L[𝕜] (F →L[𝕜] G)) (Q : E [×k - t.card]→L[𝕜] F) :
    leibnizApplyL 𝕜 E F G t P Q = leibnizApply t P Q := by
  rfl

private theorem map_succ_orderEmb_apply {k : ℕ} (s : Finset (Fin k)) {c : ℕ}
    (hc : (s.map (Fin.succEmb k)).card = c) (i : Fin s.card) :
    (s.map (Fin.succEmb k)).orderEmbOfFin hc
        (Fin.cast ((Finset.card_map _).symm.trans hc) i) =
      (s.orderEmbOfFin rfl i).succ := by
  let f : Fin c → Fin (k + 1) :=
    fun j ↦ (s.orderEmbOfFin rfl (Fin.cast (hc.symm.trans (Finset.card_map _)) j)).succ
  have hf_mem : ∀ j, f j ∈ s.map (Fin.succEmb k) := fun j ↦ by simp [f]
  have hf_mono : StrictMono f := fun a b hab ↦
    Fin.succ_lt_succ_iff.mpr ((s.orderEmbOfFin rfl).strictMono hab)
  have hf_eq : f = (s.map (Fin.succEmb k)).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc hf_mem hf_mono
  have h1 := congrFun hf_eq (Fin.cast ((Finset.card_map _).symm.trans hc) i)
  simpa [f] using h1.symm

private theorem insert_zero_map_succ_orderEmb_apply {k : ℕ} (s : Finset (Fin k)) {c : ℕ}
    (hc : (insert (0 : Fin (k + 1)) (s.map (Fin.succEmb k))).card = c) (i : Fin (s.card + 1)) :
    (insert (0 : Fin (k + 1)) (s.map (Fin.succEmb k))).orderEmbOfFin hc
        (Fin.cast (by rw [← hc, Finset.card_insert_of_notMem (by simp), Finset.card_map]) i) =
      Fin.cases 0 (fun j ↦ (s.orderEmbOfFin rfl j).succ) i := by
  have hcard : (insert (0 : Fin (k + 1)) (s.map (Fin.succEmb k))).card = s.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  let g : Fin (s.card + 1) → Fin (k + 1) :=
    Fin.cases 0 (fun j ↦ (s.orderEmbOfFin rfl j).succ)
  have hg_mono : StrictMono g := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ j => simp [g]
    | succ ia =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ jb =>
        simp only [g, Fin.cases_succ, Fin.succ_lt_succ_iff]
        exact (s.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp hab)
  let f : Fin c → Fin (k + 1) := fun j ↦ g (Fin.cast (hc.symm.trans hcard) j)
  have hf_mem : ∀ j, f j ∈ insert (0 : Fin (k + 1)) (s.map (Fin.succEmb k)) := fun j ↦ by
    set u := Fin.cast (hc.symm.trans hcard) j
    change g u ∈ insert (0 : Fin (k + 1)) (s.map (Fin.succEmb k))
    induction u using Fin.cases with
    | zero => simp [g]
    | succ a => simp [g]
  have hf_mono : StrictMono f := fun a b hab ↦ hg_mono hab
  have hf_eq : f = (insert (0 : Fin (k + 1)) (s.map (Fin.succEmb k))).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc hf_mem hf_mono
  have h1 := congrFun hf_eq
    (Fin.cast (by rw [← hc, Finset.card_insert_of_notMem (by simp), Finset.card_map]) i)
  simpa [f, g] using h1.symm

private theorem insert_zero_map_succ_compl {k : ℕ} (s : Finset (Fin k)) :
    (insert (0 : Fin (k + 1)) (s.map (Fin.succEmb k)))ᶜ = sᶜ.map (Fin.succEmb k) := by
  ext i
  induction i using Fin.cases <;> simp

private theorem map_succ_compl {k : ℕ} (s : Finset (Fin k)) :
    (s.map (Fin.succEmb k))ᶜ = insert (0 : Fin (k + 1)) (sᶜ.map (Fin.succEmb k)) := by
  ext i
  induction i using Fin.cases <;> simp

private theorem orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {c₁ c₂ : ℕ} (hc₁ : s₁.card = c₁) (hc₂ : s₂.card = c₂) (i : Fin c₁) :
    s₁.orderEmbOfFin hc₁ i =
      s₂.orderEmbOfFin hc₂ (Fin.cast (hc₁.symm.trans (by rw [hs, hc₂])) i) := by
  subst hs
  subst hc₁
  subst hc₂
  rfl

private theorem iteratedFDerivWithin_congr_dim {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace 𝕜 G'] {f : E → G'} {s : Set E} {z : E} {a b : ℕ} (hab : a = b)
    (u : Fin a → E) (w : Fin b → E) (h : ∀ i : Fin a, u i = w (Fin.cast hab i)) :
    iteratedFDerivWithin 𝕜 a f s z u = iteratedFDerivWithin 𝕜 b f s z w := by
  subst hab
  congr 1
  exact funext h

private theorem iteratedFDerivWithin_clm_apply_on {A : E → F →L[𝕜] G} {h : E → F} {U : Set E}
    (hU : UniqueDiffOn 𝕜 U) {k : ℕ} (hA : ContDiffOn 𝕜 k A U) (hh : ContDiffOn 𝕜 k h U) :
    ∀ m ≤ k, ∀ z ∈ U,
      iteratedFDerivWithin 𝕜 m (fun y ↦ A y (h y)) U z =
        ∑ t : Finset (Fin m),
          leibnizApply t (iteratedFDerivWithin 𝕜 t.card A U z)
            (iteratedFDerivWithin 𝕜 (m - t.card) h U z) := by
  intro m
  induction m with
  | zero =>
    intro _ z _
    ext v
    rw [sum_apply, Finset.sum_eq_single (∅ : Finset (Fin 0))
      (fun t _ ht ↦ absurd (Subsingleton.elim t ∅) ht)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rfl
  | succ m ih =>
    intro hmk z hz
    have ih_m := ih (Nat.le_of_succ_le hmk)
    have hderiv_sum :
        fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 m (fun y ↦ A y (h y)) U) U z =
          ∑ t : Finset (Fin m),
            fderivWithin 𝕜 (fun y ↦ leibnizApplyL 𝕜 E F G t
              (iteratedFDerivWithin 𝕜 t.card A U y)
              (iteratedFDerivWithin 𝕜 (m - t.card) h U y)) U z := by
      have heq : ∀ y ∈ U, iteratedFDerivWithin 𝕜 m (fun y ↦ A y (h y)) U y =
          ∑ t : Finset (Fin m), leibnizApplyL 𝕜 E F G t
            (iteratedFDerivWithin 𝕜 t.card A U y)
            (iteratedFDerivWithin 𝕜 (m - t.card) h U y) := fun y hy ↦ ih_m y hy
      rw [fderivWithin_congr heq (heq z hz)]
      refine fderivWithin_fun_sum (hU z hz) fun t _ ↦ ?_
      have htc : t.card ≤ m := by
        have := t.card_le_univ
        simpa using this
      have hAt : DifferentiableWithinAt 𝕜 (iteratedFDerivWithin 𝕜 t.card A U) U z :=
        ((hA z hz).iteratedFDerivWithin_right hU
          (by norm_cast; omega) hz).differentiableWithinAt one_ne_zero
      have hht : DifferentiableWithinAt 𝕜 (iteratedFDerivWithin 𝕜 (m - t.card) h U) U z :=
        ((hh z hz).iteratedFDerivWithin_right hU
          (by norm_cast; omega) hz).differentiableWithinAt one_ne_zero
      exact ((leibnizApplyL 𝕜 E F G t).hasFDerivAt.comp_hasFDerivWithinAt z
        hAt.hasFDerivWithinAt).clm_apply hht.hasFDerivWithinAt |>.differentiableWithinAt
    have hterm_deriv (t : Finset (Fin m)) :
        HasFDerivWithinAt (fun y ↦ leibnizApplyL 𝕜 E F G t
            (iteratedFDerivWithin 𝕜 t.card A U y)
            (iteratedFDerivWithin 𝕜 (m - t.card) h U y))
          ((leibnizApplyL 𝕜 E F G t).precompR E
              (iteratedFDerivWithin 𝕜 t.card A U z)
              (fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 (m - t.card) h U) U z) +
            (leibnizApplyL 𝕜 E F G t).precompL E
              (fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 t.card A U) U z)
              (iteratedFDerivWithin 𝕜 (m - t.card) h U z)) U z := by
      have htc : t.card ≤ m := by
        have := t.card_le_univ
        simpa using this
      have hAt : DifferentiableWithinAt 𝕜 (iteratedFDerivWithin 𝕜 t.card A U) U z :=
        ((hA z hz).iteratedFDerivWithin_right hU
          (by norm_cast; omega) hz).differentiableWithinAt one_ne_zero
      have hht : DifferentiableWithinAt 𝕜 (iteratedFDerivWithin 𝕜 (m - t.card) h U) U z :=
        ((hh z hz).iteratedFDerivWithin_right hU
          (by norm_cast; omega) hz).differentiableWithinAt one_ne_zero
      exact (leibnizApplyL 𝕜 E F G t).hasFDerivWithinAt_of_bilinear hAt.hasFDerivWithinAt
        hht.hasFDerivWithinAt
    ext v
    rw [iteratedFDerivWithin_succ_apply_left, hderiv_sum, sum_apply, sum_apply]
    simp_rw [fun t : Finset (Fin m) ↦ (hterm_deriv t).fderivWithin (hU z hz)]
    simp only [add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply]
    rw [Finset.sum_add_distrib, sum_apply]
    have hsplit := ((Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∉ t)
        (fun t ↦ leibnizApply t (iteratedFDerivWithin 𝕜 t.card A U z)
          (iteratedFDerivWithin 𝕜 (m + 1 - t.card) h U z) v)).symm).trans
        (congrArg (fun S ↦
          (∑ t ∈ Finset.univ.filter (fun t : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∉ t),
            leibnizApply t (iteratedFDerivWithin 𝕜 t.card A U z)
              (iteratedFDerivWithin 𝕜 (m + 1 - t.card) h U z) v) + S)
          (Finset.sum_congr (s₂ := Finset.univ.filter
            (fun t : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ t)) (by ext t; simp)
            fun _ _ ↦ rfl))
    trans (∑ t : Finset (Fin (m + 1)),
      leibnizApply t (iteratedFDerivWithin 𝕜 t.card A U z)
        (iteratedFDerivWithin 𝕜 (m + 1 - t.card) h U z) v)
    · rw [hsplit]
      congr 1
      · refine Finset.sum_bij (fun s _ ↦ s.map (Fin.succEmb m)) (fun s _ ↦ by simp)
          (fun s₁ _ s₂ _ h ↦ Finset.map_injective (Fin.succEmb m) h) ?_ (fun s _ ↦ ?_)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨t.preimage Fin.succ (Fin.succ_injective m).injOn, Finset.mem_univ _, ?_⟩
          ext i
          induction i using Fin.cases with
          | zero => simp [ht]
          | succ j => simp
        · have hc : (s.map (Fin.succEmb m)).card = s.card := Finset.card_map _
          have hsc : s.card ≤ m := by
            have := s.card_le_univ
            simpa using this
          have hsub : m - s.card + 1 = m + 1 - (s.map (Fin.succEmb m)).card := by
            rw [hc]
            omega
          rw [leibnizApplyL_apply, leibnizApply_apply, leibnizApply_apply]
          have hA_eq : iteratedFDerivWithin 𝕜 s.card A U z ((Fin.tail v) ∘ s.orderEmbOfFin rfl) =
              iteratedFDerivWithin 𝕜 (s.map (Fin.succEmb m)).card A U z
                (v ∘ (s.map (Fin.succEmb m)).orderEmbOfFin rfl) := by
            refine iteratedFDerivWithin_congr_dim hc.symm _ _ fun i ↦ ?_
            simp only [Function.comp_apply, Fin.tail]
            rw [map_succ_orderEmb_apply s rfl i]
          have hh_eq : (fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 (m - s.card) h U) U z (v 0))
                ((Fin.tail v) ∘ sᶜ.orderEmbOfFin (complCardFin s)) =
              iteratedFDerivWithin 𝕜 (m + 1 - (s.map (Fin.succEmb m)).card) h U z
                (v ∘ (s.map (Fin.succEmb m))ᶜ.orderEmbOfFin (complCardFin _)) := by
            let w_h : Fin (m - s.card + 1) → E :=
              Fin.cons (v 0) ((Fin.tail v) ∘ sᶜ.orderEmbOfFin (complCardFin s))
            have hw_h : (fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 (m - s.card) h U) U z (v 0))
                ((Fin.tail v) ∘ sᶜ.orderEmbOfFin (complCardFin s)) =
                iteratedFDerivWithin 𝕜 (m - s.card + 1) h U z w_h := by
              rw [iteratedFDerivWithin_succ_apply_left]
              simp [w_h]
            rw [hw_h]
            refine iteratedFDerivWithin_congr_dim hsub _ _ fun i ↦ ?_
            have hcpl_card : (insert (0 : Fin (m + 1)) (sᶜ.map (Fin.succEmb m))).card =
                sᶜ.card + 1 := by
              rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
            have h1 := orderEmbOfFin_congr (map_succ_compl s) (complCardFin _) hcpl_card
              (Fin.cast hsub i)
            have h2 := insert_zero_map_succ_orderEmb_apply sᶜ hcpl_card
              (Fin.cast (congrArg (· + 1) (complCardFin s).symm) i)
            have hcast_eq : (s.map (Fin.succEmb m))ᶜ.orderEmbOfFin (complCardFin _)
                (Fin.cast hsub i) =
                Fin.cases 0 (fun j ↦ (sᶜ.orderEmbOfFin rfl j).succ)
                  (Fin.cast (congrArg (· + 1) (complCardFin s).symm) i) := by
              rw [h1]
              refine Eq.trans ?_ h2
              congr 1
            simp only [Function.comp_apply]
            rw [hcast_eq]
            induction i using Fin.cases with
            | zero => simp [w_h]
            | succ j =>
              have hsucc_cast : Fin.cast (congrArg (· + 1) (complCardFin s).symm) j.succ =
                  (Fin.cast (complCardFin s).symm j).succ := rfl
              rw [hsucc_cast, Fin.cases_succ]
              simp only [w_h, Fin.cons_succ, Function.comp_apply, Fin.tail]
              exact congrArg v
                (congrArg Fin.succ (orderEmbOfFin_congr rfl (complCardFin s) rfl j))
          rw [hA_eq, hh_eq]
      · refine Finset.sum_bij (fun s _ ↦ insert 0 (s.map (Fin.succEmb m))) (fun s _ ↦ by simp)
          (fun s₁ _ s₂ _ hs_eq ↦ ?_) ?_ (fun s _ ↦ ?_)
        · ext j
          have hmem := congrArg (fun t : Finset (Fin (m + 1)) ↦ j.succ ∈ t) hs_eq
          simpa using hmem
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨t.preimage Fin.succ (Fin.succ_injective m).injOn, Finset.mem_univ _, ?_⟩
          ext i
          induction i using Fin.cases with
          | zero => simp [ht]
          | succ j => simp
        · have hc : (insert (0 : Fin (m + 1)) (s.map (Fin.succEmb m))).card = s.card + 1 := by
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
          have hsc : s.card ≤ m := by
            have := s.card_le_univ
            simpa using this
          have hsub : m - s.card =
              m + 1 - (insert (0 : Fin (m + 1)) (s.map (Fin.succEmb m))).card := by
            rw [hc]
            omega
          rw [leibnizApplyL_apply, leibnizApply_apply, leibnizApply_apply]
          have hh_eq : iteratedFDerivWithin 𝕜 (m - s.card) h U z
                ((Fin.tail v) ∘ sᶜ.orderEmbOfFin (complCardFin s)) =
              iteratedFDerivWithin 𝕜 (m + 1 - (insert 0 (s.map (Fin.succEmb m))).card) h U z
                (v ∘ (insert 0 (s.map (Fin.succEmb m)))ᶜ.orderEmbOfFin (complCardFin _)) := by
            refine iteratedFDerivWithin_congr_dim hsub _ _ fun i ↦ ?_
            have hcpl_card : (sᶜ.map (Fin.succEmb m)).card = sᶜ.card := Finset.card_map _
            have h1 := orderEmbOfFin_congr (insert_zero_map_succ_compl s)
              (complCardFin _) hcpl_card (Fin.cast hsub i)
            have h2 := map_succ_orderEmb_apply sᶜ hcpl_card
              (Fin.cast (complCardFin s).symm i)
            have hcast_eq : (insert (0 : Fin (m + 1)) (s.map (Fin.succEmb m)))ᶜ.orderEmbOfFin
                (complCardFin _) (Fin.cast hsub i) =
                (sᶜ.orderEmbOfFin rfl (Fin.cast (complCardFin s).symm i)).succ := by
              rw [h1]
              refine Eq.trans ?_ h2
              congr 1
            simp only [Function.comp_apply, Fin.tail]
            rw [hcast_eq]
            exact congrArg v
              (congrArg Fin.succ (orderEmbOfFin_congr rfl (complCardFin s) rfl i))
          have hA_eq : (fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 s.card A U) U z (v 0))
                ((Fin.tail v) ∘ s.orderEmbOfFin rfl) =
              iteratedFDerivWithin 𝕜 (insert 0 (s.map (Fin.succEmb m))).card A U z
                (v ∘ (insert 0 (s.map (Fin.succEmb m))).orderEmbOfFin rfl) := by
            let w_A : Fin (s.card + 1) → E :=
              Fin.cons (v 0) ((Fin.tail v) ∘ s.orderEmbOfFin rfl)
            have hw_A : (fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 s.card A U) U z (v 0))
                ((Fin.tail v) ∘ s.orderEmbOfFin rfl) =
                iteratedFDerivWithin 𝕜 (s.card + 1) A U z w_A := by
              rw [iteratedFDerivWithin_succ_apply_left]
              simp [w_A]
            rw [hw_A]
            refine iteratedFDerivWithin_congr_dim hc.symm _ _ fun i ↦ ?_
            have hi := insert_zero_map_succ_orderEmb_apply s rfl i
            simp only [Function.comp_apply]
            rw [hi]
            induction i using Fin.cases with
            | zero => simp [w_A]
            | succ j => simp [w_A, Fin.tail]
          rw [hh_eq]
          exact congrArg (fun T : F →L[𝕜] G ↦ T _) hA_eq
    · rfl

/-- Exact Leibniz formula for the `k`-th iterated derivative within `s` of `y ↦ A y (h y)`. -/
theorem iteratedFDerivWithin_clm_apply {A : E → F →L[𝕜] G} {h : E → F} {s : Set E} {z : E}
    (hs : UniqueDiffOn 𝕜 s) (hz : z ∈ s) {k : ℕ}
    (hA : ContDiffWithinAt 𝕜 k A s z) (hh : ContDiffWithinAt 𝕜 k h s z) :
    iteratedFDerivWithin 𝕜 k (fun y ↦ A y (h y)) s z =
      ∑ t : Finset (Fin k),
        leibnizApply t (iteratedFDerivWithin 𝕜 t.card A s z)
          (iteratedFDerivWithin 𝕜 (k - t.card) h s z) := by
  obtain ⟨uA, huAo, hzuA, hAu⟩ := hA.contDiffOn' le_rfl (by simp)
  obtain ⟨uh, huho, hzuh, hhu⟩ := hh.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem hz] at hAu hhu
  let u := uA ∩ uh
  have huo : IsOpen u := huAo.inter huho
  have hzu : z ∈ u := ⟨hzuA, hzuh⟩
  rw [← iteratedFDerivWithin_inter_open huo hzu]
  have hres := iteratedFDerivWithin_clm_apply_on (hs.inter huo)
    (hAu.mono (Set.inter_subset_inter_right s Set.inter_subset_left))
    (hhu.mono (Set.inter_subset_inter_right s Set.inter_subset_right))
    k le_rfl z ⟨hz, hzu⟩
  rw [hres]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [iteratedFDerivWithin_inter_open huo hzu, iteratedFDerivWithin_inter_open huo hzu]

/-- Order-`≤ m` Faà di Bruno pullback operator sending an ambient jet `v` on `E` along a truncated
formal multilinear series `p : ∀ r : Fin (m + 1), E' [×r]→L[𝕜] E` to an ambient jet on `E'`. -/
def taylorPullbackCLM {m : ℕ} (p : ∀ r : Fin (m + 1), E' [×r.1]→L[𝕜] E) :
    (∀ k : Fin (m + 1), E [×k.1]→L[𝕜] F) →L[𝕜] (∀ k : Fin (m + 1), E' [×k.1]→L[𝕜] F) :=
  ContinuousLinearMap.pi fun k ↦
    if hk : k.1 = 0 then
      (ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E' F
        (finCongr hk.symm)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((continuousMultilinearCurryFin0 𝕜 E' F).symm.toContinuousLinearEquiv
            |>.toContinuousLinearMap.comp
          ((continuousMultilinearCurryFin0 𝕜 E F).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)))))
    else
      ∑ c : OrderedFinpartition k.1,
        ((c.compAlongOrderedFinpartitionL 𝕜 E' E F).flipMultilinear fun j ↦
          p ⟨c.partSize j,
            Nat.lt_succ_of_le ((c.partSize_le j).trans (Nat.le_of_lt_succ k.2))⟩).comp
          (ContinuousLinearMap.proj (R := 𝕜)
            (φ := fun j : Fin (m + 1) ↦ E [×j.1]→L[𝕜] F)
            ⟨c.length, Nat.lt_succ_of_le (c.length_le.trans (Nat.le_of_lt_succ k.2))⟩)

/-- Zeroth-order evaluation formula for `taylorPullbackCLM`. -/
theorem taylorPullbackCLM_zero {m : ℕ} (p : ∀ r : Fin (m + 1), E' [×r.1]→L[𝕜] E)
    (v : ∀ k : Fin (m + 1), E [×k.1]→L[𝕜] F) (w : Fin 0 → E') :
    taylorPullbackCLM p v 0 w =
      v 0 0 := by
  change ((ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E' F
      (finCongr rfl)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((continuousMultilinearCurryFin0 𝕜 E' F).symm.toContinuousLinearEquiv
          |>.toContinuousLinearMap.comp
        ((continuousMultilinearCurryFin0 𝕜 E F).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)))))) v w = _
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    continuousMultilinearCurryFin0_symm_apply, continuousMultilinearCurryFin0_apply]
  exact congrArg (v ⟨0, Nat.zero_lt_succ m⟩) (Subsingleton.elim _ _)

/-- Positive-order Faà di Bruno expansion formula for `taylorPullbackCLM`. -/
theorem taylorPullbackCLM_pos {m : ℕ} (p : ∀ r : Fin (m + 1), E' [×r.1]→L[𝕜] E)
    (v : ∀ k : Fin (m + 1), E [×k.1]→L[𝕜] F) (k : Fin (m + 1)) (hk : k.1 ≠ 0) :
    taylorPullbackCLM p v k =
      ∑ c : OrderedFinpartition k.1,
        c.compAlongOrderedFinpartition
          (v ⟨c.length, Nat.lt_succ_of_le (c.length_le.trans (Nat.le_of_lt_succ k.2))⟩)
          (fun j ↦ p ⟨c.partSize j,
            Nat.lt_succ_of_le ((c.partSize_le j).trans (Nat.le_of_lt_succ k.2))⟩) := by
  rw [taylorPullbackCLM, ContinuousLinearMap.pi_apply, dite_eq_right (fun h ↦ absurd h hk)]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

private def piLinearMapL {ι : Type*} [Fintype ι]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Y : ι → Type*) [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)] :
    (∀ i, X →L[𝕜] Y i) →L[𝕜] (X →L[𝕜] ∀ i, Y i) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ContinuousLinearMap.pi f
      map_add' := fun f g ↦ by ext x i; simp
      map_smul' := fun c f ↦ by ext x i; simp }
    1
    fun f ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [one_mul, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg x))]
      intro i
      exact ((f i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (norm_le_pi_norm f i) (norm_nonneg x))

variable (F) in
/-- Smoothness of `x ↦ taylorPullbackCLM (p x)` when each positive-order piece `p · r` is `C^n`. -/
theorem contDiffOn_taylorPullbackCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {n : ℕ∞ω} {m : ℕ} {U : Set X}
    {p : X → ∀ r : Fin (m + 1), E' [×r.1]→L[𝕜] E}
    (hp : ∀ r : Fin (m + 1), r.1 ≠ 0 → ContDiffOn 𝕜 n (fun x ↦ p x r) U) :
    ContDiffOn 𝕜 n (fun x ↦ taylorPullbackCLM (F := F) (p x)) U := by
  let L_pi := piLinearMapL (𝕜 := 𝕜) (∀ j : Fin (m + 1), E [×j.1]→L[𝕜] F)
    (fun k : Fin (m + 1) ↦ E' [×k.1]→L[𝕜] F)
  have hfun : (fun x ↦ taylorPullbackCLM (F := F) (p x)) = fun x ↦ L_pi fun k ↦
      if hk : k.1 = 0 then
        (ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E' F
          (finCongr hk.symm)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((continuousMultilinearCurryFin0 𝕜 E' F).symm.toContinuousLinearEquiv
              |>.toContinuousLinearMap.comp
            ((continuousMultilinearCurryFin0 𝕜 E F).toContinuousLinearEquiv.toContinuousLinearMap
                |>.comp (ContinuousLinearMap.proj (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)))))
      else
        ∑ c : OrderedFinpartition k.1,
          ((c.compAlongOrderedFinpartitionL 𝕜 E' E F).flipMultilinear fun j ↦
            p x ⟨c.partSize j, Nat.lt_succ_of_le
              ((c.partSize_le j).trans (Nat.le_of_lt_succ k.2))⟩).comp
            (ContinuousLinearMap.proj (R := 𝕜)
              (φ := fun j : Fin (m + 1) ↦ E [×j.1]→L[𝕜] F)
              ⟨c.length, Nat.lt_succ_of_le (c.length_le.trans (Nat.le_of_lt_succ k.2))⟩) :=
    rfl
  rw [hfun]
  refine L_pi.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k ↦ ?_)
  by_cases hk : k.1 = 0
  · simp only [hk, ↓reduceDIte]
    exact contDiffOn_const
  · simp only [hk, ↓reduceDIte]
    refine ContDiffOn.sum fun c _ ↦ ?_
    let pr : (∀ j : Fin (m + 1), E [×j.1]→L[𝕜] F) →L[𝕜] E [×c.length]→L[𝕜] F :=
      ContinuousLinearMap.proj (R := 𝕜) (φ := fun j : Fin (m + 1) ↦ E [×j.1]→L[𝕜] F)
        ⟨c.length, Nat.lt_succ_of_le (c.length_le.trans (Nat.le_of_lt_succ k.2))⟩
    let preR : ((E [×c.length]→L[𝕜] F) →L[𝕜] E' [×k.1]→L[𝕜] F) →L[𝕜]
        ((∀ j : Fin (m + 1), E [×j.1]→L[𝕜] F) →L[𝕜] E' [×k.1]→L[𝕜] F) :=
      (ContinuousLinearMap.compL 𝕜 (∀ j : Fin (m + 1), E [×j.1]→L[𝕜] F)
        (E [×c.length]→L[𝕜] F) (E' [×k.1]→L[𝕜] F)).flip pr
    let fl := (ContinuousLinearMap.flipMultilinearEquiv 𝕜
      (fun j : Fin c.length ↦ E' [×c.partSize j]→L[𝕜] E)
      (E [×c.length]→L[𝕜] F) (E' [×k.1]→L[𝕜] F))
      (c.compAlongOrderedFinpartitionL 𝕜 E' E F)
    refine preR.contDiff.comp_contDiffOn (fl.contDiff.comp_contDiffOn ?_)
    exact contDiffOn_pi.mpr fun j ↦
      hp ⟨c.partSize j, Nat.lt_succ_of_le ((c.partSize_le j).trans (Nat.le_of_lt_succ k.2))⟩
        (c.partSize_pos j).ne'

/-- Combined Leibniz and Faà di Bruno jet pullback operator on ambient order-`≤ m` jets,
parametrized by the derivatives `gJet` of a linear transition family and the derivatives `p`
of a base coordinate map. -/
def jetPullbackAmbient {m : ℕ}
    (gJet : ∀ r : Fin (m + 1), E' [×r.1]→L[𝕜] (F →L[𝕜] G))
    (p : ∀ r : Fin (m + 1), E' [×r.1]→L[𝕜] E) :
    (∀ k : Fin (m + 1), E [×k.1]→L[𝕜] F) →L[𝕜] (∀ k : Fin (m + 1), E' [×k.1]→L[𝕜] G) :=
  (ContinuousLinearMap.pi fun k ↦
    ∑ t : Finset (Fin k.1),
      (leibnizApplyL 𝕜 E' F G t
        (gJet ⟨t.card, Nat.lt_succ_of_le
          ((by simpa using t.card_le_univ : t.card ≤ k.1).trans
            (Nat.le_of_lt_succ k.2))⟩)).comp
        (ContinuousLinearMap.proj (R := 𝕜)
          (φ := fun j : Fin (m + 1) ↦ E' [×j.1]→L[𝕜] F)
          ⟨k.1 - t.card, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ k.2))⟩)).comp
    (taylorPullbackCLM p)

/-- Smoothness of `x ↦ jetPullbackAmbient (gJet x) (p x)` when `gJet` and positive-order pieces
of `p` are `C^n`. -/
theorem contDiffOn_jetPullbackAmbient {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {n : ℕ∞ω} {m : ℕ} {U : Set X}
    {gJet : X → ∀ r : Fin (m + 1), E' [×r.1]→L[𝕜] (F →L[𝕜] G)}
    {p : X → ∀ r : Fin (m + 1), E' [×r.1]→L[𝕜] E}
    (hg : ∀ r : Fin (m + 1), ContDiffOn 𝕜 n (fun x ↦ gJet x r) U)
    (hp : ∀ r : Fin (m + 1), r.1 ≠ 0 → ContDiffOn 𝕜 n (fun x ↦ p x r) U) :
    ContDiffOn 𝕜 n (fun x ↦ jetPullbackAmbient (gJet x) (p x)) U := by
  let L_pi := piLinearMapL (𝕜 := 𝕜) (∀ j : Fin (m + 1), E' [×j.1]→L[𝕜] F)
    (fun k : Fin (m + 1) ↦ E' [×k.1]→L[𝕜] G)
  have hL : ContDiffOn 𝕜 n (fun x ↦ L_pi fun k ↦
      ∑ t : Finset (Fin k.1),
        (leibnizApplyL 𝕜 E' F G t
          (gJet x ⟨t.card, Nat.lt_succ_of_le
            ((by simpa using t.card_le_univ : t.card ≤ k.1).trans
              (Nat.le_of_lt_succ k.2))⟩)).comp
          (ContinuousLinearMap.proj (R := 𝕜)
            (φ := fun j : Fin (m + 1) ↦ E' [×j.1]→L[𝕜] F)
            ⟨k.1 - t.card, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans
              (Nat.le_of_lt_succ k.2))⟩)) U := by
    refine L_pi.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k ↦ ?_)
    refine ContDiffOn.sum fun t _ ↦ ?_
    let pr : (∀ j : Fin (m + 1), E' [×j.1]→L[𝕜] F) →L[𝕜] E' [×k.1 - t.card]→L[𝕜] F :=
      ContinuousLinearMap.proj (R := 𝕜) (φ := fun j : Fin (m + 1) ↦ E' [×j.1]→L[𝕜] F)
        ⟨k.1 - t.card, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ k.2))⟩
    let preR : ((E' [×k.1 - t.card]→L[𝕜] F) →L[𝕜] E' [×k.1]→L[𝕜] G) →L[𝕜]
        ((∀ j : Fin (m + 1), E' [×j.1]→L[𝕜] F) →L[𝕜] E' [×k.1]→L[𝕜] G) :=
      (ContinuousLinearMap.compL 𝕜 (∀ j : Fin (m + 1), E' [×j.1]→L[𝕜] F)
        (E' [×k.1 - t.card]→L[𝕜] F) (E' [×k.1]→L[𝕜] G)).flip pr
    refine preR.contDiff.comp_contDiffOn ((leibnizApplyL 𝕜 E' F G t).contDiff.comp_contDiffOn ?_)
    exact hg ⟨t.card, Nat.lt_succ_of_le
      ((by simpa using t.card_le_univ : t.card ≤ k.1).trans (Nat.le_of_lt_succ k.2))⟩
  exact hL.clm_comp (contDiffOn_taylorPullbackCLM F hp)

/-- Exact Leibniz + Faà di Bruno jet formula for `z ↦ A z (h (τ z))` within `s` at `z₀ ∈ s`. -/
theorem iteratedFDerivWithin_clm_apply_comp {A : E' → F →L[𝕜] G} {h : E → F} {τ : E' → E}
    {s : Set E'} {t : Set E} {z₀ : E'} {m : ℕ}
    (hs : UniqueDiffOn 𝕜 s) (ht : UniqueDiffOn 𝕜 t) (hz₀ : z₀ ∈ s) (hst : MapsTo τ s t)
    (hA : ContDiffWithinAt 𝕜 m A s z₀) (hh : ContDiffWithinAt 𝕜 m h t (τ z₀))
    (hτ : ContDiffWithinAt 𝕜 m τ s z₀) (k : Fin (m + 1)) :
    iteratedFDerivWithin 𝕜 k.1 (fun z ↦ A z (h (τ z))) s z₀ =
      jetPullbackAmbient
        (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1 A s z₀)
        (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1 τ s z₀)
        (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1 h t (τ z₀)) k := by
  have hk_le : (k.1 : ℕ∞ω) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hhτ : ContDiffWithinAt 𝕜 k.1 (fun z ↦ h (τ z)) s z₀ :=
    (hh.of_le hk_le).comp z₀ (hτ.of_le hk_le) hst
  have hleib := iteratedFDerivWithin_clm_apply hs hz₀ (hA.of_le hk_le) hhτ
  rw [hleib]
  simp only [jetPullbackAmbient, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    sum_apply, leibnizApplyL_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  have hsub_le : ((k.1 - u.card : ℕ) : ℕ∞ω) ≤ m := by
    exact_mod_cast (Nat.sub_le k.1 u.card).trans (Nat.le_of_lt_succ k.2)
  by_cases hzero : k.1 - u.card = 0
  · suffices ∀ (q : Fin (m + 1)) (hq0 : q.1 = 0),
        iteratedFDerivWithin 𝕜 q.1 (fun z ↦ h (τ z)) s z₀ =
          taylorPullbackCLM (fun r ↦ iteratedFDerivWithin 𝕜 r.1 τ s z₀)
            (fun r ↦ iteratedFDerivWithin 𝕜 r.1 h t (τ z₀)) q by
      exact this ⟨k.1 - u.card,
        Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ k.2))⟩ hzero
    intro q hq0
    have hq_eq : q = 0 := Fin.ext hq0
    subst hq_eq
    ext w
    erw [taylorPullbackCLM_zero]
    rfl
  · rw [taylorPullbackCLM_pos _ _ _ hzero]
    exact iteratedFDerivWithin_comp hh hτ ht hs hz₀ hst hsub_le

end LeibnizAndCoordOps

end PaperLib.Manifold
