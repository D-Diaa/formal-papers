/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorSplit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wreath Double-Complex Acyclicity, Harmonic Tensor Basis, and Free `C_p`-Orbit Killing

Building on `WreathTensorSplit`, this module establishes:
1. Strict `C_p`-equivariance of `tensorBarProj` (`tensorBarProj_cycActCochain`) and double-complex
   acyclicity of `ker wreathBarProj` (`ker_wreathBarProj_acyclic`).
2. Orthonormal harmonic tensor basis expansion (`tensorBarProj_eq_sum_pureBasis`,
   `basisCoeff_pureBasisCochain`) and `C_p`-action on tuples (`cycActCochain_pureBasisCochain`).
3. Free `C_p`-orbit cohomology killing (`exists_free_preimage`) on non-constant tuples (`p` prime).
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorSplit
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathOrbitKill

/-! ### Section 1: `C_p`-Action on Cochains and Wreath Double-Complex Acyclicity -/

section CycAction

variable (k H : Type) [Field k]

/-- Left `C_p`-action on `TensorBarIdx H p m → k` with Koszul signs
(`\label{def:sct-wcd-caction}`). -/
@[expose] def cycActCochain {p : ℕ} [NeZero p] (m : ℕ) (c : Cyc p) :
    (TensorBarIdx H p m → k) →ₗ[k] (TensorBarIdx H p m → k) where
  toFun f x := (cycActSign c⁻¹ x.deg : k) * f (cycActBar c⁻¹ x)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma cycActCochain_one {p : ℕ} [NeZero p] (m : ℕ) (f : TensorBarIdx H p m → k) :
    cycActCochain k H m 1 f = f := by
  funext x
  simp [cycActCochain, cycActSign_one, cycActBar_one]

lemma cycActCochain_mul {p : ℕ} [NeZero p] (m : ℕ) (c₁ c₂ : Cyc p)
    (f : TensorBarIdx H p m → k) :
    cycActCochain k H m (c₁ * c₂) f =
      cycActCochain k H m c₁ (cycActCochain k H m c₂ f) := by
  funext x
  dsimp only [cycActCochain, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_inv_rev, cycActBar_mul, cycActSign_mul, Int.cast_mul, ← cycActBar_deg]
  ring

/-- Reindex a cochain along equal total degrees `m₁ = m₂`. -/
@[expose] def reindexBar {p m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (TensorBarIdx H p m₁ → k) →ₗ[k] (TensorBarIdx H p m₂ → k) where
  toFun f x := f ⟨x.deg, x.sum_deg.trans h.symm, x.tuple⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem reindexBar_apply {p m₁ m₂ : ℕ} (h : m₁ = m₂) (f : TensorBarIdx H p m₁ → k)
    (x : TensorBarIdx H p m₂) :
    reindexBar k H h f x = f ⟨x.deg, x.sum_deg.trans h.symm, x.tuple⟩ := rfl

lemma reindexBar_cycActCochain {p m₁ m₂ : ℕ} [NeZero p] (h : m₁ = m₂) (c : Cyc p)
    (f : TensorBarIdx H p m₁ → k) :
    reindexBar k H h (cycActCochain k H m₁ c f) =
      cycActCochain k H m₂ c (reindexBar k H h f) := by
  subst h; rfl

end CycAction

section WreathDoubleComplex

variable (k H : Type) [Field k] [Group H]

omit [Group H] in
/-- Horizontal differential written via `cycActCochain`. -/
lemma wreathCochainDiffH_eq_cycAct {p : ℕ} [NeZero p] (d : ℕ)
    (f : ∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) (r : Fin (d + 1)) :
    wreathCochainDiffH k H p d f r.succ =
      reindexBar k H (Nat.succ_sub_succ_eq_sub d r.val).symm
        (if Odd (r.val + 1) then
          cycActCochain k H (d - r.val) (cycGen p) (f r) - f r
        else
          ∑ c : Cyc p, cycActCochain k H (d - r.val) c (f r)) := by
  funext x
  rw [wreathCochainDiffH_apply]; dsimp only [reindexBar, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.cases_succ]
  split_ifs
  · rfl
  · rw [Finset.sum_apply]; rfl

/-- Total differential on the `wreathCochainEquiv` model. -/
@[expose] def wreathCochainDiff {p : ℕ} [NeZero p] (d : ℕ) :
    (∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) →ₗ[k]
      (∀ s : Fin (d + 2), TensorBarIdx H p (d + 1 - s.val) → k) :=
  wreathCochainDiffH k H p d + wreathCochainDiffV k H p d

variable [Fintype H]

lemma reindexBar_tensorBarProj {p m₁ m₂ : ℕ} (h : m₁ = m₂) (f : TensorBarIdx H p m₁ → k) :
    reindexBar k H h (tensorBarProj k H p m₁ f) =
      tensorBarProj k H p m₂ (reindexBar k H h f) := by
  subst h; rfl

/-- `tensorBarProj` is strictly `C_p`-equivariant (`\label{thm:sct-wcd-proj-equiv}`). -/
theorem tensorBarProj_cycActCochain {p : ℕ} [NeZero p] (m : ℕ) (c : Cyc p)
    (f : TensorBarIdx H p m → k) :
    tensorBarProj k H p m (cycActCochain k H m c f) =
      cycActCochain k H m c (tensorBarProj k H p m f) := by
  classical
  have hshift : ∀ (g : TensorBarIdx H p m → k) (x : TensorBarIdx H p m),
      tensorBarProj k H p m (fun y ↦ g (shiftBarIdx (NeZero.pos p) y)) x =
        tensorBarProj k H p m g (shiftBarIdx (NeZero.pos p) x) := by
    intro g x
    change ∑ t : (∀ i : Fin p, Fin (x.deg i) → H),
        g (shiftBarIdx (NeZero.pos p) ⟨x.deg, x.sum_deg, t⟩) *
          ∏ i : Fin p, harmProj k H (x.deg i) (Pi.single (t i) 1) (x.tuple i) =
      ∑ u : (∀ i : Fin p, Fin ((shiftBarIdx (NeZero.pos p) x).deg i) → H),
        g ⟨(shiftBarIdx (NeZero.pos p) x).deg, (shiftBarIdx (NeZero.pos p) x).sum_deg, u⟩ *
          ∏ i : Fin p, harmProj k H ((shiftBarIdx (NeZero.pos p) x).deg i)
            (Pi.single (u i) 1) ((shiftBarIdx (NeZero.pos p) x).tuple i)
    let e : Fin p ≃ Fin p :=
      ⟨shiftIdx (NeZero.pos p), shiftIdxInv (NeZero.pos p),
        shiftIdxInv_inv (NeZero.pos p), shiftIdx_inv (NeZero.pos p)⟩
    let eqT : (∀ i : Fin p, Fin (x.deg i) → H) ≃
        (∀ i : Fin p, Fin ((shiftBarIdx (NeZero.pos p) x).deg i) → H) :=
      { toFun := fun t i ↦ t (shiftIdx (NeZero.pos p) i)
        invFun := fun u i ↦ cast
          (congrArg (fun j ↦ Fin (x.deg j) → H) (shiftIdx_inv (NeZero.pos p) i))
          (u (shiftIdxInv (NeZero.pos p) i))
        left_inv := fun t ↦ funext fun i ↦ by
          have hgen : ∀ (j : Fin p) (hj : j = i),
              cast (congrArg (fun l ↦ Fin (x.deg l) → H) hj) (t j) = t i := by
            rintro _ rfl; rfl
          exact hgen _ (shiftIdx_inv (NeZero.pos p) i)
        right_inv := fun u ↦ funext fun i ↦ by
          have hgen : ∀ (j : Fin p) (hj : j = i)
              (h2 : shiftIdx (NeZero.pos p) j = shiftIdx (NeZero.pos p) i),
              cast (congrArg (fun l ↦ Fin (x.deg l) → H) h2) (u j) = u i := by
            rintro _ rfl _; rfl
          exact hgen _ (shiftIdxInv_inv (NeZero.pos p) i)
            (shiftIdx_inv (NeZero.pos p) (shiftIdx (NeZero.pos p) i)) }
    refine Fintype.sum_equiv eqT _ _ fun t ↦ ?_
    exact congrArg (g (shiftBarIdx (NeZero.pos p) ⟨x.deg, x.sum_deg, t⟩) * ·)
      (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  have hpow : ∀ (n : ℕ) (g : TensorBarIdx H p m → k) (x : TensorBarIdx H p m),
      tensorBarProj k H p m (fun y ↦ g (shiftBarIdxPow (NeZero.pos p) n y)) x =
        tensorBarProj k H p m g (shiftBarIdxPow (NeZero.pos p) n x) := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro g x
      change tensorBarProj k H p m
        (fun y ↦ g (shiftBarIdx (NeZero.pos p) (shiftBarIdxPow (NeZero.pos p) n y))) x = _
      exact (ih (fun y ↦ g (shiftBarIdx (NeZero.pos p) y)) x).trans
        (hshift g (shiftBarIdxPow (NeZero.pos p) n x))
  funext x
  dsimp only [cycActCochain, LinearMap.coe_mk, AddHom.coe_mk]
  have hconst : tensorBarProj k H p m
      (fun y ↦ (cycActSign c⁻¹ y.deg : k) * f (cycActBar c⁻¹ y)) x =
      (cycActSign c⁻¹ x.deg : k) *
        tensorBarProj k H p m (fun y ↦ f (cycActBar c⁻¹ y)) x := by
    change ∑ t : (∀ i : Fin p, Fin (x.deg i) → H),
        ((cycActSign c⁻¹ x.deg : k) * f (cycActBar c⁻¹ ⟨x.deg, x.sum_deg, t⟩)) *
          ∏ i : Fin p, harmProj k H (x.deg i) (Pi.single (t i) 1) (x.tuple i) =
      (cycActSign c⁻¹ x.deg : k) *
        ∑ t : (∀ i : Fin p, Fin (x.deg i) → H),
          f (cycActBar c⁻¹ ⟨x.deg, x.sum_deg, t⟩) *
            ∏ i : Fin p, harmProj k H (x.deg i) (Pi.single (t i) 1) (x.tuple i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hconst]
  exact congrArg ((cycActSign c⁻¹ x.deg : k) * ·)
    (hpow (Multiplicative.toAdd c⁻¹).val f x)

/-- Degreewise projection `P_W(f) r = tensorBarProj (f r)` on wreath cochains. -/
@[expose] def wreathBarProj {p : ℕ} (d : ℕ) :
    (∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) →ₗ[k]
      (∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) where
  toFun f r := tensorBarProj k H p (d - r.val) (f r)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c f := funext fun r ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

@[simp] theorem wreathBarProj_apply {p : ℕ} (d : ℕ)
    (f : ∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) (r : Fin (d + 1)) :
    wreathBarProj k H d f r = tensorBarProj k H p (d - r.val) (f r) := rfl

lemma wreathCochainDiffH_wreathBarProj {p : ℕ} [NeZero p] (d : ℕ)
    (f : ∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) :
    wreathCochainDiffH k H p d (wreathBarProj k H d f) =
      wreathBarProj k H (d + 1) (wreathCochainDiffH k H p d f) := by
  funext s
  refine Fin.cases ?_ ?_ s
  · change (0 : TensorBarIdx H p (d + 1 - 0) → k) = tensorBarProj k H p (d + 1 - 0) 0
    exact (map_zero _).symm
  · intro r
    rw [wreathCochainDiffH_eq_cycAct]
    dsimp only [wreathBarProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [wreathCochainDiffH_eq_cycAct, ← reindexBar_tensorBarProj]
    congr 1
    split_ifs
    · rw [map_sub, tensorBarProj_cycActCochain]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ (tensorBarProj_cycActCochain k H _ c (f r)).symm

lemma wreathCochainDiffV_wreathBarProj {p : ℕ} (d : ℕ)
    (f : ∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) :
    wreathCochainDiffV k H p d (wreathBarProj k H d f) = 0 := by
  funext s
  refine Fin.lastCases ?_ ?_ s
  · funext x; rw [wreathCochainDiffV_apply, Fin.lastCases_last]; rfl
  · intro r
    funext x
    rw [wreathCochainDiffV_apply]
    dsimp only [wreathBarProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [Fin.lastCases_castSucc, diff_comp_tensorBarProj, Pi.zero_apply, mul_zero]

lemma wreathBarProj_wreathCochainDiffV {p : ℕ} (d : ℕ)
    (f : ∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) :
    wreathBarProj k H (d + 1) (wreathCochainDiffV k H p d f) = 0 := by
  funext s
  refine Fin.lastCases ?_ ?_ s
  · rw [wreathBarProj_apply,
      show wreathCochainDiffV k H p d f (Fin.last (d + 1)) = 0 from
        funext fun x ↦ by rw [wreathCochainDiffV_apply, Fin.lastCases_last]; rfl]
    exact map_zero _
  · intro r
    dsimp only [wreathBarProj, LinearMap.coe_mk, AddHom.coe_mk]
    have hsub : d + 1 - r.castSucc.val = d - r.val + 1 := Nat.succ_sub (Nat.le_of_lt_succ r.2)
    have hEq : ∀ (n : ℕ) (hn : d - r.val + 1 = n) (g : TensorBarIdx H p n → k),
        (∀ y : TensorBarIdx H p n, g y = (-1 : k) ^ r.val *
          tensorBarCochainDiff k H p (d - r.val) (f r)
            ⟨y.deg, y.sum_deg.trans hn.symm, y.tuple⟩) →
        tensorBarProj k H p n g = 0 := by
      rintro _ rfl g hg
      have hg' : g = (-1 : k) ^ r.val • tensorBarCochainDiff k H p (d - r.val) (f r) :=
        funext fun y ↦ hg y
      rw [hg', map_smul, tensorBarProj_comp_diff, smul_zero]
    exact hEq (d + 1 - r.castSucc.val) hsub.symm (wreathCochainDiffV k H p d f r.castSucc)
      fun y ↦ by
        rw [wreathCochainDiffV_apply]
        rw [Fin.lastCases_castSucc]

/-- **Double-Complex Acyclicity of `ker wreathBarProj`**: every wreath cocycle `δ` of degree `d`
satisfying `wreathBarProj d δ = 0` is a coboundary (`0` when `d = 0`, `wreathCochainDiff g = δ`
when `d = m + 1`) (`\label{thm:sct-wcd-ker-acyclic}`). -/
theorem ker_wreathBarProj_acyclic {p : ℕ} [NeZero p] :
    (∀ δ : ∀ r : Fin 1, TensorBarIdx H p (0 - r.val) → k,
      wreathCochainDiff k H 0 δ = 0 → wreathBarProj k H 0 δ = 0 → δ = 0) ∧
    (∀ (m : ℕ) (δ : ∀ r : Fin (m + 2), TensorBarIdx H p (m + 1 - r.val) → k),
      wreathCochainDiff k H (m + 1) δ = 0 → wreathBarProj k H (m + 1) δ = 0 →
      ∃ g : ∀ r : Fin (m + 1), TensorBarIdx H p (m - r.val) → k,
        wreathCochainDiff k H m g = δ) := by
  constructor
  · intro δ hcoc hker
    funext r
    obtain rfl : r = 0 := Fin.eq_zero r
    have hdv0 : tensorBarCochainDiff k H p 0 (δ 0) = 0 := by
      have h0 := congrFun hcoc (0 : Fin 2)
      have hh0 : wreathCochainDiffH k H p 0 δ 0 = 0 := rfl
      have hv0 : wreathCochainDiffV k H p 0 δ 0 = tensorBarCochainDiff k H p 0 (δ 0) := by
        funext x
        change (-1 : k) ^ 0 * tensorBarCochainDiff k H p 0 (δ 0) x = _
        simp
      have hsum : wreathCochainDiffV k H p 0 δ 0 = 0 := by
        have h0' : wreathCochainDiffH k H p 0 δ 0 + wreathCochainDiffV k H p 0 δ 0 = 0 := h0
        rw [hh0] at h0'
        exact (zero_add _).symm.trans h0'
      exact hv0.symm.trans hsum
    have hker0 : tensorBarProj k H p 0 (δ 0) = 0 := congrFun hker 0
    have hhom := tensorBarHomotopy_diff_zero k H p (δ 0)
    rw [hdv0, map_zero, hker0, sub_zero] at hhom
    exact hhom.symm
  · intro m
    have hind : ∀ (t : ℕ), t ≤ m + 2 →
        ∀ (δ : ∀ r : Fin (m + 2), TensorBarIdx H p (m + 1 - r.val) → k),
        wreathCochainDiff k H (m + 1) δ = 0 → wreathBarProj k H (m + 1) δ = 0 →
        (∀ r : Fin (m + 2), r.val < m + 2 - t → δ r = 0) →
        ∃ g : ∀ r : Fin (m + 1), TensorBarIdx H p (m - r.val) → k,
          wreathCochainDiff k H m g = δ := by
      intro t
      induction t with
      | zero =>
        intro _ δ _ _ hvan
        refine ⟨0, ?_⟩
        rw [map_zero]; symm; funext r
        exact hvan r (by simp)
      | succ t ih =>
        intro ht δ hcoc hker hvan
        let r₀ : Fin (m + 2) := ⟨m + 1 - t, by omega⟩
        have hh_zero : wreathCochainDiffH k H p (m + 1) δ r₀.castSucc = 0 := by
          by_cases hr0 : r₀.val = 0
          · have hr_eq : r₀ = 0 := Fin.ext hr0
            rw [hr_eq]; rfl
          · have hrlt : r₀.val - 1 < m + 2 := by have := r₀.isLt; omega
            have hrc : r₀.castSucc = (⟨r₀.val - 1, hrlt⟩ : Fin (m + 2)).succ :=
              Fin.ext (by change r₀.val = (r₀.val - 1) + 1; omega)
            rw [hrc, wreathCochainDiffH_eq_cycAct]
            have hδ0 : δ ⟨r₀.val - 1, hrlt⟩ = 0 :=
              hvan ⟨r₀.val - 1, hrlt⟩ (by
                change r₀.val - 1 < m + 2 - (t + 1)
                have : r₀.val = m + 1 - t := rfl; omega)
            rw [hδ0]
            split_ifs <;> simp
        have hv_zero : wreathCochainDiffV k H p (m + 1) δ r₀.castSucc = 0 := by
          have h0 : wreathCochainDiffH k H p (m + 1) δ r₀.castSucc +
              wreathCochainDiffV k H p (m + 1) δ r₀.castSucc = 0 := congrFun hcoc r₀.castSucc
          rw [hh_zero, zero_add] at h0; exact h0
        have hdv_zero : tensorBarCochainDiff k H p (m + 1 - r₀.val) (δ r₀) = 0 := by
          funext y
          have hsub : m + 2 - r₀.castSucc.val = m + 1 - r₀.val + 1 :=
            Nat.succ_sub (Nat.le_of_lt_succ r₀.2)
          have hv := congrFun hv_zero ⟨y.deg, y.sum_deg.trans hsub.symm, y.tuple⟩
          rw [wreathCochainDiffV_apply] at hv; dsimp only [Pi.zero_apply] at hv
          rw [Fin.lastCases_castSucc] at hv
          have h1 := congrArg ((-1 : k) ^ r₀.val * ·) hv
          rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul,
            mul_zero] at h1
          exact h1
        by_cases ht0 : t = 0
        · have hdeg0 : m + 1 - r₀.val = 0 := by dsimp [r₀]; omega
          have hker_r0 : tensorBarProj k H p (m + 1 - r₀.val) (δ r₀) = 0 := congrFun hker r₀
          have hδr0 : δ r₀ = 0 := by
            have hgen : ∀ (n : ℕ) (hn : n = 0) (v : TensorBarIdx H p n → k),
                tensorBarCochainDiff k H p n v = 0 → tensorBarProj k H p n v = 0 → v = 0 := by
              rintro _ rfl v hdv hpv
              have hh := tensorBarHomotopy_diff_zero k H p v
              rw [hdv, map_zero, hpv, sub_zero] at hh
              exact hh.symm
            exact hgen (m + 1 - r₀.val) hdeg0 (δ r₀) hdv_zero hker_r0
          exact ih (by omega) δ hcoc hker fun r hr ↦ by
            by_cases hlt : r.val < m + 2 - (t + 1)
            · exact hvan r hlt
            · have heq : r = r₀ := Fin.ext (by dsimp [r₀]; omega)
              rw [heq]; exact hδr0
        · let r₀' : Fin (m + 1) := ⟨r₀.val, by dsimp [r₀]; omega⟩
          have hsub : m + 1 - r₀.val = (m - r₀'.val) + 1 := by dsimp [r₀', r₀]; omega
          let u₀ : TensorBarIdx H p (m - r₀'.val) → k :=
            (-1 : k) ^ r₀'.val •
              tensorBarHomotopy k H p (m - r₀'.val)
                (fun y ↦ δ r₀ ⟨y.deg, y.sum_deg.trans hsub.symm, y.tuple⟩)
          let g : ∀ r : Fin (m + 1), TensorBarIdx H p (m - r.val) → k :=
            fun r ↦ if hr : r = r₀' then hr ▸ u₀ else 0
          have hg_ker : wreathBarProj k H m g = 0 := by
            funext r
            dsimp only [wreathBarProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, g]
            split_ifs with hr
            · subst hr; dsimp only [u₀]
              rw [map_smul, tensorBarProj_comp_homotopy, smul_zero]
            · exact map_zero _
          have hdg_ker : wreathBarProj k H (m + 1) (wreathCochainDiff k H m g) = 0 := by
            change wreathBarProj k H (m + 1)
              (wreathCochainDiffH k H p m g + wreathCochainDiffV k H p m g) = 0
            rw [map_add, ← wreathCochainDiffH_wreathBarProj, hg_ker, map_zero,
              wreathBarProj_wreathCochainDiffV, add_zero]
          have hdg_coc : wreathCochainDiff k H (m + 1) (wreathCochainDiff k H m g) = 0 := by
            let P := (wreathResolution k H p).complex.linearYonedaObj k
              (Rep.trivial k (WreathCyc H p) k)
            have h1 := wreathCochainEquiv_d k H p m ((wreathCochainEquiv k H p m).symm g)
            have h2 := wreathCochainEquiv_d k H p (m + 1)
              (P.d m (m + 1) ((wreathCochainEquiv k H p m).symm g))
            rw [LinearEquiv.apply_symm_apply] at h1
            have hdd := ConcreteCategory.congr_hom (P.d_comp_d m (m + 1) (m + 2))
              ((wreathCochainEquiv k H p m).symm g)
            have h0x : (0 : P.X m ⟶ P.X (m + 2)) ((wreathCochainEquiv k H p m).symm g) = 0 := rfl
            rw [ConcreteCategory.comp_apply, h0x] at hdd
            rw [hdd, map_zero] at h2
            dsimp only [P] at h2
            rw [h1] at h2
            exact h2.symm
          have hdg_below : ∀ r : Fin (m + 2), r.val < r₀.val →
              wreathCochainDiff k H m g r = 0 := by
            intro r hlt
            have hh : wreathCochainDiffH k H p m g r = 0 := by
              revert hlt
              refine Fin.cases (fun _ ↦ rfl) (fun s hlt ↦ ?_) r
              rw [wreathCochainDiffH_eq_cycAct]
              have hne : s ≠ r₀' := fun h ↦ by
                have := congrArg Fin.val h; dsimp [r₀'] at this
                simp only [Fin.val_succ] at hlt; omega
              have hgs : g s = 0 := dite_eq_right_of_eq_false (eq_false hne)
              rw [hgs]; split_ifs <;> simp
            have hv : wreathCochainDiffV k H p m g r = 0 := by
              revert hlt
              refine Fin.lastCases (fun _ ↦ funext fun x ↦ by
                rw [wreathCochainDiffV_apply, Fin.lastCases_last]; rfl) (fun s hlt ↦ ?_) r
              funext y
              rw [wreathCochainDiffV_apply]; dsimp only [Pi.zero_apply]
              rw [Fin.lastCases_castSucc]
              have hne : s ≠ r₀' := fun h ↦ by
                have := congrArg Fin.val h; dsimp only [r₀', r₀] at this ⊢
                simp only [Fin.val_castSucc] at hlt; omega
              have hgs : g s = 0 := dite_eq_right_of_eq_false (eq_false hne)
              rw [hgs, map_zero, Pi.zero_apply, mul_zero]
            change wreathCochainDiffH k H p m g r + wreathCochainDiffV k H p m g r = 0
            rw [hh, hv, add_zero]
          have hdg_at : wreathCochainDiff k H m g r₀ = δ r₀ := by
            have hh : wreathCochainDiffH k H p m g r₀ = 0 := by
              by_cases hr0 : r₀.val = 0
              · have hr_eq : r₀ = 0 := Fin.ext hr0
                rw [hr_eq]; rfl
              · have hlt : r₀.val - 1 < m + 1 := by dsimp [r₀]; omega
                have hrc : r₀ = (⟨r₀.val - 1, hlt⟩ : Fin (m + 1)).succ :=
                  Fin.ext (by change r₀.val = (r₀.val - 1) + 1; omega)
                rw [hrc, wreathCochainDiffH_eq_cycAct]
                have hne : (⟨r₀.val - 1, hlt⟩ : Fin (m + 1)) ≠ r₀' := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [r₀'] at this; omega
                have hgs : g ⟨r₀.val - 1, hlt⟩ = 0 := dite_eq_right_of_eq_false (eq_false hne)
                rw [hgs]; split_ifs <;> simp
            have hv : wreathCochainDiffV k H p m g r₀ = δ r₀ := by
              have hrc : r₀ = r₀'.castSucc := Fin.ext rfl
              rw [hrc]; funext y
              rw [wreathCochainDiffV_apply]
              rw [Fin.lastCases_castSucc]
              have hgr : g r₀' = u₀ := dite_eq_left_of_eq_true (eq_true rfl)
              rw [hgr]
              dsimp only [u₀]
              rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add,
                ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]
              let f₀ : TensorBarIdx H p (m - r₀'.val + 1) → k :=
                fun z ↦ δ r₀ ⟨z.deg, z.sum_deg.trans hsub.symm, z.tuple⟩
              have hhom := congrFun (diff_tensorBarHomotopy_add_homotopy_diff k H p
                (m - r₀'.val) f₀)
                ⟨y.deg, y.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ r₀'.2)), y.tuple⟩
              have hdv_f0 : tensorBarCochainDiff k H p (m - r₀'.val + 1) f₀ = 0 := by
                have hgen : ∀ (n : ℕ) (hn : m - r₀'.val + 1 = n) (v : TensorBarIdx H p n → k),
                    tensorBarCochainDiff k H p n v = 0 →
                    tensorBarCochainDiff k H p (m - r₀'.val + 1)
                      (fun z ↦ v ⟨z.deg, z.sum_deg.trans hn, z.tuple⟩) = 0 := by
                  rintro _ rfl v h; exact h
                exact hgen (m + 1 - r₀.val) hsub.symm (δ r₀) hdv_zero
              have hproj_f0 : tensorBarProj k H p (m - r₀'.val + 1) f₀ = 0 := by
                have hker_r0 : tensorBarProj k H p (m + 1 - r₀.val) (δ r₀) = 0 := congrFun hker r₀
                have hgen : ∀ (n : ℕ) (hn : m - r₀'.val + 1 = n) (v : TensorBarIdx H p n → k),
                    tensorBarProj k H p n v = 0 →
                    tensorBarProj k H p (m - r₀'.val + 1)
                      (fun z ↦ v ⟨z.deg, z.sum_deg.trans hn, z.tuple⟩) = 0 := by
                  rintro _ rfl v h; exact h
                exact hgen (m + 1 - r₀.val) hsub.symm (δ r₀) hker_r0
              rw [hdv_f0, map_zero, hproj_f0, Pi.add_apply, Pi.zero_apply, add_zero,
                Pi.sub_apply, Pi.zero_apply, sub_zero] at hhom
              exact hhom.trans (by
                dsimp only [f₀]
                have heq : (⟨y.deg, _, y.tuple⟩ : TensorBarIdx H p (m + 1 - r₀'.castSucc.val)) =
                    y := rfl
                cases hrc; exact congrArg (δ r₀) heq)
            change wreathCochainDiffH k H p m g r₀ + wreathCochainDiffV k H p m g r₀ = δ r₀
            rw [hh, hv, zero_add]
          obtain ⟨g', hg'⟩ := ih (by omega) (δ - wreathCochainDiff k H m g)
            (by rw [map_sub, hcoc, hdg_coc, sub_self])
            (by rw [map_sub, hker, hdg_ker, sub_self])
            (fun r hr ↦ by
              rw [Pi.sub_apply]
              by_cases hlt : r.val < r₀.val
              · rw [hvan r (by dsimp [r₀] at hlt; omega), hdg_below r hlt, sub_zero]
              · have heq : r = r₀ := Fin.ext (by dsimp [r₀] at hlt ⊢; omega)
                rw [heq, hdg_at, sub_self])
          exact ⟨g + g', by rw [map_add, hg', add_sub_cancel]⟩
    intro δ hcoc hker
    exact hind (m + 2) le_rfl δ hcoc hker fun r hr ↦ by simp at hr

end WreathDoubleComplex

/-! ### Section 2: Harmonic Tensor Basis, Tuple Orbits, and Free `C_p`-Orbit Killing -/

section Tuples

variable (H : Type) [Group H]

/-- Graded harmonic basis index `(n, α)` with `n ≤ m` (`\label{def:sct-wcd-tuple}`). -/
abbrev DegBasisIdx (p : ℕ) [Fact p.Prime] (m : ℕ) : Type :=
  Σ n : Fin (m + 1), Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H n.val))

/-- Valid total-degree-`m` tuple of harmonic basis indices (`\label{def:sct-wcd-tuple}`). -/
abbrev ValidTuple (p : ℕ) [Fact p.Prime] (m : ℕ) : Type :=
  {τ : Fin p → DegBasisIdx H p m // ∑ i : Fin p, (τ i).1.val = m}

/-- Cyclic shift action on `ValidTuple H p m`. -/
def shiftTuple {p : ℕ} [Fact p.Prime] {m : ℕ} (τ : ValidTuple H p m) : ValidTuple H p m :=
  ⟨fun i ↦ τ.1 (shiftIdx (Fact.out : p.Prime).pos i),
    (sum_shiftDeg (Fact.out : p.Prime).pos (fun i ↦ (τ.1 i).1.val)).trans τ.2⟩

/-- Iterated cyclic shift `shiftTuple^[t]` on `ValidTuple H p m`. -/
def shiftTuplePow {p : ℕ} [Fact p.Prime] {m : ℕ} :
    ℕ → ValidTuple H p m → ValidTuple H p m
  | 0, τ => τ
  | t + 1, τ => shiftTuple H (shiftTuplePow t τ)

lemma shiftTuplePow_add {p : ℕ} [Fact p.Prime] {m : ℕ} (t₁ t₂ : ℕ) (τ : ValidTuple H p m) :
    shiftTuplePow H (t₁ + t₂) τ = shiftTuplePow H t₁ (shiftTuplePow H t₂ τ) := by
  induction t₁ with
  | zero => simp [shiftTuplePow]
  | succ t₁ ih => rw [Nat.succ_add, shiftTuplePow, ih, shiftTuplePow]

lemma shiftTuplePow_p {p : ℕ} [Fact p.Prime] {m : ℕ} (τ : ValidTuple H p m) :
    shiftTuplePow H p τ = τ := by
  have hp : p.Prime := Fact.out
  have hiter : ∀ (t : ℕ) (i : Fin p),
      (shiftTuplePow H t τ).1 i = τ.1 ((shiftIdx hp.pos)^[t] i) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro i
      change (shiftTuplePow H t τ).1 (shiftIdx hp.pos i) = _
      rw [ih (shiftIdx hp.pos i), ← Function.iterate_succ_apply]
  apply Subtype.ext; funext i
  rw [hiter p i, shiftIdx_pow_p hp.pos i]

lemma shiftTuplePow_mod {p : ℕ} [Fact p.Prime] {m : ℕ} (t : ℕ) (τ : ValidTuple H p m) :
    shiftTuplePow H (t % p) τ = shiftTuplePow H t τ := by
  conv_rhs => rw [← Nat.div_add_mod t p]
  rw [shiftTuplePow_add]
  generalize shiftTuplePow H (t % p) τ = σ
  induction (t / p) with
  | zero => simp [shiftTuplePow]
  | succ q ih => rw [Nat.mul_succ, shiftTuplePow_add, shiftTuplePow_p, ← ih]

/-- Group action of `Cyc p` on `ValidTuple H p m`. -/
def cycActTuple {p : ℕ} [Fact p.Prime] {m : ℕ} (c : Cyc p) (τ : ValidTuple H p m) :
    ValidTuple H p m :=
  shiftTuplePow H (Multiplicative.toAdd c).val τ

lemma cycActTuple_one {p : ℕ} [Fact p.Prime] {m : ℕ} (τ : ValidTuple H p m) :
    cycActTuple H (1 : Cyc p) τ = τ := by
  simp [cycActTuple, shiftTuplePow]

lemma cycActTuple_mul {p : ℕ} [Fact p.Prime] {m : ℕ} (c₁ c₂ : Cyc p) (τ : ValidTuple H p m) :
    cycActTuple H (c₁ * c₂) τ = cycActTuple H c₁ (cycActTuple H c₂ τ) := by
  simp only [cycActTuple, toAdd_mul, ZMod.val_add]
  rw [shiftTuplePow_mod, shiftTuplePow_add]

lemma cycActTuple_deg {p : ℕ} [Fact p.Prime] {m : ℕ} (c : Cyc p) (τ : ValidTuple H p m) :
    (fun i ↦ ((cycActTuple H c τ).1 i).1.val) =
      shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c).val (fun i ↦ (τ.1 i).1.val) := by
  have hpow : ∀ t, (fun i ↦ ((shiftTuplePow H t τ).1 i).1.val) =
      shiftDegPow (NeZero.pos p) t (fun i ↦ (τ.1 i).1.val) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i; simp [shiftTuplePow, shiftTuple, shiftDegPow_succ, shiftDeg_apply, ← ih]
  exact hpow _

/-- Constant-tuple predicate on `ValidTuple H p m` (`\label{def:sct-wcd-const}`). -/
@[expose] def IsConstTuple {p : ℕ} [Fact p.Prime] {m : ℕ} (τ : ValidTuple H p m) : Prop :=
  ∀ i j : Fin p, τ.1 i = τ.1 j

instance instDecidablePredIsConstTuple {p : ℕ} [Fact p.Prime] {m : ℕ} :
    DecidablePred (IsConstTuple H (p := p) (m := m)) := fun τ ↦
  inferInstanceAs (Decidable (∀ i j : Fin p, τ.1 i = τ.1 j))

lemma isConstTuple_cycActTuple {p : ℕ} [Fact p.Prime] {m : ℕ}
    (c : Cyc p) (τ : ValidTuple H p m) :
    IsConstTuple H (cycActTuple H c τ) ↔ IsConstTuple H τ := by
  have hp : p.Prime := Fact.out
  have hstep : ∀ σ : ValidTuple H p m,
      IsConstTuple H (shiftTuple H σ) ↔ IsConstTuple H σ := fun σ ↦ by
    constructor
    · intro h i j
      have := h (shiftIdxInv hp.pos i) (shiftIdxInv hp.pos j)
      simpa [shiftTuple, shiftIdx_inv] using this
    · intro h i j; exact h _ _
  have hpow : ∀ t, IsConstTuple H (shiftTuplePow H t τ) ↔ IsConstTuple H τ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => exact (hstep _).trans ih
  exact hpow _

/-- Every non-constant tuple has trivial `Cyc p`-stabilizer (`p` prime!)
(`\label{lem:sct-wcd-free-orbit}`). -/
lemma cycActTuple_injective_of_not_const {p : ℕ} [Fact p.Prime] {m : ℕ}
    {τ : ValidTuple H p m} (hnc : ¬ IsConstTuple H τ) :
    Function.Injective fun c : Cyc p ↦ cycActTuple H c τ := by
  have hp : p.Prime := Fact.out
  intro c₁ c₂ hEq
  dsimp only at hEq
  have hfix : cycActTuple H (c₂⁻¹ * c₁) τ = τ := by
    rw [cycActTuple_mul, hEq, ← cycActTuple_mul, inv_mul_cancel, cycActTuple_one]
  by_contra hne
  have hc_ne : c₂⁻¹ * c₁ ≠ 1 := fun h ↦ hne (eq_of_inv_mul_eq_one h).symm
  let a : ZMod p := Multiplicative.toAdd (c₂⁻¹ * c₁)
  have ha0 : a ≠ 0 := fun h ↦ hc_ne (Multiplicative.toAdd.injective (by simpa [a] using h))
  have hgen : cycActTuple H (cycGen p) τ = τ := by
    let b : ZMod p := a⁻¹
    have hab : (b.val : ZMod p) * a = 1 := by
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ ha0]
    have hpow : ∀ k : ℕ, cycActTuple H ((c₂⁻¹ * c₁) ^ k) τ = τ := fun k ↦ by
      induction k with
      | zero => simp [cycActTuple_one]
      | succ k ih => rw [pow_succ, cycActTuple_mul, hfix, ih]
    have heq : (c₂⁻¹ * c₁) ^ b.val = cycGen p := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul]
      exact hab
    rw [← heq]; exact hpow b.val
  have hshift : shiftTuple H τ = τ := by
    have h1 : (Multiplicative.toAdd (cycGen p)).val = 1 := by
      change (1 : ZMod p).val = 1; exact ZMod.val_one p
    simpa [cycActTuple, h1, shiftTuplePow] using hgen
  apply hnc
  have h0 : ∀ n : ℕ, ∀ hn : n < p, τ.1 ⟨n, hn⟩ = τ.1 ⟨0, hp.pos⟩ := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hstep : τ.1 (shiftIdx hp.pos ⟨n + 1, hn⟩) = τ.1 ⟨n + 1, hn⟩ :=
        congrFun (congrArg Subtype.val hshift) ⟨n + 1, hn⟩
      have hidx : shiftIdx hp.pos ⟨n + 1, hn⟩ = ⟨n, by omega⟩ :=
        Fin.ext (by rw [shiftIdx_pos hp.pos (by omega : 0 < n + 1)]; simp)
      rw [hidx] at hstep
      exact hstep.symm.trans (ih (by omega))
  intro i j
  exact (h0 i.val i.isLt).trans (h0 j.val j.isLt).symm

/-- Every constant tuple is fixed by the cyclic shift action `cycActTuple`. -/
lemma cycActTuple_of_isConstTuple {p : ℕ} [Fact p.Prime] {m : ℕ}
    {τ : ValidTuple H p m} (hct : IsConstTuple H τ) (c : Cyc p) :
    cycActTuple H c τ = τ := by
  have hstep : shiftTuple H τ = τ := Subtype.ext (funext fun i ↦ hct _ _)
  have hpow : ∀ t, shiftTuplePow H t τ = τ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => simp [shiftTuplePow, ih, hstep]
  exact hpow _

end Tuples

section BasisAndOrbits

variable (H : Type) [Group H] [Fintype H]

private lemma cycActSign_mul_self {p : ℕ} [NeZero p] (c : Cyc p) (a : Fin p → ℕ) :
    cycActSign c a * cycActSign c a = 1 := by
  have hpow : ∀ (t : ℕ) (b : Fin p → ℕ),
      shiftDegSignPow (NeZero.pos p) t b * shiftDegSignPow (NeZero.pos p) t b = 1 := by
    intro t
    induction t with
    | zero => intro _; simp [shiftDegSignPow_zero]
    | succ t ih =>
      intro b
      simp only [shiftDegSignPow_succ]
      have h1 : shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t b) *
          shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t b) = 1 :=
        zSign_mul_self _
      calc (shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t b) *
              shiftDegSignPow (NeZero.pos p) t b) *
            (shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t b) *
              shiftDegSignPow (NeZero.pos p) t b)
          = (shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t b) *
              shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t b)) *
            (shiftDegSignPow (NeZero.pos p) t b * shiftDegSignPow (NeZero.pos p) t b) := by ring
        _ = 1 * 1 := by rw [h1, ih b]
        _ = 1 := one_mul 1
  exact hpow _ a

/-- Finite harmonic basis of `harmSub (ZMod p) H n` (`\label{def:sct-wcd-hbasis}`). -/
def harmBasis {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Module.Basis (Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H n))) (ZMod p)
      (harmSub (ZMod p) H n) :=
  Module.finBasis (ZMod p) (harmSub (ZMod p) H n)

/-- Coordinate linear functional on `C^n(H; ZMod p)` attached to a harmonic basis index `α`. -/
def harmCoord {p : ℕ} [Fact p.Prime] (n : ℕ)
    (α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H n))) :
    ((Fin n → H) → ZMod p) →ₗ[ZMod p] ZMod p :=
  ((harmBasis H (p := p) n).coord α).comp
    ((harmProj (ZMod p) H n).codRestrict (harmSub (ZMod p) H n)
      (harmProj_mem_harmSub (ZMod p) H n))

lemma harmProj_eq_sum_basis {p : ℕ} [Fact p.Prime] (n : ℕ) (φ : (Fin n → H) → ZMod p) :
    harmProj (ZMod p) H n φ =
      ∑ α, harmCoord H n α φ • (harmBasis H (p := p) n α : (Fin n → H) → ZMod p) := by
  have hrep := (harmBasis H (p := p) n).sum_repr
    ⟨harmProj (ZMod p) H n φ, harmProj_mem_harmSub (ZMod p) H n φ⟩
  have hval := congrArg Subtype.val hrep.symm
  rw [Submodule.coe_sum] at hval
  exact hval.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)

lemma harmCoord_harmBasis {p : ℕ} [Fact p.Prime] (n : ℕ)
    (α β : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H n))) :
    harmCoord H n α (harmBasis H (p := p) n β : (Fin n → H) → ZMod p) =
      if α = β then 1 else 0 := by
  change (harmBasis H (p := p) n).repr
    ⟨harmProj (ZMod p) H n (harmBasis H (p := p) n β).1,
      harmProj_mem_harmSub (ZMod p) H n _⟩ α = _
  have hp_eq : (⟨harmProj (ZMod p) H n (harmBasis H (p := p) n β).1,
      harmProj_mem_harmSub (ZMod p) H n _⟩ : harmSub (ZMod p) H n) =
      harmBasis H (p := p) n β :=
    Subtype.ext (harmProj_of_mem_harmSub (ZMod p) H n (harmBasis H (p := p) n β).2)
  rw [hp_eq, (harmBasis H (p := p) n).repr_self, Finsupp.single_apply]
  by_cases h : α = β
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Pure harmonic tensor basis cochain `e_τ : TensorBarIdx H p m → ZMod p`
(`\label{def:sct-wcd-tuple}`). -/
def pureBasisCochain {p : ℕ} [Fact p.Prime] {m : ℕ} (τ : ValidTuple H p m) :
    TensorBarIdx H p m → ZMod p :=
  tensorBarPureCochain (ZMod p) H p (fun i ↦ (τ.1 i).1.val)
    (fun i ↦ (harmBasis H (p := p) (τ.1 i).1.val (τ.1 i).2 : (Fin (τ.1 i).1.val → H) → ZMod p))

lemma pureBasisCochain_eq {p : ℕ} [Fact p.Prime] {m : ℕ} (τ : ValidTuple H p m) :
    pureBasisCochain H τ =
      tensorBarPureCochain (ZMod p) H p (fun i ↦ (τ.1 i).1.val)
        (fun i ↦ (harmBasis H (p := p) (τ.1 i).1.val (τ.1 i).2 :
          (Fin (τ.1 i).1.val → H) → ZMod p)) := by
  rfl

/-- Dual coordinate of a cochain `f : TensorBarIdx H p m → ZMod p` at `τ : ValidTuple`
(`\label{def:sct-wcd-tuple}`). -/
def basisCoeff {p : ℕ} [Fact p.Prime] {m : ℕ}
    (f : TensorBarIdx H p m → ZMod p) (τ : ValidTuple H p m) : ZMod p := by
  classical
  exact ∑ t : (∀ i : Fin p, Fin (τ.1 i).1.val → H),
    f ⟨fun i ↦ (τ.1 i).1.val, τ.2, t⟩ *
      ∏ i : Fin p, harmCoord H (τ.1 i).1.val (τ.1 i).2 (Pi.single (t i) (1 : ZMod p))

lemma basisCoeff_zero {p : ℕ} [Fact p.Prime] {m : ℕ} (τ : ValidTuple H p m) :
    basisCoeff H (0 : TensorBarIdx H p m → ZMod p) τ = 0 := by
  classical
  simp [basisCoeff]

lemma basisCoeff_add {p : ℕ} [Fact p.Prime] {m : ℕ}
    (f₁ f₂ : TensorBarIdx H p m → ZMod p) (τ : ValidTuple H p m) :
    basisCoeff H (f₁ + f₂) τ = basisCoeff H f₁ τ + basisCoeff H f₂ τ := by
  classical
  simp only [basisCoeff, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma basisCoeff_smul {p : ℕ} [Fact p.Prime] {m : ℕ} (c : ZMod p)
    (f : TensorBarIdx H p m → ZMod p) (τ : ValidTuple H p m) :
    basisCoeff H (c • f) τ = c * basisCoeff H f τ := by
  classical
  simp only [basisCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- **Harmonic Tensor Basis Expansion**: for every `f : TensorBarIdx H p m → ZMod p`,
`tensorBarProj f = ∑ τ, basisCoeff f τ • pureBasisCochain τ` (`\label{thm:sct-wcd-exp}`). -/
theorem tensorBarProj_eq_sum_pureBasis {p : ℕ} [Fact p.Prime] {m : ℕ}
    (f : TensorBarIdx H p m → ZMod p) :
    tensorBarProj (ZMod p) H p m f =
      ∑ τ : ValidTuple H p m, basisCoeff H f τ • pureBasisCochain H τ := by
  classical
  funext x
  rw [Finset.sum_apply]
  let aFin : Fin p → Fin (m + 1) := fun i ↦
    ⟨x.deg i, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) (le_of_eq x.sum_deg))⟩
  have hfilt' :
      ∑ τ : ValidTuple H p m, (basisCoeff H f τ • pureBasisCochain H τ) x =
      ∑ α : (∀ i : Fin p, Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H (x.deg i)))),
        basisCoeff H f ⟨fun i ↦ ⟨aFin i, α i⟩, x.sum_deg⟩ *
          ∏ i : Fin p, (harmBasis H (p := p) (x.deg i) (α i) : (Fin (x.deg i) → H) → ZMod p)
            (x.tuple i) := by
    let emb : (∀ i : Fin p, Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H (x.deg i)))) ↪
        ValidTuple H p m :=
      ⟨fun α ↦ ⟨fun i ↦ ⟨aFin i, α i⟩, x.sum_deg⟩, fun α₁ α₂ h ↦ funext fun i ↦ by
        have hi := congrFun (congrArg Subtype.val h) i
        exact eq_of_heq (Sigma.ext_iff.1 hi).2⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change basisCoeff H f ⟨fun i ↦ ⟨aFin i, α i⟩, x.sum_deg⟩ *
          (if h : x.deg = x.deg then
            ∏ i : Fin p, (harmBasis H (p := p) (x.deg i) (α i) : (Fin (x.deg i) → H) → ZMod p)
              (x.tuple i ∘ Fin.cast (congrFun h i).symm)
          else 0) = _
      rw [dite_eq_left_of_eq_true (eq_true rfl)]; rfl
    · intro τ _ hnot
      have hne : x.deg ≠ fun i ↦ (τ.1 i).1.val := by
        intro heq
        apply hnot
        rw [Finset.mem_map]
        refine ⟨fun i ↦ cast
          (congrArg (fun n ↦ Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H n)))
            (congrFun heq.symm i)) (τ.1 i).2, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; funext i
        exact Sigma.ext (Fin.ext (congrFun heq i)) (cast_heq _ _)
      simp [pureBasisCochain, tensorBarPureCochain_apply, hne]
  rw [hfilt']
  change ∑ t : (∀ i : Fin p, Fin (x.deg i) → H),
      f ⟨x.deg, x.sum_deg, t⟩ *
        ∏ i : Fin p, harmProj (ZMod p) H (x.deg i) (Pi.single (t i) 1) (x.tuple i) =
    ∑ α : (∀ i : Fin p, Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H (x.deg i)))),
      (∑ t : (∀ i : Fin p, Fin (x.deg i) → H),
        f ⟨x.deg, x.sum_deg, t⟩ *
          ∏ i : Fin p, harmCoord H (x.deg i) (α i) (Pi.single (t i) 1)) *
        ∏ i : Fin p, (harmBasis H (p := p) (x.deg i) (α i) : (Fin (x.deg i) → H) → ZMod p)
          (x.tuple i)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦
    harmCoord H (x.deg i) a (Pi.single (t i) 1) *
      (harmBasis H (p := p) (x.deg i) a : (Fin (x.deg i) → H) → ZMod p) (x.tuple i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpi := congrFun (harmProj_eq_sum_basis H (p := p) (x.deg i) (Pi.single (t i) (1 : ZMod p)))
    (x.tuple i)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpi

/-- **Dual Orthonormality** of `basisCoeff` and `pureBasisCochain`
(`\label{lem:sct-wcd-ortho}`). -/
lemma basisCoeff_pureBasisCochain {p : ℕ} [Fact p.Prime] {m : ℕ}
    (τ₁ τ₂ : ValidTuple H p m) :
    basisCoeff H (pureBasisCochain H τ₂) τ₁ = if τ₁ = τ₂ then 1 else 0 := by
  classical
  by_cases hdeg : (fun i ↦ (τ₁.1 i).1.val) = (fun i ↦ (τ₂.1 i).1.val)
  · dsimp only [basisCoeff, pureBasisCochain]; simp_rw [tensorBarPureCochain_apply]
    simp_rw [dite_eq_left_of_eq_true (eq_true hdeg), ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i u ↦
      (harmBasis H (p := p) (τ₂.1 i).1.val (τ₂.1 i).2 : (Fin (τ₂.1 i).1.val → H) → ZMod p)
        (u ∘ Fin.cast (congrFun hdeg i).symm) *
      harmCoord H (τ₁.1 i).1.val (τ₁.1 i).2 (Pi.single u (1 : ZMod p)))]
    have hfactor : ∀ i : Fin p,
        ∑ u : Fin (τ₁.1 i).1.val → H,
            (harmBasis H (p := p) (τ₂.1 i).1.val (τ₂.1 i).2 : (Fin (τ₂.1 i).1.val → H) → ZMod p)
              (u ∘ Fin.cast (congrFun hdeg i).symm) *
            harmCoord H (τ₁.1 i).1.val (τ₁.1 i).2 (Pi.single u (1 : ZMod p)) =
          if τ₁.1 i = τ₂.1 i then 1 else 0 := by
      intro i
      have hsum :
          ∑ u : Fin (τ₁.1 i).1.val → H,
              (harmBasis H (p := p) (τ₂.1 i).1.val (τ₂.1 i).2 :
                (Fin (τ₂.1 i).1.val → H) → ZMod p)
                (u ∘ Fin.cast (congrFun hdeg i).symm) *
              harmCoord H (τ₁.1 i).1.val (τ₁.1 i).2 (Pi.single u (1 : ZMod p)) =
            harmCoord H (τ₁.1 i).1.val (τ₁.1 i).2
              (fun u ↦ (harmBasis H (p := p) (τ₂.1 i).1.val (τ₂.1 i).2 :
                (Fin (τ₂.1 i).1.val → H) → ZMod p) (u ∘ Fin.cast (congrFun hdeg i).symm)) := by
        let φ : (Fin (τ₁.1 i).1.val → H) → ZMod p :=
          fun u ↦ (harmBasis H (p := p) (τ₂.1 i).1.val (τ₂.1 i).2 :
            (Fin (τ₂.1 i).1.val → H) → ZMod p) (u ∘ Fin.cast (congrFun hdeg i).symm)
        have hdecomp : φ = ∑ u : Fin (τ₁.1 i).1.val → H, φ u • Pi.single u (1 : ZMod p) := by
          funext v; rw [Finset.sum_apply, Finset.sum_eq_single v]
          · simp
          · intro u _ huv; simp [Pi.single_eq_of_ne (Ne.symm huv)]
          · intro hm; exact absurd (Finset.mem_univ v) hm
        conv_rhs => rw [show (fun u ↦ _) = φ from rfl, hdecomp, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [hsum]
      have hgen : ∀ (d₁ d₂ : DegBasisIdx H p m) (hd : d₁.1.val = d₂.1.val),
          harmCoord H d₁.1.val d₁.2
            (fun u ↦ (harmBasis H (p := p) d₂.1.val d₂.2 : (Fin d₂.1.val → H) → ZMod p)
              (u ∘ Fin.cast hd.symm)) =
          if d₁ = d₂ then 1 else 0 := by
        rintro ⟨n₁, α₁⟩ ⟨n₂, α₂⟩ hd
        have hn : n₁ = n₂ := Fin.ext hd
        subst hn
        have hcb := harmCoord_harmBasis H (p := p) n₁.val α₁ α₂
        have heq : (⟨n₁, α₁⟩ : DegBasisIdx H p m) = ⟨n₁, α₂⟩ ↔ α₁ = α₂ :=
          ⟨fun h ↦ eq_of_heq (Sigma.ext_iff.1 h).2, fun h ↦ by subst h; rfl⟩
        change harmCoord H n₁.val α₁
          (harmBasis H (p := p) n₁.val α₂ : (Fin n₁.val → H) → ZMod p) = _
        rw [hcb]; simp only [heq]
      exact hgen (τ₁.1 i) (τ₂.1 i) (congrFun hdeg i)
    simp_rw [hfactor]
    by_cases hτ : τ₁ = τ₂
    · subst hτ; simp
    · rw [ite_eq_right hτ]
      have hex : ∃ i, τ₁.1 i ≠ τ₂.1 i := by
        by_contra hall; push Not at hall
        exact hτ (Subtype.ext (funext hall))
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  · have hτ : τ₁ ≠ τ₂ := fun h ↦ hdeg (by rw [h])
    rw [ite_eq_right hτ]
    dsimp only [basisCoeff, pureBasisCochain]; simp_rw [tensorBarPureCochain_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [dite_eq_right_of_eq_false (eq_false hdeg), zero_mul]

/-- Action of `cycActCochain` on a pure harmonic tensor basis cochain `pureBasisCochain τ`
(`\label{lem:sct-wcd-caction-basis}`). -/
lemma cycActCochain_pureBasisCochain {p : ℕ} [Fact p.Prime] {m : ℕ}
    (c : Cyc p) (τ : ValidTuple H p m) :
    cycActCochain (ZMod p) H m c (pureBasisCochain H τ) =
      (cycActSign c (fun i ↦ (τ.1 i).1.val) : ZMod p) •
        pureBasisCochain H (cycActTuple H c τ) := by
  have hp : p.Prime := Fact.out
  funext x
  dsimp only [cycActCochain, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    pureBasisCochain]
  rw [tensorBarPureCochain_apply, tensorBarPureCochain_apply]
  have hiff : (cycActBar c⁻¹ x).deg = (fun i ↦ (τ.1 i).1.val) ↔
      x.deg = (fun i ↦ ((cycActTuple H c τ).1 i).1.val) := by
    rw [cycActBar_deg, cycActTuple_deg]
    constructor
    · intro h
      have h1 := congrArg (shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c).val) h
      have h2 : shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c).val
          (shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c⁻¹).val x.deg) = x.deg := by
        have := congrArg TensorBarIdx.deg (by rw [← cycActBar_mul, mul_inv_cancel, cycActBar_one] :
          cycActBar c (cycActBar c⁻¹ x) = x)
        simpa only [cycActBar_deg] using this
      exact h2.symm.trans h1
    · intro h
      have h1 := congrArg (shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c⁻¹).val) h
      have h2 : shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c⁻¹).val
          (shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c).val (fun i ↦ (τ.1 i).1.val)) =
          fun i ↦ (τ.1 i).1.val := by
        let x₀ : TensorBarIdx H p m := ⟨fun i ↦ (τ.1 i).1.val, τ.2, fun _ _ ↦ 1⟩
        have := congrArg TensorBarIdx.deg (by rw [← cycActBar_mul, inv_mul_cancel, cycActBar_one] :
          cycActBar c⁻¹ (cycActBar c x₀) = x₀)
        simpa only [cycActBar_deg, x₀] using this
      exact (congrArg _ h).trans h2
  by_cases hx : x.deg = (fun i ↦ ((cycActTuple H c τ).1 i).1.val)
  · have hx' : (cycActBar c⁻¹ x).deg = (fun i ↦ (τ.1 i).1.val) := hiff.2 hx
    rw [dite_eq_left_of_eq_true (eq_true hx'), dite_eq_left_of_eq_true (eq_true hx)]
    have hsign : (cycActSign c⁻¹ x.deg : ZMod p) =
        (cycActSign c (fun i ↦ (τ.1 i).1.val) : ZMod p) := by
      have hmul : cycActSign c⁻¹ x.deg * cycActSign c (fun i ↦ (τ.1 i).1.val) = 1 := by
        rw [hx, cycActTuple_deg, ← cycActSign_mul, inv_mul_cancel, cycActSign_one]
      have hsq : cycActSign c (fun i ↦ (τ.1 i).1.val) * cycActSign c (fun i ↦ (τ.1 i).1.val) = 1 :=
        cycActSign_mul_self c _
      have heq : cycActSign c⁻¹ x.deg = cycActSign c (fun i ↦ (τ.1 i).1.val) := by
        calc cycActSign c⁻¹ x.deg
            = cycActSign c⁻¹ x.deg *
                (cycActSign c (fun i ↦ (τ.1 i).1.val) * cycActSign c (fun i ↦ (τ.1 i).1.val)) := by
                rw [hsq, mul_one]
          _ = (cycActSign c⁻¹ x.deg * cycActSign c (fun i ↦ (τ.1 i).1.val)) *
                cycActSign c (fun i ↦ (τ.1 i).1.val) := by ring
          _ = cycActSign c (fun i ↦ (τ.1 i).1.val) := by rw [hmul, one_mul]
      rw [heq]
    rw [hsign]; congr 1
    have hprod : ∀ (t : ℕ) (y : TensorBarIdx H p m) (σ : ValidTuple H p m)
        (hy : (shiftBarIdxPow (NeZero.pos p) t y).deg = fun i ↦ (σ.1 i).1.val)
        (hy0 : y.deg = fun i ↦ ((shiftTuplePow H (p - t % p) σ).1 i).1.val),
        ∏ i : Fin p, (harmBasis H (p := p) (σ.1 i).1.val (σ.1 i).2).1
          ((shiftBarIdxPow (NeZero.pos p) t y).tuple i ∘ Fin.cast (congrFun hy i).symm) =
        ∏ i : Fin p, (harmBasis H (p := p) ((shiftTuplePow H (p - t % p) σ).1 i).1.val
          ((shiftTuplePow H (p - t % p) σ).1 i).2).1
          (y.tuple i ∘ Fin.cast (congrFun hy0 i).symm) := by
      intro t
      have h1step : ∀ (z : TensorBarIdx H p m) (ρ : ValidTuple H p m)
          (hz : (shiftBarIdx (NeZero.pos p) z).deg = fun i ↦ (ρ.1 i).1.val)
          (hz0 : z.deg = fun i ↦ ((shiftTuplePow H (p - 1) ρ).1 i).1.val),
          ∏ i : Fin p, (harmBasis H (p := p) (ρ.1 i).1.val (ρ.1 i).2).1
            ((shiftBarIdx (NeZero.pos p) z).tuple i ∘ Fin.cast (congrFun hz i).symm) =
          ∏ i : Fin p, (harmBasis H (p := p) ((shiftTuplePow H (p - 1) ρ).1 i).1.val
            ((shiftTuplePow H (p - 1) ρ).1 i).2).1
            (z.tuple i ∘ Fin.cast (congrFun hz0 i).symm) := by
        intro z ρ hz hz0
        let e : Fin p ≃ Fin p :=
          ⟨shiftIdx (NeZero.pos p), shiftIdxInv (NeZero.pos p),
            shiftIdxInv_inv (NeZero.pos p), shiftIdx_inv (NeZero.pos p)⟩
        refine Fintype.prod_equiv e _ _ fun i ↦ ?_
        have hρ : (shiftTuplePow H (p - 1) ρ).1 (shiftIdx (NeZero.pos p) i) = ρ.1 i := by
          have hp1 : shiftTuple H (shiftTuplePow H (p - 1) ρ) = ρ := by
            change shiftTuplePow H (p - 1 + 1) ρ = ρ
            rw [Nat.sub_add_cancel hp.one_lt.le, shiftTuplePow_p]
          exact congrFun (congrArg Subtype.val hp1) i
        have hgen : ∀ (d₁ d₂ : DegBasisIdx H p m) (hd : d₁ = d₂)
            (u : Fin (z.deg (shiftIdx (NeZero.pos p) i)) → H)
            (hu₁ : z.deg (shiftIdx (NeZero.pos p) i) = d₁.1.val)
            (hu₂ : z.deg (shiftIdx (NeZero.pos p) i) = d₂.1.val),
            (harmBasis H (p := p) d₁.1.val d₁.2).1 (u ∘ Fin.cast hu₁.symm) =
              (harmBasis H (p := p) d₂.1.val d₂.2).1 (u ∘ Fin.cast hu₂.symm) := by
          rintro _ _ rfl _ _ _; rfl
        exact hgen _ _ hρ.symm (z.tuple (shiftIdx (NeZero.pos p) i))
          (congrFun hz i) (congrFun hz0 (shiftIdx (NeZero.pos p) i))
      induction t with
      | zero =>
        intro y σ hy hy0
        have hσ : shiftTuplePow H (p - 0 % p) σ = σ := by simp [shiftTuplePow_p]
        have hgen : ∀ (σ' : ValidTuple H p m) (hσ' : σ' = σ)
            (hy' : y.deg = fun i ↦ (σ'.1 i).1.val),
            ∏ i : Fin p, (harmBasis H (p := p) (σ.1 i).1.val (σ.1 i).2).1
              (y.tuple i ∘ Fin.cast (congrFun hy i).symm) =
            ∏ i : Fin p, (harmBasis H (p := p) (σ'.1 i).1.val (σ'.1 i).2).1
              (y.tuple i ∘ Fin.cast (congrFun hy' i).symm) := by
          rintro _ rfl _; rfl
        exact hgen _ hσ hy0
      | succ t ih =>
        intro y σ hy hy0
        let z := shiftBarIdxPow (NeZero.pos p) t y
        have hz0 : z.deg = fun i ↦ ((shiftTuplePow H (p - 1) σ).1 i).1.val := by
          have hp1 : shiftTuple H (shiftTuplePow H (p - 1) σ) = σ := by
            change shiftTuplePow H (p - 1 + 1) σ = σ
            rw [Nat.sub_add_cancel hp.one_lt.le, shiftTuplePow_p]
          funext i
          have h1 : z.deg i = (σ.1 (shiftIdxInv (NeZero.pos p) i)).1.val := by
            have := congrFun hy (shiftIdxInv (NeZero.pos p) i)
            simpa only [shiftBarIdxPow_succ, shiftBarIdx_deg, shiftBarIdx_tuple, shiftDeg_apply,
              shiftIdx_inv] using this
          have h2 : (σ.1 (shiftIdxInv (NeZero.pos p) i)).1.val =
              ((shiftTuplePow H (p - 1) σ).1 i).1.val := by
            have hσi := congrFun (congrArg Subtype.val hp1) (shiftIdxInv (NeZero.pos p) i)
            simpa only [shiftTuple, shiftIdx_inv] using (congrArg (fun d ↦ d.1.val) hσi).symm
          exact h1.trans h2
        have hstep1 := h1step z σ hy hz0
        have hσ_eq : shiftTuplePow H (p - t % p) (shiftTuplePow H (p - 1) σ) =
            shiftTuplePow H (p - (t + 1) % p) σ := by
          rw [← shiftTuplePow_add, ← shiftTuplePow_mod, ← shiftTuplePow_mod _ (p - (t + 1) % p)]
          congr 1
          have hlt1 : t % p < p := Nat.mod_lt t hp.pos
          have hlt2 : (t + 1) % p < p := Nat.mod_lt (t + 1) hp.pos
          have h1 : (p - t % p + (p - 1) + (t + 1)) % p = 0 := by
            have : p - t % p + (p - 1) + (t + 1) = (2 + t / p) * p := by
              have hd := Nat.div_add_mod t p
              have hm : (2 + t / p) * p = 2 * p + p * (t / p) := by ring
              omega
            rw [this, Nat.mul_mod_left]
          have h2 : (p - (t + 1) % p + (t + 1)) % p = 0 := by
            have : p - (t + 1) % p + (t + 1) = (1 + (t + 1) / p) * p := by
              have hd := Nat.div_add_mod (t + 1) p
              have hm : (1 + (t + 1) / p) * p = p + p * ((t + 1) / p) := by ring
              omega
            rw [this, Nat.mul_mod_left]
          have hltA := Nat.mod_lt (p - t % p + (p - 1)) hp.pos
          have hltB := Nat.mod_lt (p - (t + 1) % p) hp.pos
          have hmod : (p - t % p + (p - 1)) % p ≡ (p - (t + 1) % p) % p [MOD p] := by
            have hc1 : ((p - t % p + (p - 1)) % p + (t + 1)) % p =
                ((p - (t + 1) % p) % p + (t + 1)) % p := by
              rw [Nat.mod_add_mod, Nat.mod_add_mod, h1, h2]
            exact Nat.ModEq.add_right_cancel' (t + 1) hc1
          exact (Nat.mod_eq_of_lt hltA).symm.trans (hmod.trans (Nat.mod_eq_of_lt hltB))
        have hz0' : y.deg = fun i ↦
            ((shiftTuplePow H (p - t % p) (shiftTuplePow H (p - 1) σ)).1 i).1.val := by
          rw [hσ_eq]; exact hy0
        refine hstep1.trans ((ih y (shiftTuplePow H (p - 1) σ) hz0 hz0').trans ?_)
        have hgen : ∀ (σ₁ σ₂ : ValidTuple H p m) (hσ : σ₁ = σ₂)
            (hy₁ : y.deg = fun i ↦ (σ₁.1 i).1.val) (hy₂ : y.deg = fun i ↦ (σ₂.1 i).1.val),
            ∏ i : Fin p, (harmBasis H (p := p) (σ₁.1 i).1.val (σ₁.1 i).2).1
              (y.tuple i ∘ Fin.cast (congrFun hy₁ i).symm) =
            ∏ i : Fin p, (harmBasis H (p := p) (σ₂.1 i).1.val (σ₂.1 i).2).1
              (y.tuple i ∘ Fin.cast (congrFun hy₂ i).symm) := by
          rintro _ _ rfl _ _; rfl
        exact hgen _ _ hσ_eq hz0' hy0
    have hinv_eq : shiftTuplePow H (p - (Multiplicative.toAdd c⁻¹).val % p) τ =
        cycActTuple H c τ := by
      rw [cycActTuple, ← shiftTuplePow_mod]
      congr 1
      have hlt : (Multiplicative.toAdd c⁻¹).val < p := (Multiplicative.toAdd c⁻¹).val_lt
      rw [Nat.mod_eq_of_lt hlt]
      have hadd : (Multiplicative.toAdd c⁻¹ : ZMod p) + (Multiplicative.toAdd c : ZMod p) = 0 := by
        rw [toAdd_inv, neg_add_cancel]
      have hval := congrArg ZMod.val hadd
      rw [ZMod.val_add, ZMod.val_zero] at hval
      have hc_lt : (Multiplicative.toAdd c).val < p := (Multiplicative.toAdd c).val_lt
      by_cases h0 : (Multiplicative.toAdd c⁻¹).val = 0
      · rw [h0, Nat.sub_zero, Nat.mod_self]
        rw [h0, zero_add, Nat.mod_eq_of_lt hc_lt] at hval
        exact hval.symm
      · have hsum : (Multiplicative.toAdd c⁻¹).val + (Multiplicative.toAdd c).val = p := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hval
          have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; omega
          have hq2 : q < 2 := by nlinarith
          have hq1 : q = 1 := by omega
          rw [hq, hq1, mul_one]
        rw [show p - (Multiplicative.toAdd c⁻¹).val = (Multiplicative.toAdd c).val by omega,
          Nat.mod_eq_of_lt hc_lt]
    have hx_inv : x.deg = fun i ↦
        ((shiftTuplePow H (p - (Multiplicative.toAdd c⁻¹).val % p) τ).1 i).1.val := by
      rw [hinv_eq]; exact hx
    refine (hprod (Multiplicative.toAdd c⁻¹).val x τ hx' hx_inv).trans ?_
    have hgen : ∀ (σ₁ σ₂ : ValidTuple H p m) (hσ : σ₁ = σ₂)
        (hy₁ : x.deg = fun i ↦ (σ₁.1 i).1.val) (hy₂ : x.deg = fun i ↦ (σ₂.1 i).1.val),
        ∏ i : Fin p, (harmBasis H (p := p) (σ₁.1 i).1.val (σ₁.1 i).2).1
          (x.tuple i ∘ Fin.cast (congrFun hy₁ i).symm) =
        ∏ i : Fin p, (harmBasis H (p := p) (σ₂.1 i).1.val (σ₂.1 i).2).1
          (x.tuple i ∘ Fin.cast (congrFun hy₂ i).symm) := by
      rintro _ _ rfl _ _; rfl
    exact hgen _ _ hinv_eq hx_inv hx
  · have hx' : (cycActBar c⁻¹ x).deg ≠ (fun i ↦ (τ.1 i).1.val) := mt hiff.1 hx
    rw [dite_eq_right_of_eq_false (eq_false hx'), dite_eq_right_of_eq_false (eq_false hx),
      mul_zero, mul_zero]

/-- Free-orbit cochain-killing lemma: if `f` lies in the span of non-constant `pureBasisCochain`
and satisfies either `∑ c, c • f = 0` (`Odd r`) or `cycGen • f - f = 0` (`Even r`), then `f` is
in the image of `(cycGen • · - id)` (`Odd r`) or `∑ c, c • ·` (`Even r`) on the same span
(`\label{lem:sct-wcd-free-kill}`). -/
theorem exists_free_preimage {p : ℕ} [Fact p.Prime] {m : ℕ}
    (f : TensorBarIdx H p m → ZMod p)
    (hsupp : f = ∑ τ ∈ Finset.univ.filter (fun τ : ValidTuple H p m ↦ ¬ IsConstTuple H τ),
      basisCoeff H f τ • pureBasisCochain H τ) :
    ((∑ c : Cyc p, cycActCochain (ZMod p) H m c f = 0) →
      ∃ g : TensorBarIdx H p m → ZMod p,
        tensorBarProj (ZMod p) H p m g = g ∧
        cycActCochain (ZMod p) H m (cycGen p) g - g = f) ∧
    ((cycActCochain (ZMod p) H m (cycGen p) f - f = 0) →
      ∃ g : TensorBarIdx H p m → ZMod p,
        tensorBarProj (ZMod p) H p m g = g ∧
        ∑ c : Cyc p, cycActCochain (ZMod p) H m c g = f) := by
  have hp : p.Prime := Fact.out
  classical
  let NonConst := {τ : ValidTuple H p m // ¬ IsConstTuple H τ}
  let orbSetoid : Setoid NonConst :=
    { r := fun x y ↦ ∃ c : Cyc p, cycActTuple H c x.1 = y.1
      iseqv :=
        ⟨fun x ↦ ⟨1, cycActTuple_one H x.1⟩,
         fun ⟨c, hc⟩ ↦ ⟨c⁻¹, by rw [← hc, ← cycActTuple_mul, inv_mul_cancel, cycActTuple_one]⟩,
         fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₂ * c₁, by rw [cycActTuple_mul, h₁, h₂]⟩⟩ }
  let Orb := Quotient orbSetoid
  let rep : Orb → ValidTuple H p m := fun O ↦ (Quotient.out O).1
  have hrep_nc : ∀ O : Orb, ¬ IsConstTuple H (rep O) := fun O ↦ (Quotient.out O).2
  let α : Orb → Cyc p → ZMod p := fun O c ↦
    (cycActSign c (fun i ↦ ((rep O).1 i).1.val) : ZMod p) *
      basisCoeff H f (cycActTuple H c (rep O))
  have hbi : Function.Bijective (fun p' : Orb × Cyc p ↦
      (⟨cycActTuple H p'.2 (rep p'.1),
        mt (isConstTuple_cycActTuple H p'.2 (rep p'.1)).1 (hrep_nc p'.1)⟩ : NonConst)) := by
    constructor
    · rintro ⟨O₁, c₁⟩ ⟨O₂, c₂⟩ hEq
      have hval : cycActTuple H c₁ (rep O₁) = cycActTuple H c₂ (rep O₂) :=
        congrArg Subtype.val hEq
      have hO : O₁ = O₂ := by
        rw [← Quotient.out_eq O₁, ← Quotient.out_eq O₂]
        exact Quotient.sound ⟨c₂⁻¹ * c₁, by
          rw [cycActTuple_mul, hval, ← cycActTuple_mul, inv_mul_cancel, cycActTuple_one]⟩
      subst hO
      exact Prod.ext rfl (cycActTuple_injective_of_not_const H (hrep_nc O₁) hval)
    · intro x
      let O : Orb := Quotient.mk orbSetoid x
      obtain ⟨c, hc⟩ := Quotient.exact (Quotient.out_eq O)
      exact ⟨(O, c), Subtype.ext hc⟩
  let eqOrb : Orb × Cyc p ≃ NonConst := Equiv.ofBijective _ hbi
  have hf_orb : f = ∑ O : Orb, ∑ c : Cyc p,
      α O c • cycActCochain (ZMod p) H m c (pureBasisCochain H (rep O)) := by
    rw [hsupp]
    have hsub' :
        ∑ τ ∈ Finset.univ.filter (fun τ : ValidTuple H p m ↦ ¬ IsConstTuple H τ),
            basisCoeff H f τ • pureBasisCochain H τ =
          ∑ x : NonConst, basisCoeff H f x.1 • pureBasisCochain H x.1 := by
      let emb : NonConst ↪ ValidTuple H p m := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap : Finset.univ.map emb =
          Finset.univ.filter (fun τ : ValidTuple H p m ↦ ¬ IsConstTuple H τ) := by
        ext τ; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun h ↦ ⟨⟨τ, h⟩, rfl⟩⟩
      rw [← hmap, Finset.sum_map]; rfl
    rw [hsub', ← Fintype.sum_equiv eqOrb _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun O _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [cycActCochain_pureBasisCochain, smul_smul]
    dsimp only [α, eqOrb, Equiv.ofBijective_apply]
    have hsq : (cycActSign c (fun i ↦ ((rep O).1 i).1.val) : ZMod p) *
        (cycActSign c (fun i ↦ ((rep O).1 i).1.val) : ZMod p) = 1 := by
      rw [← Int.cast_mul, cycActSign_mul_self, Int.cast_one]
    rw [mul_comm (cycActSign c _ : ZMod p), mul_assoc, hsq, mul_one]
  have hread : ∀ (β : Orb → Cyc p → ZMod p) (O₀ : Orb) (c₀ : Cyc p),
      basisCoeff H
        (∑ O : Orb, ∑ c : Cyc p,
          β O c • cycActCochain (ZMod p) H m c (pureBasisCochain H (rep O)))
        (cycActTuple H c₀ (rep O₀)) =
      (cycActSign c₀ (fun i ↦ ((rep O₀).1 i).1.val) : ZMod p) * β O₀ c₀ := by
    intro β O₀ c₀
    have hlin : ∀ (s : Finset Orb) (F : Orb → TensorBarIdx H p m → ZMod p),
        basisCoeff H (∑ O ∈ s, F O) (cycActTuple H c₀ (rep O₀)) =
          ∑ O ∈ s, basisCoeff H (F O) (cycActTuple H c₀ (rep O₀)) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp [basisCoeff]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, basisCoeff_add, ih]
    have hlinC : ∀ (s : Finset (Cyc p)) (F : Cyc p → TensorBarIdx H p m → ZMod p),
        basisCoeff H (∑ c ∈ s, F c) (cycActTuple H c₀ (rep O₀)) =
          ∑ c ∈ s, basisCoeff H (F c) (cycActTuple H c₀ (rep O₀)) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp [basisCoeff]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, basisCoeff_add, ih]
    rw [hlin]
    rw [Finset.sum_eq_single O₀]
    · rw [hlinC, Finset.sum_eq_single c₀]
      · rw [cycActCochain_pureBasisCochain, smul_smul, basisCoeff_smul,
          basisCoeff_pureBasisCochain, ite_eq_left rfl, mul_one, mul_comm]
      · intro c _ hc
        rw [cycActCochain_pureBasisCochain, smul_smul, basisCoeff_smul,
          basisCoeff_pureBasisCochain]
        have hne : cycActTuple H c₀ (rep O₀) ≠ cycActTuple H c (rep O₀) := fun h ↦
          hc (cycActTuple_injective_of_not_const H (hrep_nc O₀) h).symm
        rw [ite_eq_right hne, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro O _ hO
      rw [hlinC]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [cycActCochain_pureBasisCochain, smul_smul, basisCoeff_smul, basisCoeff_pureBasisCochain]
      have hne : cycActTuple H c₀ (rep O₀) ≠ cycActTuple H c (rep O) := fun h ↦ by
        have hpair : (O₀, c₀) = (O, c) := eqOrb.injective (Subtype.ext h)
        exact hO (congrArg Prod.fst hpair).symm
      rw [ite_eq_right hne, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hproj_pure : ∀ τ : ValidTuple H p m,
      tensorBarProj (ZMod p) H p m (pureBasisCochain H τ) = pureBasisCochain H τ := by
    intro τ
    rw [tensorBarProj_eq_sum_pureBasis, Finset.sum_eq_single τ]
    · rw [basisCoeff_pureBasisCochain, ite_eq_left rfl, one_smul]
    · intro σ _ hσ
      rw [basisCoeff_pureBasisCochain, ite_eq_right hσ, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  constructor
  · intro hnorm
    have hsum_zero : ∀ O : Orb, ∑ c : Cyc p, α O c = 0 := by
      intro O₀
      have hnorm_orb :
          ∑ c : Cyc p, cycActCochain (ZMod p) H m c f =
            ∑ O : Orb, ∑ c : Cyc p,
              (∑ c' : Cyc p, α O c') •
                cycActCochain (ZMod p) H m c (pureBasisCochain H (rep O)) := by
        conv_lhs => rw [hf_orb]
        simp_rw [map_sum, map_smul, ← cycActCochain_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun O _ ↦ ?_
        rw [Finset.sum_comm]
        have hre : ∀ c' : Cyc p,
            ∑ c : Cyc p, α O c' •
                cycActCochain (ZMod p) H m (c * c') (pureBasisCochain H (rep O)) =
              ∑ c : Cyc p, α O c' •
                cycActCochain (ZMod p) H m c (pureBasisCochain H (rep O)) := fun c' ↦
          Fintype.sum_equiv (Equiv.mulRight c') _ _ fun _ ↦ rfl
        simp_rw [hre]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_smul]
      have h0 : basisCoeff H (∑ c : Cyc p, cycActCochain (ZMod p) H m c f)
          (cycActTuple H 1 (rep O₀)) = 0 := by rw [hnorm]; simp [basisCoeff]
      rw [hnorm_orb, hread, cycActSign_one, Int.cast_one, one_mul] at h0
      exact h0
    let γ : Orb → Cyc p → ZMod p := fun O c ↦
      -∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val ≤ (Multiplicative.toAdd c).val),
        α O (cycGen p ^ j.val)
    let g : TensorBarIdx H p m → ZMod p :=
      ∑ O : Orb, ∑ c : Cyc p,
        γ O c • cycActCochain (ZMod p) H m c (pureBasisCochain H (rep O))
    refine ⟨g, ?_, ?_⟩
    · dsimp only [g]
      simp_rw [map_sum, map_smul, tensorBarProj_cycActCochain, hproj_pure]
    · rw [hf_orb]
      dsimp only [g]
      simp_rw [map_sum, map_smul, ← cycActCochain_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun O _ ↦ ?_
      have hre : ∑ c : Cyc p,
          γ O c • cycActCochain (ZMod p) H m (cycGen p * c) (pureBasisCochain H (rep O)) =
          ∑ c : Cyc p,
          γ O ((cycGen p)⁻¹ * c) •
            cycActCochain (ZMod p) H m c (pureBasisCochain H (rep O)) :=
        Fintype.sum_equiv (Equiv.mulLeft (cycGen p)) _ _ fun c ↦ by simp
      rw [hre, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← sub_smul]
      congr 1
      set k := (Multiplicative.toAdd c).val
      have hk : k < p := (Multiplicative.toAdd c).val_lt
      have hck : cycGen p ^ k = c := by
        apply Multiplicative.toAdd.injective
        rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]
      by_cases hk0 : k = 0
      · have hc1 : c = 1 := by
          apply Multiplicative.toAdd.injective
          exact ZMod.val_injective p (by simpa [k] using hk0)
        have hinv_val : (Multiplicative.toAdd ((cycGen p)⁻¹ * c)).val = p - 1 := by
          rw [hc1, mul_one, toAdd_inv]
          change (-1 : ZMod p).val = p - 1
          have h1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
            rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
          rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hall : Finset.univ.filter (fun j : Fin p ↦ j.val ≤ p - 1) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := j.isLt; omega
        have h0flt : Finset.univ.filter (fun j : Fin p ↦ j.val ≤ 0) = {⟨0, hp.pos⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        have htot : ∑ j : Fin p, α O (cycGen p ^ j.val) = 0 := by
          have heq : ∑ j : Fin p, α O (cycGen p ^ j.val) = ∑ d : Cyc p, α O d :=
            Fintype.sum_equiv
              ⟨fun j ↦ cycGen p ^ j.val, fun d ↦ ⟨(Multiplicative.toAdd d).val,
                (Multiplicative.toAdd d).val_lt⟩,
                fun j ↦ Fin.ext (by
                  dsimp only; rw [cycGen_pow_toAdd, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]),
                fun d ↦ Multiplicative.toAdd.injective (by
                  dsimp only; rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val])⟩
              _ _ fun _ ↦ rfl
          rw [heq]; exact hsum_zero O
        dsimp only [γ]
        rw [hinv_val, hall, htot, neg_zero, zero_sub, neg_neg, show (Multiplicative.toAdd c).val = 0
          from hk0, h0flt, Finset.sum_singleton, pow_zero, hc1]
      · have hinv_val : (Multiplicative.toAdd ((cycGen p)⁻¹ * c)).val = k - 1 := by
          rw [toAdd_mul, toAdd_inv]
          change (-(1 : ZMod p) + Multiplicative.toAdd c).val = k - 1
          rw [neg_add_eq_sub]
          have hsub : (Multiplicative.toAdd c : ZMod p) - 1 = ((k - 1 : ℕ) : ZMod p) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ZMod.natCast_zmod_val]
          rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hflt : Finset.univ.filter (fun j : Fin p ↦ j.val ≤ k) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin p ↦ j.val ≤ k - 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hni : (⟨k, hk⟩ : Fin p) ∉ Finset.univ.filter (fun j : Fin p ↦ j.val ≤ k - 1) := by
          simp; omega
        dsimp only [γ]
        rw [hinv_val, show (Multiplicative.toAdd c).val = k from rfl, hflt, Finset.sum_insert hni,
          hck]
        ring
  · intro hinv
    have hconst_α : ∀ (O : Orb) (c : Cyc p), α O c = α O 1 := by
      intro O₀ c
      have hgen_eq : cycActCochain (ZMod p) H m (cycGen p) f = f := sub_eq_zero.1 hinv
      have hstep : ∀ d : Cyc p, α O₀ (cycGen p * d) = α O₀ d := by
        intro d
        have hleft : cycActCochain (ZMod p) H m (cycGen p) f =
            ∑ O : Orb, ∑ e : Cyc p,
              α O ((cycGen p)⁻¹ * e) •
                cycActCochain (ZMod p) H m e (pureBasisCochain H (rep O)) := by
          conv_lhs => rw [hf_orb]
          simp_rw [map_sum, map_smul, ← cycActCochain_mul]
          refine Finset.sum_congr rfl fun O _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.mulLeft (cycGen p)) _ _ fun e ↦ by simp
        have h1 := congrArg (fun u ↦ basisCoeff H u (cycActTuple H (cycGen p * d) (rep O₀)))
          hgen_eq
        conv_rhs at h1 => rw [hf_orb]
        rw [hleft, hread, hread, inv_mul_cancel_left] at h1
        have hunit : (cycActSign (cycGen p * d) (fun i ↦ ((rep O₀).1 i).1.val) : ZMod p) *
            (cycActSign (cycGen p * d) (fun i ↦ ((rep O₀).1 i).1.val) : ZMod p) = 1 := by
          rw [← Int.cast_mul, cycActSign_mul_self, Int.cast_one]
        have hmul := congrArg
          ((cycActSign (cycGen p * d) (fun i ↦ ((rep O₀).1 i).1.val) : ZMod p) * ·) h1
        simp only [← mul_assoc, hunit, one_mul] at hmul
        exact hmul.symm
      have hpow : ∀ n : ℕ, α O₀ (cycGen p ^ n) = α O₀ 1 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', hstep, ih]
      have hc : cycGen p ^ (Multiplicative.toAdd c).val = c := by
        apply Multiplicative.toAdd.injective
        rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]
      rw [← hc]; exact hpow _
    let g : TensorBarIdx H p m → ZMod p :=
      ∑ O : Orb, α O 1 • pureBasisCochain H (rep O)
    refine ⟨g, ?_, ?_⟩
    · dsimp only [g]
      simp_rw [map_sum, map_smul, hproj_pure]
    · rw [hf_orb]
      dsimp only [g]
      simp_rw [map_sum, map_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun O _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        rw [hconst_α O c]

end BasisAndOrbits

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witness for `WreathOrbitKill`: `cycActCochain` acts trivially by `1` on `Cyc 2` and
`ker_wreathBarProj_acyclic` holds in degree `0` for `H = Cyc 2, p = 2`. -/
theorem ground_and_sharpness_wreathOrbitKill :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∀ f : TensorBarIdx (Cyc 2) 2 0 → ZMod 2, cycActCochain (ZMod 2) (Cyc 2) 0 1 f = f) ∧
    (∀ δ : ∀ r : Fin 1, TensorBarIdx (Cyc 2) 2 (0 - r.val) → ZMod 2,
      wreathCochainDiff (ZMod 2) (Cyc 2) 0 δ = 0 →
      wreathBarProj (ZMod 2) (Cyc 2) 0 δ = 0 → δ = 0) :=
  ⟨cycActCochain_one (ZMod 2) (Cyc 2) 0, (ker_wreathBarProj_acyclic (ZMod 2) (Cyc 2)).1⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathOrbitKill
