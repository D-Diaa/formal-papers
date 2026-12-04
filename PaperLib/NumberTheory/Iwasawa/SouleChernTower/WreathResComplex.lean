/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Sheared Free Complex `W_• ⊗ B_•(H)^{⊗ p}` and Unshearing Equivalence for `H ≀ C_p`

Constructs the sheared free `k[H ≀ C_p]`-chain complex `wreathComplex k H p`, the unshearing
`k`-linear equivalence `unshearEquiv` to `W_• ⊗_k B_•(H)^{⊗ p}`, and verifies `∂ ∘ ∂ = 0` and
`∂_0 ≫ ε = 0`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex

/-! ### Section 4: Wreath Product Resolution `W_• ⊗ B_•(H)^{⊗ p}` -/

section WreathComplex

variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ) [NeZero p]

/-- Algebra inclusion `k[H^p] →ₐ[k] k[H ≀ C_p]` (`\label{def:sct-wrc-complex}`). -/
@[expose] def baseToWreathMA : MonoidAlgebra k (Fin p → H) →ₐ[k] MonoidAlgebra k (WreathCyc H p) :=
  MonoidAlgebra.mapDomainAlgHom k k (wreathBaseIncl H p)

theorem baseToWreathMA_single (f : Fin p → H) (r : k) :
    baseToWreathMA k H p (MonoidAlgebra.single f r) =
      MonoidAlgebra.single (SemidirectProduct.inl f) r := by
  simp [baseToWreathMA, wreathBaseIncl_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single]

/-- Semidirect conjugation law in `k[H ≀ C_p]`:
`inr(c) * inl(f) = inl(i ↦ f(c⁻¹ • i)) * inr(c)` (`\label{def:sct-wrc-complex}`). -/
lemma inr_mul_inl_wreath (c : Cyc p) (f : Fin p → H) :
    (SemidirectProduct.inr c : WreathCyc H p) * SemidirectProduct.inl f =
      SemidirectProduct.inl (fun i ↦ f (c⁻¹ • i)) * SemidirectProduct.inr c := by
  apply SemidirectProduct.ext
  · funext i
    rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left]
    simp
  · simp

lemma inr_cycGen_mul_single (i : Fin p) (h : H) :
    (SemidirectProduct.inr (cycGen p) : WreathCyc H p) *
        SemidirectProduct.inl (Pi.mulSingle i h) =
      SemidirectProduct.inl (Pi.mulSingle (shiftIdxInv (NeZero.pos p) i) h) *
        SemidirectProduct.inr (cycGen p) := by
  rw [inr_mul_inl_wreath]
  congr 2; funext j
  rw [cycGen_inv_smul]
  by_cases hj : j = shiftIdxInv (NeZero.pos p) i
  · subst hj; rw [shiftIdx_inv, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have hj' : shiftIdx (NeZero.pos p) j ≠ i := fun heq ↦ hj (by rw [← heq, shiftIdxInv_inv])
    rw [Pi.mulSingle_eq_of_ne hj', Pi.mulSingle_eq_of_ne hj]

/-- Horizontal differential `∂_H` on `free k (WreathCyc H p) (WreathIdx H p (d + 1))`
(sheared basis: `∂_H(e_{s+1} ⊗ x) = σ • (e_s ⊗ σ⁻¹ • x) - e_s ⊗ x` for odd `s + 1`, and
`∑_{c : Cyc p} c • (e_s ⊗ c⁻¹ • x)` for even `s + 1`) (`\label{def:sct-wrc-complex}`). -/
@[expose] def wreathDiffH (d : ℕ) :
    free k (WreathCyc H p) (WreathIdx H p (d + 1)) ⟶ free k (WreathCyc H p) (WreathIdx H p d) :=
  freeLift k (WreathCyc H p) _ fun ⟨r, x⟩ ↦
    Fin.cases (motive := fun r : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - r.val) →
        free k (WreathCyc H p) (WreathIdx H p d))
      (fun _ ↦ 0)
      (fun s x' ↦
        let y : TensorBarIdx H p (d - s.val) :=
          ⟨x'.deg, x'.sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val), x'.tuple⟩
        if Odd (s.val + 1) then
          (cycActSign (cycGen p)⁻¹ y.deg : k) •
            Finsupp.single ⟨s, cycActBar (cycGen p)⁻¹ y⟩
              (MonoidAlgebra.single (SemidirectProduct.inr (cycGen p)) 1) -
            Finsupp.single ⟨s, y⟩ (MonoidAlgebra.single 1 1)
        else
          ∑ c : Cyc p,
            (cycActSign c⁻¹ y.deg : k) •
              Finsupp.single ⟨s, cycActBar c⁻¹ y⟩
                (MonoidAlgebra.single (SemidirectProduct.inr c) 1)) r x

/-- Vertical differential `∂_V` on `free k (WreathCyc H p) (WreathIdx H p (d + 1))`:
`∂_V(e_r ⊗ x) = (-1)^r • e_r ⊗ ∂_⊗(x)` (`\label{def:sct-wrc-complex}`). -/
@[expose] def wreathDiffV (d : ℕ) :
    free k (WreathCyc H p) (WreathIdx H p (d + 1)) ⟶ free k (WreathCyc H p) (WreathIdx H p d) :=
  freeLift k (WreathCyc H p) _ fun ⟨r, x⟩ ↦
    Fin.lastCases (motive := fun r : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - r.val) →
        free k (WreathCyc H p) (WreathIdx H p d))
      (fun _ ↦ 0)
      (fun s x' ↦
        let x'' : TensorBarIdx H p (d - s.val + 1) :=
          ⟨x'.deg, x'.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)), x'.tuple⟩
        (-1 : k) ^ s.val •
          Finsupp.mapDomain (fun y ↦ (⟨s, y⟩ : WreathIdx H p d))
            (((tensorBarDiff k H p (d - s.val)).hom
              (Finsupp.single x'' (MonoidAlgebra.single 1 1))).mapRange
                (baseToWreathMA k H p) (map_zero _))) r x

/-- Total differential `∂ = ∂_H + ∂_V` on `W_• ⊗ B_•(H)^{⊗ p}`
(`\label{def:sct-wrc-complex}`). -/
@[expose] def wreathDiff (d : ℕ) :
    free k (WreathCyc H p) (WreathIdx H p (d + 1)) ⟶ free k (WreathCyc H p) (WreathIdx H p d) :=
  wreathDiffH k H p d + wreathDiffV k H p d

theorem wreathDiff_eq_add (d : ℕ) :
    wreathDiff k H p d = wreathDiffH k H p d + wreathDiffV k H p d := by rfl

theorem wreathDiffH_single_zero (d : ℕ) (x : TensorBarIdx H p (d + 1 - (0 : Fin (d + 2)).val)) :
    (wreathDiffH k H p d).hom (Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1)) = 0 := by
  simp [wreathDiffH]; rfl

theorem wreathDiffH_single_succ (d : ℕ) (s : Fin (d + 1))
    (x : TensorBarIdx H p (d + 1 - s.succ.val)) :
    (wreathDiffH k H p d).hom (Finsupp.single ⟨s.succ, x⟩ (MonoidAlgebra.single 1 1)) =
      let y : TensorBarIdx H p (d - s.val) :=
        ⟨x.deg, x.sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val), x.tuple⟩
      if Odd (s.val + 1) then
        (cycActSign (cycGen p)⁻¹ y.deg : k) •
          Finsupp.single ⟨s, cycActBar (cycGen p)⁻¹ y⟩
            (MonoidAlgebra.single (SemidirectProduct.inr (cycGen p)) 1) -
          Finsupp.single ⟨s, y⟩ (MonoidAlgebra.single 1 1)
      else
        ∑ c : Cyc p,
          (cycActSign c⁻¹ y.deg : k) •
            Finsupp.single ⟨s, cycActBar c⁻¹ y⟩
              (MonoidAlgebra.single (SemidirectProduct.inr c) 1) := by
  simp [wreathDiffH]; rfl

theorem wreathDiffV_single_last (d : ℕ)
    (x : TensorBarIdx H p (d + 1 - (Fin.last (d + 1)).val)) :
    (wreathDiffV k H p d).hom
      (Finsupp.single ⟨Fin.last (d + 1), x⟩ (MonoidAlgebra.single 1 1)) = 0 := by
  simp [wreathDiffV]

theorem wreathDiffV_single_castSucc (d : ℕ) (s : Fin (d + 1))
    (x : TensorBarIdx H p (d + 1 - s.castSucc.val)) :
    (wreathDiffV k H p d).hom (Finsupp.single ⟨s.castSucc, x⟩ (MonoidAlgebra.single 1 1)) =
      (-1 : k) ^ s.val •
        Finsupp.mapDomain (fun y ↦ (⟨s, y⟩ : WreathIdx H p d))
          (((tensorBarDiff k H p (d - s.val)).hom
            (Finsupp.single
              ⟨x.deg, x.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)), x.tuple⟩
              (MonoidAlgebra.single 1 1))).mapRange
              (baseToWreathMA k H p) (map_zero _)) := by
  simp [wreathDiffV]

/-- Augmentation `ε : (W_• ⊗ B_•(H)^{⊗ p})_0 ⟶ Rep.trivial k (WreathCyc H p) k`
(`\label{def:sct-wrc-complex}`). -/
@[expose] def wreathAug :
    free k (WreathCyc H p) (WreathIdx H p 0) ⟶ Rep.trivial k (WreathCyc H p) k :=
  freeLift k (WreathCyc H p) (Rep.trivial k (WreathCyc H p) k) fun _ ↦ (1 : k)

@[simp] theorem wreathAug_single_one (x : TensorBarIdx H p (0 - (0 : Fin 1).val)) :
    (wreathAug k H p).hom (Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1)) = 1 := by
  simp [wreathAug]

/-- Unsheared degree-`d` `k`-module basis `(c, r, g, y)` representing `(c • e_r) ⊗ (g • [y])`
in `W_• ⊗_k B_•(H)^{⊗ p}` (`\label{def:sct-wrc-unshear}`). -/
abbrev UnshearedIdx (H : Type) (p d : ℕ) : Type :=
  Σ r : Fin (d + 1), Cyc p × (Fin p → H) × TensorBarIdx H p (d - r.val)

/-- Unshearing `k`-linear equivalence from the sheared free `k[W]`-module
`free k (WreathCyc H p) (WreathIdx H p d)` to the unsheared tensor product
`UnshearedIdx H p d →₀ k`: sends `(g, c) • (e_r ⊗ [x])` to
`cycActSign c x.deg • (c • e_r) ⊗ (g • [c • x])` (`\label{def:sct-wrc-unshear}`). -/
@[expose] def unshearEquiv (d : ℕ) :
    (free k (WreathCyc H p) (WreathIdx H p d)).V ≃ₗ[k] (UnshearedIdx H p d →₀ k) :=
  LinearEquiv.ofLinearMap
    (Finsupp.lsum k fun ⟨r, x⟩ ↦
      (Finsupp.lsum k fun w : WreathCyc H p ↦
        LinearMap.toSpanSingleton k _
          (Finsupp.single ⟨r, w.right, w.left, cycActBar w.right x⟩
            (cycActSign w.right x.deg : k))) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    (Finsupp.lsum k fun ⟨r, c, g, y⟩ ↦
      LinearMap.toSpanSingleton k _
        (Finsupp.single ⟨r, cycActBar c⁻¹ y⟩
          (MonoidAlgebra.single (SemidirectProduct.mk g c) (cycActSign c⁻¹ y.deg : k))))
    (by
      apply Finsupp.lhom_ext'; intro ⟨r, c, g, y⟩; apply LinearMap.ext; intro a
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
        MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.smul_single, MonoidAlgebra.smul_single,
        smul_eq_mul, MonoidAlgebra.coeff_single]
      rw [← cycActBar_mul, mul_inv_cancel, cycActBar_one]
      congr 1
      have hsign : (cycActSign c (cycActBar c⁻¹ y).deg : k) * (cycActSign c⁻¹ y.deg : k) = 1 := by
        rw [cycActBar_deg, ← Int.cast_mul, cycActSign_mul_inv, Int.cast_one]
      calc a * (cycActSign c⁻¹ y.deg : k) * (cycActSign c (cycActBar c⁻¹ y).deg : k)
          = a * ((cycActSign c (cycActBar c⁻¹ y).deg : k) * (cycActSign c⁻¹ y.deg : k)) := by ring
        _ = a := by rw [hsign, mul_one])
    (by
      apply Finsupp.lhom_ext'; intro ⟨r, x⟩
      apply LinearMap.ext; intro m
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
      induction m using MonoidAlgebra.induction_on with
      | of w =>
        rw [MonoidAlgebra.of_apply]
        simp only [Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
          Finsupp.smul_single, smul_eq_mul, one_mul, MonoidAlgebra.smul_single]
        rw [← cycActBar_mul, inv_mul_cancel, cycActBar_one]
        have hmk : SemidirectProduct.mk w.left w.right = w := SemidirectProduct.ext rfl rfl
        have hsign : (cycActSign w.right x.deg : k) *
            (cycActSign w.right⁻¹ (cycActBar w.right x).deg : k) = 1 := by
          rw [cycActBar_deg, ← Int.cast_mul, mul_comm, ← cycActSign_mul, inv_mul_cancel,
            cycActSign_one, Int.cast_one]
        rw [hmk, hsign]
      | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
      | smul _ _ hm => rw [← Finsupp.smul_single, map_smul, map_smul, hm])

@[simp] theorem wreathAug_single (x : TensorBarIdx H p (0 - (0 : Fin 1).val))
    (w : WreathCyc H p) (c : k) :
    (wreathAug k H p).hom (Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single w c)) = c := by
  have hs : Finsupp.single (⟨0, x⟩ : WreathIdx H p 0) (MonoidAlgebra.single w c) =
      c • (free k (WreathCyc H p) (WreathIdx H p 0)).ρ w
        (Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1)) := by
    simp [Rep.free, Representation.ofMulAction_single, Finsupp.smul_single,
      MonoidAlgebra.smul_single]
  rw [hs, map_smul, Rep.hom_comm_apply, wreathAug_single_one]
  simp

@[simp] theorem unshearEquiv_symm_single (d : ℕ) (r : Fin (d + 1)) (c : Cyc p) (g : Fin p → H)
    (y : TensorBarIdx H p (d - r.val)) (a : k) :
    (unshearEquiv k H p d).symm (Finsupp.single ⟨r, c, g, y⟩ a) =
      Finsupp.single ⟨r, cycActBar c⁻¹ y⟩
        (MonoidAlgebra.single (SemidirectProduct.mk g c) (a * (cycActSign c⁻¹ y.deg : k))) := by
  simp [unshearEquiv, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul]

lemma unshearEquiv_single (d : ℕ) (r : Fin (d + 1)) (x : TensorBarIdx H p (d - r.val))
    (w : WreathCyc H p) (a : k) :
    unshearEquiv k H p d (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single w a)) =
      Finsupp.single ⟨r, w.right, w.left, cycActBar w.right x⟩
        (a * (cycActSign w.right x.deg : k)) := by
  simp [unshearEquiv, Finsupp.smul_single, smul_eq_mul]

/-- Unsheared horizontal differential acting ONLY on `(r, c)` (`\label{def:sct-wrc-unshear}`). -/
@[expose] def unshearedDiffH (d : ℕ) :
    (UnshearedIdx H p (d + 1) →₀ k) →ₗ[k] (UnshearedIdx H p d →₀ k) :=
  Finsupp.lsum k fun ⟨r, c, g, y⟩ ↦
    LinearMap.toSpanSingleton k _ <|
      Fin.cases (motive := fun r : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - r.val) →
          (UnshearedIdx H p d →₀ k))
        (fun _ ↦ 0)
        (fun s y' ↦
          let y₀ : TensorBarIdx H p (d - s.val) :=
            ⟨y'.deg, y'.sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val), y'.tuple⟩
          if Odd (s.val + 1) then
            Finsupp.single ⟨s, c * cycGen p, g, y₀⟩ 1 - Finsupp.single ⟨s, c, g, y₀⟩ 1
          else
            ∑ t : Cyc p, Finsupp.single ⟨s, c * t, g, y₀⟩ 1) r y

/-- Unsheared vertical differential acting ONLY on `(g, y)` via `(-1)^r • tensorBarDiff`
(`\label{def:sct-wrc-unshear}`). -/
@[expose] def unshearedDiffV (d : ℕ) :
    (UnshearedIdx H p (d + 1) →₀ k) →ₗ[k] (UnshearedIdx H p d →₀ k) :=
  Finsupp.lsum k fun ⟨r, c, g, y⟩ ↦
    LinearMap.toSpanSingleton k _ <|
      Fin.lastCases (motive := fun r : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - r.val) →
          (UnshearedIdx H p d →₀ k))
        (fun _ ↦ 0)
        (fun s y' ↦
          let y'' : TensorBarIdx H p (d - s.val + 1) :=
            ⟨y'.deg, y'.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)), y'.tuple⟩
          (-1 : k) ^ s.val •
            (Finsupp.lsum k fun z : TensorBarIdx H p (d - s.val) ↦
              (Finsupp.lsum k fun h : Fin p → H ↦
                LinearMap.toSpanSingleton k _ (Finsupp.single ⟨s, c, h, z⟩ 1)) ∘ₗ
                (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
              ((tensorBarDiff k H p (d - s.val)).hom
                (Finsupp.single y'' (MonoidAlgebra.single g 1)))) r y

omit [Group H] in
theorem unshearedDiffH_single (d : ℕ) (r : Fin (d + 2)) (c : Cyc p) (g : Fin p → H)
    (y : TensorBarIdx H p (d + 1 - r.val)) (a : k) :
    unshearedDiffH k H p d (Finsupp.single ⟨r, c, g, y⟩ a) =
      a • Fin.cases (motive := fun r : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - r.val) →
          (UnshearedIdx H p d →₀ k))
        (fun _ ↦ 0)
        (fun s y' ↦
          let y₀ : TensorBarIdx H p (d - s.val) :=
            ⟨y'.deg, y'.sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val), y'.tuple⟩
          if Odd (s.val + 1) then
            Finsupp.single ⟨s, c * cycGen p, g, y₀⟩ 1 - Finsupp.single ⟨s, c, g, y₀⟩ 1
          else
            ∑ t : Cyc p, Finsupp.single ⟨s, c * t, g, y₀⟩ 1) r y := by
  simp [unshearedDiffH]

omit [NeZero p] in
theorem unshearedDiffV_single (d : ℕ) (r : Fin (d + 2)) (c : Cyc p) (g : Fin p → H)
    (y : TensorBarIdx H p (d + 1 - r.val)) (a : k) :
    unshearedDiffV k H p d (Finsupp.single ⟨r, c, g, y⟩ a) =
      a • Fin.lastCases (motive := fun r : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - r.val) →
          (UnshearedIdx H p d →₀ k))
        (fun _ ↦ 0)
        (fun s y' ↦
          let y'' : TensorBarIdx H p (d - s.val + 1) :=
            ⟨y'.deg, y'.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)), y'.tuple⟩
          (-1 : k) ^ s.val •
            (Finsupp.lsum k fun z : TensorBarIdx H p (d - s.val) ↦
              (Finsupp.lsum k fun h : Fin p → H ↦
                LinearMap.toSpanSingleton k _ (Finsupp.single ⟨s, c, h, z⟩ 1)) ∘ₗ
                (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
              ((tensorBarDiff k H p (d - s.val)).hom
                (Finsupp.single y'' (MonoidAlgebra.single g 1)))) r y := by
  simp [unshearedDiffV]

theorem unshearEquiv_wreathDiffH (d : ℕ) (u : (free k (WreathCyc H p) (WreathIdx H p (d + 1))).V) :
    unshearEquiv k H p d ((wreathDiffH k H p d).hom u) =
      unshearedDiffH k H p d (unshearEquiv k H p (d + 1) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single idx m =>
    rcases idx with ⟨r, x⟩
    induction m using MonoidAlgebra.induction_on with
    | of w =>
      rw [MonoidAlgebra.of_apply, map_free_single_mul_gen, unshearEquiv_single, one_mul]
      refine Fin.cases (motive := fun r : Fin (d + 2) ↦ ∀ x : TensorBarIdx H p (d + 1 - r.val),
          unshearEquiv k H p d
            (((wreathDiffH k H p d).hom (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single w 1 * ·) (mul_zero _)) =
          unshearedDiffH k H p d
            (Finsupp.single ⟨r, w.right, w.left, cycActBar w.right x⟩
              (cycActSign w.right x.deg : k)))
        (fun x ↦ by
          rw [wreathDiffH_single_zero, Finsupp.mapRange_zero, map_zero]
          dsimp only [unshearedDiffH]
          rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.cases_zero, smul_zero])
        (fun s x ↦ by
          rw [wreathDiffH_single_succ]
          dsimp only [unshearedDiffH]
          simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.cases_succ]
          let y : TensorBarIdx H p (d - s.val) :=
            ⟨x.deg, x.sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val), x.tuple⟩
          have hbar_cast :
              (⟨(cycActBar w.right x).deg,
                  (cycActBar w.right x).sum_deg.trans (Nat.succ_sub_succ_eq_sub d s.val),
                  (cycActBar w.right x).tuple⟩ : TensorBarIdx H p (d - s.val)) =
                cycActBar w.right y := by
            refine (TensorBarIdx.ext_iff' _ _).2 ⟨?_, ?_⟩
            · rw [cycActBar_deg, cycActBar_deg]
            · refine Function.hfunext rfl fun i j hij ↦ ?_
              obtain rfl : i = j := eq_of_heq hij
              have h1 := shiftBarIdxPow_tuple (NeZero.pos p) (Multiplicative.toAdd w.right).val x i
              have h2 := shiftBarIdxPow_tuple (NeZero.pos p) (Multiplicative.toAdd w.right).val y i
              exact h1.trans h2.symm
          rw [hbar_cast]
          have hstep (c : Cyc p) :
              unshearEquiv k H p d
                ((Finsupp.single (⟨s, cycActBar c⁻¹ y⟩ : WreathIdx H p d)
                  (MonoidAlgebra.single (w * SemidirectProduct.inr c)
                    (cycActSign c⁻¹ y.deg : k)))) =
              Finsupp.single ⟨s, w.right * c, w.left, cycActBar w.right y⟩
                (cycActSign w.right x.deg : k) := by
            rw [unshearEquiv_single]
            have hleft : (w * SemidirectProduct.inr c).left = w.left := by
              funext i; rw [TauCeti.PermutationWreathProduct.mul_left]; simp
            have hright : (w * SemidirectProduct.inr c).right = w.right * c := by simp
            rw [hleft, hright, ← cycActBar_mul, mul_assoc, mul_inv_cancel, mul_one]
            congr 1
            rw [cycActBar_deg, ← Int.cast_mul, mul_comm, ← cycActSign_mul, mul_assoc,
              mul_inv_cancel, mul_one]
          split_ifs with hodd
          · rw [Finsupp.mapRange_sub (mul_sub _), mapRange_mulLeft_smul, Finsupp.mapRange_single,
              Finsupp.mapRange_single, map_sub, map_smul, MonoidAlgebra.single_mul_single,
              MonoidAlgebra.single_mul_single, one_mul, mul_one,
              ← map_smul, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
              hstep (cycGen p), unshearEquiv_single, one_mul, smul_sub]
            simp only [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
          · rw [mapRange_mulLeft_finset_sum, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [mapRange_mulLeft_smul, Finsupp.mapRange_single,
              MonoidAlgebra.single_mul_single, one_mul, Finsupp.smul_single,
              MonoidAlgebra.smul_single, smul_eq_mul, mul_one, hstep c, Finsupp.smul_single,
              smul_eq_mul, mul_one]) r x
    | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
    | smul _ _ hm => rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, hm]

/-- Cyclic equivariance of `tensorBarDiff` under single right shift `shiftBarIdx`
(`\label{lem:sct-wrc-shift-diff}`). -/
private lemma tensorBarDiff_shiftBarIdx (m : ℕ) (x : TensorBarIdx H p (m + 1)) (g : Fin p → H) :
    let liftU : (free k (Fin p → H) (TensorBarIdx H p m)).V →ₗ[k]
        ((Fin p → H) × TensorBarIdx H p m →₀ k) :=
      Finsupp.lsum k fun z ↦
        (Finsupp.lsum k fun h : Fin p → H ↦
          LinearMap.toSpanSingleton k _ (Finsupp.single (h, z) 1)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
    let shiftU : ((Fin p → H) × TensorBarIdx H p m →₀ k) →ₗ[k]
        ((Fin p → H) × TensorBarIdx H p m →₀ k) :=
      Finsupp.lsum k fun ⟨h, z⟩ ↦
        LinearMap.toSpanSingleton k _
          (Finsupp.single (fun i ↦ h (shiftIdx (NeZero.pos p) i),
              shiftBarIdx (NeZero.pos p) z) (shiftDegSign (NeZero.pos p) z.deg : k))
    shiftU (liftU ((tensorBarDiff k H p m).hom (Finsupp.single x (MonoidAlgebra.single g 1)))) =
      (shiftDegSign (NeZero.pos p) x.deg : k) •
        liftU ((tensorBarDiff k H p m).hom
          (Finsupp.single (shiftBarIdx (NeZero.pos p) x)
            (MonoidAlgebra.single (fun i ↦ g (shiftIdx (NeZero.pos p) i)) 1))) := by
  intro liftU shiftU
  have hlift (z : TensorBarIdx H p m) (h : Fin p → H) (c : k) :
      liftU (Finsupp.single z (MonoidAlgebra.single h c)) = Finsupp.single (h, z) c := by
    simp [liftU, Finsupp.smul_single]
  have hshift (z : TensorBarIdx H p m) (h : Fin p → H) (c : k) :
      shiftU (Finsupp.single (h, z) c) =
        Finsupp.single (fun i ↦ h (shiftIdx (NeZero.pos p) i), shiftBarIdx (NeZero.pos p) z)
          (c * (shiftDegSign (NeZero.pos p) z.deg : k)) := by
    simp [shiftU, Finsupp.smul_single, smul_eq_mul]
  conv_lhs => rw [map_free_single_mul_gen]
  conv_rhs => rw [map_free_single_mul_gen]
  rw [tensorBarDiff_eq_sum_coord, rep_hom_sum_apply, rep_hom_sum_apply,
    mapRange_mulLeft_finset_sum, mapRange_mulLeft_finset_sum, map_sum, map_sum, map_sum,
    Finset.smul_sum]
  refine Fintype.sum_equiv
    ⟨shiftIdxInv (NeZero.pos p), shiftIdx (NeZero.pos p),
      shiftIdx_inv (NeZero.pos p), shiftIdxInv_inv (NeZero.pos p)⟩ _ _ fun i ↦ ?_
  dsimp only [Equiv.coe_fn_mk]
  rcases hdi : x.deg i with _ | ni
  · rw [coordBarDiff_single_zero k H p m i x hdi,
      coordBarDiff_single_zero k H p m (shiftIdxInv (NeZero.pos p) i) (shiftBarIdx (NeZero.pos p) x)
        (by simp [shiftBarIdx_deg, shiftDeg_apply, shiftIdx_inv, hdi]),
      Finsupp.mapRange_zero, Finsupp.mapRange_zero, map_zero, map_zero, smul_zero]
  · have hdi' : (shiftBarIdx (NeZero.pos p) x).deg (shiftIdxInv (NeZero.pos p) i) = ni + 1 := by
      simp [shiftBarIdx_deg, shiftDeg_apply, shiftIdx_inv, hdi]
    rw [coordBarDiff_single_succ k H p m i x hdi,
      coordBarDiff_single_succ k H p m (shiftIdxInv (NeZero.pos p) i) _ hdi',
      mapRange_mulLeft_smul, mapRange_mulLeft_smul, Finsupp.mapRange_add (mul_add _),
      Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single, Finsupp.mapRange_single,
      mapRange_mulLeft_finset_sum, mapRange_mulLeft_finset_sum]
    simp only [Finsupp.mapRange_single, MonoidAlgebra.single_mul_single,
      one_mul, mul_one, map_smul, map_add, map_sum, hlift, hshift, smul_smul]
    have hsign_eq :
        (zSign (degPrefix x.deg i) : k) *
            (shiftDegSign (NeZero.pos p) (Function.update x.deg i ni) : k) =
          (shiftDegSign (NeZero.pos p) x.deg : k) *
            (zSign (degPrefix (shiftBarIdx (NeZero.pos p) x).deg
              (shiftIdxInv (NeZero.pos p) i)) : k) := by
      rw [← Int.cast_mul, ← Int.cast_mul, shiftDegSign_update (NeZero.pos p) x.deg i hdi]; rfl
    have hxi_eq : ((shiftBarIdx (NeZero.pos p) x).tuple (shiftIdxInv (NeZero.pos p) i) ∘
        Fin.cast hdi'.symm) = x.tuple i ∘ Fin.cast hdi.symm := by
      funext l
      simp only [Function.comp_apply, shiftBarIdx_tuple]
      have haux : ∀ (j : Fin p) (hj : j = i) (h1 : x.deg j = ni + 1),
          x.tuple j (Fin.cast h1.symm l) = x.tuple i (Fin.cast hdi.symm l) := by
        rintro _ rfl _; rfl
      exact haux _ (shiftIdx_inv (NeZero.pos p) i) hdi'
    rw [hxi_eq, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one,
        shiftBarIdx_updateBarIdx]
      congr 1
      congr 1; funext j
      simp only [Pi.mul_apply]
      congr 1
      by_cases hj : j = shiftIdxInv (NeZero.pos p) i
      · subst hj; rw [shiftIdx_inv, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · have hj' : shiftIdx (NeZero.pos p) j ≠ i := fun h ↦ hj (by rw [← h, shiftIdxInv_inv])
        rw [Pi.mulSingle_eq_of_ne hj', Pi.mulSingle_eq_of_ne hj]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
        shiftBarIdx_updateBarIdx]
      congr 1
      calc (zSign (degPrefix x.deg i) : k) *
              ((-1 : k) ^ (j.val + 1) * (shiftDegSign (NeZero.pos p)
                (updateBarIdx x i hdi _).deg : k))
          = ((-1 : k) ^ (j.val + 1)) * ((zSign (degPrefix x.deg i) : k) *
              (shiftDegSign (NeZero.pos p) (Function.update x.deg i ni) : k)) := by
            simp only [updateBarIdx_deg]; ring
        _ = ((-1 : k) ^ (j.val + 1)) * ((shiftDegSign (NeZero.pos p) x.deg : k) *
              (zSign (degPrefix (shiftBarIdx (NeZero.pos p) x).deg
                (shiftIdxInv (NeZero.pos p) i)) : k)) := by rw [hsign_eq]
        _ = _ := by ring

theorem unshearEquiv_wreathDiffV (d : ℕ)
    (u : (free k (WreathCyc H p) (WreathIdx H p (d + 1))).V) :
    unshearEquiv k H p d ((wreathDiffV k H p d).hom u) =
      unshearedDiffV k H p d (unshearEquiv k H p (d + 1) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single idx m =>
    rcases idx with ⟨r, x⟩
    induction m using MonoidAlgebra.induction_on with
    | of w =>
      rw [MonoidAlgebra.of_apply, map_free_single_mul_gen, unshearEquiv_single, one_mul]
      refine Fin.lastCases (motive := fun r : Fin (d + 2) ↦ ∀ x : TensorBarIdx H p (d + 1 - r.val),
          unshearEquiv k H p d
            (((wreathDiffV k H p d).hom (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single w 1 * ·) (mul_zero _)) =
          unshearedDiffV k H p d
            (Finsupp.single ⟨r, w.right, w.left, cycActBar w.right x⟩
              (cycActSign w.right x.deg : k)))
        (fun x ↦ by
          rw [wreathDiffV_single_last, Finsupp.mapRange_zero, map_zero]
          simp [unshearedDiffV])
        (fun s x ↦ by
          rw [wreathDiffV_single_castSucc]
          dsimp only [unshearedDiffV]
          simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.lastCases_castSucc,
            mapRange_mulLeft_smul, map_smul]
          -- Pull `(-1)^s` out; remaining goal is `Cyc p`-equivariance of `tensorBarDiff`!
          rw [smul_comm]
          congr 1
          let x'' : TensorBarIdx H p (d - s.val + 1) :=
            ⟨x.deg, x.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)), x.tuple⟩
          have hbar_cast :
              (⟨(cycActBar w.right x).deg,
                  (cycActBar w.right x).sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)),
                  (cycActBar w.right x).tuple⟩ : TensorBarIdx H p (d - s.val + 1)) =
                cycActBar w.right x'' := by
            refine (TensorBarIdx.ext_iff' _ _).2 ⟨by rw [cycActBar_deg, cycActBar_deg], ?_⟩
            refine Function.hfunext rfl fun i j hij ↦ ?_
            obtain rfl : i = j := eq_of_heq hij
            exact (shiftBarIdxPow_tuple (NeZero.pos p) _ x i).trans
              (shiftBarIdxPow_tuple (NeZero.pos p) _ x'' i).symm
          rw [hbar_cast]
          -- Induct on `t = (Multiplicative.toAdd w.right).val` using `tensorBarDiff_shiftBarIdx`!
          let embedS : ((Fin p → H) × TensorBarIdx H p (d - s.val) →₀ k) →ₗ[k]
              (UnshearedIdx H p d →₀ k) :=
            Finsupp.lmapDomain k k fun ⟨h, z⟩ ↦ (⟨s, w.right, w.left * h, z⟩ : UnshearedIdx H p d)
          let liftU : (free k (Fin p → H) (TensorBarIdx H p (d - s.val))).V →ₗ[k]
              ((Fin p → H) × TensorBarIdx H p (d - s.val) →₀ k) :=
            Finsupp.lsum k fun z ↦
              (Finsupp.lsum k fun h : Fin p → H ↦
                LinearMap.toSpanSingleton k _ (Finsupp.single (h, z) 1)) ∘ₗ
                (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
          let shiftU : ((Fin p → H) × TensorBarIdx H p (d - s.val) →₀ k) →ₗ[k]
              ((Fin p → H) × TensorBarIdx H p (d - s.val) →₀ k) :=
            Finsupp.lsum k fun ⟨h, z⟩ ↦
              LinearMap.toSpanSingleton k _
                (Finsupp.single (fun i ↦ h (shiftIdx (NeZero.pos p) i),
                    shiftBarIdx (NeZero.pos p) z) (shiftDegSign (NeZero.pos p) z.deg : k))
          have hiter : ∀ (t : ℕ) (z : TensorBarIdx H p (d - s.val + 1)),
              (shiftU ^ t) (liftU ((tensorBarDiff k H p (d - s.val)).hom
                (Finsupp.single z (MonoidAlgebra.single 1 1)))) =
              (shiftDegSignPow (NeZero.pos p) t z.deg : k) •
                liftU ((tensorBarDiff k H p (d - s.val)).hom
                  (Finsupp.single (shiftBarIdxPow (NeZero.pos p) t z)
                    (MonoidAlgebra.single 1 1))) := by
            intro t; induction t with
            | zero => intro z; simp [shiftDegSignPow_zero, shiftBarIdxPow_zero]
            | succ t ih =>
              intro z
              rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
                tensorBarDiff_shiftBarIdx, smul_smul, shiftDegSignPow_succ, Int.cast_mul, mul_comm,
                shiftBarIdxPow_deg]
              rfl
          -- Identify LHS with `embedS ((shiftU ^ t) (liftU (tensorBarDiff x'')))`
          have hLHS : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (d - s.val))).V,
              unshearEquiv k H p d
                ((Finsupp.mapDomain (fun y ↦ (⟨s, y⟩ : WreathIdx H p d))
                  (v.mapRange (baseToWreathMA k H p) (map_zero _))).mapRange
                    (MonoidAlgebra.single w 1 * ·) (mul_zero _)) =
              embedS ((shiftU ^ (Multiplicative.toAdd w.right).val) (liftU v)) := by
            intro v
            induction v using Finsupp.induction_linear with
            | zero => simp
            | add _ _ h₁ h₂ =>
              simp only [Finsupp.mapRange_add (map_add _), Finsupp.mapDomain_add,
                Finsupp.mapRange_add (mul_add _), map_add, h₁, h₂]
            | single z a =>
              induction a using MonoidAlgebra.induction_on with
              | of f =>
                rw [MonoidAlgebra.of_apply, Finsupp.mapRange_single, baseToWreathMA_single,
                  Finsupp.mapDomain_single, Finsupp.mapRange_single,
                  MonoidAlgebra.single_mul_single, one_mul, unshearEquiv_single, one_mul]
                have hw_right : (w * SemidirectProduct.inl f).right = w.right := by simp
                have hw_left : (w * SemidirectProduct.inl f).left =
                    w.left * fun i ↦
                      f ((shiftIdx (NeZero.pos p))^[(Multiplicative.toAdd w.right).val] i) := by
                  funext i
                  rw [TauCeti.PermutationWreathProduct.mul_left, Pi.mul_apply]
                  congr 1
                  refine congrArg f (Fin.ext ?_)
                  rw [shiftIdx_pow_apply, cyc_smul_val, toAdd_inv]
                  have hval : (-Multiplicative.toAdd w.right).val =
                      (p - (Multiplicative.toAdd w.right).val) % p := by
                    rw [ZMod.neg_val']
                  have hval' : (i.val + (-Multiplicative.toAdd w.right).val) % p =
                      (i.val + (Multiplicative.toAdd w.right).val * (p - 1)) % p := by
                    rw [hval, Nat.add_mod_mod]
                    have hlt := ZMod.val_lt (Multiplicative.toAdd w.right)
                    have h1 : i.val + (p - (Multiplicative.toAdd w.right).val) +
                        (Multiplicative.toAdd w.right).val * p =
                        i.val + (Multiplicative.toAdd w.right).val * (p - 1) + p := by
                      have : 1 ≤ p := NeZero.pos p; zify [this, hlt.le]; ring
                    have h2 := congrArg (· % p) h1
                    simpa [Nat.add_mul_mod_self_right, Nat.add_mod_right] using h2
                  exact hval'
                rw [hw_right, hw_left]
                have hpow_shift : ∀ (t : ℕ) (h : Fin p → H) (z : TensorBarIdx H p (d - s.val)),
                    (shiftU ^ t) (Finsupp.single (h, z) 1) =
                      Finsupp.single
                        (fun i ↦ h ((shiftIdx (NeZero.pos p))^[t] i),
                          shiftBarIdxPow (NeZero.pos p) t z)
                        (shiftDegSignPow (NeZero.pos p) t z.deg : k) := by
                  intro t; induction t with
                  | zero => intro h z; simp [shiftBarIdxPow_zero, shiftDegSignPow_zero]
                  | succ t ih =>
                    intro h z
                    rw [pow_succ', mul_apply_eq_comp, ih]
                    simp only [shiftU, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
                      Finsupp.smul_single, smul_eq_mul, shiftBarIdxPow_succ, shiftBarIdxPow_deg,
                      shiftDegSignPow_succ, Int.cast_mul, mul_comm, Function.iterate_succ_apply]
                have hlift : liftU (Finsupp.single z (MonoidAlgebra.single f 1)) =
                    Finsupp.single (f, z) 1 := by simp [liftU]
                rw [hlift, hpow_shift]
                simp only [embedS, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
                rfl
              | add _ _ h₁ h₂ =>
                simp only [Finsupp.single_add, Finsupp.mapRange_add (map_add _),
                  Finsupp.mapDomain_add, Finsupp.mapRange_add (mul_add _), map_add, h₁, h₂]
              | smul c a ha =>
                have hmr : (c • Finsupp.single z a).mapRange (baseToWreathMA k H p) (map_zero _) =
                    c • (Finsupp.single z a).mapRange (baseToWreathMA k H p) (map_zero _) := by
                  ext idx; simp
                rw [← Finsupp.smul_single, hmr, Finsupp.mapDomain_smul, mapRange_mulLeft_smul,
                  map_smul, map_smul, map_smul, map_smul, ha]
          -- Identify RHS with `cycActSign • embedS (liftU (tensorBarDiff (cycActBar x)))`
          have hRHS : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (d - s.val))).V,
              (Finsupp.lsum k fun z : TensorBarIdx H p (d - s.val) ↦
                (Finsupp.lsum k fun h : Fin p → H ↦
                  LinearMap.toSpanSingleton k _ (Finsupp.single ⟨s, w.right, h, z⟩ 1)) ∘ₗ
                  (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                (v.mapRange (MonoidAlgebra.single w.left 1 * ·) (mul_zero _)) =
              embedS (liftU v) := by
            intro v
            induction v using Finsupp.induction_linear with
            | zero => simp
            | add _ _ h₁ h₂ => simp only [Finsupp.mapRange_add (mul_add _), map_add, h₁, h₂]
            | single z a =>
              induction a using MonoidAlgebra.induction_on with
              | of f =>
                rw [MonoidAlgebra.of_apply, Finsupp.mapRange_single,
                  MonoidAlgebra.single_mul_single, one_mul]
                simp [liftU, embedS]
              | add _ _ h₁ h₂ =>
                simp only [Finsupp.single_add, Finsupp.mapRange_add (mul_add _), map_add, h₁, h₂]
              | smul _ _ ha =>
                rw [← Finsupp.smul_single, mapRange_mulLeft_smul, map_smul, map_smul, map_smul, ha]
          rw [hLHS, hiter, map_smul]
          conv_rhs => rw [map_free_single_mul_gen, hRHS]
          rfl) r x
    | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
    | smul _ _ hm => rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, hm]

private lemma unshearedDiff_comp_zero (d : ℕ) (v : UnshearedIdx H p (d + 2) →₀ k) :
    (unshearedDiffH k H p d + unshearedDiffV k H p d)
      ((unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1)) v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | single idx a =>
    rcases idx with ⟨r, c, g, y⟩
    have hsmul : Finsupp.single (⟨r, c, g, y⟩ : UnshearedIdx H p (d + 2)) a =
        a • Finsupp.single ⟨r, c, g, y⟩ 1 := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul]
    suffices h1 : (unshearedDiffH k H p d + unshearedDiffV k H p d)
        ((unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1))
          (Finsupp.single ⟨r, c, g, y⟩ 1)) = 0 by rw [h1, smul_zero]
    have hH0_gen : ∀ (n : ℕ) (c' : Cyc p) (g' : Fin p → H)
        (y' : TensorBarIdx H p (n + 1 - (0 : Fin (n + 2)).val)),
        unshearedDiffH k H p n (Finsupp.single ⟨0, c', g', y'⟩ 1) = 0 := fun n c' g' y' ↦ by
      dsimp only [unshearedDiffH]
      rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.cases_zero, smul_zero]
    have hV_last_gen : ∀ (n : ℕ) (c' : Cyc p) (g' : Fin p → H)
        (y' : TensorBarIdx H p (n + 1 - (Fin.last (n + 1)).val)),
        unshearedDiffV k H p n (Finsupp.single ⟨Fin.last (n + 1), c', g', y'⟩ 1) = 0 :=
      fun n c' g' y' ↦ by
        dsimp only [unshearedDiffV]
        rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.lastCases_last, smul_zero]
    -- Show `d_H^2 = 0`, `d_V^2 = 0`, and `d_H d_V + d_V d_H = 0` directly on `(r, c, g, y)`!
    have hHH : unshearedDiffH k H p d (unshearedDiffH k H p (d + 1)
        (Finsupp.single ⟨r, c, g, y⟩ 1)) = 0 := by
      refine Fin.cases (motive := fun r : Fin (d + 3) ↦ ∀ y : TensorBarIdx H p (d + 2 - r.val),
          unshearedDiffH k H p d (unshearedDiffH k H p (d + 1) (Finsupp.single ⟨r, c, g, y⟩ 1)) = 0)
        (fun y ↦ by rw [hH0_gen, map_zero])
        (fun s ↦ Fin.cases (motive := fun s : Fin (d + 2) ↦
            ∀ y : TensorBarIdx H p (d + 2 - s.succ.val),
              unshearedDiffH k H p d (unshearedDiffH k H p (d + 1)
                (Finsupp.single ⟨s.succ, c, g, y⟩ 1)) = 0)
          (fun y ↦ by
            simp only [unshearedDiffH, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
              one_smul, Fin.cases_succ]
            split_ifs
            · rw [map_sub]
              simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
                Fin.cases_zero, sub_self]
            · rw [map_sum]
              refine Finset.sum_eq_zero fun _ _ ↦ by
                simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
                  Fin.cases_zero])
          (fun t y ↦ by
            simp only [unshearedDiffH, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
              one_smul, Fin.cases_succ]
            let y₀ : TensorBarIdx H p (d - t.val) :=
              ⟨y.deg, y.sum_deg.trans (by simp), y.tuple⟩
            by_cases ht : Odd (t.val + 1)
            · have ht1 : ¬ Odd (t.succ.val + 1) := by
                rw [Fin.val_succ]; exact Nat.not_odd_iff_even.mpr ht.add_one
              simp only [ht, ht1, ↓reduceIte, map_sum, Finsupp.lsum_single,
                LinearMap.toSpanSingleton_apply, one_smul, Fin.cases_succ, Finset.sum_sub_distrib]
              have hbij : ∑ x : Cyc p,
                    Finsupp.single (⟨t, c * x * cycGen p, g, y₀⟩ : UnshearedIdx H p d) (1 : k) =
                  ∑ x : Cyc p,
                    Finsupp.single (⟨t, c * x, g, y₀⟩ : UnshearedIdx H p d) (1 : k) :=
                Fintype.sum_equiv (Equiv.mulRight (cycGen p)) _ _ fun x ↦ by
                  simp [mul_assoc]
              exact sub_eq_zero.mpr hbij
            · have ht1 : Odd (t.succ.val + 1) := by
                rw [Fin.val_succ]; exact (Nat.not_odd_iff_even.mp ht).add_one
              simp only [ht, ht1, ↓reduceIte, map_sub, Finsupp.lsum_single,
                LinearMap.toSpanSingleton_apply, one_smul, Fin.cases_succ]
              have hbij : ∑ x : Cyc p,
                    Finsupp.single (⟨t, c * cycGen p * x, g, y₀⟩ : UnshearedIdx H p d) (1 : k) =
                  ∑ x : Cyc p,
                    Finsupp.single (⟨t, c * x, g, y₀⟩ : UnshearedIdx H p d) (1 : k) :=
                Fintype.sum_equiv (Equiv.mulLeft (cycGen p)) _ _ fun x ↦ by
                  simp [mul_assoc]
              exact sub_eq_zero.mpr hbij) s) r y
    have hVV : unshearedDiffV k H p d (unshearedDiffV k H p (d + 1)
        (Finsupp.single ⟨r, c, g, y⟩ 1)) = 0 := by
      refine Fin.lastCases (motive := fun r : Fin (d + 3) ↦ ∀ y : TensorBarIdx H p (d + 2 - r.val),
          unshearedDiffV k H p d (unshearedDiffV k H p (d + 1) (Finsupp.single ⟨r, c, g, y⟩ 1)) = 0)
        (fun y ↦ by rw [hV_last_gen, map_zero])
        (fun s ↦ Fin.lastCases (motive := fun s : Fin (d + 2) ↦
            ∀ y : TensorBarIdx H p (d + 2 - s.castSucc.val),
              unshearedDiffV k H p d (unshearedDiffV k H p (d + 1)
                (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) = 0)
          (fun y ↦ by
            simp only [unshearedDiffV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
              one_smul, Fin.lastCases_castSucc, map_smul]
            have h0 : ∀ v :
                (free k (Fin p → H) (TensorBarIdx H p (d + 1 - (Fin.last (d + 1)).val))).V,
                unshearedDiffV k H p d
                  ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                    LinearMap.toSpanSingleton k _
                      (Finsupp.single (⟨Fin.last (d + 1), c, h, z⟩ : UnshearedIdx H p (d + 1))
                        (1 : k))) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) = 0 := by
              intro v; induction v using Finsupp.induction_linear with
              | zero => simp
              | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
              | single z b =>
                induction b using MonoidAlgebra.induction_on with
                | of f =>
                  rw [MonoidAlgebra.of_apply]
                  simp only [Finsupp.lsum_single, LinearMap.comp_apply,
                    LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
                    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul]
                  exact hV_last_gen d c f z
                | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, add_zero]
                | smul _ _ hb => rw [← Finsupp.smul_single, map_smul, map_smul, hb, smul_zero]
            change (-1 : k) ^ (Fin.last (d + 1)).val • unshearedDiffV k H p d _ = 0
            rw [h0, smul_zero])
          (fun t y ↦ by
            simp only [unshearedDiffV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
              one_smul, Fin.lastCases_castSucc, map_smul]
            have hstep : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (d + 1 - t.castSucc.val))).V,
                unshearedDiffV k H p d
                  ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                    LinearMap.toSpanSingleton k _
                      (Finsupp.single (⟨t.castSucc, c, h, z⟩ : UnshearedIdx H p (d + 1))
                        (1 : k))) ∘ₗ
                      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) =
                (-1 : k) ^ t.val •
                  (Finsupp.lsum k fun z : TensorBarIdx H p (d - t.val) ↦
                    (Finsupp.lsum k fun h : Fin p → H ↦
                      LinearMap.toSpanSingleton k _
                        (Finsupp.single (⟨t, c, h, z⟩ : UnshearedIdx H p d) (1 : k))) ∘ₗ
                      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                    ((tensorBarDiff k H p (d - t.val)).hom
                      (Finsupp.mapDomain
                        (fun z ↦ ⟨z.deg, z.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ t.2)),
                          z.tuple⟩) v)) := by
              intro v; induction v using Finsupp.induction_linear with
              | zero => simp
              | add _ _ h₁ h₂ => simp only [map_add, Finsupp.mapDomain_add, h₁, h₂, smul_add]
              | single z b =>
                induction b using MonoidAlgebra.induction_on with
                | of f => rw [MonoidAlgebra.of_apply]; simp [unshearedDiffV]
                | add _ _ h₁ h₂ =>
                  simp only [Finsupp.single_add, map_add, Finsupp.mapDomain_add, h₁, h₂, smul_add]
                | smul _ _ hb =>
                  rw [← Finsupp.smul_single, map_smul, map_smul, Finsupp.mapDomain_smul, map_smul,
                    map_smul, hb, smul_comm]
            change (-1 : k) ^ t.castSucc.val • unshearedDiffV k H p d _ = 0
            rw [hstep]
            have hdd : (tensorBarDiff k H p (d - t.val)).hom
                (Finsupp.mapDomain
                  (fun z ↦ ⟨z.deg, z.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ t.2)), z.tuple⟩)
                  ((tensorBarDiff k H p (d + 1 - t.castSucc.val)).hom
                    (Finsupp.single
                      ⟨y.deg, y.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ t.castSucc.2)),
                        y.tuple⟩ (MonoidAlgebra.single g 1)))) = 0 := by
              have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
                  (z : TensorBarIdx H p (n₁ + 1)),
                  Finsupp.mapDomain (fun w ↦ ⟨w.deg, w.sum_deg.trans hn, w.tuple⟩)
                    ((tensorBarDiff k H p n₁).hom (Finsupp.single z (MonoidAlgebra.single g 1))) =
                  (tensorBarDiff k H p n₂).hom
                    (Finsupp.single ⟨z.deg, z.sum_deg.trans (by omega), z.tuple⟩
                      (MonoidAlgebra.single g 1)) := by rintro n _ rfl z; simp
              rw [hcast (d + 1 - t.castSucc.val) (d - t.val + 1)
                (Nat.succ_sub (Nat.le_of_lt_succ t.2))]
              let y' : TensorBarIdx H p (d - t.val + 1 + 1) :=
                ⟨y.deg, y.sum_deg.trans (by
                  have := Nat.succ_sub (Nat.le_of_lt_succ t.castSucc.2)
                  have := Nat.succ_sub (Nat.le_of_lt_succ t.2)
                  simp only [Fin.val_castSucc] at this ⊢; omega), y.tuple⟩
              have hc := congrArg (fun φ ↦ φ.hom (Finsupp.single y' (MonoidAlgebra.single g 1)))
                (tensorBarDiff_comp_tensorBarDiff k H p (d - t.val))
              simpa [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom] using hc
            rw [hdd, map_zero, smul_zero, smul_zero]) s) r y
    have hHV : unshearedDiffH k H p d (unshearedDiffV k H p (d + 1)
          (Finsupp.single ⟨r, c, g, y⟩ 1)) +
        unshearedDiffV k H p d (unshearedDiffH k H p (d + 1)
          (Finsupp.single ⟨r, c, g, y⟩ 1)) = 0 := by
      refine Fin.cases (motive := fun r : Fin (d + 3) ↦ ∀ y : TensorBarIdx H p (d + 2 - r.val),
          unshearedDiffH k H p d (unshearedDiffV k H p (d + 1) (Finsupp.single ⟨r, c, g, y⟩ 1)) +
            unshearedDiffV k H p d (unshearedDiffH k H p (d + 1)
              (Finsupp.single ⟨r, c, g, y⟩ 1)) = 0)
        (fun y ↦ by
          rw [hH0_gen, map_zero, add_zero]
          have h0 : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (d + 1 - (0 : Fin (d + 2)).val))).V,
              unshearedDiffH k H p d
                ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                  LinearMap.toSpanSingleton k _
                    (Finsupp.single (⟨0, c, h, z⟩ : UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
                    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) = 0 := by
            intro v; induction v using Finsupp.induction_linear with
            | zero => rw [map_zero, map_zero]
            | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
            | single z b =>
              induction b using MonoidAlgebra.induction_on with
              | of f =>
                rw [MonoidAlgebra.of_apply]
                simp only [Finsupp.lsum_single, LinearMap.comp_apply,
                  LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
                  MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul]
                exact hH0_gen d c f z
              | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, add_zero]
              | smul _ _ hb => rw [← Finsupp.smul_single, map_smul, map_smul, hb, smul_zero]
          have hV0 : unshearedDiffV k H p (d + 1) (Finsupp.single ⟨0, c, g, y⟩ 1) =
              (-1 : k) ^ (0 : Fin (d + 2)).val •
                (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                  LinearMap.toSpanSingleton k _
                    (Finsupp.single (⟨0, c, h, z⟩ : UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
                    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                  ((tensorBarDiff k H p (d + 1 - (0 : Fin (d + 2)).val)).hom
                    (Finsupp.single
                      ⟨y.deg, y.sum_deg.trans
                        (Nat.succ_sub (Nat.le_of_lt_succ (0 : Fin (d + 2)).2)),
                        y.tuple⟩ (MonoidAlgebra.single g 1))) := by
            change unshearedDiffV k H p (d + 1)
                (Finsupp.single ⟨(0 : Fin (d + 2)).castSucc, c, g, y⟩ 1) = _
            dsimp only [unshearedDiffV]
            simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
              Fin.lastCases_castSucc]
          rw [hV0, map_smul, h0, smul_zero])
        (fun s ↦ Fin.lastCases (motive := fun s : Fin (d + 2) ↦
            ∀ y : TensorBarIdx H p (d + 2 - s.succ.val),
              unshearedDiffH k H p d (unshearedDiffV k H p (d + 1)
                  (Finsupp.single ⟨s.succ, c, g, y⟩ 1)) +
                unshearedDiffV k H p d (unshearedDiffH k H p (d + 1)
                  (Finsupp.single ⟨s.succ, c, g, y⟩ 1)) = 0)
          (fun y ↦ by
            have hV0 : unshearedDiffV k H p (d + 1)
                (Finsupp.single ⟨(Fin.last (d + 1)).succ, c, g, y⟩ 1) = 0 :=
              hV_last_gen (d + 1) c g y
            rw [hV0, map_zero, zero_add]
            dsimp only [unshearedDiffH]
            simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
              one_smul, Fin.cases_succ]
            split_ifs
            · rw [map_sub, hV_last_gen, hV_last_gen, sub_self]
            · rw [map_sum]; refine Finset.sum_eq_zero fun _ _ ↦ hV_last_gen _ _ _ _)
          (fun t y ↦ by
            have hpush (c' : Cyc p) (v : (free k (Fin p → H) (TensorBarIdx H p (d - t.val))).V) :
                unshearedDiffH k H p d
                  ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                    LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t.succ, c', h, z⟩ 1)) ∘ₗ
                      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                    (Finsupp.mapDomain (fun z ↦ ⟨z.deg, z.sum_deg.trans
                      (Nat.succ_sub_succ_eq_sub d t.val).symm, z.tuple⟩) v)) =
                if Odd (t.val + 1) then
                  (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                    LinearMap.toSpanSingleton k _
                      (Finsupp.single ⟨t, c' * cycGen p, h, z⟩ 1)) ∘ₗ
                      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v -
                  (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                    LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t, c', h, z⟩ 1)) ∘ₗ
                      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v
                else
                  ∑ q : Cyc p, (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                    LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t, c' * q, h, z⟩ 1)) ∘ₗ
                      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v := by
              induction v using Finsupp.induction_linear with
              | zero => split_ifs <;> simp
              | add _ _ h₁ h₂ =>
                simp only [Finsupp.mapDomain_add, map_add, h₁, h₂]
                split_ifs
                · abel
                · rw [Finset.sum_add_distrib]
              | single z b =>
                induction b using MonoidAlgebra.induction_on with
                | of f =>
                  rw [MonoidAlgebra.of_apply, Finsupp.mapDomain_single]
                  simp only [unshearedDiffH, Finsupp.lsum_single, LinearMap.comp_apply,
                    LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
                    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul,
                    Fin.cases_succ]
                | add _ _ h₁ h₂ =>
                  simp only [Finsupp.single_add, Finsupp.mapDomain_add, map_add, h₁, h₂]
                  split_ifs
                  · abel
                  · rw [Finset.sum_add_distrib]
                | smul _ _ hb =>
                  rw [← Finsupp.smul_single, Finsupp.mapDomain_smul, map_smul, map_smul, hb]
                  split_ifs
                  · rw [map_smul, map_smul, smul_sub]
                  · rw [Finset.smul_sum]
                    refine Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
            have hcast_d : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
                (z : TensorBarIdx H p (n₁ + 1)),
                (tensorBarDiff k H p n₁).hom (Finsupp.single z (MonoidAlgebra.single g 1)) =
                Finsupp.mapDomain (fun w ↦ ⟨w.deg, w.sum_deg.trans hn.symm, w.tuple⟩)
                  ((tensorBarDiff k H p n₂).hom
                    (Finsupp.single ⟨z.deg, z.sum_deg.trans (by omega), z.tuple⟩
                      (MonoidAlgebra.single g 1))) := by rintro n _ rfl z; simp
            have hLHS : unshearedDiffH k H p d (unshearedDiffV k H p (d + 1)
                (Finsupp.single ⟨t.castSucc.succ, c, g, y⟩ 1)) =
                (-1 : k) ^ t.succ.val •
                  (if Odd (t.val + 1) then
                    (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                      LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t, c * cycGen p, h, z⟩ 1)) ∘ₗ
                        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                      ((tensorBarDiff k H p (d - t.val)).hom
                        (Finsupp.single ⟨y.deg, y.sum_deg.trans (by simp; omega), y.tuple⟩
                          (MonoidAlgebra.single g 1))) -
                    (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                      LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t, c, h, z⟩ 1)) ∘ₗ
                        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                      ((tensorBarDiff k H p (d - t.val)).hom
                        (Finsupp.single ⟨y.deg, y.sum_deg.trans (by simp; omega), y.tuple⟩
                          (MonoidAlgebra.single g 1)))
                  else
                    ∑ q : Cyc p, (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                      LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t, c * q, h, z⟩ 1)) ∘ₗ
                        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                      ((tensorBarDiff k H p (d - t.val)).hom
                        (Finsupp.single ⟨y.deg, y.sum_deg.trans (by simp; omega), y.tuple⟩
                          (MonoidAlgebra.single g 1)))) := by
              change unshearedDiffH k H p d (unshearedDiffV k H p (d + 1)
                (Finsupp.single ⟨t.succ.castSucc, c, g, y⟩ 1)) = _
              simp only [unshearedDiffV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
                one_smul, Fin.lastCases_castSucc, map_smul]
              congr 1
              rw [hcast_d (d + 1 - t.succ.val) (d - t.val)
                (Nat.succ_sub_succ_eq_sub d t.val), hpush]
            have hRHS : unshearedDiffV k H p d (unshearedDiffH k H p (d + 1)
                (Finsupp.single ⟨t.castSucc.succ, c, g, y⟩ 1)) =
                (-1 : k) ^ t.val •
                  (if Odd (t.val + 1) then
                    (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                      LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t, c * cycGen p, h, z⟩ 1)) ∘ₗ
                        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                      ((tensorBarDiff k H p (d - t.val)).hom
                        (Finsupp.single ⟨y.deg, y.sum_deg.trans (by simp; omega), y.tuple⟩
                          (MonoidAlgebra.single g 1))) -
                    (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                      LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t, c, h, z⟩ 1)) ∘ₗ
                        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                      ((tensorBarDiff k H p (d - t.val)).hom
                        (Finsupp.single ⟨y.deg, y.sum_deg.trans (by simp; omega), y.tuple⟩
                          (MonoidAlgebra.single g 1)))
                  else
                    ∑ q : Cyc p, (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                      LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t, c * q, h, z⟩ 1)) ∘ₗ
                        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                      ((tensorBarDiff k H p (d - t.val)).hom
                        (Finsupp.single ⟨y.deg, y.sum_deg.trans (by simp; omega), y.tuple⟩
                          (MonoidAlgebra.single g 1)))) := by
              simp only [unshearedDiffH, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
                one_smul, Fin.cases_succ, Fin.val_castSucc]
              split_ifs
              · rw [map_sub]; simp only [unshearedDiffV, Finsupp.lsum_single,
                  LinearMap.toSpanSingleton_apply, one_smul, Fin.lastCases_castSucc, smul_sub]
              · rw [map_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                simp only [unshearedDiffV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
                  one_smul, Fin.lastCases_castSucc]
            rw [hLHS, hRHS, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]) s) r y
    simp only [LinearMap.add_apply, map_add]
    rw [hHH, zero_add, hVV, add_zero, add_comm]
    exact hHV

theorem wreathDiff_comp_wreathDiff (d : ℕ) :
    wreathDiff k H p (d + 1) ≫ wreathDiff k H p d = 0 := by
  refine free_ext _ _ _ _ _ fun idx ↦ ?_
  apply (unshearEquiv k H p d).injective
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (unshearEquiv k H p d) _ = (unshearEquiv k H p d) 0
  rw [map_zero]
  change unshearEquiv k H p d ((wreathDiffH k H p d).hom _ + (wreathDiffV k H p d).hom _) = 0
  rw [map_add, unshearEquiv_wreathDiffH, unshearEquiv_wreathDiffV]
  change (unshearedDiffH k H p d + unshearedDiffV k H p d)
    (unshearEquiv k H p (d + 1) ((wreathDiffH k H p (d + 1)).hom _ +
      (wreathDiffV k H p (d + 1)).hom _)) = 0
  rw [map_add, unshearEquiv_wreathDiffH, unshearEquiv_wreathDiffV]
  exact unshearedDiff_comp_zero k H p d _

theorem wreathDiff_zero_comp_aug :
    wreathDiff k H p 0 ≫ wreathAug k H p = 0 := by
  refine free_ext _ _ _ _ _ fun ⟨r, x⟩ ↦ ?_
  have hact (y : TensorBarIdx H p 0) (w : WreathCyc H p) (c : k) :
      (wreathAug k H p).hom (Finsupp.single ⟨0, y⟩ (MonoidAlgebra.single w c)) = c := by
    have hs : Finsupp.single (⟨0, y⟩ : WreathIdx H p 0) (MonoidAlgebra.single w c) =
        c • (free k (WreathCyc H p) (WreathIdx H p 0)).ρ w
          (Finsupp.single ⟨0, y⟩ (MonoidAlgebra.single 1 1)) := by
      simp [Rep.free, Representation.ofMulAction_single, Finsupp.smul_single,
        MonoidAlgebra.smul_single]
    rw [hs, map_smul, Rep.hom_comm_apply]; simp [wreathAug]
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (wreathAug k H p).hom ((wreathDiffH k H p 0).hom
      (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1)) +
    (wreathDiffV k H p 0).hom (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1))) = 0
  rw [map_add]
  refine Fin.cases (motive := fun r : Fin 2 ↦ ∀ x : TensorBarIdx H p (1 - r.val),
      (wreathAug k H p).hom ((wreathDiffH k H p 0).hom
          (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1))) +
        (wreathAug k H p).hom ((wreathDiffV k H p 0).hom
          (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1))) = 0)
    (fun x ↦ by
      rw [wreathDiffH_single_zero, map_zero, zero_add]
      have hV := wreathDiffV_single_castSucc k H p 0 0 x
      change (wreathAug k H p).hom ((wreathDiffV k H p 0).hom
          (Finsupp.single ⟨(0 : Fin 1).castSucc, x⟩ (MonoidAlgebra.single 1 1))) = 0
      rw [hV, map_smul, show (-1 : k) ^ (0 : Fin 1).val = 1 from pow_zero _, one_smul]
      have haug_push : ∀ v : (free k (Fin p → H) (TensorBarIdx H p 0)).V,
          (wreathAug k H p).hom
            (Finsupp.mapDomain (fun y ↦ (⟨0, y⟩ : WreathIdx H p 0))
              (v.mapRange (baseToWreathMA k H p) (map_zero _))) =
          (tensorBarAug k H p).hom v := by
        intro v; induction v using Finsupp.induction_linear with
        | zero => simp
        | add _ _ h₁ h₂ =>
          simp only [Finsupp.mapRange_add (map_add _), Finsupp.mapDomain_add, map_add, h₁, h₂]
        | single y b =>
          induction b using MonoidAlgebra.induction_on with
          | of f =>
            rw [MonoidAlgebra.of_apply, Finsupp.mapRange_single, baseToWreathMA_single,
              Finsupp.mapDomain_single, hact]
            have hs : Finsupp.single y (MonoidAlgebra.single f (1 : k)) =
                (free k (Fin p → H) (TensorBarIdx H p 0)).ρ f
                  (Finsupp.single y (MonoidAlgebra.single 1 1)) := by
              simp [Rep.free, Representation.ofMulAction_single]
            rw [hs, Rep.hom_comm_apply]
            exact (tensorBarAug_single_one k H p y).symm
          | add _ _ h₁ h₂ =>
            simp only [Finsupp.single_add, Finsupp.mapRange_add (map_add _), Finsupp.mapDomain_add,
              map_add, h₁, h₂]
          | smul c b hb =>
            have hmr : (c • Finsupp.single y b).mapRange (baseToWreathMA k H p) (map_zero _) =
                c • (Finsupp.single y b).mapRange (baseToWreathMA k H p) (map_zero _) := by
              ext idx; simp
            rw [← Finsupp.smul_single, hmr, Finsupp.mapDomain_smul, map_smul, map_smul, hb]
      rw [haug_push]
      let x' : TensorBarIdx H p (0 + 1) := ⟨x.deg, x.sum_deg, x.tuple⟩
      have hc := congrArg (fun φ ↦ φ.hom (Finsupp.single x' (MonoidAlgebra.single 1 1)))
        (tensorBarDiff_zero_comp_aug k H p)
      simpa [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom] using hc)
    (fun s x ↦ by
      obtain rfl : s = 0 := Fin.eq_zero s
      change (wreathAug k H p).hom ((wreathDiffH k H p 0).hom
            (Finsupp.single ⟨(0 : Fin 1).succ, x⟩ (MonoidAlgebra.single 1 1))) +
          (wreathAug k H p).hom ((wreathDiffV k H p 0).hom
            (Finsupp.single ⟨Fin.last 1, x⟩ (MonoidAlgebra.single 1 1))) = 0
      rw [wreathDiffV_single_last, map_zero, add_zero, wreathDiffH_single_succ]
      simp only [Fin.val_zero, zero_add, odd_one, ↓reduceIte, map_sub, map_smul, hact]
      have hdeg0 : x.deg = (emptyTensorBar H p).deg :=
        congrArg TensorBarIdx.deg (eq_emptyTensorBar
          ⟨x.deg, x.sum_deg.trans (Nat.succ_sub_succ_eq_sub 0 0), x.tuple⟩)
      have hsign1 : cycActSign (cycGen p)⁻¹ (emptyTensorBar H p).deg = 1 := by
        have hall : ∀ t : ℕ, shiftDegSignPow (NeZero.pos p) t (fun _ : Fin p ↦ 0) = 1 := by
          intro t; induction t with
          | zero => rfl
          | succ t ih =>
            rw [shiftDegSignPow_succ, ih, mul_one]
            have h0 : shiftDegPow (NeZero.pos p) t (fun _ : Fin p ↦ 0) = fun _ ↦ 0 := by
              funext i; rw [shiftDegPow_apply]
            rw [h0]; exact shiftDegSign_const_zero (NeZero.pos p)
        exact hall _
      rw [hdeg0, hsign1, Int.cast_one, smul_eq_mul, mul_one, sub_self]) r x

/-- The sheared projective complex `W_• ⊗ B_•(H)^{⊗ p}` in `Rep k (WreathCyc H p)`
(`\label{def:sct-wrc-complex}`). -/
@[expose] def wreathComplex : ChainComplex (Rep k (WreathCyc H p)) ℕ :=
  ChainComplex.of (fun d ↦ free k (WreathCyc H p) (WreathIdx H p d))
    (wreathDiff k H p) (wreathDiff_comp_wreathDiff k H p)

/-- Augmentation chain map `wreathComplex ⟶ single₀ k` (`\label{thm:sct-wrc-resolution}`). -/
@[expose] def wreathAugToSingle₀ :
    wreathComplex k H p ⟶ (ChainComplex.single₀ _).obj (Rep.trivial k (WreathCyc H p) k) :=
  ((wreathComplex k H p).toSingle₀Equiv _).symm
    ⟨wreathAug k H p, wreathDiff_zero_comp_aug k H p⟩

end WreathComplex

section GroundAndSharpness

/-- Ground witness for `WreathResComplex`: `wreathDiff 0 ≫ wreathAug = 0` for `H = Cyc 2`,
`p = 2`, `k = ZMod 2`. -/
theorem ground_and_sharpness_wreathResComplex :
    wreathDiff (ZMod 2) (Cyc 2) 2 0 ≫ wreathAug (ZMod 2) (Cyc 2) 2 = 0 :=
  wreathDiff_zero_comp_aug (ZMod 2) (Cyc 2) 2

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex
