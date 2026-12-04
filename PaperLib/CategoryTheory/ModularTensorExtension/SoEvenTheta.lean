/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenTensor

/-!
# Quasi-$R$-Matrix Operators on $U_q(\mathfrak{so}_{2r})$-Modules

This module constructs the Cartan weight-pairing operator $\Pi_{X, Y}$ and Lusztig's quasi-$R$-
matrix $\Theta_{X, Y} = \sum_\nu \Theta_\nu$ on `SoEvenMod r hr t ht`, proving naturality,
weight-projection compatibility, invertibility via nilpotency of $\Theta_{X, Y} - \mathrm{id}$,
and $U_q(\mathfrak{so}_{2r})$-intertwining identities.

## Main declarations

* `CategoryTheory.SoEvenMod.piMap`, `CategoryTheory.SoEvenMod.piMapInv`: the Cartan
  weight-pairing operator $\Pi_{X, Y}$ and its inverse.
* `CategoryTheory.SoEvenMod.degBox`: bounded degree box for quasi-$R$-matrix truncation.
* `CategoryTheory.SoEvenMod.thetaTerm`, `CategoryTheory.SoEvenMod.thetaMap`: degree-$\nu$
  component and total quasi-$R$-matrix $\Theta_{X, Y}$.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

/-! ### Weight-Vector Extensionality and Degree Helpers -/

lemma tensorMap_sum_left {M₁ M₂ N₁ N₂ ι : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂] [Module ℂ N₂]
    (s : Finset ι) (f : ι → (M₁ →ₗ[ℂ] N₁)) (g : M₂ →ₗ[ℂ] N₂) :
    TensorProduct.map (∑ i ∈ s, f i) g = ∑ i ∈ s, TensorProduct.map (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.map_add_left, ih]

lemma tensorMap_sum_right {M₁ M₂ N₁ N₂ ι : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂] [Module ℂ N₂]
    (s : Finset ι) (f : M₁ →ₗ[ℂ] N₁) (g : ι → (M₂ →ₗ[ℂ] N₂)) :
    TensorProduct.map f (∑ i ∈ s, g i) = ∑ i ∈ s, TensorProduct.map f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.map_add_right, ih]

private lemma tensorMap_sub_left {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂] [Module ℂ N₂]
    (f₁ f₂ : M₁ →ₗ[ℂ] N₁) (g : M₂ →ₗ[ℂ] N₂) :
    TensorProduct.map (f₁ - f₂) g = TensorProduct.map f₁ g - TensorProduct.map f₂ g := by
  apply TensorProduct.ext'; intro x y; simp [TensorProduct.sub_tmul]

private lemma tensorMap_sub_right {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂] [Module ℂ N₂]
    (f : M₁ →ₗ[ℂ] N₁) (g₁ g₂ : M₂ →ₗ[ℂ] N₂) :
    TensorProduct.map f (g₁ - g₂) = TensorProduct.map f g₁ - TensorProduct.map f g₂ := by
  apply TensorProduct.ext'; intro x y; simp [TensorProduct.tmul_sub]

lemma wtProj_eq_self_of_wtProj (X : SoEvenMod r hr t ht) (w : SoEvenWt r)
    (x : X.carrier) : X.wtProj w (X.wtProj w x) = X.wtProj w x := by
  have h := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x) (X.wtProj_idem w)
  simpa only [LinearMap.comp_apply] using h

lemma wtProj_eq_zero_of_ne (X : SoEvenMod r hr t ht) {w v : SoEvenWt r} (hwv : w ≠ v)
    {x : X.carrier} (hx : X.wtProj v x = x) : X.wtProj w x = 0 := by
  rw [← hx]
  have h := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x) (X.wtProj_orth w v hwv)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

lemma sum_wtProj_apply (X : SoEvenMod r hr t ht) (x : X.carrier) :
    ∑ w ∈ X.wtSupp, X.wtProj w x = x := by
  have h := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x) X.sum_wtProj
  simpa only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.id_apply] using h

lemma tensor_ext_wt {X Y : SoEvenMod r hr t ht} {W : Type*}
    [AddCommGroup W] [Module ℂ W]
    {A B : (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] W}
    (h : ∀ w₁ ∈ X.wtSupp, ∀ w₂ ∈ Y.wtSupp, ∀ (x : X.carrier) (y : Y.carrier),
      X.wtProj w₁ x = x → Y.wtProj w₂ y = y → A (x ⊗ₜ[ℂ] y) = B (x ⊗ₜ[ℂ] y)) :
    A = B := by
  apply TensorProduct.ext'; intro x y
  rw [← sum_wtProj_apply X x, ← sum_wtProj_apply Y y, TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w₁ hw₁ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
  exact h w₁ hw₁ w₂ hw₂ (X.wtProj w₁ x) (Y.wtProj w₂ y)
    (wtProj_eq_self_of_wtProj X w₁ x) (wtProj_eq_self_of_wtProj Y w₂ y)

lemma tensor3_left_ext_wt {X Y Z : SoEvenMod r hr t ht} {W : Type*}
    [AddCommGroup W] [Module ℂ W]
    {A B : ((X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier) →ₗ[ℂ] W}
    (h : ∀ w₁ ∈ X.wtSupp, ∀ w₂ ∈ Y.wtSupp, ∀ w₃ ∈ Z.wtSupp,
      ∀ (x : X.carrier) (y : Y.carrier) (z : Z.carrier),
        X.wtProj w₁ x = x → Y.wtProj w₂ y = y → Z.wtProj w₃ z = z →
        A ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = B ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) :
    A = B := by
  apply TensorProduct.ext'; intro xy z
  induction xy using TensorProduct.inductionOn with
  | add a b iha ihb => simp [TensorProduct.add_tmul, map_add, iha, ihb]
  | tmul x y =>
    rw [← sum_wtProj_apply X x, ← sum_wtProj_apply Y y, ← sum_wtProj_apply Z z]
    rw [TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w₁ hw₁ ↦ ?_
    have h2 : (X.wtProj w₁ x ⊗ₜ[ℂ] ∑ w ∈ Y.wtSupp, Y.wtProj w y) =
        ∑ w ∈ Y.wtSupp, X.wtProj w₁ x ⊗ₜ[ℂ] Y.wtProj w y :=
      TensorProduct.tmul_sum (X.wtProj w₁ x) Y.wtSupp (fun w ↦ Y.wtProj w y)
    rw [h2, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w₃ hw₃ ↦ ?_
    exact h w₁ hw₁ w₂ hw₂ w₃ hw₃ (X.wtProj w₁ x) (Y.wtProj w₂ y) (Z.wtProj w₃ z)
      (wtProj_eq_self_of_wtProj X w₁ x) (wtProj_eq_self_of_wtProj Y w₂ y)
      (wtProj_eq_self_of_wtProj Z w₃ z)

lemma tensor3_right_ext_wt {X Y Z : SoEvenMod r hr t ht} {W : Type*}
    [AddCommGroup W] [Module ℂ W]
    {A B : (X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier)) →ₗ[ℂ] W}
    (h : ∀ w₁ ∈ X.wtSupp, ∀ w₂ ∈ Y.wtSupp, ∀ w₃ ∈ Z.wtSupp,
      ∀ (x : X.carrier) (y : Y.carrier) (z : Z.carrier),
        X.wtProj w₁ x = x → Y.wtProj w₂ y = y → Z.wtProj w₃ z = z →
        A (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = B (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) :
    A = B := by
  apply TensorProduct.ext'; intro x yz
  induction yz using TensorProduct.inductionOn with
  | add a b iha ihb => simp [TensorProduct.tmul_add, map_add, iha, ihb]
  | tmul y z =>
    rw [← sum_wtProj_apply X x, ← sum_wtProj_apply Y y, ← sum_wtProj_apply Z z]
    rw [TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w₁ hw₁ ↦ ?_
    rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
    rw [TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w₃ hw₃ ↦ ?_
    exact h w₁ hw₁ w₂ hw₂ w₃ hw₃ (X.wtProj w₁ x) (Y.wtProj w₂ y) (Z.wtProj w₃ z)
      (wtProj_eq_self_of_wtProj X w₁ x) (wtProj_eq_self_of_wtProj Y w₂ y)
      (wtProj_eq_self_of_wtProj Z w₃ z)

lemma wordEval_opE_wtProj (X : SoEvenMod r hr t ht) {ν : Fin r → ℕ}
    (f : Word r ν → ℂ) (w : SoEvenWt r) :
    X.wtProj (w + degWt r ν) ∘ₗ wordEval X.opE f = wordEval X.opE f ∘ₗ X.wtProj w := by
  rw [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hu := wordOp_opE_wtProj X u.1 w
  rw [u.2] at hu
  rw [LinearMap.comp_smul, LinearMap.smul_comp, hu]

lemma wordEval_opF_wtProj (X : SoEvenMod r hr t ht) {ν : Fin r → ℕ}
    (f : Word r ν → ℂ) (w : SoEvenWt r) :
    X.wtProj (w - degWt r ν) ∘ₗ wordEval X.opF f = wordEval X.opF f ∘ₗ X.wtProj w := by
  rw [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hu := wordOp_opF_wtProj X u.1 w
  rw [u.2] at hu
  rw [LinearMap.comp_smul, LinearMap.smul_comp, hu]

lemma wordEval_opE_apply_wt (X : SoEvenMod r hr t ht) {ν : Fin r → ℕ}
    (f : Word r ν → ℂ) {w : SoEvenWt r} {x : X.carrier} (hx : X.wtProj w x = x) :
    X.wtProj (w + degWt r ν) (wordEval X.opE f x) = wordEval X.opE f x := by
  have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (wordEval_opE_wtProj X f w)
  simpa only [LinearMap.comp_apply, hx] using h

lemma wordEval_opF_apply_wt (X : SoEvenMod r hr t ht) {ν : Fin r → ℕ}
    (f : Word r ν → ℂ) {w : SoEvenWt r} {x : X.carrier} (hx : X.wtProj w x = x) :
    X.wtProj (w - degWt r ν) (wordEval X.opF f x) = wordEval X.opF f x := by
  have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (wordEval_opF_wtProj X f w)
  simpa only [LinearMap.comp_apply, hx] using h

lemma wordEval_opE_eq_zero_of_gt (X : SoEvenMod r hr t ht) {ν : Fin r → ℕ}
    (hν : X.wtHeightBound < ∑ i : Fin r, ν i) (f : Word r ν → ℂ) :
    wordEval X.opE f = 0 := by
  rw [wordEval_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hlen : X.wtHeightBound < u.1.length := by rw [length_eq_sum_wordDeg, u.2]; exact hν
  rw [wordOp_opE_eq_zero_of_gt_wtHeightBound X hlen, smul_zero]

lemma wordEval_opF_eq_zero_of_gt (X : SoEvenMod r hr t ht) {ν : Fin r → ℕ}
    (hν : X.wtHeightBound < ∑ i : Fin r, ν i) (f : Word r ν → ℂ) :
    wordEval X.opF f = 0 := by
  rw [wordEval_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hlen : X.wtHeightBound < u.1.length := by rw [length_eq_sum_wordDeg, u.2]; exact hν
  rw [wordOp_opF_eq_zero_of_gt_wtHeightBound X hlen, smul_zero]

/-! ### Weight-Pairing Operator $\Pi_{X, Y}$ -/

/-- Cartan weight-pairing operator $\Pi_{X, Y}$ acting on $X_{w_1} \otimes Y_{w_2}$ by
$\zeta^{\langle w_1, w_2 \rangle_4}$. -/
noncomputable def piMap (X Y : SoEvenMod r hr t ht) :
    (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
  ∑ w₁ ∈ X.wtSupp, ∑ w₂ ∈ Y.wtSupp,
    qZeta t ^ soEvenInner4 w₁.1 w₂.1 • TensorProduct.map (X.wtProj w₁) (Y.wtProj w₂)

/-- Inverse Cartan weight-pairing operator $\Pi_{X, Y}^{-1}$. -/
noncomputable def piMapInv (X Y : SoEvenMod r hr t ht) :
    (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
  ∑ w₁ ∈ X.wtSupp, ∑ w₂ ∈ Y.wtSupp,
    qZeta t ^ (-soEvenInner4 w₁.1 w₂.1) • TensorProduct.map (X.wtProj w₁) (Y.wtProj w₂)

lemma piMap_def (X Y : SoEvenMod r hr t ht) :
    piMap X Y = ∑ w₁ ∈ X.wtSupp, ∑ w₂ ∈ Y.wtSupp,
      qZeta t ^ soEvenInner4 w₁.1 w₂.1 • TensorProduct.map (X.wtProj w₁) (Y.wtProj w₂) := rfl

lemma piMapInv_def (X Y : SoEvenMod r hr t ht) :
    piMapInv X Y = ∑ w₁ ∈ X.wtSupp, ∑ w₂ ∈ Y.wtSupp,
      qZeta t ^ (-soEvenInner4 w₁.1 w₂.1) • TensorProduct.map (X.wtProj w₁) (Y.wtProj w₂) := rfl

lemma piMap_apply_wt (X Y : SoEvenMod r hr t ht) {w₁ w₂ : SoEvenWt r}
    {x : X.carrier} {y : Y.carrier} (hx : X.wtProj w₁ x = x) (hy : Y.wtProj w₂ y = y) :
    piMap X Y (x ⊗ₜ[ℂ] y) = qZeta t ^ soEvenInner4 w₁.1 w₂.1 • (x ⊗ₜ[ℂ] y) := by
  by_cases hw₁ : w₁ ∈ X.wtSupp
  · by_cases hw₂ : w₂ ∈ Y.wtSupp
    · rw [piMap_def, LinearMap.sum_apply, Finset.sum_eq_single w₁]
      · rw [LinearMap.sum_apply, Finset.sum_eq_single w₂]
        · simp only [LinearMap.smul_apply, TensorProduct.map_tmul, hx, hy]
        · intro u _ hu
          simp only [LinearMap.smul_apply, TensorProduct.map_tmul,
            wtProj_eq_zero_of_ne Y hu hy, TensorProduct.tmul_zero, smul_zero]
        · intro h; exact (h hw₂).elim
      · intro u _ hu
        rw [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp only [LinearMap.smul_apply, TensorProduct.map_tmul,
          wtProj_eq_zero_of_ne X hu hx, TensorProduct.zero_tmul, smul_zero]
      · intro h; exact (h hw₁).elim
    · have hy0 : y = 0 := by rw [← hy, Y.wtProj_eq_zero_of_notMem w₂ hw₂, LinearMap.zero_apply]
      simp [hy0]
  · have hx0 : x = 0 := by rw [← hx, X.wtProj_eq_zero_of_notMem w₁ hw₁, LinearMap.zero_apply]
    simp [hx0]

lemma piMapInv_apply_wt (X Y : SoEvenMod r hr t ht) {w₁ w₂ : SoEvenWt r}
    {x : X.carrier} {y : Y.carrier} (hx : X.wtProj w₁ x = x) (hy : Y.wtProj w₂ y = y) :
    piMapInv X Y (x ⊗ₜ[ℂ] y) = qZeta t ^ (-soEvenInner4 w₁.1 w₂.1) • (x ⊗ₜ[ℂ] y) := by
  by_cases hw₁ : w₁ ∈ X.wtSupp
  · by_cases hw₂ : w₂ ∈ Y.wtSupp
    · rw [piMapInv_def, LinearMap.sum_apply, Finset.sum_eq_single w₁]
      · rw [LinearMap.sum_apply, Finset.sum_eq_single w₂]
        · simp only [LinearMap.smul_apply, TensorProduct.map_tmul, hx, hy]
        · intro u _ hu
          simp only [LinearMap.smul_apply, TensorProduct.map_tmul,
            wtProj_eq_zero_of_ne Y hu hy, TensorProduct.tmul_zero, smul_zero]
        · intro h; exact (h hw₂).elim
      · intro u _ hu
        rw [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp only [LinearMap.smul_apply, TensorProduct.map_tmul,
          wtProj_eq_zero_of_ne X hu hx, TensorProduct.zero_tmul, smul_zero]
      · intro h; exact (h hw₁).elim
    · have hy0 : y = 0 := by rw [← hy, Y.wtProj_eq_zero_of_notMem w₂ hw₂, LinearMap.zero_apply]
      simp [hy0]
  · have hx0 : x = 0 := by rw [← hx, X.wtProj_eq_zero_of_notMem w₁ hw₁, LinearMap.zero_apply]
    simp [hx0]

@[simp] lemma piMap_comp_piMapInv (X Y : SoEvenMod r hr t ht) :
    piMap X Y ∘ₗ piMapInv X Y = LinearMap.id := by
  refine tensor_ext_wt fun w₁ _ w₂ _ x y hx hy ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, piMapInv_apply_wt X Y hx hy, map_smul,
    piMap_apply_wt X Y hx hy, smul_smul, ← zpow_add₀ (qZeta_ne_zero t), neg_add_cancel,
    zpow_zero, one_smul]

@[simp] lemma piMapInv_comp_piMap (X Y : SoEvenMod r hr t ht) :
    piMapInv X Y ∘ₗ piMap X Y = LinearMap.id := by
  refine tensor_ext_wt fun w₁ _ w₂ _ x y hx hy ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, piMap_apply_wt X Y hx hy, map_smul,
    piMapInv_apply_wt X Y hx hy, smul_smul, ← zpow_add₀ (qZeta_ne_zero t), add_neg_cancel,
    zpow_zero, one_smul]

lemma piMap_bijective (X Y : SoEvenMod r hr t ht) : Function.Bijective (piMap X Y) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨piMapInv X Y,
      fun z ↦ by
        have h := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f z) (piMapInv_comp_piMap X Y)
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h,
      fun z ↦ by
        have h := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f z) (piMap_comp_piMapInv X Y)
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h⟩

lemma piMap_naturality {X₁ X₂ Y₁ Y₂ : SoEvenMod r hr t ht} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ piMap X₁ Y₁ =
      piMap X₂ Y₂ ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap := by
  refine tensor_ext_wt fun w₁ _ w₂ _ x y hx hy ↦ ?_
  have hfx : X₂.wtProj w₁ (f.toLinearMap x) = f.toLinearMap x := by
    have h := congrArg (fun k : X₁.carrier →ₗ[ℂ] X₂.carrier ↦ k x) (f.map_wtProj w₁)
    simpa only [LinearMap.comp_apply, hx] using h.symm
  have hgy : Y₂.wtProj w₂ (g.toLinearMap y) = g.toLinearMap y := by
    have h := congrArg (fun k : Y₁.carrier →ₗ[ℂ] Y₂.carrier ↦ k y) (g.map_wtProj w₂)
    simpa only [LinearMap.comp_apply, hy] using h.symm
  simp only [LinearMap.comp_apply, piMap_apply_wt X₁ Y₁ hx hy, map_smul,
    TensorProduct.map_tmul, piMap_apply_wt X₂ Y₂ hfx hgy]

lemma piMap_comp_tensorWtProj (X Y : SoEvenMod r hr t ht) (w : SoEvenWt r) :
    piMap X Y ∘ₗ tensorWtProj X Y w = tensorWtProj X Y w ∘ₗ piMap X Y := by
  refine tensor_ext_wt fun w₁ hw₁ w₂ hw₂ x y hx hy ↦ ?_
  have hproj : tensorWtProj X Y w (x ⊗ₜ[ℂ] y) = if w₁ + w₂ = w then x ⊗ₜ[ℂ] y else 0 := by
    rw [tensorWtProj_eq_sum_of_subset (Finset.Subset.refl _) (Finset.Subset.refl _),
      LinearMap.sum_apply]
    by_cases hsum : w₁ + w₂ = w
    · rw [Finset.sum_eq_single (w₁, w₂)]
      · simp [TensorProduct.map_tmul, hx, hy, hsum]
      · intro p _ hp
        have hne : p.1 ≠ w₁ ∨ p.2 ≠ w₂ := by
          by_contra h
          have h1 : p.1 = w₁ := by by_contra hc; exact h (Or.inl hc)
          have h2 : p.2 = w₂ := by by_contra hc; exact h (Or.inr hc)
          exact hp (Prod.ext h1 h2)
        rcases hne with h1 | h2
        · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne X h1 hx]
        · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne Y h2 hy]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁, hw₂⟩, hsum⟩)).elim
    · simp only [hsum, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : p.1 ≠ w₁ ∨ p.2 ≠ w₂ := by
        by_contra h
        have h1 : p.1 = w₁ := by
          by_contra hc; exact h (Or.inl hc)
        have h2 : p.2 = w₂ := by
          by_contra hc; exact h (Or.inr hc)
        exact hsum (by rw [← h1, ← h2]; exact (Finset.mem_filter.mp hp).2)
      rcases hne with h1 | h2
      · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne X h1 hx]
      · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne Y h2 hy]
  simp only [LinearMap.comp_apply, piMap_apply_wt X Y hx hy, map_smul, hproj]
  split_ifs
  · exact piMap_apply_wt X Y hx hy
  · simp

lemma piMap_comp_tensorOpE (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    piMap X Y ∘ₗ tensorOpE X Y i =
      (TensorProduct.map (X.opE i) (Y.opK i) + TensorProduct.map LinearMap.id (Y.opE i)) ∘ₗ
        piMap X Y := by
  refine tensor_ext_wt fun w₁ _ w₂ _ x y hx hy ↦ ?_
  have hEx : X.wtProj (w₁ + soEvenSimpleRoot r i) (X.opE i x) = X.opE i x := by
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.opE_wtProj i w₁)
    simpa only [LinearMap.comp_apply, hx] using h
  have hEy : Y.wtProj (w₂ + soEvenSimpleRoot r i) (Y.opE i y) = Y.opE i y := by
    have h := congrArg (fun g : Y.carrier →ₗ[ℂ] Y.carrier ↦ g y) (Y.opE_wtProj i w₂)
    simpa only [LinearMap.comp_apply, hy] using h
  have hKx : X.opKInv i x = qParam t ^ (-soEvenCartanPair r w₁ i) • x := by
    rw [opKInv_def, wtDiag_apply_of_wtProj X _ hx]
  have hKy : Y.opK i y = qParam t ^ soEvenCartanPair r w₂ i • y := by
    rw [opK_def, wtDiag_apply_of_wtProj Y _ hy]
  have hE_def : tensorOpE X Y i (x ⊗ₜ[ℂ] y) =
      X.opE i x ⊗ₜ[ℂ] y + X.opKInv i x ⊗ₜ[ℂ] Y.opE i y := rfl
  simp only [LinearMap.comp_apply, hE_def, map_add, LinearMap.add_apply, piMap_apply_wt X Y hx hy,
    map_smul, TensorProduct.map_tmul, LinearMap.id_apply, hKx, hKy, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, piMap_apply_wt X Y hEx hy, piMap_apply_wt X Y hx hEy, smul_add,
    smul_smul]
  congr 1
  · rw [AddSubgroup.coe_add, soEvenInner4_add_left,
      soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
      zpow_add₀ (qZeta_ne_zero t), qZeta_zpow_four_mul, mul_comm]
  · rw [AddSubgroup.coe_add, soEvenInner4_add_right, soEvenInner4_simpleRoot hr,
      zpow_add₀ (qZeta_ne_zero t), qZeta_zpow_four_mul, mul_left_comm,
      ← zpow_add₀ (qParam_ne_zero t), neg_add_cancel, zpow_zero, mul_one]

lemma piMap_comp_tensorOpF (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    piMap X Y ∘ₗ tensorOpF X Y i =
      (TensorProduct.map (X.opF i) LinearMap.id + TensorProduct.map (X.opKInv i) (Y.opF i)) ∘ₗ
        piMap X Y := by
  refine tensor_ext_wt fun w₁ _ w₂ _ x y hx hy ↦ ?_
  have hFx : X.wtProj (w₁ - soEvenSimpleRoot r i) (X.opF i x) = X.opF i x := by
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.opF_wtProj i w₁)
    simpa only [LinearMap.comp_apply, hx] using h
  have hFy : Y.wtProj (w₂ - soEvenSimpleRoot r i) (Y.opF i y) = Y.opF i y := by
    have h := congrArg (fun g : Y.carrier →ₗ[ℂ] Y.carrier ↦ g y) (Y.opF_wtProj i w₂)
    simpa only [LinearMap.comp_apply, hy] using h
  have hKx : X.opKInv i x = qParam t ^ (-soEvenCartanPair r w₁ i) • x := by
    rw [opKInv_def, wtDiag_apply_of_wtProj X _ hx]
  have hKy : Y.opK i y = qParam t ^ soEvenCartanPair r w₂ i • y := by
    rw [opK_def, wtDiag_apply_of_wtProj Y _ hy]
  have hF_def : tensorOpF X Y i (x ⊗ₜ[ℂ] y) =
      X.opF i x ⊗ₜ[ℂ] Y.opK i y + x ⊗ₜ[ℂ] Y.opF i y := rfl
  simp only [LinearMap.comp_apply, hF_def, map_add, LinearMap.add_apply, piMap_apply_wt X Y hx hy,
    map_smul, TensorProduct.map_tmul, LinearMap.id_apply, hKx, hKy, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, piMap_apply_wt X Y hFx hy, piMap_apply_wt X Y hx hFy, smul_add,
    smul_smul]
  congr 1
  · rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left,
      soEvenInner4_neg_left, soEvenInner4_comm (soEvenSimpleRoot r i).1,
      soEvenInner4_simpleRoot hr, zpow_add₀ (qZeta_ne_zero t),
      show -(4 * soEvenCartanPair r w₂ i) = 4 * (-soEvenCartanPair r w₂ i) by ring,
      qZeta_zpow_four_mul, mul_comm (qZeta t ^ _), ← mul_assoc,
      ← zpow_add₀ (qParam_ne_zero t), add_neg_cancel, zpow_zero, one_mul]
  · rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_right,
      soEvenInner4_neg_right, soEvenInner4_simpleRoot hr, zpow_add₀ (qZeta_ne_zero t),
      show -(4 * soEvenCartanPair r w₁ i) = 4 * (-soEvenCartanPair r w₁ i) by ring,
      qZeta_zpow_four_mul, mul_comm]

/-! ### Quasi-$R$-Matrix $\Theta_{X, Y}$ -/

/-- Finite box of root-degrees `ν : Fin r → ℕ` with total degree `∑ i, ν i ≤ N`. -/
def degBox (r N : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range (N + 1)).filter fun ν ↦ ∑ i : Fin r, ν i ≤ N

lemma mem_degBox {r N : ℕ} {ν : Fin r → ℕ} :
    ν ∈ degBox r N ↔ ∑ i : Fin r, ν i ≤ N := by
  simp only [degBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ν j)) (Finset.mem_univ i)
  omega

lemma zero_mem_degBox (r N : ℕ) : (0 : Fin r → ℕ) ∈ degBox r N :=
  mem_degBox.mpr (by simp)

/-- Degree-$\nu$ summand $\Theta_\nu = \sum_m E(b_{\nu, m}) \otimes F(b^*_{\nu, m})$. -/
noncomputable def thetaTerm (X Y : SoEvenMod r hr t ht) (ν : Fin r → ℕ) :
    (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
  ∑ m : Fin (lusztigRank r t ν),
    TensorProduct.map (wordEval X.opE (lusztigBasis r t ν m))
      (wordEval Y.opF (lusztigDualBasis r t ν m))

lemma thetaTerm_def (X Y : SoEvenMod r hr t ht) (ν : Fin r → ℕ) :
    thetaTerm X Y ν = ∑ m : Fin (lusztigRank r t ν),
      TensorProduct.map (wordEval X.opE (lusztigBasis r t ν m))
        (wordEval Y.opF (lusztigDualBasis r t ν m)) := rfl

@[simp] lemma thetaTerm_zero (X Y : SoEvenMod r hr t ht) :
    thetaTerm X Y 0 = LinearMap.id := by
  let M : (Word r 0 → ℂ) →ₗ[ℂ] (Word r 0 → ℂ) →ₗ[ℂ]
      ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
    LinearMap.mk₂ ℂ (fun u v ↦ TensorProduct.map (wordEval X.opE u) (wordEval Y.opF v))
      (fun u₁ u₂ v ↦ by rw [map_add, TensorProduct.map_add_left])
      (fun c u v ↦ by rw [map_smul, TensorProduct.map_smul_left])
      (fun u v₁ v₂ ↦ by rw [map_add, TensorProduct.map_add_right])
      (fun c u v ↦ by rw [map_smul, TensorProduct.map_smul_right])
  have h := sum_lusztigBasis_zero t M (fun u hu v ↦ by
    change TensorProduct.map (wordEval X.opE u) (wordEval Y.opF v) = 0
    rw [X.radE_zero 0 u hu, TensorProduct.map_zero_left])
  rw [thetaTerm_def]
  simpa only [M, LinearMap.mk₂_apply, wordEval_single_nil, TensorProduct.map_id] using h

lemma thetaTerm_single (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    thetaTerm X Y (Pi.single i 1) = qDiff t • TensorProduct.map (X.opE i) (Y.opF i) := by
  let M : (Word r (Pi.single i 1) → ℂ) →ₗ[ℂ] (Word r (Pi.single i 1) → ℂ) →ₗ[ℂ]
      ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
    LinearMap.mk₂ ℂ (fun u v ↦ TensorProduct.map (wordEval X.opE u) (wordEval Y.opF v))
      (fun u₁ u₂ v ↦ by rw [map_add, TensorProduct.map_add_left])
      (fun c u v ↦ by rw [map_smul, TensorProduct.map_smul_left])
      (fun u v₁ v₂ ↦ by rw [map_add, TensorProduct.map_add_right])
      (fun c u v ↦ by rw [map_smul, TensorProduct.map_smul_right])
  have h := sum_lusztigBasis_single ht i M (fun u hu v ↦ by
    change TensorProduct.map (wordEval X.opE u) (wordEval Y.opF v) = 0
    rw [X.radE_zero _ u hu, TensorProduct.map_zero_left])
  rw [thetaTerm_def]
  simpa only [M, LinearMap.mk₂_apply, wordEval_single_singleton] using h

lemma thetaTerm_eq_zero_of_gt_left (X Y : SoEvenMod r hr t ht) {ν : Fin r → ℕ}
    (hν : X.wtHeightBound < ∑ i : Fin r, ν i) :
    thetaTerm X Y ν = 0 := by
  rw [thetaTerm_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [wordEval_opE_eq_zero_of_gt X hν, TensorProduct.map_zero_left]

lemma thetaTerm_eq_zero_of_gt_right (X Y : SoEvenMod r hr t ht) {ν : Fin r → ℕ}
    (hν : Y.wtHeightBound < ∑ i : Fin r, ν i) :
    thetaTerm X Y ν = 0 := by
  rw [thetaTerm_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [wordEval_opF_eq_zero_of_gt Y hν, TensorProduct.map_zero_right]

/-- Total quasi-$R$-matrix $\Theta_{X, Y} = \sum_\nu \Theta_\nu$ acting on $X \otimes Y$. -/
noncomputable def thetaMap (X Y : SoEvenMod r hr t ht) :
    (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
  ∑ ν ∈ degBox r (min X.wtHeightBound Y.wtHeightBound), thetaTerm X Y ν

lemma thetaMap_eq_sum_of_ge (X Y : SoEvenMod r hr t ht) {N : ℕ}
    (hN : min X.wtHeightBound Y.wtHeightBound ≤ N) :
    thetaMap X Y = ∑ ν ∈ degBox r N, thetaTerm X Y ν := by
  rw [thetaMap]
  refine Finset.sum_subset (fun ν hν ↦ mem_degBox.mpr ((mem_degBox.mp hν).trans hN)) ?_
  intro ν _ hnot
  have hgt : min X.wtHeightBound Y.wtHeightBound < ∑ i : Fin r, ν i :=
    lt_of_not_ge (fun hle ↦ hnot (mem_degBox.mpr hle))
  rcases min_lt_iff.mp hgt with hX | hY
  · exact thetaTerm_eq_zero_of_gt_left X Y hX
  · exact thetaTerm_eq_zero_of_gt_right X Y hY

lemma thetaTerm_naturality {X₁ X₂ Y₁ Y₂ : SoEvenMod r hr t ht} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (ν : Fin r → ℕ) :
    TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ thetaTerm X₁ Y₁ ν =
      thetaTerm X₂ Y₂ ν ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap := by
  simp only [thetaTerm_def, linearMap_comp_sum, linearMap_sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hom_map_wordEval_opE f,
    hom_map_wordEval_opF g]

lemma thetaMap_naturality {X₁ X₂ Y₁ Y₂ : SoEvenMod r hr t ht} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ thetaMap X₁ Y₁ =
      thetaMap X₂ Y₂ ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap := by
  let N := max (min X₁.wtHeightBound Y₁.wtHeightBound) (min X₂.wtHeightBound Y₂.wtHeightBound)
  rw [thetaMap_eq_sum_of_ge X₁ Y₁ (le_max_left _ _),
    thetaMap_eq_sum_of_ge X₂ Y₂ (le_max_right _ _), linearMap_comp_sum, linearMap_sum_comp]
  exact Finset.sum_congr rfl fun ν _ ↦ thetaTerm_naturality f g ν

lemma thetaTerm_comp_tensorWtProj (X Y : SoEvenMod r hr t ht) (ν : Fin r → ℕ) (w : SoEvenWt r) :
    thetaTerm X Y ν ∘ₗ tensorWtProj X Y w = tensorWtProj X Y w ∘ₗ thetaTerm X Y ν := by
  refine tensor_ext_wt fun w₁ hw₁ w₂ hw₂ x y hx hy ↦ ?_
  have hproj : ∀ {u₁ u₂ : SoEvenWt r} {a : X.carrier} {b : Y.carrier},
      X.wtProj u₁ a = a → Y.wtProj u₂ b = b →
      tensorWtProj X Y w (a ⊗ₜ[ℂ] b) = if u₁ + u₂ = w then a ⊗ₜ[ℂ] b else 0 := by
    intro u₁ u₂ a b ha hb
    by_cases hu₁ : u₁ ∈ X.wtSupp
    · by_cases hu₂ : u₂ ∈ Y.wtSupp
      · rw [tensorWtProj_eq_sum_of_subset (Finset.Subset.refl _) (Finset.Subset.refl _),
          LinearMap.sum_apply]
        by_cases hsum : u₁ + u₂ = w
        · rw [Finset.sum_eq_single (u₁, u₂)]
          · simp [TensorProduct.map_tmul, ha, hb, hsum]
          · intro p _ hp
            have hne : p.1 ≠ u₁ ∨ p.2 ≠ u₂ := by
              by_contra h
              exact hp (Prod.ext (by by_contra hc; exact h (Or.inl hc))
                (by by_contra hc; exact h (Or.inr hc)))
            rcases hne with h1 | h2
            · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne X h1 ha]
            · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne Y h2 hb]
          · intro hnot
            exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hsum⟩)).elim
        · simp only [hsum, ↓reduceIte]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hne : p.1 ≠ u₁ ∨ p.2 ≠ u₂ := by
            by_contra h
            have h1 : p.1 = u₁ := by by_contra hc; exact h (Or.inl hc)
            have h2 : p.2 = u₂ := by by_contra hc; exact h (Or.inr hc)
            exact hsum (by rw [← h1, ← h2]; exact (Finset.mem_filter.mp hp).2)
          rcases hne with h1 | h2
          · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne X h1 ha]
          · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne Y h2 hb]
      · have hb0 : b = 0 := by rw [← hb, Y.wtProj_eq_zero_of_notMem u₂ hu₂, LinearMap.zero_apply]
        simp [hb0]
    · have ha0 : a = 0 := by rw [← ha, X.wtProj_eq_zero_of_notMem u₁ hu₁, LinearMap.zero_apply]
      simp [ha0]
  simp only [LinearMap.comp_apply, hproj hx hy, thetaTerm_def, LinearMap.sum_apply,
    TensorProduct.map_tmul, map_sum]
  by_cases hsum : w₁ + w₂ = w
  · simp only [hsum, ↓reduceIte]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hEx := wordEval_opE_apply_wt X (lusztigBasis r t ν m) hx
    have hFy := wordEval_opF_apply_wt Y (lusztigDualBasis r t ν m) hy
    rw [TensorProduct.map_tmul, hproj hEx hFy]
    simp [show w₁ + degWt r ν + (w₂ - degWt r ν) = w by abel_nf; exact hsum]
  · simp only [hsum, ↓reduceIte, map_zero, Finset.sum_const_zero]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hEx := wordEval_opE_apply_wt X (lusztigBasis r t ν m) hx
    have hFy := wordEval_opF_apply_wt Y (lusztigDualBasis r t ν m) hy
    rw [hproj hEx hFy]
    simp [hsum]

lemma thetaMap_comp_tensorWtProj (X Y : SoEvenMod r hr t ht) (w : SoEvenWt r) :
    thetaMap X Y ∘ₗ tensorWtProj X Y w = tensorWtProj X Y w ∘ₗ thetaMap X Y := by
  rw [thetaMap, linearMap_sum_comp, linearMap_comp_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ thetaTerm_comp_tensorWtProj X Y ν w

/-! ### Nilpotency and Invertibility of $\Theta_{X, Y}$ -/

private noncomputable def thetaStrict (X Y : SoEvenMod r hr t ht) :
    (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
  ∑ ν ∈ (degBox r (min X.wtHeightBound Y.wtHeightBound)).erase 0, thetaTerm X Y ν

private lemma thetaMap_eq_id_add_strict (X Y : SoEvenMod r hr t ht) :
    thetaMap X Y = LinearMap.id + thetaStrict X Y := by
  rw [thetaMap, thetaStrict,
    ← Finset.add_sum_erase _ _ (zero_mem_degBox r (min X.wtHeightBound Y.wtHeightBound)),
    thetaTerm_zero]

private lemma thetaStrict_pow_eq_zero (X Y : SoEvenMod r hr t ht) :
    (thetaStrict X Y) ^ (X.wtHeightBound + 1) = 0 := by
  have hstep : ∀ (k : ℕ) (w₁ : SoEvenWt r) (z : X.carrier ⊗[ℂ] Y.carrier),
      (∀ u ∈ X.wtSupp, soEvenInner4 u.1 (soEvenFourRho r).1 <
        soEvenInner4 w₁.1 (soEvenFourRho r).1 →
        TensorProduct.map (X.wtProj u) LinearMap.id z = 0) →
      ∀ u ∈ X.wtSupp, soEvenInner4 u.1 (soEvenFourRho r).1 <
        soEvenInner4 w₁.1 (soEvenFourRho r).1 + 8 * (k : ℤ) →
        TensorProduct.map (X.wtProj u) LinearMap.id (((thetaStrict X Y) ^ k) z) = 0 := by
    intro k
    induction k with
    | zero =>
      intro w₁ z hz u hu hlt
      simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, mul_zero, add_zero] at hlt ⊢
      exact hz u hu hlt
    | succ k ih =>
      intro w₁ z hz u hu hlt
      rw [pow_succ', mul_apply_eq_comp]
      set z' := ((thetaStrict X Y) ^ k) z
      have hz' : ∀ v ∈ X.wtSupp, soEvenInner4 v.1 (soEvenFourRho r).1 <
          soEvenInner4 w₁.1 (soEvenFourRho r).1 + 8 * (k : ℤ) →
          TensorProduct.map (X.wtProj v) LinearMap.id z' = 0 := ih w₁ z hz
      have hdecomp : z' = ∑ v ∈ X.wtSupp, TensorProduct.map (X.wtProj v) LinearMap.id z' := by
        rw [← LinearMap.sum_apply, ← tensorMap_sum_left, X.sum_wtProj, TensorProduct.map_id,
          LinearMap.id_apply]
      rw [hdecomp, map_sum, map_sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      by_cases hvlt : soEvenInner4 v.1 (soEvenFourRho r).1 <
          soEvenInner4 w₁.1 (soEvenFourRho r).1 + 8 * (k : ℤ)
      · rw [hz' v hv hvlt, map_zero, map_zero]
      · rw [thetaStrict, LinearMap.sum_apply, map_sum]
        refine Finset.sum_eq_zero fun ν hν ↦ ?_
        have hν0 : ν ≠ 0 := (Finset.mem_erase.mp hν).1
        have hpos : 0 < ∑ i : Fin r, ν i := by
          by_contra h
          have h0 : ∑ i : Fin r, ν i = 0 := Nat.eq_zero_of_not_pos h
          apply hν0; funext i
          have hi := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ν j)) (Finset.mem_univ i)
          change ν i = 0
          omega
        have hne : u ≠ v + degWt r ν := by
          intro heq
          have hinner : soEvenInner4 u.1 (soEvenFourRho r).1 =
              soEvenInner4 v.1 (soEvenFourRho r).1 + 8 * (∑ i : Fin r, (ν i : ℤ)) := by
            rw [heq, AddSubgroup.coe_add, soEvenInner4_add_left, soEvenInner4_degWt_fourRho hr]
          have hsumZ : (1 : ℤ) ≤ ∑ i : Fin r, (ν i : ℤ) := by
            have : (∑ i : Fin r, (ν i : ℤ)) = ((∑ i : Fin r, ν i : ℕ) : ℤ) := by push_cast; rfl
            omega
          push_cast at hlt
          omega
        rw [thetaTerm_def, LinearMap.sum_apply, map_sum]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hcomp : TensorProduct.map (X.wtProj u) LinearMap.id ∘ₗ
            TensorProduct.map (wordEval X.opE (lusztigBasis r t ν m))
              (wordEval Y.opF (lusztigDualBasis r t ν m)) ∘ₗ
            TensorProduct.map (X.wtProj v) LinearMap.id = 0 := by
          rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, ← wordEval_opE_wtProj,
            ← LinearMap.comp_assoc, X.wtProj_orth u (v + degWt r ν) hne, LinearMap.zero_comp,
            TensorProduct.map_zero_left]
        have h0 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g z') hcomp
        simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h0
  apply LinearMap.ext; intro z
  have hbase : ∃ w₀ : SoEvenWt r, ∀ u ∈ X.wtSupp,
      soEvenInner4 w₀.1 (soEvenFourRho r).1 ≤ soEvenInner4 u.1 (soEvenFourRho r).1 ∧
      soEvenInner4 u.1 (soEvenFourRho r).1 <
        soEvenInner4 w₀.1 (soEvenFourRho r).1 + 8 * ((X.wtHeightBound + 1 : ℕ) : ℤ) := by
    by_cases hne : X.wtSupp.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := X.wtSupp.exists_min_image
        (fun u ↦ soEvenInner4 u.1 (soEvenFourRho r).1) hne
      refine ⟨w₀, fun u hu ↦ ⟨hmin u hu, ?_⟩⟩
      have hb0 := X.abs_inner4_fourRho_le_half hw₀
      have hbu := X.abs_inner4_fourRho_le_half hu
      have h1 : -((X.wtHeightBound : ℤ)) ≤ 2 * soEvenInner4 w₀.1 (soEvenFourRho r).1 := by omega
      have h2 : 2 * soEvenInner4 u.1 (soEvenFourRho r).1 ≤ (X.wtHeightBound : ℤ) := by omega
      push_cast
      omega
    · refine ⟨0, fun u hu ↦ (hne ⟨u, hu⟩).elim⟩
  rcases hbase with ⟨w₀, hw₀⟩
  have hz : ∀ u ∈ X.wtSupp, soEvenInner4 u.1 (soEvenFourRho r).1 <
      soEvenInner4 w₀.1 (soEvenFourRho r).1 →
      TensorProduct.map (X.wtProj u) LinearMap.id z = 0 := fun u hu hlt ↦
    (not_lt_of_ge (hw₀ u hu).1 hlt).elim
  have hall := hstep (X.wtHeightBound + 1) w₀ z hz
  have hdecomp : ((thetaStrict X Y) ^ (X.wtHeightBound + 1)) z =
      ∑ u ∈ X.wtSupp,
        TensorProduct.map (X.wtProj u) LinearMap.id
          (((thetaStrict X Y) ^ (X.wtHeightBound + 1)) z) := by
    rw [← LinearMap.sum_apply, ← tensorMap_sum_left, X.sum_wtProj, TensorProduct.map_id,
      LinearMap.id_apply]
  rw [hdecomp, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun u hu ↦ hall u hu (hw₀ u hu).2

lemma thetaMap_bijective (X Y : SoEvenMod r hr t ht) : Function.Bijective (thetaMap X Y) := by
  let T : Module.End ℂ (X.carrier ⊗[ℂ] Y.carrier) := thetaStrict X Y
  let N := X.wtHeightBound + 1
  let invT : Module.End ℂ (X.carrier ⊗[ℂ] Y.carrier) := ∑ k ∈ Finset.range N, (-T) ^ k
  have hpow_neg : ∀ k : ℕ, (-T) ^ k = ((-1 : ℂ) ^ k) • T ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, mul_neg, smul_mul_assoc, ← neg_smul, pow_succ, mul_neg_one]
  have hpow0 : (-T) ^ N = 0 := by
    rw [hpow_neg, thetaStrict_pow_eq_zero X Y, smul_zero]
  have hgeom : (1 + T) * invT = 1 ∧ invT * (1 + T) = 1 := by
    have hmul : (-T - 1) * invT = (-T) ^ N - 1 := mul_geom_sum (-T) N
    have hmul' : invT * (-T - 1) = (-T) ^ N - 1 := geom_sum_mul (-T) N
    rw [hpow0, zero_sub] at hmul hmul'
    have hneg : -(-T - 1) = 1 + T := by abel
    exact ⟨by rw [← hneg, neg_mul, hmul, neg_neg], by rw [← hneg, mul_neg, hmul', neg_neg]⟩
  have h1 : thetaMap X Y = 1 + T := thetaMap_eq_id_add_strict X Y
  refine Function.bijective_iff_has_inverse.mpr ⟨invT, ?_, ?_⟩
  · intro z
    have h := congrArg (fun f : Module.End ℂ _ ↦ f z) hgeom.2
    simpa only [← h1, mul_apply_eq_comp, one_apply_eq_self] using h
  · intro z
    have h := congrArg (fun f : Module.End ℂ _ ↦ f z) hgeom.1
    simpa only [← h1, mul_apply_eq_comp, one_apply_eq_self] using h

/-! ### $U_q(\mathfrak{so}_{2r})$-Equivariance of $\Theta_{X, Y}$ -/

private lemma degBox_pos_bijection (r N : ℕ) (i : Fin r) :
    (degBox r (N + 1)).filter (fun ν ↦ 0 < ν i) =
      (degBox r N).image (fun ν ↦ Pi.single i 1 + ν) := by
  ext ν'
  simp only [Finset.mem_filter, Finset.mem_image, mem_degBox]
  constructor
  · rintro ⟨hle, hpos⟩
    let ν : Fin r → ℕ := Function.update ν' i (ν' i - 1)
    have hadd : Pi.single i 1 + ν = ν' := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, ν, Function.update_self]; omega
      · simp [ν, Pi.single_eq_of_ne hj, Function.update_of_ne hj]
    refine ⟨ν, ?_, hadd⟩
    have hsum := congrArg (fun f : Fin r → ℕ ↦ ∑ j : Fin r, f j) hadd
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hsum
    have hs1 : (∑ j : Fin r, (Pi.single i (1 : ℕ) : Fin r → ℕ) j) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    omega
  · rintro ⟨ν, hle, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      have hs1 : (∑ j : Fin r, (Pi.single i (1 : ℕ) : Fin r → ℕ) j) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      omega
    · simp

lemma opE_intertwine_thetaMap (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    (TensorProduct.map LinearMap.id (Y.opE i) + TensorProduct.map (X.opE i) (Y.opKInv i)) ∘ₗ
        thetaMap X Y =
      thetaMap X Y ∘ₗ
        (TensorProduct.map LinearMap.id (Y.opE i) + TensorProduct.map (X.opE i) (Y.opK i)) := by
  let N := min X.wtHeightBound Y.wtHeightBound
  have hL : TensorProduct.map LinearMap.id (Y.opE i) ∘ₗ thetaMap X Y -
      thetaMap X Y ∘ₗ TensorProduct.map LinearMap.id (Y.opE i) =
      thetaMap X Y ∘ₗ TensorProduct.map (X.opE i) (Y.opK i) -
        TensorProduct.map (X.opE i) (Y.opKInv i) ∘ₗ thetaMap X Y := by
    conv_lhs => rw [thetaMap_eq_sum_of_ge X Y (N := N + 1) (Nat.le_succ N)]
    conv_rhs => rw [thetaMap_eq_sum_of_ge X Y (N := N) (le_refl N)]
    have hsplit : ∑ ν' ∈ degBox r (N + 1),
          (TensorProduct.map LinearMap.id (Y.opE i) ∘ₗ thetaTerm X Y ν' -
            thetaTerm X Y ν' ∘ₗ TensorProduct.map LinearMap.id (Y.opE i)) =
        ∑ ν ∈ degBox r N,
          (thetaTerm X Y ν ∘ₗ TensorProduct.map (X.opE i) (Y.opK i) -
            TensorProduct.map (X.opE i) (Y.opKInv i) ∘ₗ thetaTerm X Y ν) := by
      rw [← Finset.sum_filter_add_sum_filter_not (degBox r (N + 1)) (fun ν' ↦ 0 < ν' i)]
      have hzero : ∑ ν' ∈ (degBox r (N + 1)).filter (fun ν' ↦ ¬ 0 < ν' i),
          (TensorProduct.map LinearMap.id (Y.opE i) ∘ₗ thetaTerm X Y ν' -
            thetaTerm X Y ν' ∘ₗ TensorProduct.map LinearMap.id (Y.opE i)) = 0 := by
        refine Finset.sum_eq_zero fun ν' hν' ↦ ?_
        have hi0 : ν' i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hν').2
        simp only [thetaTerm_def, linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
          LinearMap.comp_id, ← tensorMap_sub_right,
          opE_comp_wordEval_opF_of_zero Y i hi0, TensorProduct.map_zero_right]
      rw [hzero, add_zero, degBox_pos_bijection r N i, Finset.sum_image]
      · refine Finset.sum_congr rfl fun ν _ ↦ ?_
        set ν' := Pi.single i 1 + ν
        have hν_l : Pi.single i 1 + ν = ν' := rfl
        have hν_r : ν + Pi.single i 1 = ν' := add_comm _ _
        simp only [thetaTerm_def, linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_sub_distrib]
        have hcomm : ∀ m : Fin (lusztigRank r t ν'),
            TensorProduct.map LinearMap.id (Y.opE i) ∘ₗ
                TensorProduct.map (wordEval X.opE (lusztigBasis r t ν' m))
                  (wordEval Y.opF (lusztigDualBasis r t ν' m)) -
              TensorProduct.map (wordEval X.opE (lusztigBasis r t ν' m))
                (wordEval Y.opF (lusztigDualBasis r t ν' m)) ∘ₗ
                TensorProduct.map LinearMap.id (Y.opE i) =
              TensorProduct.map (wordEval X.opE (lusztigBasis r t ν' m))
                (wordEval Y.opF ((qDiff t)⁻¹ • rightDerivMap r t i (lusztigDualBasis r t ν' m)) ∘ₗ
                  Y.opK i) -
              TensorProduct.map (wordEval X.opE (lusztigBasis r t ν' m))
                (Y.opKInv i ∘ₗ
                  wordEval Y.opF ((qDiff t)⁻¹ • leftDerivMap r t i (lusztigDualBasis r t ν' m))) :=
          fun m ↦ by
            rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
              LinearMap.comp_id, ← tensorMap_sub_right,
              opE_comp_wordEval_opF_sub Y i hν_l, smul_sub, tensorMap_sub_right,
              map_smul, map_smul, LinearMap.smul_comp, LinearMap.comp_smul]
        simp_rw [hcomm, Finset.sum_sub_distrib]
        let M₁ : (Word r ν' → ℂ) →ₗ[ℂ] (Word r ν → ℂ) →ₗ[ℂ]
            ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
          LinearMap.mk₂ ℂ
            (fun u v ↦ TensorProduct.map (wordEval X.opE u) (wordEval Y.opF v ∘ₗ Y.opK i))
            (fun u₁ u₂ v ↦ by rw [map_add, TensorProduct.map_add_left])
            (fun c u v ↦ by rw [map_smul, TensorProduct.map_smul_left])
            (fun u v₁ v₂ ↦ by rw [map_add, LinearMap.add_comp, TensorProduct.map_add_right])
            (fun c u v ↦ by rw [map_smul, LinearMap.smul_comp, TensorProduct.map_smul_right])
        let M₂ : (Word r ν' → ℂ) →ₗ[ℂ] (Word r ν → ℂ) →ₗ[ℂ]
            ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
          LinearMap.mk₂ ℂ
            (fun u v ↦ TensorProduct.map (wordEval X.opE u) (Y.opKInv i ∘ₗ wordEval Y.opF v))
            (fun u₁ u₂ v ↦ by rw [map_add, TensorProduct.map_add_left])
            (fun c u v ↦ by rw [map_smul, TensorProduct.map_smul_left])
            (fun u v₁ v₂ ↦ by rw [map_add, LinearMap.comp_add, TensorProduct.map_add_right])
            (fun c u v ↦ by rw [map_smul, LinearMap.comp_smul, TensorProduct.map_smul_right])
        have h1 := sum_lusztigBasis_rightDeriv_right t i hν_r M₁
          (fun u hu v ↦ by
            change TensorProduct.map (wordEval X.opE u) _ = 0
            rw [X.radE_zero ν' u hu, TensorProduct.map_zero_left])
          (fun u v hv ↦ by
            change TensorProduct.map _ (wordEval Y.opF v ∘ₗ Y.opK i) = 0
            rw [Y.radF_zero ν v hv, LinearMap.zero_comp, TensorProduct.map_zero_right])
        have h2 := sum_lusztigBasis_leftDeriv_right t i hν_l M₂
          (fun u hu v ↦ by
            change TensorProduct.map (wordEval X.opE u) _ = 0
            rw [X.radE_zero ν' u hu, TensorProduct.map_zero_left])
          (fun u v hv ↦ by
            change TensorProduct.map _ (Y.opKInv i ∘ₗ wordEval Y.opF v) = 0
            rw [Y.radF_zero ν v hv, LinearMap.comp_zero, TensorProduct.map_zero_right])
        simp only [M₁, M₂, LinearMap.mk₂_apply] at h1 h2
        rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [wordEval_wordMul X.opE hν_r, wordEval_wordMul X.opE hν_l, wordEval_single_singleton,
          ← TensorProduct.map_comp, ← TensorProduct.map_comp]
      · intro a _ b _ hab
        funext j
        have h := congrFun hab j
        simp only [Pi.add_apply] at h
        omega
    rw [linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_sub_distrib, hsplit,
      Finset.sum_sub_distrib, ← linearMap_sum_comp, ← linearMap_comp_sum]
  rw [LinearMap.add_comp, LinearMap.comp_add]
  exact eq_of_sub_eq_zero (by
    calc
      TensorProduct.map LinearMap.id (Y.opE i) ∘ₗ thetaMap X Y +
          TensorProduct.map (X.opE i) (Y.opKInv i) ∘ₗ thetaMap X Y -
        (thetaMap X Y ∘ₗ TensorProduct.map LinearMap.id (Y.opE i) +
          thetaMap X Y ∘ₗ TensorProduct.map (X.opE i) (Y.opK i))
        = (TensorProduct.map LinearMap.id (Y.opE i) ∘ₗ thetaMap X Y -
            thetaMap X Y ∘ₗ TensorProduct.map LinearMap.id (Y.opE i)) -
          (thetaMap X Y ∘ₗ TensorProduct.map (X.opE i) (Y.opK i) -
            TensorProduct.map (X.opE i) (Y.opKInv i) ∘ₗ thetaMap X Y) := by abel
      _ = 0 := sub_eq_zero.mpr hL)

lemma opF_intertwine_thetaMap (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    (TensorProduct.map (X.opF i) LinearMap.id + TensorProduct.map (X.opK i) (Y.opF i)) ∘ₗ
        thetaMap X Y =
      thetaMap X Y ∘ₗ
        (TensorProduct.map (X.opF i) LinearMap.id + TensorProduct.map (X.opKInv i) (Y.opF i)) := by
  let N := min X.wtHeightBound Y.wtHeightBound
  have hL : thetaMap X Y ∘ₗ TensorProduct.map (X.opF i) LinearMap.id -
      TensorProduct.map (X.opF i) LinearMap.id ∘ₗ thetaMap X Y =
      TensorProduct.map (X.opK i) (Y.opF i) ∘ₗ thetaMap X Y -
        thetaMap X Y ∘ₗ TensorProduct.map (X.opKInv i) (Y.opF i) := by
    conv_lhs => rw [thetaMap_eq_sum_of_ge X Y (N := N + 1) (Nat.le_succ N)]
    conv_rhs => rw [thetaMap_eq_sum_of_ge X Y (N := N) (le_refl N)]
    have hsplit : ∑ ν' ∈ degBox r (N + 1),
          (thetaTerm X Y ν' ∘ₗ TensorProduct.map (X.opF i) LinearMap.id -
            TensorProduct.map (X.opF i) LinearMap.id ∘ₗ thetaTerm X Y ν') =
        ∑ ν ∈ degBox r N,
          (TensorProduct.map (X.opK i) (Y.opF i) ∘ₗ thetaTerm X Y ν -
            thetaTerm X Y ν ∘ₗ TensorProduct.map (X.opKInv i) (Y.opF i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (degBox r (N + 1)) (fun ν' ↦ 0 < ν' i)]
      have hzero : ∑ ν' ∈ (degBox r (N + 1)).filter (fun ν' ↦ ¬ 0 < ν' i),
          (thetaTerm X Y ν' ∘ₗ TensorProduct.map (X.opF i) LinearMap.id -
            TensorProduct.map (X.opF i) LinearMap.id ∘ₗ thetaTerm X Y ν') = 0 := by
        refine Finset.sum_eq_zero fun ν' hν' ↦ ?_
        have hi0 : ν' i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hν').2
        simp only [thetaTerm_def, linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
          LinearMap.comp_id, ← tensorMap_sub_left,
          wordEval_opE_comp_opF_of_zero X i hi0, TensorProduct.map_zero_left]
      rw [hzero, add_zero, degBox_pos_bijection r N i, Finset.sum_image]
      · refine Finset.sum_congr rfl fun ν _ ↦ ?_
        set ν' := Pi.single i 1 + ν
        have hν_l : Pi.single i 1 + ν = ν' := rfl
        have hν_r : ν + Pi.single i 1 = ν' := add_comm _ _
        simp only [thetaTerm_def, linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_sub_distrib]
        have hcomm : ∀ m : Fin (lusztigRank r t ν'),
            TensorProduct.map (wordEval X.opE (lusztigBasis r t ν' m))
                (wordEval Y.opF (lusztigDualBasis r t ν' m)) ∘ₗ
                TensorProduct.map (X.opF i) LinearMap.id -
              TensorProduct.map (X.opF i) LinearMap.id ∘ₗ
                TensorProduct.map (wordEval X.opE (lusztigBasis r t ν' m))
                  (wordEval Y.opF (lusztigDualBasis r t ν' m)) =
              TensorProduct.map
                (X.opK i ∘ₗ
                  wordEval X.opE ((qDiff t)⁻¹ • leftDerivMap r t i (lusztigBasis r t ν' m)))
                (wordEval Y.opF (lusztigDualBasis r t ν' m)) -
              TensorProduct.map
                (wordEval X.opE ((qDiff t)⁻¹ • rightDerivMap r t i (lusztigBasis r t ν' m)) ∘ₗ
                  X.opKInv i)
                (wordEval Y.opF (lusztigDualBasis r t ν' m)) :=
          fun m ↦ by
            rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
              LinearMap.comp_id, ← tensorMap_sub_left,
              wordEval_opE_comp_opF_sub X i hν_l, smul_sub, tensorMap_sub_left,
              map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp]
        simp_rw [hcomm, Finset.sum_sub_distrib]
        let M₁ : (Word r ν → ℂ) →ₗ[ℂ] (Word r ν' → ℂ) →ₗ[ℂ]
            ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
          LinearMap.mk₂ ℂ
            (fun u v ↦ TensorProduct.map (X.opK i ∘ₗ wordEval X.opE u) (wordEval Y.opF v))
            (fun u₁ u₂ v ↦ by rw [map_add, LinearMap.comp_add, TensorProduct.map_add_left])
            (fun c u v ↦ by rw [map_smul, LinearMap.comp_smul, TensorProduct.map_smul_left])
            (fun u v₁ v₂ ↦ by rw [map_add, TensorProduct.map_add_right])
            (fun c u v ↦ by rw [map_smul, TensorProduct.map_smul_right])
        let M₂ : (Word r ν → ℂ) →ₗ[ℂ] (Word r ν' → ℂ) →ₗ[ℂ]
            ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
          LinearMap.mk₂ ℂ
            (fun u v ↦ TensorProduct.map (wordEval X.opE u ∘ₗ X.opKInv i) (wordEval Y.opF v))
            (fun u₁ u₂ v ↦ by rw [map_add, LinearMap.add_comp, TensorProduct.map_add_left])
            (fun c u v ↦ by rw [map_smul, LinearMap.smul_comp, TensorProduct.map_smul_left])
            (fun u v₁ v₂ ↦ by rw [map_add, TensorProduct.map_add_right])
            (fun c u v ↦ by rw [map_smul, TensorProduct.map_smul_right])
        have h1 := sum_lusztigBasis_leftDeriv_left t i hν_l M₁
          (fun u hu v ↦ by
            change TensorProduct.map (X.opK i ∘ₗ wordEval X.opE u) _ = 0
            rw [X.radE_zero ν u hu, LinearMap.comp_zero, TensorProduct.map_zero_left])
          (fun u v hv ↦ by
            change TensorProduct.map _ (wordEval Y.opF v) = 0
            rw [Y.radF_zero ν' v hv, TensorProduct.map_zero_right])
        have h2 := sum_lusztigBasis_rightDeriv_left t i hν_r M₂
          (fun u hu v ↦ by
            change TensorProduct.map (wordEval X.opE u ∘ₗ X.opKInv i) _ = 0
            rw [X.radE_zero ν u hu, LinearMap.zero_comp, TensorProduct.map_zero_left])
          (fun u v hv ↦ by
            change TensorProduct.map _ (wordEval Y.opF v) = 0
            rw [Y.radF_zero ν' v hv, TensorProduct.map_zero_right])
        simp only [M₁, M₂, LinearMap.mk₂_apply] at h1 h2
        rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [wordEval_wordMul Y.opF hν_l, wordEval_wordMul Y.opF hν_r, wordEval_single_singleton,
          ← TensorProduct.map_comp, ← TensorProduct.map_comp]
      · intro a _ b _ hab
        funext j
        have h := congrFun hab j
        simp only [Pi.add_apply] at h
        omega
    rw [linearMap_sum_comp, linearMap_comp_sum, ← Finset.sum_sub_distrib, hsplit,
      Finset.sum_sub_distrib, ← linearMap_comp_sum, ← linearMap_sum_comp]
  rw [LinearMap.add_comp, LinearMap.comp_add]
  exact eq_of_sub_eq_zero (by
    calc
      TensorProduct.map (X.opF i) LinearMap.id ∘ₗ thetaMap X Y +
          TensorProduct.map (X.opK i) (Y.opF i) ∘ₗ thetaMap X Y -
        (thetaMap X Y ∘ₗ TensorProduct.map (X.opF i) LinearMap.id +
          thetaMap X Y ∘ₗ TensorProduct.map (X.opKInv i) (Y.opF i))
        = (TensorProduct.map (X.opK i) (Y.opF i) ∘ₗ thetaMap X Y -
            thetaMap X Y ∘ₗ TensorProduct.map (X.opKInv i) (Y.opF i)) -
          (thetaMap X Y ∘ₗ TensorProduct.map (X.opF i) LinearMap.id -
            TensorProduct.map (X.opF i) LinearMap.id ∘ₗ thetaMap X Y) := by abel
      _ = 0 := sub_eq_zero.mpr hL.symm)


end CategoryTheory.SoEvenMod
