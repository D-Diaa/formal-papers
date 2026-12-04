/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy.DualInvolutions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endoscopic $L$-Group Embeddings and Weil-Group Realizations for $\mathrm{U}(3)$

Under standard Lean axioms, this module develops quadratic Weil-extension $L$-groups for
quasi-split $\mathrm{U}(3)$, its elliptic endoscopic group $H = \mathrm{U}(2) \times \mathrm{U}(1)$,
and $\mathrm{Res}_{E/F}\mathrm{GL}_3$, constructs Rogawski's endoscopic $L$-embedding
$\xi_\mu : {}^L H \hookrightarrow {}^L \mathrm{U}(3)$ (Proposition 4.8.1), establishes standard
base-change compatibility, and constructs archimedean ($W_{\mathbb{R}}$) and finite cyclic
($\mathbb{Z}/4\mathbb{Z}$) splitting-character realizations.

## Main definitions

- `lGroupAction3`, `lGroupActionH`, `lGroupActionResGL3`, `LGroupU3`, `LGroupU21`,
  `LGroupResGL3`: quadratic Weil-extension $L$-groups realized via `SemidirectProduct`.
- `IsSplittingCharacter`, `conj_mem_ker`, `endoscopicLMap`, `rogawskiEndoscopicLEmbed`,
  `standardBaseChangeLHom`: splitting characters, kernel conjugation invariance, Rogawski's
  endoscopic $L$-embedding ${}^L H \hookrightarrow {}^L \mathrm{U}(3)$, and standard base change
  ${}^L \mathrm{U}(3) \hookrightarrow {}^L \mathrm{Res}\,\mathrm{GL}_3$.
- `complexConjUnit`, `ArchWeilGroup`, `archWeilJ`, `archWeilSign`, `archWeilInl`,
  `archWeilKerEquiv`, `archWeilUnitCircleChar`: explicit archimedean Weil group $W_{\mathbb{R}}$
  and its unitary splitting characters.
- `cyclicWeil4Sign`, `cyclicWeil4Sigma`, `cyclicWeil4SplittingChar`: finite cyclic
  $\mathbb{Z}/4\mathbb{Z}$ Weil-group model and splitting character.

## Main results

- `endoscopicLMap_multiplicative_iff`, `rogawskiEndoscopicLEmbed_injective`,
  `endoscopicLMap_one_not_multiplicative`: Rogawski Proposition 4.8.1 and its exact converse.
- `standardBaseChangeLHom_injective`,
  `standardBaseChangeLHom_rogawskiEndoscopicLEmbed_of_mem_ker`,
  `standardBaseChangeLHom_rogawskiEndoscopicLEmbed_of_eq_neg_one`: endoscopic--base-change
  compatibility on both cosets of $\ker \omega$.
- `isSplittingCharacter_archWeilUnitCircleChar_iff`,
  `isSplittingCharacter_cyclicWeil4SplittingChar`: parity criterion on $W_{\mathbb{R}}$ and
  splitting character on $\mathbb{Z}/4\mathbb{Z}$.

## References

* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies, vol. 123, Princeton University Press, 1990, ISBN 978-1-4008-8244-1,
  DOI `10.1515/9781400882441`, §§1.9, 4.8, 15.1.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy

/-! ### 1. Quadratic Weil-Extension $L$-Groups -/

private def quadSignAut {G : Type*} [Group G] (θ : G ≃* G) (hθ : Function.Involutive θ) :
    ℤˣ →* MulAut G where
  toFun u := if u = 1 then 1 else θ
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · ext g
      simp [hθ g]

/-- Quadratic Weil action of $W$ on $\mathrm{GL}_3(R)$ via $\theta_3$. -/
def lGroupAction3 (R : Type*) [CommRing R] {W : Type*} [Group W] (ω : W →* ℤˣ) :
    W →* MulAut (GL (Fin 3) R) :=
  (quadSignAut (dualInvolution3 R) (dualInvolution3_involutive R)).comp ω

/-- Quadratic Weil action of $W$ on $\widehat{H} = \mathrm{GL}_2(R) \times R^\times$ via
$\theta_H$. -/
def lGroupActionH (R : Type*) [CommRing R] {W : Type*} [Group W] (ω : W →* ℤˣ) :
    W →* MulAut (GL (Fin 2) R × Rˣ) :=
  (quadSignAut (dualInvolutionH R) (dualInvolutionH_involutive R)).comp ω

/-- Quadratic Weil action of $W$ on $\mathrm{GL}_3(R) \times \mathrm{GL}_3(R)$ swapping
factors. -/
def lGroupActionResGL3 (R : Type*) [CommRing R] {W : Type*} [Group W] (ω : W →* ℤˣ) :
    W →* MulAut (GL (Fin 3) R × GL (Fin 3) R) :=
  (quadSignAut (@MulEquiv.prodComm (GL (Fin 3) R) (GL (Fin 3) R) _ _)
    fun _ => rfl).comp ω

/-- Unfolding of `lGroupAction3` via `ω`. -/
theorem lGroupAction3_apply {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (w : W) (g : GL (Fin 3) R) :
    lGroupAction3 R ω w g = if ω w = 1 then g else dualInvolution3 R g := by
  change (if ω w = 1 then (1 : MulAut (GL (Fin 3) R)) else dualInvolution3 R) g = _
  split_ifs <;> rfl

/-- Unfolding of `lGroupActionH` via `ω`. -/
theorem lGroupActionH_apply {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (w : W) (x : GL (Fin 2) R × Rˣ) :
    lGroupActionH R ω w x = if ω w = 1 then x else dualInvolutionH R x := by
  change (if ω w = 1 then (1 : MulAut (GL (Fin 2) R × Rˣ)) else dualInvolutionH R) x = _
  split_ifs <;> rfl

/-- Unfolding of `lGroupActionResGL3` via `ω`. -/
theorem lGroupActionResGL3_apply {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (w : W) (x : GL (Fin 3) R × GL (Fin 3) R) :
    lGroupActionResGL3 R ω w x = if ω w = 1 then x else (x.2, x.1) := by
  change (if ω w = 1 then (1 : MulAut (GL (Fin 3) R × GL (Fin 3) R))
      else @MulEquiv.prodComm (GL (Fin 3) R) (GL (Fin 3) R) _ _) x = _
  split_ifs <;> rfl

/-- Evaluation of `lGroupAction3` when $\omega(w) = 1$. -/
theorem lGroupAction3_of_eq_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    {ω : W →* ℤˣ} {w : W} (hw : ω w = 1) (g : GL (Fin 3) R) :
    lGroupAction3 R ω w g = g := by
  rw [lGroupAction3_apply]
  simp [hw]

/-- Evaluation of `lGroupAction3` when $\omega(w) = -1$. -/
theorem lGroupAction3_of_eq_neg_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    {ω : W →* ℤˣ} {w : W} (hw : ω w = -1) (g : GL (Fin 3) R) :
    lGroupAction3 R ω w g = dualInvolution3 R g := by
  have hne : ω w ≠ 1 := by rw [hw]; decide
  rw [lGroupAction3_apply]
  simp [hne]

/-- Evaluation of `lGroupActionH` when $\omega(w) = 1$. -/
theorem lGroupActionH_of_eq_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    {ω : W →* ℤˣ} {w : W} (hw : ω w = 1) (x : GL (Fin 2) R × Rˣ) :
    lGroupActionH R ω w x = x := by
  rw [lGroupActionH_apply]
  simp [hw]

/-- Evaluation of `lGroupActionH` when $\omega(w) = -1$. -/
theorem lGroupActionH_of_eq_neg_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    {ω : W →* ℤˣ} {w : W} (hw : ω w = -1) (x : GL (Fin 2) R × Rˣ) :
    lGroupActionH R ω w x = dualInvolutionH R x := by
  have hne : ω w ≠ 1 := by rw [hw]; decide
  rw [lGroupActionH_apply]
  simp [hne]

/-- Evaluation of `lGroupActionResGL3` when $\omega(w) = 1$. -/
theorem lGroupActionResGL3_of_eq_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    {ω : W →* ℤˣ} {w : W} (hw : ω w = 1) (x : GL (Fin 3) R × GL (Fin 3) R) :
    lGroupActionResGL3 R ω w x = x := by
  rw [lGroupActionResGL3_apply]
  simp [hw]

/-- Evaluation of `lGroupActionResGL3` when $\omega(w) = -1$. -/
theorem lGroupActionResGL3_of_eq_neg_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    {ω : W →* ℤˣ} {w : W} (hw : ω w = -1) (x : GL (Fin 3) R × GL (Fin 3) R) :
    lGroupActionResGL3 R ω w x = (x.2, x.1) := by
  have hne : ω w ≠ 1 := by rw [hw]; decide
  rw [lGroupActionResGL3_apply]
  simp [hne]

/-- Quadratic Weil-extension $L$-group ${}^L \mathrm{U}(3) = \mathrm{GL}_3(R) \rtimes W$. -/
abbrev LGroupU3 (R : Type*) [CommRing R] {W : Type*} [Group W] (ω : W →* ℤˣ) :=
  SemidirectProduct (GL (Fin 3) R) W (lGroupAction3 R ω)

/-- Quadratic Weil-extension $L$-group ${}^L H = (\mathrm{GL}_2(R) \times R^\times) \rtimes W$. -/
abbrev LGroupU21 (R : Type*) [CommRing R] {W : Type*} [Group W] (ω : W →* ℤˣ) :=
  SemidirectProduct (GL (Fin 2) R × Rˣ) W (lGroupActionH R ω)

/-- Quadratic Weil-extension $L$-group
${}^L \mathrm{Res}\,\mathrm{GL}_3 = (\mathrm{GL}_3(R) \times \mathrm{GL}_3(R)) \rtimes W$. -/
abbrev LGroupResGL3 (R : Type*) [CommRing R] {W : Type*} [Group W] (ω : W →* ℤˣ) :=
  SemidirectProduct (GL (Fin 3) R × GL (Fin 3) R) W (lGroupActionResGL3 R ω)

/-! ### 2. Rogawski's Endoscopic $L$-Embedding (Proposition 4.8.1) and Base Change -/

/-- If $\omega(\sigma) = -1$, then $\sigma^2 \in \ker \omega$. -/
theorem sq_mem_ker_of_eq_neg_one {W : Type*} [Group W]
    {ω : W →* ℤˣ} {σ : W} (hσ : ω σ = -1) : σ ^ 2 ∈ ω.ker := by
  rw [MonoidHom.mem_ker, map_pow, hσ]
  decide

/-- Conjugation by $\sigma \in W$ preserves $\ker \omega$. -/
theorem conj_mem_ker {W : Type*} [Group W]
    {ω : W →* ℤˣ} (σ : W) (e : ω.ker) : σ * (e : W) * σ⁻¹ ∈ ω.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, e.2, mul_one, mul_inv_cancel]

/-- If $\omega(\sigma) = -1$ and $\omega(w) = -1$, then $w \sigma^{-1} \in \ker \omega$. -/
theorem mul_inv_mem_ker_of_eq_neg_one {W : Type*} [Group W]
    {ω : W →* ℤˣ} {σ w : W} (hσ : ω σ = -1) (hw : ω w = -1) : w * σ⁻¹ ∈ ω.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, hw, hσ]
  decide

/-- Splitting-character condition for Rogawski's endoscopic $L$-embedding:
$\mu(\sigma^2) = -1$ and $\mu(\sigma e \sigma^{-1}) = \mu(e)^{-1}$ for all $e \in \ker \omega$. -/
def IsSplittingCharacter {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ) : Prop :=
  μ ⟨σ ^ 2, sq_mem_ker_of_eq_neg_one hσ⟩ = -1 ∧
    ∀ e : ω.ker, μ ⟨σ * (e : W) * σ⁻¹, conj_mem_ker σ e⟩ = (μ e)⁻¹

/-- Equivalence characterization of `IsSplittingCharacter`. -/
theorem isSplittingCharacter_iff {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ) :
    IsSplittingCharacter ω σ hσ μ ↔
      μ ⟨σ ^ 2, sq_mem_ker_of_eq_neg_one hσ⟩ = -1 ∧
        ∀ e : ω.ker, μ ⟨σ * (e : W) * σ⁻¹, conj_mem_ker σ e⟩ = (μ e)⁻¹ := by
  rfl

/-- Raw map underlying Rogawski's endoscopic $L$-embedding ${}^L H \to {}^L \mathrm{U}(3)$. -/
def endoscopicLMap {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ) :
    LGroupU21 R ω → LGroupU3 R ω := fun x =>
  if hw : ω x.right = 1 then
    ⟨endoscopicEmbedHat R (scalarGL2 (μ ⟨x.right, hw⟩) * x.left.1, x.left.2), x.right⟩
  else
    have hwneg : ω x.right = -1 :=
      (Int.units_eq_one_or (ω x.right)).resolve_left hw
    ⟨endoscopicEmbedHat R
        (scalarGL2 (μ ⟨x.right * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hwneg⟩) * x.left.1,
          x.left.2) * endoscopicTwistMat R,
      x.right⟩

/-- Evaluation of `endoscopicLMap` in terms of `ω x.right`. -/
theorem endoscopicLMap_apply {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ) (x : LGroupU21 R ω) :
    endoscopicLMap ω σ hσ μ x =
      if hw : ω x.right = 1 then
        ⟨endoscopicEmbedHat R (scalarGL2 (μ ⟨x.right, hw⟩) * x.left.1, x.left.2), x.right⟩
      else
        ⟨endoscopicEmbedHat R
            (scalarGL2 (μ ⟨x.right * σ⁻¹,
                mul_inv_mem_ker_of_eq_neg_one hσ
                  ((Int.units_eq_one_or (ω x.right)).resolve_left hw)⟩) * x.left.1,
              x.left.2) * endoscopicTwistMat R,
          x.right⟩ := by
  rfl

/-- Evaluation of `endoscopicLMap` on $\ker \omega$. -/
theorem endoscopicLMap_of_eq_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (h : GL (Fin 2) R) (z : Rˣ) {w : W} (hw : ω w = 1) :
    endoscopicLMap ω σ hσ μ ⟨(h, z), w⟩ =
      ⟨endoscopicEmbedHat R (scalarGL2 (μ ⟨w, hw⟩) * h, z), w⟩ := by
  change (if hw' : ω w = 1 then _ else _) = _
  simp [hw]

/-- Evaluation of `endoscopicLMap` on the $\sigma$-coset ($\omega(w) = -1$). -/
theorem endoscopicLMap_of_eq_neg_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (h : GL (Fin 2) R) (z : Rˣ) {w : W} (hw : ω w = -1) :
    endoscopicLMap ω σ hσ μ ⟨(h, z), w⟩ =
      ⟨endoscopicEmbedHat R
          (scalarGL2 (μ ⟨w * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw⟩) * h, z) *
        endoscopicTwistMat R, w⟩ := by
  have hne : ω w ≠ 1 := by rw [hw]; decide
  change (if hw' : ω w = 1 then _ else _) = _
  simp [hne]

/-- `endoscopicLMap` preserves the identity element for any character $\mu$. -/
theorem endoscopicLMap_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ) :
    endoscopicLMap ω σ hσ μ 1 = 1 := by
  have h1 : (1 : LGroupU21 R ω) = ⟨(1, 1), 1⟩ := rfl
  rw [h1, endoscopicLMap_of_eq_one ω σ hσ μ 1 1 (map_one ω)]
  have hm : μ ⟨1, map_one ω⟩ = 1 := map_one μ
  rw [hm, map_one, one_mul]
  change (⟨endoscopicEmbedHat R 1, 1⟩ : LGroupU3 R ω) = 1
  rw [map_one]
  rfl

private theorem scalarGL2_mul_four_comm {R : Type*} [CommRing R] (u v : Rˣ)
    (h₁ h₂ : GL (Fin 2) R) :
    scalarGL2 (u * v) * (h₁ * h₂) = (scalarGL2 u * h₁) * (scalarGL2 v * h₂) := by
  rw [map_mul]
  calc
    scalarGL2 u * scalarGL2 v * (h₁ * h₂)
        = scalarGL2 u * (scalarGL2 v * h₁) * h₂ := by simp only [mul_assoc]
    _ = scalarGL2 u * (h₁ * scalarGL2 v) * h₂ := by rw [scalarGL2_mul_comm (u := v)]
    _ = (scalarGL2 u * h₁) * (scalarGL2 v * h₂) := by simp only [mul_assoc]

private theorem endoscopicLMap_conj_step {R : Type*} [CommRing R] (u : Rˣ)
    (h : GL (Fin 2) R) (z : Rˣ) :
    endoscopicTwistMat R *
        dualInvolution3 R (endoscopicEmbedHat R (scalarGL2 u * h, z)) =
      endoscopicEmbedHat R (scalarGL2 u⁻¹ * dualInvolution2 R h, z⁻¹) *
        endoscopicTwistMat R := by
  have hc := endoscopicTwistMat_conj_dualInvolution3 R (scalarGL2 u * h, z)
  rw [dualInvolutionH_apply, map_mul, dualInvolution2_scalarGL2] at hc
  calc
    endoscopicTwistMat R *
        dualInvolution3 R (endoscopicEmbedHat R (scalarGL2 u * h, z))
        = endoscopicTwistMat R *
            dualInvolution3 R (endoscopicEmbedHat R (scalarGL2 u * h, z)) *
            (endoscopicTwistMat R)⁻¹ * endoscopicTwistMat R := by
          simp only [endoscopicTwistMat_inv, mul_assoc, endoscopicTwistMat_sq, mul_one]
    _ = endoscopicEmbedHat R (scalarGL2 u⁻¹ * dualInvolution2 R h, z⁻¹) *
          endoscopicTwistMat R := by rw [hc]

private theorem endoscopicLMap_mul_one_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (h₁ h₂ : GL (Fin 2) R) (z₁ z₂ : Rˣ) {w₁ w₂ : W}
    (hw₁ : ω w₁ = 1) (hw₂ : ω w₂ = 1) :
    endoscopicLMap ω σ hσ μ (⟨(h₁, z₁), w₁⟩ * ⟨(h₂, z₂), w₂⟩) =
      endoscopicLMap ω σ hσ μ ⟨(h₁, z₁), w₁⟩ * endoscopicLMap ω σ hσ μ ⟨(h₂, z₂), w₂⟩ := by
  have hw12 : ω (w₁ * w₂) = 1 := by rw [map_mul, hw₁, hw₂, one_mul]
  have hprod : (⟨(h₁, z₁), w₁⟩ : LGroupU21 R ω) * ⟨(h₂, z₂), w₂⟩ =
      ⟨(h₁ * h₂, z₁ * z₂), w₁ * w₂⟩ := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, lGroupActionH_of_eq_one hw₁]
      rfl
    · rfl
  rw [hprod, endoscopicLMap_of_eq_one ω σ hσ μ (h₁ * h₂) (z₁ * z₂) hw12,
    endoscopicLMap_of_eq_one ω σ hσ μ h₁ z₁ hw₁,
    endoscopicLMap_of_eq_one ω σ hσ μ h₂ z₂ hw₂]
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, lGroupAction3_of_eq_one hw₁, ← map_mul]
    congr 1
    simp only [Prod.mk_mul_mk]
    have hker : (⟨w₁ * w₂, hw12⟩ : ω.ker) = ⟨w₁, hw₁⟩ * ⟨w₂, hw₂⟩ := rfl
    rw [hker, map_mul]
    exact Prod.ext (scalarGL2_mul_four_comm _ _ h₁ h₂) rfl
  · rfl

private theorem endoscopicLMap_mul_one_neg {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (h₁ h₂ : GL (Fin 2) R) (z₁ z₂ : Rˣ) {w₁ w₂ : W}
    (hw₁ : ω w₁ = 1) (hw₂ : ω w₂ = -1) :
    endoscopicLMap ω σ hσ μ (⟨(h₁, z₁), w₁⟩ * ⟨(h₂, z₂), w₂⟩) =
      endoscopicLMap ω σ hσ μ ⟨(h₁, z₁), w₁⟩ * endoscopicLMap ω σ hσ μ ⟨(h₂, z₂), w₂⟩ := by
  have hw12 : ω (w₁ * w₂) = -1 := by rw [map_mul, hw₁, hw₂, one_mul]
  have hprod : (⟨(h₁, z₁), w₁⟩ : LGroupU21 R ω) * ⟨(h₂, z₂), w₂⟩ =
      ⟨(h₁ * h₂, z₁ * z₂), w₁ * w₂⟩ := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, lGroupActionH_of_eq_one hw₁]
      rfl
    · rfl
  rw [hprod, endoscopicLMap_of_eq_neg_one ω σ hσ μ (h₁ * h₂) (z₁ * z₂) hw12,
    endoscopicLMap_of_eq_one ω σ hσ μ h₁ z₁ hw₁,
    endoscopicLMap_of_eq_neg_one ω σ hσ μ h₂ z₂ hw₂]
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, lGroupAction3_of_eq_one hw₁, ← mul_assoc, ← map_mul]
    congr 2
    simp only [Prod.mk_mul_mk]
    have hker : (⟨w₁ * w₂ * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw12⟩ : ω.ker) =
        ⟨w₁, hw₁⟩ * ⟨w₂ * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw₂⟩ := by
      ext; simp [mul_assoc]
    rw [hker, map_mul, mul_assoc (scalarGL2 _)]
    exact Prod.ext (scalarGL2_mul_four_comm _ _ h₁ h₂) rfl
  · rfl

private theorem endoscopicLMap_mul_neg_one {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hconj : ∀ e : ω.ker, μ ⟨σ * (e : W) * σ⁻¹, conj_mem_ker σ e⟩ = (μ e)⁻¹)
    (h₁ h₂ : GL (Fin 2) R) (z₁ z₂ : Rˣ) {w₁ w₂ : W}
    (hw₁ : ω w₁ = -1) (hw₂ : ω w₂ = 1) :
    endoscopicLMap ω σ hσ μ (⟨(h₁, z₁), w₁⟩ * ⟨(h₂, z₂), w₂⟩) =
      endoscopicLMap ω σ hσ μ ⟨(h₁, z₁), w₁⟩ * endoscopicLMap ω σ hσ μ ⟨(h₂, z₂), w₂⟩ := by
  have hw12 : ω (w₁ * w₂) = -1 := by rw [map_mul, hw₁, hw₂, mul_one]
  have hprod : (⟨(h₁, z₁), w₁⟩ : LGroupU21 R ω) * ⟨(h₂, z₂), w₂⟩ =
      ⟨(h₁ * dualInvolution2 R h₂, z₁ * z₂⁻¹), w₁ * w₂⟩ := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, lGroupActionH_of_eq_neg_one hw₁, dualInvolutionH_apply]
      rfl
    · rfl
  rw [hprod, endoscopicLMap_of_eq_neg_one ω σ hσ μ (h₁ * dualInvolution2 R h₂) (z₁ * z₂⁻¹) hw12,
    endoscopicLMap_of_eq_neg_one ω σ hσ μ h₁ z₁ hw₁,
    endoscopicLMap_of_eq_one ω σ hσ μ h₂ z₂ hw₂]
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, lGroupAction3_of_eq_neg_one hw₁]
    rw [mul_assoc (endoscopicEmbedHat R _), endoscopicLMap_conj_step,
      ← mul_assoc _ _ (endoscopicTwistMat R), ← map_mul]
    congr 2
    simp only [Prod.mk_mul_mk]
    have hker : (⟨w₁ * w₂ * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw12⟩ : ω.ker) =
        ⟨w₁ * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw₁⟩ *
          ⟨σ * w₂ * σ⁻¹, conj_mem_ker σ ⟨w₂, hw₂⟩⟩ := by
      ext; simp [mul_assoc]
    rw [hker, map_mul, hconj ⟨w₂, hw₂⟩]
    exact Prod.ext (scalarGL2_mul_four_comm _ _ h₁ (dualInvolution2 R h₂)) rfl
  · rfl

private theorem endoscopicLMap_mul_neg_neg {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hsq : μ ⟨σ ^ 2, sq_mem_ker_of_eq_neg_one hσ⟩ = -1)
    (hconj : ∀ e : ω.ker, μ ⟨σ * (e : W) * σ⁻¹, conj_mem_ker σ e⟩ = (μ e)⁻¹)
    (h₁ h₂ : GL (Fin 2) R) (z₁ z₂ : Rˣ) {w₁ w₂ : W}
    (hw₁ : ω w₁ = -1) (hw₂ : ω w₂ = -1) :
    endoscopicLMap ω σ hσ μ (⟨(h₁, z₁), w₁⟩ * ⟨(h₂, z₂), w₂⟩) =
      endoscopicLMap ω σ hσ μ ⟨(h₁, z₁), w₁⟩ * endoscopicLMap ω σ hσ μ ⟨(h₂, z₂), w₂⟩ := by
  have hw12 : ω (w₁ * w₂) = 1 := by rw [map_mul, hw₁, hw₂]; decide
  have hprod : (⟨(h₁, z₁), w₁⟩ : LGroupU21 R ω) * ⟨(h₂, z₂), w₂⟩ =
      ⟨(h₁ * dualInvolution2 R h₂, z₁ * z₂⁻¹), w₁ * w₂⟩ := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, lGroupActionH_of_eq_neg_one hw₁, dualInvolutionH_apply]
      rfl
    · rfl
  rw [hprod, endoscopicLMap_of_eq_one ω σ hσ μ (h₁ * dualInvolution2 R h₂) (z₁ * z₂⁻¹) hw12,
    endoscopicLMap_of_eq_neg_one ω σ hσ μ h₁ z₁ hw₁,
    endoscopicLMap_of_eq_neg_one ω σ hσ μ h₂ z₂ hw₂]
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, lGroupAction3_of_eq_neg_one hw₁, map_mul]
    set e₁ : ω.ker := ⟨w₁ * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw₁⟩
    set e₂ : ω.ker := ⟨w₂ * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw₂⟩
    have hstep : endoscopicTwistMat R *
        (dualInvolution3 R (endoscopicEmbedHat R (scalarGL2 (μ e₂) * h₂, z₂)) *
          dualInvolution3 R (endoscopicTwistMat R)) =
        endoscopicEmbedHat R (scalarGL2 (μ e₂)⁻¹ * dualInvolution2 R h₂, z₂⁻¹) *
          endoscopicEmbedHat R (scalarGL2 (-1), 1) := by
      rw [← mul_assoc, endoscopicLMap_conj_step, mul_assoc,
        endoscopicTwistMat_mul_dualInvolution3_self]
    rw [mul_assoc (endoscopicEmbedHat R _), hstep, ← map_mul, ← map_mul]
    congr 1
    simp only [Prod.mk_mul_mk]
    have hker : (⟨w₁ * w₂, hw12⟩ : ω.ker) =
        e₁ * ⟨σ * e₂.1 * σ⁻¹, conj_mem_ker σ e₂⟩ * ⟨σ ^ 2, sq_mem_ker_of_eq_neg_one hσ⟩ := by
      ext
      change w₁ * w₂ = w₁ * σ⁻¹ * (σ * (w₂ * σ⁻¹) * σ⁻¹) * σ ^ 2
      rw [sq]
      group
    rw [hker, μ.map_mul, μ.map_mul, hconj e₂, hsq]
    apply Prod.ext
    · calc
        scalarGL2 (μ e₁ * (μ e₂)⁻¹ * -1) * (h₁ * dualInvolution2 R h₂)
            = scalarGL2 (μ e₁ * (μ e₂)⁻¹) * (scalarGL2 (-1) * (h₁ * dualInvolution2 R h₂)) := by
              rw [map_mul, mul_assoc]
        _ = scalarGL2 (μ e₁ * (μ e₂)⁻¹) * (h₁ * dualInvolution2 R h₂ * scalarGL2 (-1)) := by
              rw [scalarGL2_mul_comm (u := (-1 : Rˣ))]
        _ = (scalarGL2 (μ e₁) * h₁) * ((scalarGL2 (μ e₂)⁻¹ * dualInvolution2 R h₂) *
              scalarGL2 (-1)) := by
              rw [← mul_assoc, scalarGL2_mul_four_comm, mul_assoc]
    · simp
  · rfl

/-- Exact characterization of multiplicativity for `endoscopicLMap`:
it is multiplicative if and only if $\mu$ is a splitting character. -/
theorem endoscopicLMap_multiplicative_iff {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ) :
    (∀ x y : LGroupU21 R ω,
      endoscopicLMap ω σ hσ μ (x * y) =
        endoscopicLMap ω σ hσ μ x * endoscopicLMap ω σ hσ μ y) ↔
      IsSplittingCharacter ω σ hσ μ := by
  constructor
  · intro hmul
    constructor
    · have hsq := hmul ⟨(1, 1), σ⟩ ⟨(1, 1), σ⟩
      have hss : ω (σ * σ) = 1 := by rw [map_mul, hσ]; decide
      have hprod : (⟨(1, 1), σ⟩ : LGroupU21 R ω) * ⟨(1, 1), σ⟩ = ⟨(1, 1), σ * σ⟩ := by
        apply SemidirectProduct.ext
        · simp [lGroupActionH_of_eq_neg_one hσ]
        · rfl
      rw [hprod, endoscopicLMap_of_eq_one ω σ hσ μ 1 1 hss,
        endoscopicLMap_of_eq_neg_one ω σ hσ μ 1 1 hσ] at hsq
      have hleft := congr_arg SemidirectProduct.left hsq
      simp only [SemidirectProduct.mul_left, lGroupAction3_of_eq_neg_one hσ] at hleft
      have h1 : (⟨σ * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hσ⟩ : ω.ker) = 1 := by
        ext; simp
      have he1 : endoscopicEmbedHat R (1, 1) = 1 := map_one (endoscopicEmbedHat R)
      have hm1 : (1 : GL (Fin 2) R) * 1 = 1 := mul_one 1
      rw [h1, map_one, map_one, hm1, he1, one_mul,
        endoscopicTwistMat_mul_dualInvolution3_self] at hleft
      simp only [mul_one] at hleft
      have hp : (scalarGL2 (μ ⟨σ * σ, hss⟩), (1 : Rˣ)) = (scalarGL2 (-1 : Rˣ), 1) :=
        endoscopicEmbedHat_injective R hleft
      have hs : μ ⟨σ * σ, hss⟩ = -1 := scalarGL2_injective (congr_arg Prod.fst hp)
      have heq_sq : (⟨σ ^ 2, sq_mem_ker_of_eq_neg_one hσ⟩ : ω.ker) = ⟨σ * σ, hss⟩ := by
        ext; exact sq σ
      rw [heq_sq]
      exact hs
    · intro e
      have hce := hmul ⟨(1, 1), σ⟩ ⟨(1, 1), e.1⟩
      have hse : ω (σ * e.1) = -1 := by rw [map_mul, hσ, e.2, mul_one]
      have hprod : (⟨(1, 1), σ⟩ : LGroupU21 R ω) * ⟨(1, 1), e.1⟩ = ⟨(1, 1), σ * e.1⟩ := by
        apply SemidirectProduct.ext
        · simp [lGroupActionH_of_eq_neg_one hσ]
        · rfl
      rw [hprod, endoscopicLMap_of_eq_neg_one ω σ hσ μ 1 1 hse,
        endoscopicLMap_of_eq_neg_one ω σ hσ μ 1 1 hσ,
        endoscopicLMap_of_eq_one ω σ hσ μ 1 1 e.2] at hce
      have hleft := congr_arg SemidirectProduct.left hce
      simp only [SemidirectProduct.mul_left, lGroupAction3_of_eq_neg_one hσ] at hleft
      have h1 : (⟨σ * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hσ⟩ : ω.ker) = 1 := by
        ext; simp
      have he1 : endoscopicEmbedHat R (1, 1) = 1 := map_one (endoscopicEmbedHat R)
      have hm1 : (1 : GL (Fin 2) R) * 1 = 1 := mul_one 1
      rw [h1, map_one, map_one, hm1, he1, one_mul,
        endoscopicLMap_conj_step (μ e) 1 1] at hleft
      simp only [map_one, mul_one, inv_one] at hleft
      have hcancel := mul_right_cancel hleft
      have hp := endoscopicEmbedHat_injective R hcancel
      have hs : μ ⟨σ * e.1 * σ⁻¹, conj_mem_ker σ e⟩ = (μ e)⁻¹ := by
        have h' : μ ⟨σ * e.1 * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hse⟩ = (μ e)⁻¹ :=
          scalarGL2_injective (congr_arg Prod.fst hp)
        exact h'
      exact hs
  · rintro ⟨hsq, hconj⟩ ⟨⟨h₁, z₁⟩, w₁⟩ ⟨⟨h₂, z₂⟩, w₂⟩
    rcases Int.units_eq_one_or (ω w₁) with hw₁ | hw₁ <;>
      rcases Int.units_eq_one_or (ω w₂) with hw₂ | hw₂
    · exact endoscopicLMap_mul_one_one ω σ hσ μ h₁ h₂ z₁ z₂ hw₁ hw₂
    · exact endoscopicLMap_mul_one_neg ω σ hσ μ h₁ h₂ z₁ z₂ hw₁ hw₂
    · exact endoscopicLMap_mul_neg_one ω σ hσ μ hconj h₁ h₂ z₁ z₂ hw₁ hw₂
    · exact endoscopicLMap_mul_neg_neg ω σ hσ μ hsq hconj h₁ h₂ z₁ z₂ hw₁ hw₂

/-- Rogawski's endoscopic $L$-embedding ${}^L H \hookrightarrow {}^L \mathrm{U}(3)$
(Proposition 4.8.1). -/
def rogawskiEndoscopicLEmbed {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ) :
    LGroupU21 R ω →* LGroupU3 R ω where
  toFun := endoscopicLMap ω σ hσ μ
  map_one' := endoscopicLMap_one ω σ hσ μ
  map_mul' := (endoscopicLMap_multiplicative_iff ω σ hσ μ).mpr hμ

/-- Underlying function of `rogawskiEndoscopicLEmbed`. -/
theorem rogawskiEndoscopicLEmbed_apply {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ) (x : LGroupU21 R ω) :
    rogawskiEndoscopicLEmbed ω σ hσ μ hμ x = endoscopicLMap ω σ hσ μ x := by
  rfl

/-- `rogawskiEndoscopicLEmbed` preserves projection to $W$. -/
@[simp]
theorem rogawskiEndoscopicLEmbed_right {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ) (x : LGroupU21 R ω) :
    (rogawskiEndoscopicLEmbed ω σ hσ μ hμ x).right = x.right := by
  change (endoscopicLMap ω σ hσ μ x).right = x.right
  dsimp [endoscopicLMap]
  split_ifs <;> rfl

/-- `rogawskiEndoscopicLEmbed` commutes with `SemidirectProduct.rightHom`. -/
theorem rightHom_comp_rogawskiEndoscopicLEmbed {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ) :
    SemidirectProduct.rightHom.comp (rogawskiEndoscopicLEmbed ω σ hσ μ hμ) =
      SemidirectProduct.rightHom := by
  ext x
  exact rogawskiEndoscopicLEmbed_right ω σ hσ μ hμ x

/-- On the connected dual group $\widehat{H}$, `rogawskiEndoscopicLEmbed` restricts to
`endoscopicEmbedHat`. -/
theorem rogawskiEndoscopicLEmbed_inl {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ) (x : GL (Fin 2) R × Rˣ) :
    rogawskiEndoscopicLEmbed ω σ hσ μ hμ (SemidirectProduct.inl x) =
      SemidirectProduct.inl (endoscopicEmbedHat R x) := by
  rcases x with ⟨h, z⟩
  change endoscopicLMap ω σ hσ μ ⟨(h, z), 1⟩ = ⟨endoscopicEmbedHat R (h, z), 1⟩
  rw [endoscopicLMap_of_eq_one ω σ hσ μ h z (map_one ω)]
  have hm : μ ⟨1, map_one ω⟩ = 1 := map_one μ
  rw [hm, map_one, one_mul]

/-- `rogawskiEndoscopicLEmbed` is injective. -/
theorem rogawskiEndoscopicLEmbed_injective {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ) :
    Function.Injective (rogawskiEndoscopicLEmbed ω σ hσ μ hμ) := by
  rintro ⟨⟨h₁, z₁⟩, w₁⟩ ⟨⟨h₂, z₂⟩, w₂⟩ heq
  have hw : w₁ = w₂ := by
    simpa only [rogawskiEndoscopicLEmbed_right] using congr_arg SemidirectProduct.right heq
  subst hw
  rcases Int.units_eq_one_or (ω w₁) with hw1 | hw1
  · simp only [rogawskiEndoscopicLEmbed_apply,
      endoscopicLMap_of_eq_one ω σ hσ μ _ _ hw1] at heq
    have hleft := congr_arg SemidirectProduct.left heq
    have hp := endoscopicEmbedHat_injective R hleft
    rcases Prod.mk.inj hp with ⟨hh, hz⟩
    exact SemidirectProduct.ext (Prod.ext (mul_left_cancel hh) hz) rfl
  · simp only [rogawskiEndoscopicLEmbed_apply,
      endoscopicLMap_of_eq_neg_one ω σ hσ μ _ _ hw1] at heq
    have hleft := mul_right_cancel (congr_arg SemidirectProduct.left heq)
    have hp := endoscopicEmbedHat_injective R hleft
    rcases Prod.mk.inj hp with ⟨hh, hz⟩
    exact SemidirectProduct.ext (Prod.ext (mul_left_cancel hh) hz) rfl

/-- Obstruction theorem: whenever $-1 \neq 1$ in $R^\times$, the trivial character $\mu = 1$
never yields an $L$-homomorphism ${}^L H \to {}^L \mathrm{U}(3)$. -/
theorem endoscopicLMap_one_not_multiplicative {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (hneg : (-1 : Rˣ) ≠ 1) :
    ¬ ∀ x y : LGroupU21 R ω,
        endoscopicLMap ω σ hσ (1 : ω.ker →* Rˣ) (x * y) =
          endoscopicLMap ω σ hσ (1 : ω.ker →* Rˣ) x *
            endoscopicLMap ω σ hσ (1 : ω.ker →* Rˣ) y := by
  rw [endoscopicLMap_multiplicative_iff]
  rintro ⟨hsq, -⟩
  exact hneg hsq.symm

/-- Standard base change $L$-homomorphism
${}^L \mathrm{U}(3) \hookrightarrow {}^L \mathrm{Res}\,\mathrm{GL}_3$,
sending $\langle g, w \rangle \mapsto \langle (g, \theta_3(g)), w \rangle$. -/
def standardBaseChangeLHom (R : Type*) [CommRing R] {W : Type*} [Group W] (ω : W →* ℤˣ) :
    LGroupU3 R ω →* LGroupResGL3 R ω where
  toFun x := ⟨(x.left, dualInvolution3 R x.left), x.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change ((1 : GL (Fin 3) R), dualInvolution3 R 1) = (1, 1)
      simp
    · rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · rcases Int.units_eq_one_or (ω x.right) with hw | hw
      · simp [lGroupAction3_of_eq_one hw, lGroupActionResGL3_of_eq_one hw]
      · simp [lGroupAction3_of_eq_neg_one hw, lGroupActionResGL3_of_eq_neg_one hw]
    · rfl

/-- Evaluation of `standardBaseChangeLHom`. -/
theorem standardBaseChangeLHom_apply (R : Type*) [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (g : GL (Fin 3) R) (w : W) :
    standardBaseChangeLHom R ω ⟨g, w⟩ = ⟨(g, dualInvolution3 R g), w⟩ := by
  rfl

/-- `standardBaseChangeLHom` preserves projection to $W$. -/
@[simp]
theorem standardBaseChangeLHom_right (R : Type*) [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (x : LGroupU3 R ω) :
    (standardBaseChangeLHom R ω x).right = x.right := by
  rfl

/-- `standardBaseChangeLHom` commutes with `SemidirectProduct.rightHom`. -/
theorem rightHom_comp_standardBaseChangeLHom (R : Type*) [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) :
    SemidirectProduct.rightHom.comp (standardBaseChangeLHom R ω) =
      SemidirectProduct.rightHom := by
  ext x
  exact standardBaseChangeLHom_right R ω x

/-- `standardBaseChangeLHom` is injective. -/
theorem standardBaseChangeLHom_injective (R : Type*) [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) : Function.Injective (standardBaseChangeLHom R ω) := by
  rintro ⟨g₁, w₁⟩ ⟨g₂, w₂⟩ heq
  have hl := congr_arg SemidirectProduct.left heq
  have hr := congr_arg SemidirectProduct.right heq
  exact SemidirectProduct.ext (congr_arg Prod.fst hl) hr

/-- Endoscopic--base-change compatibility on $\ker \omega$: explicit evaluation of
$\mathrm{BC} \circ \xi_\mu$ on $\langle (h, z), w \rangle$ with $\omega(w) = 1$. -/
theorem standardBaseChangeLHom_rogawskiEndoscopicLEmbed_of_mem_ker
    {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ)
    (h : GL (Fin 2) R) (z : Rˣ) {w : W} (hw : ω w = 1) :
    standardBaseChangeLHom R ω (rogawskiEndoscopicLEmbed ω σ hσ μ hμ ⟨(h, z), w⟩) =
      ⟨(endoscopicEmbedHat R (scalarGL2 (μ ⟨w, hw⟩) * h, z),
        endoscopicTwistMat R *
          endoscopicEmbedHat R (scalarGL2 (μ ⟨w, hw⟩)⁻¹ * dualInvolution2 R h, z⁻¹) *
          (endoscopicTwistMat R)⁻¹), w⟩ := by
  rw [rogawskiEndoscopicLEmbed_apply, endoscopicLMap_of_eq_one ω σ hσ μ h z hw,
    standardBaseChangeLHom_apply]
  apply SemidirectProduct.ext
  · apply Prod.ext
    · rfl
    · have hc := endoscopicTwistMat_conj_dualInvolution3 R
        (scalarGL2 (μ ⟨w, hw⟩) * h, z)
      rw [dualInvolutionH_apply, map_mul, dualInvolution2_scalarGL2] at hc
      calc
        dualInvolution3 R (endoscopicEmbedHat R (scalarGL2 (μ ⟨w, hw⟩) * h, z))
            = endoscopicTwistMat R *
                (endoscopicTwistMat R *
                  dualInvolution3 R (endoscopicEmbedHat R (scalarGL2 (μ ⟨w, hw⟩) * h, z)) *
                  (endoscopicTwistMat R)⁻¹) * (endoscopicTwistMat R)⁻¹ := by
              simp only [endoscopicTwistMat_inv, mul_assoc]
              rw [← mul_assoc (endoscopicTwistMat R), endoscopicTwistMat_sq, one_mul, mul_one]
        _ = endoscopicTwistMat R *
              endoscopicEmbedHat R (scalarGL2 (μ ⟨w, hw⟩)⁻¹ * dualInvolution2 R h, z⁻¹) *
              (endoscopicTwistMat R)⁻¹ := by rw [hc]
  · rfl

/-- Endoscopic--base-change compatibility on the $\sigma$-coset: explicit evaluation of
$\mathrm{BC} \circ \xi_\mu$ on $\langle (h, z), w \rangle$ with $\omega(w) = -1$. -/
theorem standardBaseChangeLHom_rogawskiEndoscopicLEmbed_of_eq_neg_one
    {R : Type*} [CommRing R] {W : Type*} [Group W]
    (ω : W →* ℤˣ) (σ : W) (hσ : ω σ = -1) (μ : ω.ker →* Rˣ)
    (hμ : IsSplittingCharacter ω σ hσ μ)
    (h : GL (Fin 2) R) (z : Rˣ) {w : W} (hw : ω w = -1) :
    standardBaseChangeLHom R ω (rogawskiEndoscopicLEmbed ω σ hσ μ hμ ⟨(h, z), w⟩) =
      ⟨(endoscopicEmbedHat R
          (scalarGL2 (μ ⟨w * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw⟩) * h, z) *
          endoscopicTwistMat R,
        endoscopicTwistMat R *
          endoscopicEmbedHat R
            (scalarGL2 (-(μ ⟨w * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw⟩)⁻¹) *
              dualInvolution2 R h, z⁻¹)), w⟩ := by
  rw [rogawskiEndoscopicLEmbed_apply, endoscopicLMap_of_eq_neg_one ω σ hσ μ h z hw,
    standardBaseChangeLHom_apply]
  set e : ω.ker := ⟨w * σ⁻¹, mul_inv_mem_ker_of_eq_neg_one hσ hw⟩
  apply SemidirectProduct.ext
  · apply Prod.ext
    · rfl
    · have hneg_s : scalarGL2 (-(μ e)⁻¹) * dualInvolution2 R h =
          scalarGL2 (μ e)⁻¹ * dualInvolution2 R h * scalarGL2 (-1) := by
        have h1 : -(μ e)⁻¹ = (μ e)⁻¹ * (-1 : Rˣ) := by simp
        rw [h1, map_mul, mul_assoc, scalarGL2_mul_comm (u := (-1 : Rˣ)), ← mul_assoc]
      calc
        dualInvolution3 R (endoscopicEmbedHat R (scalarGL2 (μ e) * h, z) * endoscopicTwistMat R)
            = endoscopicTwistMat R *
                (endoscopicTwistMat R *
                  dualInvolution3 R (endoscopicEmbedHat R (scalarGL2 (μ e) * h, z))) *
                dualInvolution3 R (endoscopicTwistMat R) := by
              rw [map_mul, ← mul_assoc (endoscopicTwistMat R), endoscopicTwistMat_sq, one_mul]
        _ = endoscopicTwistMat R *
              (endoscopicEmbedHat R (scalarGL2 (μ e)⁻¹ * dualInvolution2 R h, z⁻¹) *
                endoscopicTwistMat R) *
              dualInvolution3 R (endoscopicTwistMat R) := by
              rw [endoscopicLMap_conj_step]
        _ = endoscopicTwistMat R *
              endoscopicEmbedHat R (scalarGL2 (μ e)⁻¹ * dualInvolution2 R h, z⁻¹) *
              (endoscopicTwistMat R * dualInvolution3 R (endoscopicTwistMat R)) := by
              simp only [mul_assoc]
        _ = endoscopicTwistMat R *
              endoscopicEmbedHat R (scalarGL2 (μ e)⁻¹ * dualInvolution2 R h, z⁻¹) *
              endoscopicEmbedHat R (scalarGL2 (-1), 1) := by
              rw [endoscopicTwistMat_mul_dualInvolution3_self]
        _ = endoscopicTwistMat R *
              endoscopicEmbedHat R (scalarGL2 (-(μ e)⁻¹) * dualInvolution2 R h, z⁻¹) := by
              rw [mul_assoc, ← map_mul]
              congr 2
              exact Prod.ext hneg_s.symm (by simp)
  · rfl

/-! ### 3. Archimedean ($W_{\mathbb{R}}$) and Cyclic ($\mathbb{Z}/4\mathbb{Z}$) Realizations -/

/-- Complex conjugation as a group automorphism of $\mathbb{C}^\times$. -/
def complexConjUnit : ℂˣ →* ℂˣ :=
  Units.map (starRingEnd ℂ).toMonoidHom

/-- Coercion of `complexConjUnit`. -/
theorem complexConjUnit_val (z : ℂˣ) : (complexConjUnit z : ℂ) = starRingEnd ℂ (z : ℂ) := by
  rfl

/-- `complexConjUnit` is involutive. -/
@[simp]
theorem complexConjUnit_involutive (z : ℂˣ) : complexConjUnit (complexConjUnit z) = z := by
  apply Units.ext
  change starRingEnd ℂ (starRingEnd ℂ (z : ℂ)) = (z : ℂ)
  exact Complex.conj_conj (z : ℂ)

/-- `complexConjUnit (-1) = -1`. -/
theorem complexConjUnit_neg_one : complexConjUnit (-1) = -1 := by
  apply Units.ext
  change starRingEnd ℂ (-1 : ℂ) = (-1 : ℂ)
  simp

/-- `complexConjUnit (-z) = -complexConjUnit z`. -/
@[simp]
theorem complexConjUnit_neg (z : ℂˣ) : complexConjUnit (-z) = -complexConjUnit z := by
  apply Units.ext
  change starRingEnd ℂ (-(z : ℂ)) = -(starRingEnd ℂ (z : ℂ))
  exact map_neg (starRingEnd ℂ) (z : ℂ)

/-- The archimedean Weil group $W_{\mathbb{R}} = \mathbb{C}^\times \sqcup \mathbb{C}^\times j$
with relations $j^2 = -1$ and $j z j^{-1} = \bar{z}$. -/
@[ext]
structure ArchWeilGroup where
  /-- Component in $\mathbb{C}^\times$. -/
  val : ℂˣ
  /-- Coset indicator (`false` for $\mathbb{C}^\times$, `true` for $\mathbb{C}^\times j$). -/
  isJ : Bool

/-- Multiplication on `ArchWeilGroup`. -/
@[expose]
def ArchWeilGroup.mul (x y : ArchWeilGroup) : ArchWeilGroup :=
  match x.isJ, y.isJ with
  | false, false => ⟨x.val * y.val, false⟩
  | false, true => ⟨x.val * y.val, true⟩
  | true, false => ⟨x.val * complexConjUnit y.val, true⟩
  | true, true => ⟨-(x.val * complexConjUnit y.val), false⟩

/-- Inversion on `ArchWeilGroup`. -/
@[expose]
def ArchWeilGroup.inv (x : ArchWeilGroup) : ArchWeilGroup :=
  match x.isJ with
  | false => ⟨x.val⁻¹, false⟩
  | true => ⟨-(complexConjUnit x.val)⁻¹, true⟩

/-- Group structure on `ArchWeilGroup`. -/
instance instGroupArchWeilGroup : Group ArchWeilGroup where
  mul := ArchWeilGroup.mul
  one := ⟨1, false⟩
  inv := ArchWeilGroup.inv
  mul_assoc := by
    rintro ⟨a, ba⟩ ⟨b, bb⟩ ⟨c, bc⟩
    change ArchWeilGroup.mul (ArchWeilGroup.mul ⟨a, ba⟩ ⟨b, bb⟩) ⟨c, bc⟩ =
      ArchWeilGroup.mul ⟨a, ba⟩ (ArchWeilGroup.mul ⟨b, bb⟩ ⟨c, bc⟩)
    cases ba <;> cases bb <;> cases bc <;> apply ArchWeilGroup.ext
    all_goals first | rfl | (
      dsimp [ArchWeilGroup.mul]
      repeat rw [complexConjUnit_neg]
      repeat rw [map_mul]
      repeat rw [complexConjUnit_involutive]
      repeat rw [neg_mul]
      repeat rw [mul_neg]
      rw [mul_assoc])
  one_mul := by
    rintro ⟨a, ba⟩
    change ArchWeilGroup.mul ⟨1, false⟩ ⟨a, ba⟩ = ⟨a, ba⟩
    cases ba <;> apply ArchWeilGroup.ext <;> simp [ArchWeilGroup.mul]
  mul_one := by
    rintro ⟨a, ba⟩
    change ArchWeilGroup.mul ⟨a, ba⟩ ⟨1, false⟩ = ⟨a, ba⟩
    cases ba <;> apply ArchWeilGroup.ext <;> simp [ArchWeilGroup.mul]
  inv_mul_cancel := by
    rintro ⟨a, ba⟩
    change ArchWeilGroup.mul (ArchWeilGroup.inv ⟨a, ba⟩) ⟨a, ba⟩ = ⟨1, false⟩
    cases ba <;> apply ArchWeilGroup.ext <;> simp [ArchWeilGroup.mul, ArchWeilGroup.inv]

/-- Distinguished element $j \in W_{\mathbb{R}}$. -/
def archWeilJ : ArchWeilGroup := ⟨1, true⟩

/-- Component values of `archWeilJ`. -/
theorem archWeilJ_val : archWeilJ = ⟨1, true⟩ := by
  rfl

/-- Inclusion $\mathbb{C}^\times \hookrightarrow W_{\mathbb{R}}$. -/
def archWeilInl : ℂˣ →* ArchWeilGroup where
  toFun z := ⟨z, false⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `archWeilInl`. -/
theorem archWeilInl_apply (z : ℂˣ) : archWeilInl z = ⟨z, false⟩ := by
  rfl

/-- Quadratic sign character $W_{\mathbb{R}} \to \{\pm 1\}$ with kernel $\mathbb{C}^\times$. -/
def archWeilSign : ArchWeilGroup →* ℤˣ where
  toFun x := if x.isJ then -1 else 1
  map_one' := rfl
  map_mul' := by
    rintro ⟨a, ba⟩ ⟨b, bb⟩
    cases ba <;> cases bb <;> rfl

/-- Evaluation of `archWeilSign`. -/
theorem archWeilSign_apply (x : ArchWeilGroup) :
    archWeilSign x = if x.isJ then -1 else 1 := by
  rfl

/-- $\omega_{\mathbb{R}}(j) = -1$. -/
theorem archWeilSign_archWeilJ : archWeilSign archWeilJ = -1 := by
  rfl

/-- $j^2 = -1$ inside $W_{\mathbb{R}}$. -/
theorem archWeilJ_sq : archWeilJ ^ 2 = archWeilInl (-1) := by
  rw [sq]
  apply ArchWeilGroup.ext
  · change -(1 * complexConjUnit 1) = -1
    simp
  · rfl

/-- $j z j^{-1} = \bar{z}$ inside $W_{\mathbb{R}}$. -/
theorem archWeilJ_conj_inl (z : ℂˣ) :
    archWeilJ * archWeilInl z * archWeilJ⁻¹ = archWeilInl (complexConjUnit z) := by
  apply ArchWeilGroup.ext
  · change -(1 * complexConjUnit z * complexConjUnit (-(complexConjUnit 1)⁻¹)) = complexConjUnit z
    simp
  · rfl

/-- Identification $\ker(\omega_{\mathbb{R}}) \simeq \mathbb{C}^\times$. -/
def archWeilKerEquiv : archWeilSign.ker ≃* ℂˣ where
  toFun x := x.1.val
  invFun z := ⟨archWeilInl z, rfl⟩
  left_inv := by
    rintro ⟨⟨z, b⟩, hb⟩
    cases b
    · rfl
    · exfalso
      exact absurd (show (-1 : ℤˣ) = 1 from hb) (by decide)
  right_inv _ := rfl
  map_mul' := by
    rintro ⟨⟨a, ba⟩, ha⟩ ⟨⟨b, bb⟩, hb⟩
    cases ba
    · cases bb
      · rfl
      · exfalso
        exact absurd (show (-1 : ℤˣ) = 1 from hb) (by decide)
    · exfalso
      exact absurd (show (-1 : ℤˣ) = 1 from ha) (by decide)

/-- Evaluation of `archWeilKerEquiv`. -/
theorem archWeilKerEquiv_apply (x : archWeilSign.ker) : archWeilKerEquiv x = x.1.val := by
  rfl

private def complexUnitCircleHom : ℂˣ →* ℂˣ where
  toFun z :=
    Units.mk0 ((z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ)) (by
      apply div_ne_zero z.ne_zero
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
  map_one' := by
    apply Units.ext
    simp
  map_mul' z₁ z₂ := by
    apply Units.ext
    simp [Complex.ofReal_mul, div_mul_div_comm]

private theorem complexUnitCircleHom_conj (z : ℂˣ) :
    complexUnitCircleHom (complexConjUnit z) = (complexUnitCircleHom z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  change (starRingEnd ℂ (z : ℂ) / ((‖starRingEnd ℂ (z : ℂ)‖ : ℝ) : ℂ)) *
      ((z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ)) = 1
  have hnorm : ‖starRingEnd ℂ (z : ℂ)‖ = ‖(z : ℂ)‖ := Complex.norm_conj (z : ℂ)
  rw [hnorm, div_mul_div_comm, ← sq, Complex.conj_mul', ← Complex.ofReal_pow]
  have hne : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr z.ne_zero))
  exact div_self hne

private theorem complexUnitCircleHom_neg_one : complexUnitCircleHom (-1) = -1 := by
  apply Units.ext
  change ((-1 : ℂ) / ((‖(-1 : ℂ)‖ : ℝ) : ℂ)) = -1
  simp

/-- Archimedean unitary character $z \mapsto (z / \|z\|)^m$ on
$\ker \omega_{\mathbb{R}} \simeq \mathbb{C}^\times$. -/
def archWeilUnitCircleChar (m : ℤ) : archWeilSign.ker →* ℂˣ where
  toFun e := (complexUnitCircleHom (archWeilKerEquiv e)) ^ m
  map_one' := by simp
  map_mul' e₁ e₂ := by rw [map_mul, map_mul, mul_zpow]

/-- Complex value of `archWeilUnitCircleChar m` on `e`. -/
theorem archWeilUnitCircleChar_val (m : ℤ) (e : archWeilSign.ker) :
    (archWeilUnitCircleChar m e : ℂ) =
      ((e.1.val : ℂ) / ((‖(e.1.val : ℂ)‖ : ℝ) : ℂ)) ^ m := by
  change ((complexUnitCircleHom (archWeilKerEquiv e) ^ m : ℂˣ) : ℂ) = _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

/-- Parity criterion on $W_{\mathbb{R}}$: $z \mapsto (z / \|z\|)^m$ is a splitting character if
and only if $m$ is odd. -/
theorem isSplittingCharacter_archWeilUnitCircleChar_iff (m : ℤ) :
    IsSplittingCharacter archWeilSign archWeilJ archWeilSign_archWeilJ
      (archWeilUnitCircleChar m) ↔ Odd m := by
  have hconj_all : ∀ e : archWeilSign.ker,
      archWeilUnitCircleChar m ⟨archWeilJ * (e : ArchWeilGroup) * archWeilJ⁻¹,
        conj_mem_ker archWeilJ e⟩ = (archWeilUnitCircleChar m e)⁻¹ := by
    rintro ⟨⟨z, b⟩, hb⟩
    cases b
    · have hker : archWeilKerEquiv
          ⟨archWeilJ * (⟨z, false⟩ : ArchWeilGroup) * archWeilJ⁻¹,
            conj_mem_ker archWeilJ ⟨⟨z, false⟩, hb⟩⟩ = complexConjUnit z := by
        rw [archWeilKerEquiv_apply]
        change (archWeilJ * archWeilInl z * archWeilJ⁻¹).val = complexConjUnit z
        rw [archWeilJ_conj_inl]
        rfl
      change (complexUnitCircleHom (archWeilKerEquiv _)) ^ m =
        ((complexUnitCircleHom (archWeilKerEquiv ⟨⟨z, false⟩, hb⟩)) ^ m)⁻¹
      rw [hker, archWeilKerEquiv_apply, complexUnitCircleHom_conj, inv_zpow]
    · exfalso
      exact absurd (show (-1 : ℤˣ) = 1 from hb) (by decide)
  have hsq_val : archWeilUnitCircleChar m
      ⟨archWeilJ ^ 2, sq_mem_ker_of_eq_neg_one archWeilSign_archWeilJ⟩ = (-1 : ℂˣ) ^ m := by
    have hker : archWeilKerEquiv
        ⟨archWeilJ ^ 2, sq_mem_ker_of_eq_neg_one archWeilSign_archWeilJ⟩ = -1 := by
      rw [archWeilKerEquiv_apply]
      change (archWeilJ ^ 2).val = -1
      rw [archWeilJ_sq]
      rfl
    change (complexUnitCircleHom (archWeilKerEquiv _)) ^ m = (-1 : ℂˣ) ^ m
    rw [hker, complexUnitCircleHom_neg_one]
  constructor
  · rintro ⟨hsq, -⟩
    rw [hsq_val] at hsq
    by_contra hnot
    obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hnot
    have hev : (-1 : ℂˣ) ^ m = 1 := by
      rw [hk, zpow_add, ← zpow_two, ← zpow_mul, mul_comm, zpow_mul]
      simp
    rw [hev] at hsq
    have h1 : (1 : ℂ) = -1 := congr_arg Units.val hsq
    norm_num at h1
  · rintro ⟨k, rfl⟩
    refine ⟨?_, hconj_all⟩
    rw [hsq_val, zpow_add, zpow_mul]
    simp

/-- Quadratic sign homomorphism $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \to \{\pm 1\}$. -/
def cyclicWeil4Sign : Multiplicative (ZMod 4) →* ℤˣ where
  toFun x := (-1 : ℤˣ) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    change (-1 : ℤˣ) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      (-1 : ℤˣ) ^ (Multiplicative.toAdd x).val * (-1 : ℤˣ) ^ (Multiplicative.toAdd y).val
    generalize Multiplicative.toAdd x = a
    generalize Multiplicative.toAdd y = b
    fin_cases a <;> fin_cases b <;> decide

/-- Evaluation of `cyclicWeil4Sign`. -/
theorem cyclicWeil4Sign_apply (x : Multiplicative (ZMod 4)) :
    cyclicWeil4Sign x = (-1 : ℤˣ) ^ (Multiplicative.toAdd x).val := by
  rfl

/-- Generator $\sigma = 1 \in \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
def cyclicWeil4Sigma : Multiplicative (ZMod 4) :=
  Multiplicative.ofAdd (1 : ZMod 4)

/-- Unfolding of `cyclicWeil4Sigma`. -/
theorem cyclicWeil4Sigma_eq : cyclicWeil4Sigma = Multiplicative.ofAdd (1 : ZMod 4) := by
  rfl

/-- $\omega(\sigma) = -1$ in the $\mathbb{Z}/4\mathbb{Z}$ model. -/
theorem cyclicWeil4Sign_sigma : cyclicWeil4Sign cyclicWeil4Sigma = -1 := by
  decide

/-- Concrete splitting character on
$\ker(\omega) \subset \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ with values in $R^\times$. -/
def cyclicWeil4SplittingChar (R : Type*) [CommRing R] : cyclicWeil4Sign.ker →* Rˣ where
  toFun e := if Multiplicative.toAdd (e : Multiplicative (ZMod 4)) = 0 then 1 else -1
  map_one' := by simp
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : Rˣ) else -1) =
      (if Multiplicative.toAdd a = 0 then 1 else -1) *
        (if Multiplicative.toAdd b = 0 then 1 else -1)
    have ha' : (-1 : ℤˣ) ^ (Multiplicative.toAdd a).val = 1 := ha
    have hb' : (-1 : ℤˣ) ^ (Multiplicative.toAdd b).val = 1 := hb
    have h02 : ∀ z : ZMod 4, (-1 : ℤˣ) ^ z.val = 1 → z = 0 ∨ z = 2 := by
      intro z hz
      fin_cases z
      · left; rfl
      · exact absurd hz (by decide)
      · right; rfl
      · exact absurd hz (by decide)
    have h2n0 : (2 : ZMod 4) ≠ 0 := by decide
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    rcases h02 (Multiplicative.toAdd a) ha' with ha0 | ha2 <;>
      rcases h02 (Multiplicative.toAdd b) hb' with hb0 | hb2
    · simp [ha0, hb0]
    · simp [ha0, hb2, h2n0]
    · simp [ha2, hb0, h2n0]
    · simp [ha2, hb2, h22, h2n0]

/-- Evaluation of `cyclicWeil4SplittingChar`. -/
theorem cyclicWeil4SplittingChar_apply (R : Type*) [CommRing R] (e : cyclicWeil4Sign.ker) :
    cyclicWeil4SplittingChar R e =
      if Multiplicative.toAdd (e : Multiplicative (ZMod 4)) = 0 then 1 else -1 := by
  rfl

/-- `cyclicWeil4SplittingChar R` satisfies `IsSplittingCharacter` over any commutative ring
$R$. -/
theorem isSplittingCharacter_cyclicWeil4SplittingChar (R : Type*) [CommRing R] :
    IsSplittingCharacter cyclicWeil4Sign cyclicWeil4Sigma cyclicWeil4Sign_sigma
      (cyclicWeil4SplittingChar R) := by
  constructor
  · change (if Multiplicative.toAdd (cyclicWeil4Sigma ^ 2) = 0 then (1 : Rˣ) else -1) = -1
    have h2 : (2 : ZMod 4) * Multiplicative.toAdd cyclicWeil4Sigma ≠ 0 := by decide
    simp [h2]
  · rintro ⟨a, ha⟩
    change (if Multiplicative.toAdd (cyclicWeil4Sigma * a * cyclicWeil4Sigma⁻¹) = 0
        then (1 : Rˣ) else -1) =
      (if Multiplicative.toAdd a = 0 then (1 : Rˣ) else -1)⁻¹
    have hcomm : cyclicWeil4Sigma * a * cyclicWeil4Sigma⁻¹ = a := by
      rw [mul_comm cyclicWeil4Sigma a, mul_assoc, mul_inv_cancel, mul_one]
    rw [hcomm]
    split_ifs <;> simp

/-! ### Non-Vacuity Realizations -/

example : Function.Injective (rogawskiEndoscopicLEmbed archWeilSign archWeilJ
    archWeilSign_archWeilJ (archWeilUnitCircleChar 1)
    ((isSplittingCharacter_archWeilUnitCircleChar_iff 1).mpr odd_one)) :=
  rogawskiEndoscopicLEmbed_injective _ _ _ _ _

example : Function.Injective (rogawskiEndoscopicLEmbed cyclicWeil4Sign cyclicWeil4Sigma
    cyclicWeil4Sign_sigma (cyclicWeil4SplittingChar ℚ)
    (isSplittingCharacter_cyclicWeil4SplittingChar ℚ)) :=
  rogawskiEndoscopicLEmbed_injective _ _ _ _ _

example : Function.Injective (rogawskiEndoscopicLEmbed cyclicWeil4Sign cyclicWeil4Sigma
    cyclicWeil4Sign_sigma (cyclicWeil4SplittingChar ℂ)
    (isSplittingCharacter_cyclicWeil4SplittingChar ℂ)) :=
  rogawskiEndoscopicLEmbed_injective _ _ _ _ _

example : ¬ ∀ x y : LGroupU21 ℚ cyclicWeil4Sign,
    endoscopicLMap cyclicWeil4Sign cyclicWeil4Sigma cyclicWeil4Sign_sigma
      (1 : cyclicWeil4Sign.ker →* ℚˣ) (x * y) =
    endoscopicLMap cyclicWeil4Sign cyclicWeil4Sigma cyclicWeil4Sign_sigma
      (1 : cyclicWeil4Sign.ker →* ℚˣ) x *
    endoscopicLMap cyclicWeil4Sign cyclicWeil4Sigma cyclicWeil4Sign_sigma
      (1 : cyclicWeil4Sign.ker →* ℚˣ) y :=
  endoscopicLMap_one_not_multiplicative cyclicWeil4Sign cyclicWeil4Sigma cyclicWeil4Sign_sigma
    (by decide)

end PaperLib.NumberTheory.Automorphic.UnitaryThreeEndoscopy
