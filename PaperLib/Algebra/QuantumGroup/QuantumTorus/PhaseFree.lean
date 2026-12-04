/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Lattice
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Difference Phases and Phase-Free Normalized Monomials

For a finite-rank free `ℤ`-module `L` equipped with a skew-symmetric `ℤ`-bilinear form
`Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ`, a group `W` acting on `L` by `Ω`-preserving automorphisms
`ρ : W →* (L ≃ₗ[ℤ] L)`, and a `W`-commuting `Ω`-preserving automorphism `γL : L ≃ₗ[ℤ] L`, this
module constructs rational difference phases and normalized monomials in `LatticeQuantumTorus q Ω`:

1. **Combined automorphisms and difference cokernels (`QuantumTorus`)**: the combined automorphism
   `combinedAut ρ γL w = (ρ w).trans γL`, the difference map `diffMap ρ γL w = I - A_w`, its
   cokernel `diffCokernel ρ γL w`, conjugation covariance of `diffMap` and its determinant, and
   the canonical centralizer action `centralizerCokernelAction`.
2. **Rational base change and phase-free normalized monomials (`QuantumTorus`)**: rational base
   change `ratBaseChange` and `ratBilinForm Ω`, determinant preservation
   `ratBaseChange_det_ne_zero`, the rational inverse `rationallyInvertibleEquiv`, the rational
   phase `rationallyDiffPhase`, the normalized monomial `normalizedMonomial`, the phase-free
   twisted commutator identity `monomial_mul_smul_basis_sub`, conjugation covariance
   `latticeAutAlgEquiv_normalizedMonomial`, centralizer equivariance
   `centralizer_normalizedMonomial`, and the free `K`-basis `normalizedMonomialBasis`.

## Main declarations

* `QuantumTorus.combinedAut`, `QuantumTorus.diffMap`, `QuantumTorus.diffCokernel`,
  `QuantumTorus.centralizerCokernelAction`, `QuantumTorus.det_diffMap_conj`.
* `QuantumTorus.ratBaseChange`, `QuantumTorus.ratBilinForm`,
  `QuantumTorus.ratBaseChange_det_ne_zero`, `QuantumTorus.rationallyInvertibleEquiv`,
  `QuantumTorus.rationallyDiffPhase`, `QuantumTorus.normalizedMonomial`,
  `QuantumTorus.normalizedMonomialBasis`.
* `QuantumTorus.rationallyDiffPhase_comm_eq`, `QuantumTorus.monomial_mul_smul_basis_sub`,
  `QuantumTorus.rationallyDiffPhase_conj`, `QuantumTorus.latticeAutAlgEquiv_normalizedMonomial`,
  `QuantumTorus.centralizer_normalizedMonomial`.
-/

@[expose] public section

open scoped TensorProduct

namespace QuantumTorus

open PaperLib.CrossedSystem (ofAlgAutHom ofAlgAutHom_action)
open TauCeti.CrossedSystem.Algebra (inc basis smul_def basis_mul_inc)

/-! ### 1. Combined automorphisms, difference cokernel, and centralizer action -/

section CombinedAndCokernel

variable {L W : Type*} [AddCommGroup L] [Group W]

/-- The combined automorphism `A_w = γL ∘ ρ w` on `L`. -/
def combinedAut (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W) : L ≃ₗ[ℤ] L :=
  (ρ w).trans γL

/-- Definitional unfolding of `QuantumTorus.combinedAut`. -/
theorem combinedAut_def (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W) :
    combinedAut ρ γL w = (ρ w).trans γL := rfl

/-- Evaluation of `combinedAut ρ γL w` on `x : L`. -/
@[simp, grind =] theorem combinedAut_apply (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W)
    (x : L) :
    combinedAut ρ γL w x = γL (ρ w x) := rfl

/-- The `ℤ`-linear difference map `I - A_w : L →ₗ[ℤ] L`. -/
def diffMap (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W) : L →ₗ[ℤ] L :=
  LinearMap.id - (combinedAut ρ γL w).toLinearMap

/-- Definitional unfolding of `QuantumTorus.diffMap`. -/
theorem diffMap_def (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W) :
    diffMap ρ γL w = LinearMap.id - (combinedAut ρ γL w).toLinearMap := rfl

/-- Evaluation of `diffMap ρ γL w` at `x : L`. -/
@[simp, grind =] theorem diffMap_apply (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W)
    (x : L) :
    diffMap ρ γL w x = x - combinedAut ρ γL w x := rfl

/-- When `γL` commutes with `ρ`, conjugation `g * v' * g⁻¹` conjugates `combinedAut` by `ρ g`. -/
theorem combinedAut_conj_apply (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (g v' : W) (x : L) :
    combinedAut ρ γL (g * v' * g⁻¹) (ρ g x) = ρ g (combinedAut ρ γL v' x) := by
  have hcomm_g : γL (ρ g (ρ v' x)) = ρ g (γL (ρ v' x)) :=
    LinearMap.congr_fun (hcomm g) (ρ v' x)
  simp only [combinedAut_apply, map_mul, mul_apply_eq_comp]
  have hg : ρ g⁻¹ (ρ g x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hg]
  exact hcomm_g

/-- When `γL` commutes with `ρ`, conjugation `g * v' * g⁻¹` intertwines `diffMap`. -/
theorem diffMap_conj_apply (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (g v' : W) (x : L) :
    diffMap ρ γL (g * v' * g⁻¹) (ρ g x) = ρ g (diffMap ρ γL v' x) := by
  rw [diffMap_apply, diffMap_apply, map_sub, combinedAut_conj_apply ρ γL hcomm]

/-- `diffMap` commutes with `ρ g.1` for every `g ∈ Subgroup.centralizer {w}`. -/
theorem diffMap_centralizer_apply (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    {w : W} (g : Subgroup.centralizer ({w} : Set W)) (x : L) :
    diffMap ρ γL w (ρ g.1 x) = ρ g.1 (diffMap ρ γL w x) := by
  have hconj : (g.1 : W) * w * (g.1 : W)⁻¹ = w := by
    have hg := Subgroup.mem_centralizer_iff.mp g.2 w rfl
    rw [← hg, mul_inv_cancel_right]
  have hd := diffMap_conj_apply ρ γL hcomm g.1 w x
  rwa [hconj] at hd

/-- The difference cokernel `L ⧸ LinearMap.range (diffMap ρ γL w)`. -/
abbrev diffCokernel (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W) : Type _ :=
  L ⧸ LinearMap.range (diffMap ρ γL w)

/-- The canonical centralizer action of `Subgroup.centralizer {w}` on `diffCokernel ρ γL w`. -/
@[instance_reducible]
def centralizerCokernelAction (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (w : W) :
    MulAction (Subgroup.centralizer ({w} : Set W)) (diffCokernel ρ γL w) where
  smul g q := (LinearMap.range (diffMap ρ γL w)).mapQ (LinearMap.range (diffMap ρ γL w))
    (ρ g.1).toLinearMap (fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]; exact ⟨ρ g.1 x, diffMap_centralizer_apply ρ γL hcomm g x⟩) q
  one_smul q := by
    induction q using Submodule.Quotient.induction_on with | H x =>
    change Submodule.Quotient.mk (ρ (1 : W) x) = Submodule.Quotient.mk x
    simp
  mul_smul g₁ g₂ q := by
    induction q using Submodule.Quotient.induction_on with | H x =>
    change Submodule.Quotient.mk (ρ (g₁.1 * g₂.1) x) = Submodule.Quotient.mk (ρ g₁.1 (ρ g₂.1 x))
    simp [map_mul, mul_apply_eq_comp]

/-- Evaluation of `centralizerCokernelAction` on `Submodule.Quotient.mk x`. -/
@[simp] theorem centralizerCokernelAction_smul_mk (ρ : W →* (L ≃ₗ[ℤ] L))
    (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (w : W) (g : Subgroup.centralizer ({w} : Set W)) (x : L) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (centralizerCokernelAction ρ γL hcomm w).toSMul)
      g (Submodule.Quotient.mk x : diffCokernel ρ γL w) =
      Submodule.Quotient.mk (ρ g.1 x) :=
  rfl

/-- Conjugating `v' ↦ g * v' * g⁻¹` preserves `LinearMap.det (diffMap ρ γL v')`. -/
theorem det_diffMap_conj (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (g v' : W) :
    LinearMap.det (diffMap ρ γL (g * v' * g⁻¹)) = LinearMap.det (diffMap ρ γL v') := by
  have hconj : diffMap ρ γL (g * v' * g⁻¹) =
      (ρ g).toLinearMap ∘ₗ diffMap ρ γL v' ∘ₗ (ρ g).symm.toLinearMap := by
    ext x
    have hinv : ρ g ((ρ g).symm x) = x := (ρ g).apply_symm_apply x
    calc diffMap ρ γL (g * v' * g⁻¹) x
        = diffMap ρ γL (g * v' * g⁻¹) (ρ g ((ρ g).symm x)) := by rw [hinv]
      _ = ρ g (diffMap ρ γL v' ((ρ g).symm x)) :=
          diffMap_conj_apply ρ γL hcomm g v' ((ρ g).symm x)
  rw [hconj, LinearMap.det_conj]

end CombinedAndCokernel

/-! ### 2. Rational base change and phase-free normalized monomials -/

section RatBaseChange

variable {L : Type*} [AddCommGroup L]

/-- The `ℚ`-linear extension of a `ℤ`-linear endomorphism `f : L →ₗ[ℤ] L` to `ℚ ⊗[ℤ] L`. -/
noncomputable def ratBaseChange (f : L →ₗ[ℤ] L) : (ℚ ⊗[ℤ] L) →ₗ[ℚ] (ℚ ⊗[ℤ] L) :=
  f.baseChange ℚ

/-- Definitional unfolding of `QuantumTorus.ratBaseChange`. -/
theorem ratBaseChange_def (f : L →ₗ[ℤ] L) : ratBaseChange f = f.baseChange ℚ := rfl

/-- Evaluation of `ratBaseChange f` on a pure tensor `r ⊗ₜ x`. -/
@[simp, grind =] theorem ratBaseChange_tmul (f : L →ₗ[ℤ] L) (r : ℚ) (x : L) :
    ratBaseChange f (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] f x :=
  LinearMap.baseChange_tmul f r x

/-- The rational bilinear extension `Ω_ℚ` of `Ω` to `ℚ ⊗[ℤ] L`. -/
noncomputable def ratBilinForm (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) :
    LinearMap.BilinForm ℚ (ℚ ⊗[ℤ] L) :=
  LinearMap.BilinForm.baseChange ℚ Ω

/-- Evaluation of `ratBilinForm Ω` on pure tensors `a ⊗ₜ x` and `b ⊗ₜ y`. -/
@[simp, grind =] theorem ratBilinForm_tmul (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (a b : ℚ) (x y : L) :
    ratBilinForm Ω (a ⊗ₜ[ℤ] x) (b ⊗ₜ[ℤ] y) = (a * b) * (Ω x y : ℚ) := by
  change (LinearMap.BilinForm.baseChange ℚ Ω (a ⊗ₜ[ℤ] x)) (b ⊗ₜ[ℤ] y) = (a * b) * (Ω x y : ℚ)
  rw [LinearMap.BilinForm.baseChange_tmul]
  rw [zsmul_eq_mul]
  ring

/-- Skew-symmetry of `Ω` extends to `ratBilinForm Ω`. -/
theorem ratBilinForm_skew {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ x y : L, Ω x y = -Ω y x)
    (u v : ℚ ⊗[ℤ] L) : ratBilinForm Ω u v = -ratBilinForm Ω v u := by
  induction u using TensorProduct.inductionOn generalizing v with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y =>
      rw [ratBilinForm_tmul, ratBilinForm_tmul, hΩ x y]
      push_cast; ring
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, LinearMap.add_apply]
      rw [hv₁, hv₂]
      ring
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [hu₁ v, hu₂ v]
    ring

/-- Diagonal vanishing of `ratBilinForm Ω` when `Ω` is skew-symmetric. -/
theorem ratBilinForm_self {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ x y : L, Ω x y = -Ω y x)
    (u : ℚ ⊗[ℤ] L) : ratBilinForm Ω u u = 0 := by
  have h := ratBilinForm_skew hΩ u u
  linarith

/-- Preservation of `Ω` under `f : L →ₗ[ℤ] L` extends to `ratBilinForm Ω` under `ratBaseChange f`.
-/
theorem ratBilinForm_ratBaseChange {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {f : L →ₗ[ℤ] L}
    (hf : ∀ x y : L, Ω (f x) (f y) = Ω x y) (u v : ℚ ⊗[ℤ] L) :
    ratBilinForm Ω (ratBaseChange f u) (ratBaseChange f v) = ratBilinForm Ω u v := by
  induction u using TensorProduct.inductionOn generalizing v with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y =>
      rw [ratBaseChange_tmul, ratBaseChange_tmul, ratBilinForm_tmul, ratBilinForm_tmul, hf x y]
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add]
      rw [hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [hu₁ v, hu₂ v]

end RatBaseChange

section PhaseFree

variable {K L W : Type*} [AddCommGroup L] [Group W]

/-- Determinant nonvanishing is preserved under rational base change `ratBaseChange`. -/
theorem ratBaseChange_det_ne_zero [Module.Free ℤ L] [Module.Finite ℤ L]
    {f : L →ₗ[ℤ] L} (hf : LinearMap.det f ≠ 0) : LinearMap.det (ratBaseChange f) ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  have hmat : LinearMap.toMatrix (Algebra.TensorProduct.basis ℚ b)
      (Algebra.TensorProduct.basis ℚ b) (ratBaseChange f) =
      ((algebraMap ℤ ℚ).mapMatrix (LinearMap.toMatrix b b f)) := by
    rw [ratBaseChange_def, LinearMap.toMatrix_baseChange ℚ f b b]; rfl
  rw [← LinearMap.det_toMatrix (Algebra.TensorProduct.basis ℚ b), hmat,
    ← RingHom.map_det (algebraMap ℤ ℚ), LinearMap.det_toMatrix b]
  exact Int.cast_ne_zero.mpr hf

/-- When `LinearMap.det (diffMap ρ γL w) ≠ 0`, `ratBaseChange (diffMap ρ γL w)` is a
`ℚ`-linear equivalence on `ℚ ⊗[ℤ] L`. -/
noncomputable def rationallyInvertibleEquiv [Module.Free ℤ L] [Module.Finite ℤ L]
    (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W)
    (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) :
    (ℚ ⊗[ℤ] L) ≃ₗ[ℚ] (ℚ ⊗[ℤ] L) :=
  LinearMap.equivOfDetNeZero (ratBaseChange (diffMap ρ γL w))
    (ratBaseChange_det_ne_zero hdet)

/-- Forward evaluation of `rationallyInvertibleEquiv` equals `ratBaseChange (diffMap ρ γL w)`. -/
@[simp, grind =] theorem rationallyInvertibleEquiv_apply [Module.Free ℤ L] [Module.Finite ℤ L]
    (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (w : W) (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) (v : ℚ ⊗[ℤ] L) :
    rationallyInvertibleEquiv ρ γL w hdet v = ratBaseChange (diffMap ρ γL w) v := rfl

/-- The rational difference phase function `ϕ_w(x) = Ω_ℚ((I - A_w)⁻¹ (1 ⊗ₜ x), 1 ⊗ₜ x) : ℚ`. -/
noncomputable def rationallyDiffPhase [Module.Free ℤ L] [Module.Finite ℤ L]
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (γL : L ≃ₗ[ℤ] L) (w : W) (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) (x : L) : ℚ :=
  ratBilinForm Ω ((rationallyInvertibleEquiv ρ γL w hdet).symm (1 ⊗ₜ[ℤ] x)) (1 ⊗ₜ[ℤ] x)

/-- Definitional formula for `QuantumTorus.rationallyDiffPhase`. -/
theorem rationallyDiffPhase_def [Module.Free ℤ L] [Module.Finite ℤ L]
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (γL : L ≃ₗ[ℤ] L) (w : W) (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) (x : L) :
    rationallyDiffPhase Ω ρ γL w hdet x =
      ratBilinForm Ω ((rationallyInvertibleEquiv ρ γL w hdet).symm (1 ⊗ₜ[ℤ] x)) (1 ⊗ₜ[ℤ] x) :=
  rfl

/-- The phase-free normalized monomial `m̃_x^(w) = q(ϕ_w(x)/2) • m_x`. -/
noncomputable def normalizedMonomial [CommRing K] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W)
    (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) (x : L) :
    LatticeQuantumTorus q Ω :=
  (q (Multiplicative.ofAdd (rationallyDiffPhase Ω ρ γL w hdet x / 2)) : K) • monomial q Ω x

/-- Definitional unfolding of `QuantumTorus.normalizedMonomial`. -/
theorem normalizedMonomial_def [CommRing K] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W)
    (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) (x : L) :
    normalizedMonomial q Ω ρ γL w hdet x =
      (q (Multiplicative.ofAdd (rationallyDiffPhase Ω ρ γL w hdet x / 2)) : K) •
        monomial q Ω x := rfl

/-- Inverting `normalizedMonomial`: `m_x = q(-ϕ_w(x)/2) • m̃_x^(w)`. -/
theorem monomial_eq_smul_normalizedMonomial [CommRing K] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W)
    (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) (x : L) :
    monomial q Ω x =
      (q (Multiplicative.ofAdd (-rationallyDiffPhase Ω ρ γL w hdet x / 2)) : K) •
        normalizedMonomial q Ω ρ γL w hdet x := by
  rw [normalizedMonomial_def, smul_smul, ← Units.val_mul, ← map_mul, ← ofAdd_add]
  have hsum : -rationallyDiffPhase Ω ρ γL w hdet x / 2 +
      rationallyDiffPhase Ω ρ γL w hdet x / 2 = 0 := by ring
  rw [hsum, ofAdd_zero, map_one, Units.val_one, one_smul]

/-- Twisted commutator phase identity: when `Ω` is skew-symmetric and `A_w` preserves `Ω`, both
`Ω(y, z) - ϕ_w(y + z)` and `Ω(z, A_w y) - ϕ_w(z + A_w y)` equal
`2 Ω_ℚ(v, u) + 2 Ω_ℚ(u, A_w v) + Ω_ℚ(v, A_w v) + Ω_ℚ(u, A_w u)`. -/
theorem rationallyDiffPhase_comm_eq [Module.Free ℤ L] [Module.Finite ℤ L]
    {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a)
    (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (w : W) (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) (y z : L) :
    (Ω y z : ℚ) - rationallyDiffPhase Ω ρ γL w hdet (y + z) =
      (Ω z (combinedAut ρ γL w y) : ℚ) -
        rationallyDiffPhase Ω ρ γL w hdet (z + combinedAut ρ γL w y) := by
  let E := rationallyInvertibleEquiv ρ γL w hdet
  let Aw : (ℚ ⊗[ℤ] L) →ₗ[ℚ] (ℚ ⊗[ℤ] L) := ratBaseChange (combinedAut ρ γL w).toLinearMap
  have hAw_pres : ∀ a b : ℚ ⊗[ℤ] L, ratBilinForm Ω (Aw a) (Aw b) = ratBilinForm Ω a b :=
    ratBilinForm_ratBaseChange fun a b ↦ (hγ _ _).trans (hρ w a b)
  let u : ℚ ⊗[ℤ] L := E.symm (1 ⊗ₜ[ℤ] z)
  let v : ℚ ⊗[ℤ] L := E.symm (1 ⊗ₜ[ℤ] y)
  have hu : 1 ⊗ₜ[ℤ] z = u - Aw u := by
    have hE := E.apply_symm_apply (1 ⊗ₜ[ℤ] z)
    change E u = 1 ⊗ₜ[ℤ] z at hE
    rw [← hE, rationallyInvertibleEquiv_apply, ratBaseChange_def, diffMap_def,
      LinearMap.baseChange_sub, LinearMap.baseChange_id]
    rfl
  have hv : 1 ⊗ₜ[ℤ] y = v - Aw v := by
    have hE := E.apply_symm_apply (1 ⊗ₜ[ℤ] y)
    change E v = 1 ⊗ₜ[ℤ] y at hE
    rw [← hE, rationallyInvertibleEquiv_apply, ratBaseChange_def, diffMap_def,
      LinearMap.baseChange_sub, LinearMap.baseChange_id]
    rfl
  have hAwy : 1 ⊗ₜ[ℤ] combinedAut ρ γL w y = Aw (1 ⊗ₜ[ℤ] y) := by
    change 1 ⊗ₜ[ℤ] combinedAut ρ γL w y = ratBaseChange _ (1 ⊗ₜ[ℤ] y)
    rw [ratBaseChange_tmul]; rfl
  have hinv_add : E.symm (1 ⊗ₜ[ℤ] (y + z)) = v + u := by
    rw [TensorProduct.tmul_add, map_add]
  have hinv_Awy : E.symm (1 ⊗ₜ[ℤ] (z + combinedAut ρ γL w y)) = u + Aw v := by
    rw [TensorProduct.tmul_add, map_add]
    congr 1
    apply E.injective
    rw [E.apply_symm_apply, hAwy, hv, map_sub]
    symm
    change E (Aw v) = Aw v - Aw (Aw v)
    rw [rationallyInvertibleEquiv_apply, ratBaseChange_def, diffMap_def,
      LinearMap.baseChange_sub, LinearMap.baseChange_id]
    rfl
  have hskew := ratBilinForm_skew hΩ
  have hself := ratBilinForm_self hΩ
  have hLHS : (Ω y z : ℚ) - rationallyDiffPhase Ω ρ γL w hdet (y + z) =
      2 * ratBilinForm Ω v u + 2 * ratBilinForm Ω u (Aw v) +
        ratBilinForm Ω v (Aw v) + ratBilinForm Ω u (Aw u) := by
    have h1 : (Ω y z : ℚ) = ratBilinForm Ω (v - Aw v) (u - Aw u) := by
      rw [← hu, ← hv, ratBilinForm_tmul, one_mul, one_mul]
    have h2 : rationallyDiffPhase Ω ρ γL w hdet (y + z) =
        ratBilinForm Ω (v + u) ((v - Aw v) + (u - Aw u)) := by
      rw [rationallyDiffPhase_def, hinv_add, TensorProduct.tmul_add, hv, hu]
    rw [h1, h2]
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hself u, hself v]
    rw [hAw_pres v u, hskew u v, hskew (Aw v) u, hskew v (Aw u)]
    ring
  have hRHS : (Ω z (combinedAut ρ γL w y) : ℚ) -
      rationallyDiffPhase Ω ρ γL w hdet (z + combinedAut ρ γL w y) =
      2 * ratBilinForm Ω v u + 2 * ratBilinForm Ω u (Aw v) +
        ratBilinForm Ω v (Aw v) + ratBilinForm Ω u (Aw u) := by
    have h1 : (Ω z (combinedAut ρ γL w y) : ℚ) =
        ratBilinForm Ω (u - Aw u) (Aw (v - Aw v)) := by
      rw [← hu, ← hv, ← hAwy, ratBilinForm_tmul, one_mul, one_mul]
    have h2 : rationallyDiffPhase Ω ρ γL w hdet (z + combinedAut ρ γL w y) =
        ratBilinForm Ω (u + Aw v) ((u - Aw u) + Aw (v - Aw v)) := by
      rw [rationallyDiffPhase_def, hinv_Awy, TensorProduct.tmul_add, hAwy, hu, hv]
    rw [h1, h2]
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hself u, hself (Aw v)]
    have h12 : ratBilinForm Ω (Aw v) (Aw u) = ratBilinForm Ω v u := hAw_pres v u
    have h21 : ratBilinForm Ω (Aw u) (Aw v) = ratBilinForm Ω u v := hAw_pres u v
    have h22 : ratBilinForm Ω (Aw u) (Aw (Aw v)) = ratBilinForm Ω u (Aw v) := hAw_pres u (Aw v)
    have h31 : ratBilinForm Ω (Aw v) (Aw (Aw v)) = ratBilinForm Ω v (Aw v) := hAw_pres v (Aw v)
    have h32 : ratBilinForm Ω (Aw v) u = -ratBilinForm Ω u (Aw v) := hskew (Aw v) u
    have h41 : ratBilinForm Ω u v = -ratBilinForm Ω v u := hskew u v
    have h42 : ratBilinForm Ω (Aw u) v = -ratBilinForm Ω v (Aw u) := hskew (Aw u) v
    have h43 : ratBilinForm Ω (Aw u) (Aw (Aw v)) = -ratBilinForm Ω (Aw (Aw v)) (Aw u) :=
      hskew (Aw u) (Aw (Aw v))
    have h44 : ratBilinForm Ω u (Aw (Aw v)) = -ratBilinForm Ω (Aw (Aw v)) u :=
      hskew u (Aw (Aw v))
    have h45 : ratBilinForm Ω v (Aw u) = ratBilinForm Ω (Aw v) (Aw (Aw u)) :=
      (hAw_pres v (Aw u)).symm
    have h46 : ratBilinForm Ω (Aw (Aw v)) (Aw u) = ratBilinForm Ω (Aw v) u :=
      hAw_pres (Aw v) u
    linarith
  rw [hLHS, hRHS]

/-- Phase-free twisted commutator identity in `LatticeQuantumTorus q Ω ⋊ W`:
`m_y * (m_z • u_w) - (m_z • u_w) * γ(m_y) = c • (m̃_{y+z}^(w) • u_w - m̃_{z + A_w y}^(w) • u_w)`
with `c = q((Ω(y, z) - ϕ_w(y + z))/2)`. -/
theorem monomial_mul_smul_basis_sub [CommRing K] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hΩ : ∀ a b : L, Ω a b = -Ω b a) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (w : W) (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) (y z : L) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    (inc (ofAlgAutHom α) (monomial q Ω y)) *
        ((monomial q Ω z) • basis (ofAlgAutHom α) w) -
      ((monomial q Ω z) • basis (ofAlgAutHom α) w) *
        (inc (ofAlgAutHom α) (γ (monomial q Ω y))) =
      (q (Multiplicative.ofAdd (((Ω y z : ℚ) -
        rationallyDiffPhase Ω ρ γL w hdet (y + z)) / 2)) : K) •
        (normalizedMonomial q Ω ρ γL w hdet (y + z) • basis (ofAlgAutHom α) w -
          normalizedMonomial q Ω ρ γL w hdet (z + combinedAut ρ γL w y) •
            basis (ofAlgAutHom α) w) := by
  dsimp only
  let α := latticeAutGroupHom q Ω ρ hρ
  let γ := latticeAutAlgEquiv q Ω γL hγ
  have hL : inc (ofAlgAutHom α) (monomial q Ω y) * (monomial q Ω z • basis (ofAlgAutHom α) w) =
      ((q (Multiplicative.ofAdd (((Ω y z : ℚ) -
        rationallyDiffPhase Ω ρ γL w hdet (y + z)) / 2)) : K) •
        normalizedMonomial q Ω ρ γL w hdet (y + z)) • basis (ofAlgAutHom α) w := by
    rw [smul_def, ← mul_assoc, ← map_mul, monomial_mul_monomial,
      monomial_eq_smul_normalizedMonomial q Ω ρ γL w hdet (y + z), smul_smul,
      ← Units.val_mul, ← map_mul, ← ofAdd_add]
    have hexp : ((Ω y z : ℚ) / 2) + (-rationallyDiffPhase Ω ρ γL w hdet (y + z) / 2) =
        ((Ω y z : ℚ) - rationallyDiffPhase Ω ρ γL w hdet (y + z)) / 2 := by ring
    rw [hexp, ← smul_def]
  have hR : (monomial q Ω z • basis (ofAlgAutHom α) w) * inc (ofAlgAutHom α) (γ (monomial q Ω y)) =
      ((q (Multiplicative.ofAdd (((Ω y z : ℚ) -
        rationallyDiffPhase Ω ρ γL w hdet (y + z)) / 2)) : K) •
        normalizedMonomial q Ω ρ γL w hdet (z + combinedAut ρ γL w y)) •
          basis (ofAlgAutHom α) w := by
    rw [latticeAutAlgEquiv_monomial, smul_def, mul_assoc, basis_mul_inc, ofAlgAutHom_action,
      latticeAutGroupHom_apply_monomial, ← mul_assoc, ← map_mul, monomial_mul_monomial]
    have hAw : ρ w (γL y) = combinedAut ρ γL w y := by
      have hc := LinearMap.congr_fun (hcomm w) y
      exact hc.symm
    rw [hAw, monomial_eq_smul_normalizedMonomial q Ω ρ γL w hdet (z + combinedAut ρ γL w y),
      smul_smul, ← Units.val_mul, ← map_mul, ← ofAdd_add]
    have hexp : ((Ω z (combinedAut ρ γL w y) : ℚ) / 2) +
        (-rationallyDiffPhase Ω ρ γL w hdet (z + combinedAut ρ γL w y) / 2) =
        ((Ω y z : ℚ) - rationallyDiffPhase Ω ρ γL w hdet (y + z)) / 2 := by
      have hphase := rationallyDiffPhase_comm_eq hΩ ρ γL hρ hγ w hdet y z
      linarith
    rw [hexp, ← smul_def]
  rw [hL, hR]
  have hKsmul : ∀ (r : K) (a : LatticeQuantumTorus q Ω),
      (r • a) • basis (ofAlgAutHom α) w = r • (a • basis (ofAlgAutHom α) w) := fun r a ↦ by
    rw [smul_def, smul_def, map_smul, smul_mul_assoc]
  rw [hKsmul, hKsmul, ← smul_sub]

/-- Conjugation covariance of `rationallyDiffPhase`: when `v = g * v' * g⁻¹`,
`rationallyDiffPhase Ω ρ γL v hv (ρ g x) = rationallyDiffPhase Ω ρ γL v' hv' x`. -/
theorem rationallyDiffPhase_conj [Module.Free ℤ L] [Module.Finite ℤ L]
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (g v' : W) (hv' : LinearMap.det (diffMap ρ γL v') ≠ 0) (x : L) :
    have hv : LinearMap.det (diffMap ρ γL (g * v' * g⁻¹)) ≠ 0 := by
      rw [det_diffMap_conj ρ γL hcomm g v']; exact hv'
    rationallyDiffPhase Ω ρ γL (g * v' * g⁻¹) hv (ρ g x) =
      rationallyDiffPhase Ω ρ γL v' hv' x := by
  intro hv
  let e_g : (ℚ ⊗[ℤ] L) ≃ₗ[ℚ] (ℚ ⊗[ℤ] L) := LinearEquiv.baseChange ℤ ℚ L L (ρ g)
  have he_g_tmul : ∀ r : ℚ, ∀ y : L, e_g (r ⊗ₜ[ℤ] y) = r ⊗ₜ[ℤ] ρ g y :=
    fun r y ↦ LinearEquiv.baseChange_tmul ℤ ℚ L L r y
  have he_g_coe : (e_g : (ℚ ⊗[ℤ] L) →ₗ[ℚ] (ℚ ⊗[ℤ] L)) = ratBaseChange (ρ g).toLinearMap :=
    LinearEquiv.coe_baseChange ℤ ℚ L L (ρ g)
  have he_g_apply : ∀ u : ℚ ⊗[ℤ] L, e_g u = ratBaseChange (ρ g).toLinearMap u :=
    fun u ↦ LinearMap.congr_fun he_g_coe u
  have hconj :
      (rationallyInvertibleEquiv ρ γL (g * v' * g⁻¹) hv).toLinearMap ∘ₗ e_g.toLinearMap =
        e_g.toLinearMap ∘ₗ (rationallyInvertibleEquiv ρ γL v' hv').toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r y =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he_g_tmul,
        rationallyInvertibleEquiv_apply, ratBaseChange_tmul,
        diffMap_conj_apply ρ γL hcomm g v' y]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂]
  have hinv_eq :
      (rationallyInvertibleEquiv ρ γL (g * v' * g⁻¹) hv).symm (1 ⊗ₜ[ℤ] ρ g x) =
        e_g ((rationallyInvertibleEquiv ρ γL v' hv').symm (1 ⊗ₜ[ℤ] x)) := by
    apply (rationallyInvertibleEquiv ρ γL (g * v' * g⁻¹) hv).injective
    rw [(rationallyInvertibleEquiv ρ γL (g * v' * g⁻¹) hv).apply_symm_apply]
    have hc := LinearMap.congr_fun hconj ((rationallyInvertibleEquiv ρ γL v' hv').symm (1 ⊗ₜ[ℤ] x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hc
    rw [hc, he_g_tmul]
  rw [rationallyDiffPhase_def, hinv_eq, ← he_g_tmul, he_g_apply, he_g_apply,
    ratBilinForm_ratBaseChange (hρ g), rationallyDiffPhase_def]

/-- Conjugation covariance of `normalizedMonomial`: when `v = g * v' * g⁻¹`,
`latticeAutAlgEquiv q Ω (ρ g) _ (m̃_x^(v')) = m̃_{ρ g x}^(v)`. -/
theorem latticeAutAlgEquiv_normalizedMonomial [CommRing K] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (g v' : W) (hv' : LinearMap.det (diffMap ρ γL v') ≠ 0) (x : L) :
    have hv : LinearMap.det (diffMap ρ γL (g * v' * g⁻¹)) ≠ 0 := by
      rw [det_diffMap_conj ρ γL hcomm g v']; exact hv'
    latticeAutAlgEquiv q Ω (ρ g) (hρ g) (normalizedMonomial q Ω ρ γL v' hv' x) =
      normalizedMonomial q Ω ρ γL (g * v' * g⁻¹) hv (ρ g x) := by
  intro hv
  rw [normalizedMonomial_def, map_smul, latticeAutAlgEquiv_monomial, normalizedMonomial_def,
    rationallyDiffPhase_conj Ω ρ hρ γL hcomm g v' hv' x]

/-- Centralizer equivariance of `normalizedMonomial`: for every `g ∈ C_W(w)` and `x : L`,
`latticeAutAlgEquiv q Ω (ρ g) _ (m̃_x^(w)) = m̃_{ρ g x}^(w)`. -/
theorem centralizer_normalizedMonomial [CommRing K] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    {w : W} (g : Subgroup.centralizer ({w} : Set W))
    (hw : LinearMap.det (diffMap ρ γL w) ≠ 0) (x : L) :
    latticeAutAlgEquiv q Ω (ρ g.1) (hρ g.1) (normalizedMonomial q Ω ρ γL w hw x) =
      normalizedMonomial q Ω ρ γL w hw (ρ g.1 x) := by
  have hconj : (g.1 : W) * w * (g.1 : W)⁻¹ = w := by
    have hg := Subgroup.mem_centralizer_iff.mp g.2 w rfl
    rw [← hg, mul_inv_cancel_right]
  have h := latticeAutAlgEquiv_normalizedMonomial q Ω ρ hρ γL hcomm g.1 w hw x
  simpa only [hconj] using h

/-- `normalizedMonomial` forms a free `K`-module basis of `LatticeQuantumTorus q Ω`
indexed by `L`. -/
noncomputable def normalizedMonomialBasis [CommRing K] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W)
    (hw : LinearMap.det (diffMap ρ γL w) ≠ 0) :
    Module.Basis L K (LatticeQuantumTorus q Ω) :=
  (monomialBasis q Ω).unitsSMul fun x ↦
    q (Multiplicative.ofAdd (rationallyDiffPhase Ω ρ γL w hw x / 2))

/-- Evaluating `normalizedMonomialBasis` at `x : L` gives `normalizedMonomial`. -/
@[simp] theorem normalizedMonomialBasis_apply [CommRing K] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L) (w : W)
    (hw : LinearMap.det (diffMap ρ γL w) ≠ 0) (x : L) :
    normalizedMonomialBasis q Ω ρ γL w hw x = normalizedMonomial q Ω ρ γL w hw x := by
  rw [normalizedMonomialBasis, Module.Basis.unitsSMul_apply, monomialBasis_apply,
    normalizedMonomial_def, Units.smul_def]

end PhaseFree

end QuantumTorus
