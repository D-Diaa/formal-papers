/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.RingTheory.Unramified.Fiber
import PaperLib.RepresentationTheory.ModPGeometricSatake.FerrandHomology

/-!
# Ferrand patching for étale algebras across Cartesian ring squares

Given a Cartesian square of commutative rings
```
  R  --> R₁
  |       |
  v       v
  R₂ --> R₀
```
with `R` Noetherian, `R → R₁` and `R₂ → R₀` surjective, and `R₂` finite over `R`,
`AlgebraicGeometry.Scheme.Hom.ferrandPatchEtale` glues any pair of étale algebras `B₁ / R₁` and
`B₂ / R₂` equipped with an `R₀`-algebra isomorphism `θ : R₀ ⊗[R₁] B₁ ≃ₐ[R₀] R₀ ⊗[R₂] B₂` to an
étale `R`-algebra `B = {(b₁, b₂) ∈ B₁ × B₂ | θ (1 ⊗ₜ b₁) = 1 ⊗ₜ b₂}` whose base changes along
`R → R₁` and `R → R₂` recover `B₁` and `B₂` compatibly with `θ`.

The proof proceeds in five stages (under standard Lean axioms):
1. Constructing the pullback `R`-subalgebra `B ≤ B₁ × B₂` and lifting `J = ker(R₂ → R₀)` uniquely
   to `I₁ = ker(R → R₁)`.
2. Proving bijectivity of the base-change maps `R₁ ⊗[R] B →ₐ[R₁] B₁` and `R₂ ⊗[R] B →ₐ[R₂] B₂`.
3. Establishing `R`-flatness of `B` via a 3-step free-resolution homology chase (`H₁ = 0`) using
   `ferrand_ring_homology_exact` and `ferrand_diff_inj_surj` from `FerrandHomology`.
4. Proving finite type (hence finite presentation over Noetherian `R`) by lifting algebra
   generators of `B₁` and `B₂`.
5. Proving formal unramifiedness via base change to residue fields `K` over `R`, splitting
   `I₁ · I₂ = 0` into `I₁ ≤ ker(R → K)` versus lifting `ker(R → K)` along the integral injection
   `R / I₂ ↪ R₂` and passing to a field quotient of `k_Q ⊗[k_P] K`.

## References

- D. Ferrand, *Conducteur, descente et pincement*, Bull. SMF 131 (2003), Thm. 2.2, used in the
  Noetherian induction step of Grothendieck's topological invariance of the small étale site.
-/

public section

open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

universe u

section FerrandSetup

variable {R R₁ R₂ R₀ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₀]
  [Algebra R R₁] [Algebra R R₂] [Algebra R R₀] [Algebra R₁ R₀] [Algebra R₂ R₀]
  [IsScalarTower R R₁ R₀] [IsScalarTower R R₂ R₀]
  {B₁ B₂ : Type u} [CommRing B₁] [Algebra R₁ B₁] [CommRing B₂] [Algebra R₂ B₂]

/-- The Ferrand pullback `R`-subalgebra of `B₁ × B₂` determined by a gluing isomorphism
`θ : R₀ ⊗[R₁] B₁ ≃ₐ[R₀] R₀ ⊗[R₂] B₂`. -/
private def ferrandSubalgebra [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)) :
    Subalgebra R (B₁ × B₂) where
  carrier := { p | θ (1 ⊗ₜ[R₁] p.1) = 1 ⊗ₜ[R₂] p.2 }
  mul_mem' {a b} ha hb := by
    change θ (1 ⊗ₜ[R₁] (a.1 * b.1)) = 1 ⊗ₜ[R₂] (a.2 * b.2)
    have h1 : (1 : R₀) ⊗ₜ[R₁] (a.1 * b.1) =
        ((1 : R₀) ⊗ₜ[R₁] a.1) * ((1 : R₀) ⊗ₜ[R₁] b.1) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have h2 : (1 : R₀) ⊗ₜ[R₂] (a.2 * b.2) =
        ((1 : R₀) ⊗ₜ[R₂] a.2) * ((1 : R₀) ⊗ₜ[R₂] b.2) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [h1, h2, map_mul, ha, hb]
  one_mem' := by
    change θ (1 ⊗ₜ[R₁] 1) = 1 ⊗ₜ[R₂] 1
    exact map_one θ
  add_mem' {a b} ha hb := by
    change θ (1 ⊗ₜ[R₁] (a.1 + b.1)) = 1 ⊗ₜ[R₂] (a.2 + b.2)
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, ha, hb]
  zero_mem' := by
    change θ (1 ⊗ₜ[R₁] 0) = 1 ⊗ₜ[R₂] 0
    rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero]
  algebraMap_mem' r := by
    change θ (1 ⊗ₜ[R₁] algebraMap R B₁ r) = 1 ⊗ₜ[R₂] algebraMap R B₂ r
    have h1 : (1 : R₀) ⊗ₜ[R₁] algebraMap R B₁ r =
        algebraMap R₀ (R₀ ⊗[R₁] B₁) (algebraMap R R₀ r) := by
      rw [IsScalarTower.algebraMap_apply R R₁ B₁, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
        ← IsScalarTower.algebraMap_apply R R₁ R₀]
      rfl
    have h2 : (1 : R₀) ⊗ₜ[R₂] algebraMap R B₂ r =
        algebraMap R₀ (R₀ ⊗[R₂] B₂) (algebraMap R R₀ r) := by
      rw [IsScalarTower.algebraMap_apply R R₂ B₂, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
        ← IsScalarTower.algebraMap_apply R R₂ R₀]
      rfl
    rw [h1, h2, AlgEquiv.commutes]

/-- First coordinate projection from `ferrandSubalgebra (R := R) θ` to `B₁`. -/
private def ferrandPi1 [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)) :
    ferrandSubalgebra (R := R) θ →ₐ[R] B₁ :=
  (AlgHom.fst R B₁ B₂).comp (ferrandSubalgebra (R := R) θ).val

/-- Second coordinate projection from `ferrandSubalgebra (R := R) θ` to `B₂`. -/
private def ferrandPi2 [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)) :
    ferrandSubalgebra (R := R) θ →ₐ[R] B₂ :=
  (AlgHom.snd R B₁ B₂).comp (ferrandSubalgebra (R := R) θ).val

/-- Canonical base change `R₁ ⊗[R] B →ₐ[R₁] B₁`. -/
private noncomputable def ferrandAlpha1 [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)) :
    (R₁ ⊗[R] ferrandSubalgebra (R := R) θ) →ₐ[R₁] B₁ :=
  Algebra.TensorProduct.lift (Algebra.ofId R₁ B₁) (ferrandPi1 (R := R) θ) (fun _ _ ↦ mul_comm _ _)

/-- Canonical base change `R₂ ⊗[R] B →ₐ[R₂] B₂`. -/
private noncomputable def ferrandAlpha2 [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)) :
    (R₂ ⊗[R] ferrandSubalgebra (R := R) θ) →ₐ[R₂] B₂ :=
  Algebra.TensorProduct.lift (Algebra.ofId R₂ B₂) (ferrandPi2 (R := R) θ) (fun _ _ ↦ mul_comm _ _)

/-- The canonical map `x ↦ 1 ⊗ₜ x : B₂ → R₀ ⊗[R₂] B₂` is surjective when `R₂ → R₀`
is surjective. -/
private lemma ferrand_tmul_R0_surj (hq₂_surj : Function.Surjective (algebraMap R₂ R₀)) :
    Function.Surjective (fun x : B₂ ↦ (1 : R₀) ⊗ₜ[R₂] x) := by
  let f : B₂ →ₗ[R₂] (R₀ ⊗[R₂] B₂) := TensorProduct.mk R₂ R₀ B₂ 1
  change Function.Surjective f
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _
  refine TensorProduct.inductionOn z (fun r₀ x ↦ ?_) (fun a b ha hb ↦ add_mem ha hb)
  obtain ⟨r₂, rfl⟩ := hq₂_surj r₀
  refine ⟨r₂ • x, ?_⟩
  change (1 : R₀) ⊗ₜ[R₂] (r₂ • x) = algebraMap R₂ R₀ r₂ ⊗ₜ[R₂] x
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- The kernel of `x ↦ 1 ⊗ₜ x : B₂ → R₀ ⊗[R₂] B₂` equals `(ker (R₂ → R₀)) • ⊤`. -/
private lemma ferrand_ker_tmul_R0 (hq₂_surj : Function.Surjective (algebraMap R₂ R₀)) :
    LinearMap.ker (TensorProduct.mk R₂ R₀ B₂ (1 : R₀)) =
      (RingHom.ker (algebraMap R₂ R₀)) • (⊤ : Submodule R₂ B₂) := by
  let J := RingHom.ker (algebraMap R₂ R₀)
  let e : (R₂ ⧸ J) ≃ₐ[R₂] R₀ :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R₂ R₀) hq₂_surj
  let eT : ((R₂ ⧸ J) ⊗[R₂] B₂) ≃ₗ[R₂] (R₀ ⊗[R₂] B₂) :=
    e.toLinearEquiv.rTensor B₂
  have hcomp : eT.toLinearMap.comp (TensorProduct.mk R₂ (R₂ ⧸ J) B₂ 1) =
      TensorProduct.mk R₂ R₀ B₂ 1 := by
    ext x
    change e 1 ⊗ₜ[R₂] x = (1 : R₀) ⊗ₜ[R₂] x
    rw [map_one]
  rw [← hcomp, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr eT.injective)]
  exact LinearMap.ker_tensorProductMk (R := R₂) (I := J) (Q := B₂)

/-- Every element of `J = ker(R₂ → R₀)` lifts uniquely to `I₁ = ker(R → R₁)` as an
`R`-linear map `J →ₗ[R] R`. -/
private noncomputable def ferrandLiftJ
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂) :
    (RingHom.ker (algebraMap R₂ R₀)) →ₗ[R] R := by
  have hex : ∀ y : RingHom.ker (algebraMap R₂ R₀),
      ∃ r : R, algebraMap R R₁ r = 0 ∧ algebraMap R R₂ r = y.1 := fun y ↦
    hpb 0 y.1 (by rw [map_zero, RingHom.mem_ker.mp y.2])
  let f : RingHom.ker (algebraMap R₂ R₀) → R := fun y ↦ Classical.choose (hex y)
  have hf1 : ∀ y, algebraMap R R₁ (f y) = 0 := fun y ↦ (Classical.choose_spec (hex y)).1
  have hf2 : ∀ y, algebraMap R R₂ (f y) = y.1 := fun y ↦ (Classical.choose_spec (hex y)).2
  exact {
    toFun := f
    map_add' := fun x y ↦ by
      apply sub_eq_zero.mp
      apply hker
      · rw [map_sub, map_add, hf1, hf1, hf1, add_zero, sub_zero]
      · rw [map_sub, map_add, hf2, hf2, hf2]; exact sub_self _
    map_smul' := fun r x ↦ by
      dsimp only [RingHom.id_apply, smul_eq_mul]
      apply sub_eq_zero.mp
      apply hker
      · rw [map_sub, map_mul, hf1, hf1, mul_zero, sub_self]
      · rw [map_sub, map_mul, hf2, hf2]
        rw [Submodule.coe_smul_of_tower, Algebra.smul_def, sub_self]
  }

omit [Algebra R R₀] [IsScalarTower R R₁ R₀] [IsScalarTower R R₂ R₀] in
private lemma ferrandLiftJ_map1
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂)
    (y : RingHom.ker (algebraMap R₂ R₀)) :
    algebraMap R R₁ (ferrandLiftJ hker hpb y) = 0 :=
  (Classical.choose_spec (hpb 0 y.1 (by rw [map_zero, RingHom.mem_ker.mp y.2]))).1

omit [Algebra R R₀] [IsScalarTower R R₁ R₀] [IsScalarTower R R₂ R₀] in
private lemma ferrandLiftJ_map2
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂)
    (y : RingHom.ker (algebraMap R₂ R₀)) :
    algebraMap R R₂ (ferrandLiftJ hker hpb y) = y.1 :=
  (Classical.choose_spec (hpb 0 y.1 (by rw [map_zero, RingHom.mem_ker.mp y.2]))).2

/-- The first projection `B → B₁` is surjective. -/
private lemma ferrand_pi1_surj [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀)) :
    Function.Surjective (ferrandPi1 (R := R) θ) := by
  intro b₁
  obtain ⟨b₂, hb₂⟩ := ferrand_tmul_R0_surj hq₂_surj (θ (1 ⊗ₜ[R₁] b₁))
  exact ⟨⟨(b₁, b₂), hb₂.symm⟩, rfl⟩

/-- Any element of `J • ⊤ ≤ B₂` embeds into `B` as `(0, z)`. -/
private lemma ferrand_mem_of_zero_left [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    {z : B₂} (hz : z ∈ (RingHom.ker (algebraMap R₂ R₀)) • (⊤ : Submodule R₂ B₂)) :
    ((0 : B₁), z) ∈ ferrandSubalgebra (R := R) θ := by
  change θ (1 ⊗ₜ[R₁] 0) = 1 ⊗ₜ[R₂] z
  rw [TensorProduct.tmul_zero, map_zero]
  rw [← ferrand_ker_tmul_R0 hq₂_surj, LinearMap.mem_ker] at hz
  exact hz.symm

/-- Decomposition lemma: every element `x ∈ B₂` can be written as an `R₂`-linear combination
of images of elements of `B` under `π₂` plus an element of `J • ⊤`. -/
private lemma ferrand_decomp_B2 [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀)) (x : B₂) :
    ∃ (n : ℕ) (u : Fin n → R₂) (c : Fin n → ferrandSubalgebra (R := R) θ) (z : B₂),
      z ∈ (RingHom.ker (algebraMap R₂ R₀)) • (⊤ : Submodule R₂ B₂) ∧
      x = (∑ i, u i • ferrandPi2 (R := R) θ (c i)) + z := by
  have hspan : ∀ t : R₀ ⊗[R₁] B₁,
      ∃ (n : ℕ) (u : Fin n → R₂) (c : Fin n → ferrandSubalgebra (R := R) θ),
        θ t = 1 ⊗ₜ[R₂] (∑ i, u i • ferrandPi2 (R := R) θ (c i)) := by
    intro t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro r₀ b₁
      obtain ⟨r₂, rfl⟩ := hq₂_surj r₀
      obtain ⟨c, hc⟩ := ferrand_pi1_surj (R := R) θ hq₂_surj b₁
      refine ⟨1, fun _ ↦ r₂, fun _ ↦ c, ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have h1 : algebraMap R₂ R₀ r₂ ⊗ₜ[R₁] b₁ =
          algebraMap R₂ R₀ r₂ • ((1 : R₀) ⊗ₜ[R₁] b₁) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, ← hc]
      change algebraMap R₂ R₀ r₂ • θ (1 ⊗ₜ[R₁] c.1.1) = 1 ⊗ₜ[R₂] (r₂ • c.1.2)
      rw [c.2, IsScalarTower.algebraMap_smul R₀, ← TensorProduct.tmul_smul]
    · rintro t₁ t₂ ⟨n₁, u₁, c₁, ht₁⟩ ⟨n₂, u₂, c₂, ht₂⟩
      refine ⟨n₁ + n₂, Fin.append u₁ u₂, Fin.append c₁ c₂, ?_⟩
      rw [map_add, ht₁, ht₂, ← TensorProduct.tmul_add, Fin.sum_univ_add]
      congr 1
      simp [Fin.append_left, Fin.append_right]
  obtain ⟨n, u, c, ht⟩ := hspan (θ.symm (1 ⊗ₜ[R₂] x))
  rw [AlgEquiv.apply_symm_apply] at ht
  refine ⟨n, u, c, x - ∑ i, u i • ferrandPi2 (R := R) θ (c i), ?_, by ring⟩
  rw [← ferrand_ker_tmul_R0 hq₂_surj, LinearMap.mem_ker]
  change (1 : R₀) ⊗ₜ[R₂] (x - ∑ i, u i • ferrandPi2 (R := R) θ (c i)) = 0
  rw [TensorProduct.tmul_sub, ht, sub_self]

/-- The kernel of `π₁ : B → B₁` equals `I₁ • ⊤`. -/
private lemma ferrand_ker_pi1 [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂) :
    LinearMap.ker (ferrandPi1 (R := R) θ).toLinearMap =
      (RingHom.ker (algebraMap R R₁)) • (⊤ : Submodule R (ferrandSubalgebra (R := R) θ)) := by
  let I₁ := RingHom.ker (algebraMap R R₁)
  let J := RingHom.ker (algebraMap R₂ R₀)
  let B := ferrandSubalgebra (R := R) θ
  let ψ := ferrandLiftJ hker hpb
  apply le_antisymm
  · intro b hb
    have hb1 : b.1.1 = 0 := hb
    have hb2 : b.1.2 ∈ J • (⊤ : Submodule R₂ B₂) := by
      rw [← ferrand_ker_tmul_R0 hq₂_surj, LinearMap.mem_ker]
      change (1 : R₀) ⊗ₜ[R₂] b.1.2 = 0
      rw [← b.2, hb1, TensorProduct.tmul_zero, map_zero]
    have hmem : ∀ y : B₂, y ∈ J • (⊤ : Submodule R₂ B₂) →
        ((0 : B₁), y) ∈ B ∧
          ∀ hB : ((0 : B₁), y) ∈ B, (⟨(0, y), hB⟩ : B) ∈ I₁ • (⊤ : Submodule R B) := by
      intro y hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro r hr w _
        refine ⟨ferrand_mem_of_zero_left (R := R) θ hq₂_surj (Submodule.smul_mem_smul hr trivial),
          fun hB ↦ ?_⟩
        obtain ⟨n, u, c, z, hz, hw⟩ := ferrand_decomp_B2 (R := R) θ hq₂_surj w
        have hsum_eq : (⟨(0, r • w), hB⟩ : B) =
            (∑ i, ψ ⟨r * u i, J.mul_mem_right (u i) hr⟩ • c i) +
              ψ ⟨r, hr⟩ •
                (⟨(0, z), ferrand_mem_of_zero_left (R := R) θ hq₂_surj hz⟩ : B) := by
          apply Subtype.ext
          apply Prod.ext
          · change ferrandPi1 (R := R) θ ⟨(0, r • w), hB⟩ =
              ferrandPi1 (R := R) θ ((∑ i, ψ ⟨r * u i, J.mul_mem_right (u i) hr⟩ • c i) +
                ψ ⟨r, hr⟩ • ⟨(0, z), ferrand_mem_of_zero_left (R := R) θ hq₂_surj hz⟩)
            rw [map_add, map_sum, map_smul]
            change (0 : B₁) = (∑ i, ferrandPi1 (R := R) θ
              (ψ ⟨r * u i, J.mul_mem_right (u i) hr⟩ • c i)) + ψ ⟨r, hr⟩ • (0 : B₁)
            rw [smul_zero, add_zero]
            symm
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R R₁ B₁,
              ferrandLiftJ_map1, map_zero, zero_mul]
          · change ferrandPi2 (R := R) θ ⟨(0, r • w), hB⟩ =
              ferrandPi2 (R := R) θ ((∑ i, ψ ⟨r * u i, J.mul_mem_right (u i) hr⟩ • c i) +
                ψ ⟨r, hr⟩ • ⟨(0, z), ferrand_mem_of_zero_left (R := R) θ hq₂_surj hz⟩)
            rw [map_add, map_sum, map_smul]
            change r • w = (∑ i, ferrandPi2 (R := R) θ
              (ψ ⟨r * u i, J.mul_mem_right (u i) hr⟩ • c i)) + ψ ⟨r, hr⟩ • z
            rw [hw, smul_add, Finset.smul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, smul_smul]
              symm
              rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R R₂ B₂,
                ferrandLiftJ_map2, ← Algebra.smul_def]
            · symm
              rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R R₂ B₂,
                ferrandLiftJ_map2, ← Algebra.smul_def]
        rw [hsum_eq]
        refine add_mem (sum_mem fun i _ ↦ ?_) ?_
        · exact Submodule.smul_mem_smul (ferrandLiftJ_map1 hker hpb _) trivial
        · exact Submodule.smul_mem_smul (ferrandLiftJ_map1 hker hpb _) trivial
      · rintro y₁ y₂ ⟨hB1, ih₁⟩ ⟨hB2, ih₂⟩
        refine ⟨by simpa using B.add_mem hB1 hB2, fun hB ↦ ?_⟩
        have heq : (⟨(0, y₁ + y₂), hB⟩ : B) =
            ⟨(0, y₁), hB1⟩ + ⟨(0, y₂), hB2⟩ := by
          apply Subtype.ext; apply Prod.ext <;> simp
        rw [heq]
        exact add_mem (ih₁ hB1) (ih₂ hB2)
    have hbeq : b = ⟨(0, b.1.2), by rw [← hb1]; exact b.2⟩ := by
      apply Subtype.ext; apply Prod.ext
      · exact hb1
      · rfl
    rw [hbeq]
    exact (hmem b.1.2 hb2).2 _
  · rw [Submodule.smul_le]
    intro r hr b _
    rw [LinearMap.mem_ker]
    change (ferrandPi1 (R := R) θ) (r • b) = 0
    rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R R₁ B₁,
      RingHom.mem_ker.mp hr, map_zero, zero_mul]

/-- Claim 2a: `ferrandAlpha1 : R₁ ⊗[R] B →ₐ[R₁] B₁` is bijective. -/
private lemma ferrand_alpha1_bijective [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hp₁_surj : Function.Surjective (algebraMap R R₁))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂) :
    Function.Bijective (ferrandAlpha1 (R := R) θ) := by
  let I₁ := RingHom.ker (algebraMap R R₁)
  let B := ferrandSubalgebra (R := R) θ
  let eR₁ : (R ⧸ I₁) ≃ₐ[R] R₁ :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R R₁) hp₁_surj
  let e1 : (R₁ ⊗[R] B) ≃ₗ[R] ((R ⧸ I₁) ⊗[R] B) := eR₁.symm.toLinearEquiv.rTensor B
  let e2 : ((R ⧸ I₁) ⊗[R] B) ≃ₗ[R] (B ⧸ (I₁ • (⊤ : Submodule R B))) :=
    TensorProduct.quotTensorEquivQuotSMul B I₁
  let e3 : (B ⧸ (I₁ • (⊤ : Submodule R B))) ≃ₗ[R]
      (B ⧸ LinearMap.ker (ferrandPi1 (R := R) θ).toLinearMap) :=
    Submodule.quotEquivOfEq _ _ (ferrand_ker_pi1 (R := R) θ hq₂_surj hker hpb).symm
  let e4 : (B ⧸ LinearMap.ker (ferrandPi1 (R := R) θ).toLinearMap) ≃ₗ[R] B₁ :=
    LinearMap.quotKerEquivOfSurjective (ferrandPi1 (R := R) θ).toLinearMap
      (ferrand_pi1_surj (R := R) θ hq₂_surj)
  let eAll : (R₁ ⊗[R] B) ≃ₗ[R] B₁ := e1 ≪≫ₗ e2 ≪≫ₗ e3 ≪≫ₗ e4
  have heq : (ferrandAlpha1 (R := R) θ : R₁ ⊗[R] B → B₁) = eAll := by
    suffices h : (ferrandAlpha1 (R := R) θ).toLinearMap.restrictScalars R = eAll.toLinearMap by
      exact funext fun x ↦ LinearMap.congr_fun h x
    refine TensorProduct.ext' fun r₁ b ↦ ?_
    obtain ⟨r, rfl⟩ := hp₁_surj r₁
    have hsymm : eR₁.symm (algebraMap R R₁ r) = Ideal.Quotient.mk I₁ r :=
      Ideal.quotientKerAlgEquivOfSurjective_symm_apply hp₁_surj r
    have hlhs : (ferrandAlpha1 (R := R) θ).toLinearMap.restrictScalars R
        (algebraMap R R₁ r ⊗ₜ[R] b) = algebraMap R₁ B₁ (algebraMap R R₁ r) * b.1.1 := rfl
    have hrhs : eAll.toLinearMap (algebraMap R R₁ r ⊗ₜ[R] b) =
        ferrandPi1 (R := R) θ (r • b) := by
      change e4 (e3 (e2 (eR₁.symm (algebraMap R R₁ r) ⊗ₜ[R] b))) = _
      rw [hsymm, TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
      rfl
    rw [hlhs, hrhs, map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R R₁ B₁]
    rfl
  rw [heq]
  exact eAll.bijective

/-- Claim 2b: `ferrandAlpha2 : R₂ ⊗[R] B →ₐ[R₂] B₂` is bijective. -/
private lemma ferrand_alpha2_bijective [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hp₁_surj : Function.Surjective (algebraMap R R₁))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂) :
    Function.Bijective (ferrandAlpha2 (R := R) θ) := by
  let B := ferrandSubalgebra (R := R) θ
  let J := RingHom.ker (algebraMap R₂ R₀)
  let e1 : (R₁ ⊗[R] B) ≃ₐ[R₁] B₁ :=
    AlgEquiv.ofBijective (ferrandAlpha1 (R := R) θ)
      (ferrand_alpha1_bijective (R := R) θ hp₁_surj hq₂_surj hker hpb)
  refine ⟨?_, ?_⟩
  · -- Injectivity of `ferrandAlpha2 θ`
    rw [injective_iff_map_eq_zero]
    intro z hz
    -- Step 1: Identify `R₀ ⊗[R] B ≃ R₀ ⊗[R₂] B₂` via `e1` and `θ`
    let e0 : (R₀ ⊗[R] B) ≃ₗ[R] (R₀ ⊗[R₂] B₂) :=
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R R₁ R₁ R₀ B).symm ≪≫ₗ
      (e1.toLinearEquiv.lTensor R₀) ≪≫ₗ
      (θ.toLinearEquiv.restrictScalars R₁)).restrictScalars R
    let q : (R₂ ⊗[R] B) →ₗ[R] (R₀ ⊗[R] B) :=
      (Algebra.linearMap R₂ R₀).restrictScalars R |>.rTensor B
    have he0_q : ∀ w : R₂ ⊗[R] B, e0 (q w) = 1 ⊗ₜ[R₂] (ferrandAlpha2 (R := R) θ w) := by
      intro w
      refine TensorProduct.inductionOn w (fun r₂ b ↦ ?_) (fun a c ha hc ↦ by
        simp only [map_add, TensorProduct.tmul_add, ha, hc])
      have h1 : q (r₂ ⊗ₜ[R] b) = algebraMap R₂ R₀ r₂ ⊗ₜ[R] b := rfl
      rw [h1]
      have h2 : e0 (algebraMap R₂ R₀ r₂ ⊗ₜ[R] b) =
          θ (algebraMap R₂ R₀ r₂ ⊗ₜ[R₁] e1 (1 ⊗ₜ[R] b)) := by
        simp [e0, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
      rw [h2]
      have he1_b : e1 (1 ⊗ₜ[R] b) = b.1.1 := by
        change algebraMap R₁ B₁ 1 * b.1.1 = b.1.1
        rw [map_one, one_mul]
      have ha2_b : ferrandAlpha2 (R := R) θ (r₂ ⊗ₜ[R] b) = r₂ • b.1.2 := by
        change algebraMap R₂ B₂ r₂ * b.1.2 = r₂ • b.1.2
        rw [Algebra.smul_def]
      rw [he1_b, ha2_b]
      have hsm : algebraMap R₂ R₀ r₂ ⊗ₜ[R₁] b.1.1 =
          algebraMap R₂ R₀ r₂ • ((1 : R₀) ⊗ₜ[R₁] b.1.1) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm, map_smul, b.2, IsScalarTower.algebraMap_smul R₀, ← TensorProduct.tmul_smul]
    have hqz : q z = 0 := e0.injective (by rw [he0_q, hz, TensorProduct.tmul_zero, map_zero])
    -- Step 2: Right exactness of `J → R₂ → R₀ → 0` tensored with `B`
    let g_sub : ↥(J.restrictScalars R) →ₗ[R] R₂ := (J.restrictScalars R).subtype
    let f_alg : R₂ →ₗ[R] R₀ := (Algebra.linearMap R₂ R₀).restrictScalars R
    have hexact : Function.Exact g_sub f_alg := by
      rw [LinearMap.exact_iff]
      ext x
      simp [g_sub, f_alg, J, LinearMap.mem_ker]
    have hrt : Function.Exact (g_sub.rTensor B) q := rTensor_exact B hexact hq₂_surj
    obtain ⟨w, hw⟩ : z ∈ LinearMap.range (g_sub.rTensor B) := by
      rw [hrt.linearMap_ker_eq.symm]
      exact hqz
    -- Step 3: Contract `J ⊗[R] B → B` via `ferrandLiftJ`
    let ψ := ferrandLiftJ hker hpb
    let ψ_sub : (J.restrictScalars R) →ₗ[R] R := {
      toFun := fun y ↦ ψ ⟨y.1, y.2⟩
      map_add' := fun x y ↦ ψ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun r x ↦ ψ.map_smul r ⟨x.1, x.2⟩
    }
    let Φ : ((J.restrictScalars R) ⊗[R] B) →ₗ[R] B :=
      TensorProduct.lift (LinearMap.lsmul R B |>.comp ψ_sub)
    have hidA : ∀ t : (J.restrictScalars R) ⊗[R] B,
        g_sub.rTensor B t = 1 ⊗ₜ[R] Φ t := fun t ↦ by
      refine TensorProduct.inductionOn t (fun y b ↦ ?_) (fun a c ha hc ↦ by
        simp only [map_add, TensorProduct.tmul_add, ha, hc])
      change y.1 ⊗ₜ[R] b = (1 : R₂) ⊗ₜ[R] (ψ ⟨y.1, y.2⟩ • b)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
        ferrandLiftJ_map2]
    have hidB1 : ∀ t : (J.restrictScalars R) ⊗[R] B, (Φ t).1.1 = 0 := fun t ↦ by
      refine TensorProduct.inductionOn t (fun y b ↦ ?_) (fun a c ha hc ↦ by
        rw [map_add]; exact (add_zero (0 : B₁)).symm ▸ congrArg₂ (· + ·) ha hc)
      have hΦ : Φ (y ⊗ₜ[R] b) = ψ ⟨y.1, y.2⟩ • b := rfl
      rw [hΦ]
      change ψ ⟨y.1, y.2⟩ • b.1.1 = 0
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R R₁ B₁, ferrandLiftJ_map1,
        map_zero, zero_mul]
    have hidB2 : ∀ t : (J.restrictScalars R) ⊗[R] B,
        (Φ t).1.2 = ferrandAlpha2 (R := R) θ (g_sub.rTensor B t) := fun t ↦ by
      refine TensorProduct.inductionOn t (fun y b ↦ ?_) (fun a c ha hc ↦ by
        rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) ha hc)
      have hΦ : Φ (y ⊗ₜ[R] b) = ψ ⟨y.1, y.2⟩ • b := rfl
      rw [hΦ]
      change ψ ⟨y.1, y.2⟩ • b.1.2 = algebraMap R₂ B₂ y.1 * b.1.2
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R R₂ B₂, ferrandLiftJ_map2]
    have hΦw : Φ w = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · exact hidB1 w
      · rw [hidB2 w, hw, hz]; rfl
    rw [← hw, hidA w, hΦw, TensorProduct.tmul_zero]
  · -- Surjectivity of `ferrandAlpha2 θ`
    intro x
    obtain ⟨n, u, c, z, hz, hx⟩ := ferrand_decomp_B2 (R := R) θ hq₂_surj x
    refine ⟨(∑ i, u i ⊗ₜ[R] c i) +
      1 ⊗ₜ[R] ⟨(0, z), ferrand_mem_of_zero_left (R := R) θ hq₂_surj hz⟩, ?_⟩
    rw [map_add, map_sum, hx]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change algebraMap R₂ B₂ (u i) * (c i).1.2 = u i • (c i).1.2
      rw [Algebra.smul_def]
    · change algebraMap R₂ B₂ 1 * z = z
      rw [map_one, one_mul]

end FerrandSetup

/-! ### Flatness of the Ferrand pullback -/

section FerrandFlatProof

variable {R R₁ R₂ R₀ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₀]
  [Algebra R R₁] [Algebra R R₂] [Algebra R R₀] [Algebra R₁ R₀] [Algebra R₂ R₀]
  [IsScalarTower R R₁ R₀] [IsScalarTower R R₂ R₀]
  {B₁ B₂ : Type u} [CommRing B₁] [Algebra R₁ B₁] [CommRing B₂] [Algebra R₂ B₂]

/-- Flat base-change identification `M ⊗_S H(S ⊗_R C) ≃ H(M ⊗_R C)` for a 3-term complex. -/
private lemma ferrand_buildE
    {S : Type u} [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Flat S M]
    {A C D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D]
    (g : A →ₗ[R] C) (f : C →ₗ[R] D) (hfg : f.comp g = 0) :
    let eC := TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M C
    let gM := TensorProduct.AlgebraTensorModule.lTensor S M g
    let fM := TensorProduct.AlgebraTensorModule.lTensor S M f
    ∃ E : (M ⊗[S] complexHomology (g.baseChange S) (f.baseChange S)) ≃ₗ[S]
        complexHomology gM fM,
      ∀ (m : M) (c : LinearMap.ker (f.baseChange S)),
        E (m ⊗ₜ[S] Submodule.Quotient.mk c) = Submodule.Quotient.mk
          ⟨eC (m ⊗ₜ[S] c.1), by
            rw [LinearMap.mem_ker]
            have hcomm : ∀ y : M ⊗[S] (S ⊗[R] C),
                fM (eC y) = TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M D
                  (((f.baseChange S).lTensor M) y) := fun y ↦ by
              refine TensorProduct.inductionOn y (fun m' t ↦ ?_) (fun a b ha hb ↦ by
                simp only [map_add, ha, hb])
              refine TensorProduct.inductionOn t (fun s' c' ↦ rfl) (fun a b ha hb ↦ by
                simp only [TensorProduct.tmul_add, map_add, ha, hb])
            rw [hcomm]
            change TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M D
              (m ⊗ₜ[S] f.baseChange S c.1) = 0
            rw [LinearMap.mem_ker.mp c.2, TensorProduct.tmul_zero, map_zero]⟩ := by
  intro eC gM fM
  let eA := TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M A
  let eD := TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M D
  have hfgS : (f.baseChange S).comp (g.baseChange S) = 0 := by
    rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_zero]
  let eH := homologyLTensorEquiv M (g.baseChange S) (f.baseChange S) hfgS
  have hcomm_f : ∀ y, fM (eC y) = eD (((f.baseChange S).lTensor M) y) := fun y ↦ by
    refine TensorProduct.inductionOn y (fun m' t ↦ ?_) (fun a b ha hb ↦ by
      simp only [map_add, ha, hb])
    refine TensorProduct.inductionOn t (fun s' c' ↦ rfl) (fun a b ha hb ↦ by
      simp only [TensorProduct.tmul_add, map_add, ha, hb])
  have hcomm_g : ∀ y, gM (eA y) = eC (((g.baseChange S).lTensor M) y) := fun y ↦ by
    refine TensorProduct.inductionOn y (fun m' t ↦ ?_) (fun a b ha hb ↦ by
      simp only [map_add, ha, hb])
    refine TensorProduct.inductionOn t (fun s' a' ↦ rfl) (fun a b ha hb ↦ by
      simp only [TensorProduct.tmul_add, map_add, ha, hb])
  have hkerC : Submodule.map eC.toLinearMap (LinearMap.ker ((f.baseChange S).lTensor M)) =
      LinearMap.ker fM := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [LinearEquiv.coe_coe, hcomm_f, hy, map_zero]
    · intro hx
      refine ⟨eC.symm x, ?_, eC.apply_symm_apply x⟩
      apply eD.injective
      rw [← hcomm_f, eC.apply_symm_apply, hx, map_zero]
  let eK : LinearMap.ker ((f.baseChange S).lTensor M) ≃ₗ[S] LinearMap.ker fM :=
    LinearEquiv.ofLinearMap
      (LinearMap.codRestrict _ (eC.toLinearMap.comp (LinearMap.ker _).subtype) fun ⟨y, hy⟩ ↦ by
        rw [← hkerC]; exact ⟨y, hy, rfl⟩)
      (LinearMap.codRestrict _ (eC.symm.toLinearMap.comp (LinearMap.ker _).subtype)
        fun ⟨x, hx⟩ ↦ by rw [← hkerC] at hx; obtain ⟨y, hy, rfl⟩ := hx; simpa using hy)
      (by ext ⟨x, hx⟩; simp) (by ext ⟨y, hy⟩; simp)
  have hmapB : Submodule.map eK.toLinearMap
      (complexBoundaries ((g.baseChange S).lTensor M) ((f.baseChange S).lTensor M)) =
      complexBoundaries gM fM := by
    ext ⟨x, hx⟩
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨y, hy⟩, hy_mem, hxy⟩
      obtain ⟨a, ha⟩ : y ∈ LinearMap.range ((g.baseChange S).lTensor M) := hy_mem
      have hval : eC y = x := congrArg Subtype.val hxy
      exact ⟨eA a, (hcomm_g a).trans (by rw [ha, hval]; rfl)⟩
    · intro hx_mem
      obtain ⟨a, ha⟩ : x ∈ LinearMap.range gM := hx_mem
      refine ⟨eK.symm ⟨x, hx⟩, ?_, eK.apply_symm_apply _⟩
      refine ⟨eA.symm a, ?_⟩
      apply eC.injective
      rw [← hcomm_g, eA.apply_symm_apply, ha]
      change x = eC (eC.symm x)
      exact (eC.apply_symm_apply x).symm
  refine ⟨eH.trans (Submodule.Quotient.equiv _ _ eK hmapB), fun m c ↦ ?_⟩
  rw [LinearEquiv.trans_apply, homologyLTensorEquiv_tmul]
  rfl

/-- First transition map `B₁ →ₗ[R] (R₀ ⊗[R₂] B₂)` in the Ferrand patching sequence. -/
private def ferrandQ1 [Algebra R B₁] [IsScalarTower R R₁ B₁]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)) : B₁ →ₗ[R] (R₀ ⊗[R₂] B₂) :=
  (θ.toLinearMap.restrictScalars R).comp
    ((Algebra.TensorProduct.includeRight (R := R₁) (A := R₀)
      (B := B₁)).toLinearMap.restrictScalars R)

/-- Second transition map `B₂ →ₗ[R] (R₀ ⊗[R₂] B₂)` in the Ferrand patching sequence. -/
private def ferrandQ2 [Algebra R B₂] [IsScalarTower R R₂ B₂] :
    B₂ →ₗ[R] (R₀ ⊗[R₂] B₂) :=
  (Algebra.TensorProduct.includeRight (R := R₂) (A := R₀) (B := B₂)).toLinearMap.restrictScalars R

/-- Short exactness of `0 → B ⊗_R M → (B₁ ⊗_R M) × (B₂ ⊗_R M) → B₀ ⊗_R M` for flat `M`. -/
private lemma ferrand_ses_rTensor [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Flat R M] :
    Function.Injective
      (((ferrandPi1 (R := R) θ).toLinearMap.rTensor M).prod
        ((ferrandPi2 (R := R) θ).toLinearMap.rTensor M)) ∧
    Function.Exact
      (((ferrandPi1 (R := R) θ).toLinearMap.rTensor M).prod
        ((ferrandPi2 (R := R) θ).toLinearMap.rTensor M))
      (((ferrandQ1 (R := R) θ).rTensor M).coprod
        (-((ferrandQ2 (R := R) (R₀ := R₀) (R₂ := R₂) (B₂ := B₂)).rTensor M))) := by
  let B := ferrandSubalgebra (R := R) θ
  let B₀ := R₀ ⊗[R₂] B₂
  let p₁B : B →ₗ[R] B₁ := (ferrandPi1 (R := R) θ).toLinearMap
  let p₂B : B →ₗ[R] B₂ := (ferrandPi2 (R := R) θ).toLinearMap
  let q₁B : B₁ →ₗ[R] B₀ := ferrandQ1 (R := R) θ
  let q₂B : B₂ →ₗ[R] B₀ := ferrandQ2 (R := R) (R₀ := R₀)
  have hq₂B_surj : Function.Surjective q₂B := ferrand_tmul_R0_surj hq₂_surj
  let ιB : B →ₗ[R] (B₁ × B₂) := p₁B.prod p₂B
  let πB : (B₁ × B₂) →ₗ[R] B₀ := q₁B.coprod (-q₂B)
  have hιB_inj : Function.Injective ιB := fun a b hab ↦
    Subtype.ext (Prod.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab))
  have hπB_surj : Function.Surjective πB := fun b₀ ↦ by
    obtain ⟨b₂, hb₂⟩ := hq₂B_surj (-b₀)
    exact ⟨(0, b₂), by simp [πB, hb₂]⟩
  have hex_B : Function.Exact ιB πB := by
    rw [LinearMap.exact_iff]
    ext ⟨b₁, b₂⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, πB, ιB, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.prod_apply, p₁B, p₂B, q₁B, q₂B, ferrandQ1, ferrandQ2]
    constructor
    · intro h
      have h' : θ (1 ⊗ₜ[R₁] b₁) = 1 ⊗ₜ[R₂] b₂ :=
        sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)
      exact ⟨⟨(b₁, b₂), h'⟩, rfl⟩
    · rintro ⟨b, hb⟩
      have h1 : b.1.1 = b₁ := congrArg Prod.fst hb
      have h2 : b.1.2 = b₂ := congrArg Prod.snd hb
      rw [← h1, ← h2]
      change θ (1 ⊗ₜ[R₁] b.1.1) + -(1 ⊗ₜ[R₂] b.1.2) = 0
      rw [b.2, add_neg_cancel]
  let eP : ((B₁ × B₂) ⊗[R] M) ≃ₗ[R] ((B₁ ⊗[R] M) × (B₂ ⊗[R] M)) :=
    TensorProduct.prodLeft R R B₁ B₂ M
  have hi : (p₁B.rTensor M).prod (p₂B.rTensor M) = eP.toLinearMap.comp (ιB.rTensor M) := by
    refine TensorProduct.ext' fun b m ↦ ?_
    apply Prod.ext <;> rfl
  have hp : ((q₁B.rTensor M).coprod (-(q₂B.rTensor M))).comp eP.toLinearMap = πB.rTensor M := by
    refine TensorProduct.ext' fun ⟨b₁, b₂⟩ m ↦ ?_
    change q₁B b₁ ⊗ₜ[R] m + -(q₂B b₂ ⊗ₜ[R] m) = (q₁B b₁ + -q₂B b₂) ⊗ₜ[R] m
    rw [TensorProduct.add_tmul, TensorProduct.neg_tmul]
  refine ⟨?_, ?_⟩
  · rw [hi]
    exact eP.injective.comp (Module.Flat.rTensor_preserves_injective_linearMap ιB hιB_inj)
  · rw [LinearMap.exact_iff]
    ext z
    rw [← eP.apply_symm_apply z, LinearMap.mem_ker]
    have h1 : ((q₁B.rTensor M).coprod (-(q₂B.rTensor M))) (eP (eP.symm z)) =
        (πB.rTensor M) (eP.symm z) := LinearMap.congr_fun hp (eP.symm z)
    rw [h1, ← LinearMap.mem_ker, (rTensor_exact M hex_B hπB_surj).linearMap_ker_eq,
      LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, by rw [hi, LinearMap.comp_apply, hw]; rfl⟩
    · rintro ⟨w, hw⟩
      rw [hi, LinearMap.comp_apply] at hw
      exact ⟨w, eP.injective hw⟩

/-- Naturality of `ferrand_buildE` along any semilinear map `q : M₁ →ₗ[R] M₀` between atomic
module types (avoiding heavy `isDefEq` on nested tensor products). -/
private lemma ferrand_homology_comm_single
    {S₁ S₀ M₁ M₀ : Type u} [CommRing S₁] [CommRing S₀]
    [Algebra R S₁] [Algebra R S₀] [Algebra S₁ S₀] [IsScalarTower R S₁ S₀]
    [AddCommGroup M₁] [Module R M₁] [Module S₁ M₁] [IsScalarTower R S₁ M₁]
    [AddCommGroup M₀] [Module R M₀] [Module S₀ M₀] [IsScalarTower R S₀ M₀]
    (q : M₁ →ₗ[R] M₀) (hq : ∀ (s₁ : S₁) (m₁ : M₁), q (s₁ • m₁) = algebraMap S₁ S₀ s₁ • q m₁)
    {FA FB FC : Type u} [AddCommGroup FA] [Module R FA] [AddCommGroup FB] [Module R FB]
    [AddCommGroup FC] [Module R FC]
    (dA : FA →ₗ[R] FB) (dB : FB →ₗ[R] FC)
    (E₁ : (M₁ ⊗[S₁] complexHomology (dA.baseChange S₁) (dB.baseChange S₁)) ≃ₗ[S₁]
      complexHomology (TensorProduct.AlgebraTensorModule.lTensor S₁ M₁ dA)
        (TensorProduct.AlgebraTensorModule.lTensor S₁ M₁ dB))
    (hE₁ : ∀ (m : M₁) (c : LinearMap.ker (dB.baseChange S₁)),
      ∃ h, E₁ (m ⊗ₜ[S₁] Submodule.Quotient.mk c) = Submodule.Quotient.mk
        ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange R S₁ S₁ M₁ FB (m ⊗ₜ[S₁] c.1), h⟩)
    (E₀ : (M₀ ⊗[S₀] complexHomology (dA.baseChange S₀) (dB.baseChange S₀)) ≃ₗ[S₀]
      complexHomology (TensorProduct.AlgebraTensorModule.lTensor S₀ M₀ dA)
        (TensorProduct.AlgebraTensorModule.lTensor S₀ M₀ dB))
    (hE₀ : ∀ (m : M₀) (c : LinearMap.ker (dB.baseChange S₀)),
      ∃ h, E₀ (m ⊗ₜ[S₀] Submodule.Quotient.mk c) = Submodule.Quotient.mk
        ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange R S₀ S₀ M₀ FB (m ⊗ₜ[S₀] c.1), h⟩)
    (g : (M₁ ⊗[S₁] complexHomology (dA.baseChange S₁) (dB.baseChange S₁)) →+
      (M₀ ⊗[S₀] complexHomology (dA.baseChange S₀) (dB.baseChange S₀)))
    (hg : ∀ (m₁ : M₁) (t₁ : complexHomology (dA.baseChange S₁) (dB.baseChange S₁)),
      g (m₁ ⊗ₜ[S₁] t₁) = q m₁ ⊗ₜ[S₀] homologyBaseChangeMap (S := S₁) (T := S₀) dA dB t₁)
    (u : M₁ ⊗[S₁] complexHomology (dA.baseChange S₁) (dB.baseChange S₁)) :
    homologyRTensorMap (S₁ := S₁) (S₀ := S₀) q dA dB (E₁ u) = E₀ (g u) := by
  have hnat : ∀ (m₁ : M₁) (t₁ : S₁ ⊗[R] FB),
      q.rTensor FB (TensorProduct.AlgebraTensorModule.cancelBaseChange R S₁ S₁ M₁ FB
        (m₁ ⊗ₜ[S₁] t₁)) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S₀ S₀ M₀ FB
        (q m₁ ⊗ₜ[S₀] ((Algebra.linearMap S₁ S₀).restrictScalars R).rTensor FB t₁) := by
    intro m₁ t₁
    refine TensorProduct.inductionOn t₁ (fun s₁ x ↦ ?_) (fun a c ha hc ↦ by
      simp only [TensorProduct.tmul_add, map_add, ha, hc])
    change q (s₁ • m₁) ⊗ₜ[R] x = (algebraMap S₁ S₀ s₁ • q m₁) ⊗ₜ[R] x
    rw [hq]
  refine TensorProduct.inductionOn u (fun m₁ t₁ ↦ ?_) (fun a c ha hc ↦ by
    simp only [map_add, ha, hc])
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ t₁
  obtain ⟨_, h1⟩ := hE₁ m₁ c
  rw [h1, hg, homologyRTensorMap_mk, homologyBaseChangeMap_mk]
  obtain ⟨_, h0⟩ := hE₀ (q m₁) _
  rw [h0]
  congr 1; apply Subtype.ext; exact hnat m₁ c.1

/-- Abstract transfer of difference-map injectivity and surjectivity across additive equivalences
(keeps heavy tensor/homology types out of tactic unification). -/
private lemma addEquiv_diff_transfer
    {U₁ U₂ U₀ V₁ V₂ V₀ : Type u}
    [AddCommGroup U₁] [AddCommGroup U₂] [AddCommGroup U₀]
    [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₀]
    (E₁ : U₁ ≃+ V₁) (E₂ : U₂ ≃+ V₂) (E₀ : U₀ ≃+ V₀)
    (g₁ : U₁ → U₀) (g₂ : U₂ → U₀) (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (q₁ : V₁ → V₀) (q₂ : V₂ → V₀)
    (hc₁ : ∀ u, q₁ (E₁ u) = E₀ (g₁ u)) (hc₂ : ∀ v, q₂ (E₂ v) = E₀ (g₂ v))
    {P : Prop}
    (hinj : Function.Injective (fun p : U₁ × U₂ ↦ g₁ p.1 - g₂ p.2))
    (hsurj_imp : P → Function.Surjective (fun p : U₁ × U₂ ↦ g₁ p.1 - g₂ p.2)) :
    (∀ x₁ x₂, q₁ x₁ = q₂ x₂ → x₁ = 0 ∧ x₂ = 0) ∧
    (P → ∀ z₀, ∃ u₁ u₂, q₁ u₁ - q₂ u₂ = z₀) := by
  refine ⟨fun x₁ x₂ hq ↦ ?_, fun hP z₀ ↦ ?_⟩
  · have huv : (E₁.symm x₁, E₂.symm x₂) = (0, 0) := by
      apply hinj
      dsimp only
      rw [hg₁0, hg₂0, sub_self]
      apply E₀.injective
      rw [map_sub, map_zero, ← hc₁, ← hc₂, E₁.apply_symm_apply, E₂.apply_symm_apply, sub_eq_zero]
      exact hq
    exact ⟨by simpa using congrArg E₁ (Prod.mk.inj huv).1,
      by simpa using congrArg E₂ (Prod.mk.inj huv).2⟩
  · obtain ⟨⟨u₁, u₂⟩, hu⟩ := hsurj_imp hP (E₀.symm z₀)
    dsimp only at hu
    exact ⟨E₁ u₁, E₂ u₂, by rw [hc₁, hc₂, ← map_sub, hu, E₀.apply_symm_apply]⟩

/-- Transfers injectivity / surjectivity of the ring-level homology difference map to the
`B₁, B₂, B₀` homology difference map for a single pair `(dA, dB)`. -/
private lemma ferrand_homology_inj_surj [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    [Module.Flat R₁ B₁] [Module.Flat R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    {FA FB FC : Type u} [AddCommGroup FA] [Module R FA] [AddCommGroup FB] [Module R FB]
    [AddCommGroup FC] [Module R FC]
    (dA : FA →ₗ[R] FB) (dB : FB →ₗ[R] FC) (hdBA : dB.comp dA = 0)
    (hR_inj : Function.Injective (fun p :
      complexHomology (dA.baseChange R₁) (dB.baseChange R₁) ×
      complexHomology (dA.baseChange R₂) (dB.baseChange R₂) ↦
      homologyBaseChangeMap (S := R₁) (T := R₀) dA dB p.1 -
      homologyBaseChangeMap (S := R₂) (T := R₀) dA dB p.2)) :
    let q1H := homologyRTensorMap (S₁ := R₁) (S₀ := R₀) (ferrandQ1 (R := R) θ) dA dB
    let q2H := homologyRTensorMap (S₁ := R₂) (S₀ := R₀) (ferrandQ2 (R := R) (R₀ := R₀)) dA dB
    (∀ x₁ x₂, q1H x₁ = q2H x₂ → x₁ = 0 ∧ x₂ = 0) ∧
    (Function.Surjective (fun p :
      complexHomology (dA.baseChange R₁) (dB.baseChange R₁) ×
      complexHomology (dA.baseChange R₂) (dB.baseChange R₂) ↦
      homologyBaseChangeMap (S := R₁) (T := R₀) dA dB p.1 -
      homologyBaseChangeMap (S := R₂) (T := R₀) dA dB p.2) →
      ∀ z₀, ∃ u₁ u₂, q1H u₁ - q2H u₂ = z₀) := by
  intro q1H q2H
  let B₀ := R₀ ⊗[R₂] B₂
  let h1 := homologyBaseChangeMap (S := R₁) (T := R₀) dA dB
  let h2 := homologyBaseChangeMap (S := R₂) (T := R₀) dA dB
  have hdiff := ferrand_diff_inj_surj hq₂_surj θ h1 h2 hR_inj
  obtain ⟨E1, hE1⟩ := ferrand_buildE (S := R₁) B₁ dA dB hdBA
  obtain ⟨E2, hE2⟩ := ferrand_buildE (S := R₂) B₂ dA dB hdBA
  obtain ⟨E0, hE0⟩ := ferrand_buildE (S := R₀) B₀ dA dB hdBA
  have hq1_smul : ∀ (r₁ : R₁) (b₁ : B₁),
      ferrandQ1 (R := R) θ (r₁ • b₁) = algebraMap R₁ R₀ r₁ • ferrandQ1 (R := R) θ b₁ := by
    intro r₁ b₁
    change θ (1 ⊗ₜ[R₁] (r₁ • b₁)) = algebraMap R₁ R₀ r₁ • θ (1 ⊗ₜ[R₁] b₁)
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul R₀ r₁ ((1 : R₀) ⊗ₜ[R₁] b₁),
      map_smul]
  have hq2_smul : ∀ (r₂ : R₂) (b₂ : B₂),
      ferrandQ2 (R := R) (R₀ := R₀) (R₂ := R₂) (r₂ • b₂) =
        algebraMap R₂ R₀ r₂ • ferrandQ2 (R := R) (R₀ := R₀) (R₂ := R₂) b₂ := by
    intro r₂ b₂
    change (1 : R₀) ⊗ₜ[R₂] (r₂ • b₂) = algebraMap R₂ R₀ r₂ • ((1 : R₀) ⊗ₜ[R₂] b₂)
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul R₀ r₂ ((1 : R₀) ⊗ₜ[R₂] b₂)]
  have hcomm1 : ∀ u, q1H (E1 u) = E0 (ferrandMap1 θ h1 u) :=
    ferrand_homology_comm_single (S₁ := R₁) (S₀ := R₀) (ferrandQ1 (R := R) θ) hq1_smul dA dB E1
      (fun m c ↦ ⟨_, hE1 m c⟩) E0 (fun m c ↦ ⟨_, hE0 m c⟩) (ferrandMap1 θ h1).toAddMonoidHom
      (fun m t ↦ by change ferrandMap1 θ h1 (m ⊗ₜ[R₁] t) = _; rw [ferrandMap1_tmul]; rfl)
  have hcomm2 : ∀ v, q2H (E2 v) = E0 (ferrandMap2 (B₂ := B₂) h2 v) :=
    ferrand_homology_comm_single (S₁ := R₂) (S₀ := R₀)
      (ferrandQ2 (R := R) (R₀ := R₀) (R₂ := R₂)) hq2_smul dA dB E2
      (fun m c ↦ ⟨_, hE2 m c⟩) E0 (fun m c ↦ ⟨_, hE0 m c⟩)
      (ferrandMap2 (B₂ := B₂) h2).toAddMonoidHom
      (fun m t ↦ by
        change ferrandMap2 (B₂ := B₂) h2 (m ⊗ₜ[R₂] t) = _
        rw [ferrandMap2_tmul]
        rfl)
  exact addEquiv_diff_transfer E1.toAddEquiv E2.toAddEquiv E0.toAddEquiv
    (ferrandMap1 θ h1) (ferrandMap2 (B₂ := B₂) h2) (map_zero _) (map_zero _)
    q1H q2H hcomm1 hcomm2 hdiff.1 hdiff.2

omit [Algebra R₁ R₀] [Algebra R₂ R₀] [IsScalarTower R R₁ R₀] [IsScalarTower R R₂ R₀] in
/-- Abstract diagram chase on atomic modules `M, M₁, M₂, M₀` yielding exactness of `M ⊗_R -` at
`F₁`. -/
private lemma ferrand_flat_chase
    {M M₁ M₂ M₀ : Type u}
    [AddCommGroup M] [Module R M]
    [AddCommGroup M₁] [Module R M₁] [Module R₁ M₁] [IsScalarTower R R₁ M₁]
    [AddCommGroup M₂] [Module R M₂] [Module R₂ M₂] [IsScalarTower R R₂ M₂]
    [AddCommGroup M₀] [Module R M₀] [Module R₀ M₀] [IsScalarTower R R₀ M₀]
    (p₁M : M →ₗ[R] M₁) (p₂M : M →ₗ[R] M₂) (q₁M : M₁ →ₗ[R] M₀) (q₂M : M₂ →ₗ[R] M₀)
    (hcomp : q₁M.comp p₁M = q₂M.comp p₂M) (hq₂M_surj : Function.Surjective q₂M)
    {F₃ F₂ F₁ F₀ : Type u}
    [AddCommGroup F₃] [Module R F₃] [AddCommGroup F₂] [Module R F₂]
    [AddCommGroup F₁] [Module R F₁] [AddCommGroup F₀] [Module R F₀]
    (d₃ : F₃ →ₗ[R] F₂) (d₂ : F₂ →ₗ[R] F₁) (d₁ : F₁ →ₗ[R] F₀) (hd23 : d₂.comp d₃ = 0)
    (hF1_inj : Function.Injective ((p₁M.rTensor F₁).prod (p₂M.rTensor F₁)))
    (hF2_ex : Function.Exact ((p₁M.rTensor F₂).prod (p₂M.rTensor F₂))
      ((q₁M.rTensor F₂).coprod (-(q₂M.rTensor F₂))))
    (hH1_inj : ∀ x₁ x₂,
      homologyRTensorMap (S₁ := R₁) (S₀ := R₀) q₁M d₂ d₁ x₁ =
        homologyRTensorMap (S₁ := R₂) (S₀ := R₀) q₂M d₂ d₁ x₂ → x₁ = 0 ∧ x₂ = 0)
    (hH2_surj : ∀ z₀, ∃ u₁ u₂,
      homologyRTensorMap (S₁ := R₁) (S₀ := R₀) q₁M d₃ d₂ u₁ -
        homologyRTensorMap (S₁ := R₂) (S₀ := R₀) q₂M d₃ d₂ u₂ = z₀) :
    ∀ x ∈ LinearMap.ker (d₁.lTensor M), x ∈ LinearMap.range (d₂.lTensor M) := by
  intro x hx
  let x₁ : LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor R₁ M₁ d₁) :=
    ⟨p₁M.rTensor F₁ x, by
      rw [LinearMap.mem_ker]
      change d₁.lTensor M₁ (p₁M.rTensor F₁ x) = 0
      rw [lTensor_rTensor_apply, LinearMap.mem_ker.mp hx, map_zero]⟩
  let x₂ : LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor R₂ M₂ d₁) :=
    ⟨p₂M.rTensor F₁ x, by
      rw [LinearMap.mem_ker]
      change d₁.lTensor M₂ (p₂M.rTensor F₁ x) = 0
      rw [lTensor_rTensor_apply, LinearMap.mem_ker.mp hx, map_zero]⟩
  have hq_eq : q₁M.rTensor F₁ x₁.1 = q₂M.rTensor F₁ x₂.1 := by
    change (q₁M.rTensor F₁) ((p₁M.rTensor F₁) x) = (q₂M.rTensor F₁) ((p₂M.rTensor F₁) x)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, hcomp]
  have ⟨hx1_zero, hx2_zero⟩ := hH1_inj (Submodule.Quotient.mk x₁) (Submodule.Quotient.mk x₂) (by
    rw [homologyRTensorMap_mk, homologyRTensorMap_mk]
    congr 1; apply Subtype.ext; exact hq_eq)
  have hx1_bd : x₁.1 ∈ LinearMap.range (d₂.lTensor M₁) := by
    have hmem' := (Submodule.Quotient.mk_eq_zero _).mp hx1_zero
    exact hmem'
  have hx2_bd : x₂.1 ∈ LinearMap.range (d₂.lTensor M₂) := by
    have hmem' := (Submodule.Quotient.mk_eq_zero _).mp hx2_zero
    exact hmem'
  obtain ⟨y₁, hy₁⟩ := hx1_bd
  obtain ⟨y₂, hy₂⟩ := hx2_bd
  let z0 : LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor R₀ M₀ d₂) :=
    ⟨q₁M.rTensor F₂ y₁ - q₂M.rTensor F₂ y₂, by
      rw [LinearMap.mem_ker]
      change d₂.lTensor M₀ (q₁M.rTensor F₂ y₁ - q₂M.rTensor F₂ y₂) = 0
      rw [map_sub, lTensor_rTensor_apply, lTensor_rTensor_apply, hy₁, hy₂, hq_eq, sub_self]⟩
  obtain ⟨u₁_q, u₂_q, hu_eq⟩ := hH2_surj (Submodule.Quotient.mk z0)
  obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁_q
  obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂_q
  have hu1_ker : d₂.lTensor M₁ u₁.1 = 0 := LinearMap.mem_ker.mp u₁.2
  have hu2_ker : d₂.lTensor M₂ u₂.1 = 0 := LinearMap.mem_ker.mp u₂.2
  have hdiff_z : z0.1 - (q₁M.rTensor F₂ u₁.1 - q₂M.rTensor F₂ u₂.1) ∈
      LinearMap.range (d₃.lTensor M₀) := by
    have hsub : Submodule.Quotient.mk z0 -
        (homologyRTensorMap (S₁ := R₁) (S₀ := R₀) q₁M d₃ d₂ (Submodule.Quotient.mk u₁) -
         homologyRTensorMap (S₁ := R₂) (S₀ := R₀) q₂M d₃ d₂ (Submodule.Quotient.mk u₂)) = 0 := by
      rw [hu_eq, sub_self]
    rw [homologyRTensorMap_mk, homologyRTensorMap_mk, ← Submodule.mkQ_apply,
      ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← map_sub, ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub
    exact hsub
  obtain ⟨w₀, hw₀⟩ := hdiff_z
  obtain ⟨w₂, hw₂⟩ := LinearMap.rTensor_surjective F₃ hq₂M_surj w₀
  let y₁' := y₁ - u₁.1
  let y₂' := y₂ - u₂.1 + d₃.lTensor M₂ w₂
  have hy_compat : (y₁', y₂') ∈
      LinearMap.ker ((q₁M.rTensor F₂).coprod (-(q₂M.rTensor F₂))) := by
    rw [LinearMap.mem_ker]
    change q₁M.rTensor F₂ y₁' + -(q₂M.rTensor F₂ y₂') = 0
    have h3 : q₂M.rTensor F₂ (d₃.lTensor M₂ w₂) = d₃.lTensor M₀ w₀ := by
      rw [← lTensor_rTensor_apply, hw₂]
    simp only [y₁', y₂', map_sub, map_add, h3, hw₀]
    dsimp only [z0]
    abel
  rw [hF2_ex.linearMap_ker_eq] at hy_compat
  obtain ⟨y, hy⟩ := hy_compat
  refine ⟨y, ?_⟩
  apply hF1_inj
  apply Prod.ext
  · change p₁M.rTensor F₁ (d₂.lTensor M y) = p₁M.rTensor F₁ x
    rw [← lTensor_rTensor_apply]
    have h1 : p₁M.rTensor F₂ y = y₁' := congrArg Prod.fst hy
    rw [h1]
    simp only [y₁', map_sub, hy₁, hu1_ker, sub_zero]
    rfl
  · change p₂M.rTensor F₁ (d₂.lTensor M y) = p₂M.rTensor F₁ x
    rw [← lTensor_rTensor_apply]
    have h2 : p₂M.rTensor F₂ y = y₂' := congrArg Prod.snd hy
    rw [h2]
    have hd23_M2 : (d₂.lTensor M₂).comp (d₃.lTensor M₂) = 0 := by
      rw [← LinearMap.lTensor_comp, hd23, LinearMap.lTensor_zero]
    have h0 : d₂.lTensor M₂ (d₃.lTensor M₂ w₂) = 0 := LinearMap.congr_fun hd23_M2 w₂
    simp only [y₂', map_add, map_sub, hy₂, hu2_ker, sub_zero, h0, add_zero]
    rfl

/-- Homological diagram chase: for any exact sequence `F₃ → F₂ → F₁ → F₀` of flat `R`-modules,
tensoring on the left with `ferrandSubalgebra (R := R) θ` is exact at `F₁`. -/
private lemma ferrand_flat_H1_zero [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    [Module.Flat R₁ B₁] [Module.Flat R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂)
    {F₃ F₂ F₁ F₀ : Type u}
    [AddCommGroup F₃] [Module R F₃] [Module.Flat R F₃]
    [AddCommGroup F₂] [Module R F₂] [Module.Flat R F₂]
    [AddCommGroup F₁] [Module R F₁] [Module.Flat R F₁]
    [AddCommGroup F₀] [Module R F₀] [Module.Flat R F₀]
    (d₃ : F₃ →ₗ[R] F₂) (d₂ : F₂ →ₗ[R] F₁) (d₁ : F₁ →ₗ[R] F₀)
    (hex32 : Function.Exact d₃ d₂) (hex21 : Function.Exact d₂ d₁) :
    ∀ x ∈ LinearMap.ker (d₁.lTensor (ferrandSubalgebra (R := R) θ)),
      x ∈ LinearMap.range (d₂.lTensor (ferrandSubalgebra (R := R) θ)) := by
  have ⟨hR1_inj, hR2_bij⟩ := ferrand_ring_homology_exact hq₂_surj hker hpb d₃ d₂ d₁ hex32 hex21
  have hd12 : d₁.comp d₂ = 0 := by apply LinearMap.ext; intro u; exact hex21.apply_apply_eq_zero u
  have hd23 : d₂.comp d₃ = 0 := by apply LinearMap.ext; intro u; exact hex32.apply_apply_eq_zero u
  have hH1 := (ferrand_homology_inj_surj (R := R) θ hq₂_surj d₂ d₁ hd12 hR1_inj).1
  have hH2 := (ferrand_homology_inj_surj (R := R) θ hq₂_surj d₃ d₂ hd23 hR2_bij.1).2 hR2_bij.2
  obtain ⟨hF1_inj, _⟩ := ferrand_ses_rTensor (R := R) θ hq₂_surj (M := F₁)
  obtain ⟨_, hF2_ex⟩ := ferrand_ses_rTensor (R := R) θ hq₂_surj (M := F₂)
  exact ferrand_flat_chase (R₁ := R₁) (R₂ := R₂) (R₀ := R₀)
    (ferrandPi1 (R := R) θ).toLinearMap (ferrandPi2 (R := R) θ).toLinearMap
    (ferrandQ1 (R := R) θ) (ferrandQ2 (R := R) (R₀ := R₀))
    (by ext b; exact b.2) (ferrand_tmul_R0_surj hq₂_surj)
    d₃ d₂ d₁ hd23 hF1_inj hF2_ex hH1 hH2

/-- Claim 3: `ferrandSubalgebra (R := R) θ` is a flat `R`-module. -/
private lemma ferrand_flat [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    [Module.Flat R₁ B₁] [Module.Flat R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂) :
    Module.Flat R (ferrandSubalgebra (R := R) θ) := by
  let B := ferrandSubalgebra (R := R) θ
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  let F₁ := I →₀ R
  let d₁ : F₁ →ₗ[R] R := Finsupp.linearCombination R (fun x : I ↦ (x : R))
  let pI : F₁ →ₗ[R] I := Finsupp.linearCombination R id
  have hpI_surj : Function.Surjective pI := fun x ↦
    ⟨Finsupp.single x 1, by dsimp only [pI]; rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
  have hd₁_eq : d₁ = I.subtype.comp pI := by
    ext x; simp [d₁, pI]
  let K₁ := LinearMap.ker d₁
  let F₂ := K₁ →₀ R
  let d₂ : F₂ →ₗ[R] F₁ := Finsupp.linearCombination R (fun x : K₁ ↦ (x : F₁))
  let K₂ := LinearMap.ker d₂
  let F₃ := K₂ →₀ R
  let d₃ : F₃ →ₗ[R] F₂ := Finsupp.linearCombination R (fun x : K₂ ↦ (x : F₂))
  have hex21 : Function.Exact d₂ d₁ := by
    rw [LinearMap.exact_iff]
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · intro hx
      exact ⟨Finsupp.single ⟨x, LinearMap.mem_ker.mpr hx⟩ 1, by
        dsimp only [d₂]; rw [Finsupp.linearCombination_single, one_smul]⟩
    · rintro ⟨w, rfl⟩
      refine Finsupp.induction_linear w (by simp) (fun a b ha hb ↦ by
        rw [map_add, map_add, ha, hb, add_zero]) (fun k r ↦ by
        dsimp only [d₂]
        rw [Finsupp.linearCombination_single, map_smul, LinearMap.mem_ker.mp k.2, smul_zero])
  have hex32 : Function.Exact d₃ d₂ := by
    rw [LinearMap.exact_iff]
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · intro hx
      exact ⟨Finsupp.single ⟨x, LinearMap.mem_ker.mpr hx⟩ 1, by
        dsimp only [d₃]; rw [Finsupp.linearCombination_single, one_smul]⟩
    · rintro ⟨w, rfl⟩
      refine Finsupp.induction_linear w (by simp) (fun a b ha hb ↦ by
        rw [map_add, map_add, ha, hb, add_zero]) (fun k r ↦ by
        dsimp only [d₃]
        rw [Finsupp.linearCombination_single, map_smul, LinearMap.mem_ker.mp k.2, smul_zero])
  have hH1B := ferrand_flat_H1_zero θ hq₂_surj hker hpb d₃ d₂ d₁ hex32 hex21
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective B hpI_surj z
  have hw_ker : w ∈ LinearMap.ker (d₁.lTensor B) := by
    rw [LinearMap.mem_ker, hd₁_eq, LinearMap.lTensor_comp, LinearMap.comp_apply, hz]
  obtain ⟨y, rfl⟩ := hH1B w hw_ker
  have hpI_d2 : pI.comp d₂ = 0 := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    have h : I.subtype (pI (d₂ u)) = d₁ (d₂ u) := by rw [hd₁_eq]; rfl
    simpa using h.trans (hex21.apply_apply_eq_zero u)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hpI_d2, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

end FerrandFlatProof

/-! ### Finite type and formal unramifiedness of the Ferrand pullback -/

section FerrandEtaleProof

variable {R R₁ R₂ R₀ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₀]
  [Algebra R R₁] [Algebra R R₂] [Algebra R R₀] [Algebra R₁ R₀] [Algebra R₂ R₀]
  [IsScalarTower R R₁ R₀] [IsScalarTower R R₂ R₀]
  {B₁ B₂ : Type u} [CommRing B₁] [Algebra R₁ B₁] [CommRing B₂] [Algebra R₂ B₂]

/-- Claim 4: `ferrandSubalgebra (R := R) θ` is of finite type over `R`. -/
private lemma ferrand_finiteType [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    [Algebra.FiniteType R₁ B₁] [Algebra.FiniteType R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hp₁_surj : Function.Surjective (algebraMap R R₁))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂) :
    Algebra.FiniteType R (ferrandSubalgebra (R := R) θ) := by
  classical
  let B := ferrandSubalgebra (R := R) θ
  let J := RingHom.ker (algebraMap R₂ R₀)
  let ψ := ferrandLiftJ hker hpb
  obtain ⟨S₁, hS₁⟩ := ‹Algebra.FiniteType R₁ B₁›.out
  obtain ⟨S₂, hS₂⟩ := ‹Algebra.FiniteType R₂ B₂›.out
  -- Lift generators `S₁` of `B₁` to `B`
  let lift1 : B₁ → B := fun b₁ ↦ Classical.choose (ferrand_pi1_surj (R := R) θ hq₂_surj b₁)
  have hlift1 : ∀ b₁, ferrandPi1 (R := R) θ (lift1 b₁) = b₁ :=
    fun b₁ ↦ Classical.choose_spec (ferrand_pi1_surj (R := R) θ hq₂_surj b₁)
  -- For each `x ∈ S₂`, decompose `x = ∑ u_i • π₂(c_i) + z` and collect `c_i` and `(0, z)`
  let dec := fun x : B₂ ↦ ferrand_decomp_B2 (R := R) θ hq₂_surj x
  let T₂ : B₂ → Finset B := fun x ↦
    let n := Classical.choose (dec x)
    let h1 := Classical.choose_spec (dec x)
    let u := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let c := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let z := Classical.choose h3
    let hz := (Classical.choose_spec h3).1
    (Finset.univ.image c) ∪ {⟨(0, z), ferrand_mem_of_zero_left (R := R) θ hq₂_surj hz⟩}
  let T : Finset B := S₁.image lift1 ∪ S₂.biUnion T₂
  refine ⟨⟨T, ?_⟩⟩
  rw [eq_top_iff]
  let B' := Algebra.adjoin R (T : Set B)
  -- Step 1: `π₁(B') = B₁`
  have hpi1_B' : ∀ b₁ : B₁, ∃ a ∈ B', ferrandPi1 (R := R) θ a = b₁ := by
    let A₁ : Subalgebra R₁ B₁ := {
      carrier := (ferrandPi1 (R := R) θ) '' (B' : Set B)
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, map_mul _ _ _⟩
      one_mem' := ⟨1, one_mem _, map_one _⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
      zero_mem' := ⟨0, zero_mem _, map_zero _⟩
      algebraMap_mem' := fun r₁ ↦ by
        obtain ⟨r, rfl⟩ := hp₁_surj r₁
        refine ⟨algebraMap R B r, algebraMap_mem B' r, ?_⟩
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R R₁ B₁]
    }
    have hA1_top : A₁ = ⊤ := by
      rw [eq_top_iff, ← hS₁, Algebra.adjoin_le_iff]
      intro x hx
      refine ⟨lift1 x, Algebra.subset_adjoin ?_, hlift1 x⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    intro b₁
    have : b₁ ∈ A₁ := hA1_top ▸ trivial
    exact this
  -- Step 2: `R₂ • π₂(B') = B₂`
  have hpi2_B' : Submodule.span R₂ ((ferrandPi2 (R := R) θ) '' (B' : Set B)) = ⊤ := by
    let M₂ := Submodule.span R₂ ((ferrandPi2 (R := R) θ) '' (B' : Set B))
    let A₂ : Subalgebra R₂ B₂ := {
      carrier := (M₂ : Set B₂)
      mul_mem' := fun {x y} hx hy ↦ by
        refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ M₂) ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
          (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem M₂ r ha) hx
        rintro _ ⟨a, ha, rfl⟩
        refine Submodule.span_induction (p := fun v _ ↦ ferrandPi2 (R := R) θ a * v ∈ M₂)
          ?_ (by simp)
          (fun c d _ _ hc hd ↦ by rw [mul_add]; exact add_mem hc hd)
          (fun r c _ hc ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem M₂ r hc) hy
        rintro _ ⟨b, hb, rfl⟩
        rw [← map_mul]
        exact Submodule.subset_span ⟨a * b, mul_mem ha hb, rfl⟩
      one_mem' := Submodule.subset_span ⟨1, one_mem _, map_one _⟩
      add_mem' := fun hx hy ↦ add_mem hx hy
      zero_mem' := zero_mem _
      algebraMap_mem' := fun r₂ ↦ by
        rw [← mul_one (algebraMap R₂ B₂ r₂), ← Algebra.smul_def]
        exact Submodule.smul_mem M₂ r₂ (Submodule.subset_span ⟨1, one_mem _, map_one _⟩)
    }
    have hA2_top : A₂ = ⊤ := by
      rw [eq_top_iff, ← hS₂, Algebra.adjoin_le_iff]
      intro x hx
      let h1 := Classical.choose_spec (dec x)
      let u := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let c := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let z := Classical.choose h3
      let hz := (Classical.choose_spec h3).1
      have hx_eq : x = (∑ i, u i • ferrandPi2 (R := R) θ (c i)) + z := (Classical.choose_spec h3).2
      change x ∈ M₂
      rw [hx_eq]
      refine add_mem (sum_mem fun i _ ↦ Submodule.smul_mem M₂ (u i) (Submodule.subset_span ?_))
        (Submodule.subset_span ?_)
      · refine ⟨c i, Algebra.subset_adjoin ?_, rfl⟩
        refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩))
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ i))
      · refine ⟨⟨(0, z), ferrand_mem_of_zero_left (R := R) θ hq₂_surj hz⟩,
          Algebra.subset_adjoin ?_, rfl⟩
        refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩))
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    exact eq_top_iff.mpr fun x _ ↦ by
      have hx : x ∈ A₂ := by rw [hA2_top]; trivial
      exact hx
  -- Step 3: `ker π₁ ⊆ B'`
  have hker_sub : ∀ b : B, ferrandPi1 (R := R) θ b = 0 → b ∈ B' := by
    intro b hb
    have hb2 : b.1.2 ∈ J • (⊤ : Submodule R₂ B₂) := by
      rw [← ferrand_ker_tmul_R0 hq₂_surj, LinearMap.mem_ker]
      change (1 : R₀) ⊗ₜ[R₂] b.1.2 = 0
      rw [← b.2, show b.1.1 = 0 from hb, TensorProduct.tmul_zero, map_zero]
    rw [← hpi2_B'] at hb2
    have hmem : ∀ y : B₂, y ∈ J • Submodule.span R₂ ((ferrandPi2 (R := R) θ) '' (B' : Set B)) →
        ((0 : B₁), y) ∈ B ∧ ∀ hB : ((0 : B₁), y) ∈ B, (⟨(0, y), hB⟩ : B) ∈ B' := by
      intro y hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro r hr w hw
        refine ⟨ferrand_mem_of_zero_left (R := R) θ hq₂_surj (Submodule.smul_mem_smul hr trivial),
          ?_⟩
        refine Submodule.span_induction (p := fun w' _ ↦
          ∀ (r'' : R₂), r'' ∈ J → ∀ hB' : ((0 : B₁), r'' • w') ∈ B,
            (⟨(0, r'' • w'), hB'⟩ : B) ∈ B') ?_ ?_ ?_ ?_ hw r hr
        · rintro _ ⟨a, ha, rfl⟩ r'' hr'' hB'
          have heq : (⟨(0, r'' • ferrandPi2 (R := R) θ a), hB'⟩ : B) = ψ ⟨r'', hr''⟩ • a := by
            apply Subtype.ext; apply Prod.ext
            · change (0 : B₁) = ψ ⟨r'', hr''⟩ • a.1.1
              rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R R₁ B₁, ferrandLiftJ_map1,
                map_zero, zero_mul]
            · change r'' • a.1.2 = ψ ⟨r'', hr''⟩ • a.1.2
              rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R R₂ B₂,
                ferrandLiftJ_map2]
          rw [heq]; exact Subalgebra.smul_mem B' ha _
        · intro r'' _ hB'
          have : (⟨(0, r'' • (0 : B₂)), hB'⟩ : B) = 0 := by
            apply Subtype.ext; apply Prod.ext <;> simp
          rw [this]; exact zero_mem B'
        · intro a₁ a₂ _ _ iha1 iha2 r'' hr'' hB'
          have hB1 : ((0 : B₁), r'' • a₁) ∈ B :=
            ferrand_mem_of_zero_left (R := R) θ hq₂_surj (Submodule.smul_mem_smul hr'' trivial)
          have hB2 : ((0 : B₁), r'' • a₂) ∈ B :=
            ferrand_mem_of_zero_left (R := R) θ hq₂_surj (Submodule.smul_mem_smul hr'' trivial)
          have heq : (⟨(0, r'' • (a₁ + a₂)), hB'⟩ : B) =
              ⟨(0, r'' • a₁), hB1⟩ + ⟨(0, r'' • a₂), hB2⟩ := by
            apply Subtype.ext; apply Prod.ext <;> simp [smul_add]
          rw [heq]; exact add_mem (iha1 r'' hr'' hB1) (iha2 r'' hr'' hB2)
        · intro s' a₁ _ iha1 r'' hr'' hB'
          have hsm : r'' • (s' • a₁) = (r'' * s') • a₁ := smul_smul r'' s' a₁
          have hB1 : ((0 : B₁), (r'' * s') • a₁) ∈ B := hsm ▸ hB'
          have heq : (⟨(0, r'' • (s' • a₁)), hB'⟩ : B) = ⟨(0, (r'' * s') • a₁), hB1⟩ := by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · exact hsm
          rw [heq]; exact iha1 (r'' * s') (J.mul_mem_right s' hr'') hB1
      · rintro y₁ y₂ ⟨hB1, ih₁⟩ ⟨hB2, ih₂⟩
        refine ⟨by simpa using B.add_mem hB1 hB2, fun hB ↦ ?_⟩
        have heq : (⟨(0, y₁ + y₂), hB⟩ : B) = ⟨(0, y₁), hB1⟩ + ⟨(0, y₂), hB2⟩ := by
          apply Subtype.ext; apply Prod.ext <;> simp
        rw [heq]; exact add_mem (ih₁ hB1) (ih₂ hB2)
    have hbeq : b = ⟨(0, b.1.2), by rw [← show b.1.1 = 0 from hb]; exact b.2⟩ := by
      apply Subtype.ext; apply Prod.ext
      · exact hb
      · rfl
    rw [hbeq]
    exact (hmem b.1.2 hb2).2 _
  -- Step 4: Any `b ∈ B` differs from some `a ∈ B'` by an element of `ker π₁ ⊆ B'`
  intro b _
  obtain ⟨a, ha, hba⟩ := hpi1_B' (ferrandPi1 (R := R) θ b)
  have hsub : b - a ∈ B' := hker_sub (b - a) (by rw [map_sub, hba, sub_self])
  have : b = a + (b - a) := by abel
  rw [this]
  exact add_mem ha hsub

/-- Descent of formal unramifiedness along a field extension `K → L`. -/
private lemma formallyUnramified_of_baseChange_field_ext
    {K L A : Type u} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [Algebra.FormallyUnramified L (L ⊗[K] A)] :
    Algebra.FormallyUnramified K A := by
  classical
  let _ : Algebra A (L ⊗[K] A) := Algebra.TensorProduct.rightAlgebra
  have hsub_L : Subsingleton (L ⊗[K] KaehlerDifferential K A) :=
    (KaehlerDifferential.tensorKaehlerEquivBase K L A (L ⊗[K] A)).subsingleton
  -- Construct a `K`-linear retraction `ρ : L →ₗ[K] K` with `ρ 1 = 1`
  let b := Module.Basis.ofVectorSpace K L
  have hne : b.repr (1 : L) ≠ 0 := by
    intro h0
    exact one_ne_zero (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.repr (1 : L) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  let ρ : L →ₗ[K] K := (b.repr (1 : L) i)⁻¹ • ((Finsupp.lapply i).comp b.repr.toLinearMap)
  have hρ1 : ρ 1 = 1 := by
    change (b.repr (1 : L) i)⁻¹ * (b.repr (1 : L) i) = 1
    exact inv_mul_cancel₀ hi
  let ret : (L ⊗[K] KaehlerDifferential K A) →ₗ[K] KaehlerDifferential K A :=
    (TensorProduct.lid K _).toLinearMap.comp (ρ.rTensor _)
  have hret : ∀ ω : KaehlerDifferential K A, ret ((1 : L) ⊗ₜ[K] ω) = ω := fun ω ↦ by
    change ρ 1 • ω = ω
    rw [hρ1, one_smul]
  constructor
  refine ⟨fun ω₁ ω₂ ↦ ?_⟩
  rw [← hret ω₁, ← hret ω₂]
  exact congrArg ret (Subsingleton.elim _ _)

/-- Wrapper around `A ⧸ M` preventing unwanted inherited `SMul` instances on quotient fields. -/
private def FerrandFieldQuot {A : Type u} [CommRing A] (M : Ideal A) : Type u := A ⧸ M

/-- Claim 5: `ferrandSubalgebra (R := R) θ` is formally unramified over `R`. -/
private lemma ferrand_formallyUnramified [Algebra R B₁] [IsScalarTower R R₁ B₁]
    [Algebra R B₂] [IsScalarTower R R₂ B₂]
    [Module.Finite R R₂]
    [Algebra.Etale R₁ B₁] [Algebra.Etale R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂))
    (hp₁_surj : Function.Surjective (algebraMap R R₁))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂) :
    Algebra.FormallyUnramified R (ferrandSubalgebra (R := R) θ) := by
  let B := ferrandSubalgebra (R := R) θ
  have _ : Algebra.FiniteType R B := ferrand_finiteType θ hp₁_surj hq₂_surj hker hpb
  let e1 : (R₁ ⊗[R] B) ≃ₐ[R₁] B₁ :=
    AlgEquiv.ofBijective (ferrandAlpha1 (R := R) θ)
      (ferrand_alpha1_bijective (R := R) θ hp₁_surj hq₂_surj hker hpb)
  let e2 : (R₂ ⊗[R] B) ≃ₐ[R₂] B₂ :=
    AlgEquiv.ofBijective (ferrandAlpha2 (R := R) θ)
      (ferrand_alpha2_bijective (R := R) θ hp₁_surj hq₂_surj hker hpb)
  apply Algebra.FormallyUnramified.of_formallyUnramified_baseChange_field
  intro K _ _
  let P := RingHom.ker (algebraMap R K)
  have hP_prime : P.IsPrime := RingHom.ker_isPrime (algebraMap R K)
  let I₁ := RingHom.ker (algebraMap R R₁)
  let I₂ := RingHom.ker (algebraMap R R₂)
  have hmul : I₁ * I₂ ≤ P := by
    rw [Ideal.mul_le]
    intro a ha b hb
    have hab : a * b = 0 := hker (a * b)
      (by rw [map_mul, RingHom.mem_ker.mp ha, zero_mul])
      (by rw [map_mul, RingHom.mem_ker.mp hb, mul_zero])
    rw [hab]
    exact P.zero_mem
  rcases hP_prime.mul_le.mp hmul with hI1 | hI2
  · -- Subcase A: `I₁ ≤ P`, so `R → K` factors through `R₁`
    let g₁ : R₁ →+* K :=
      (Ideal.Quotient.lift I₁ (algebraMap R K) fun r hr ↦ RingHom.mem_ker.mp (hI1 hr)).comp
        (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R R₁) hp₁_surj).symm.toRingHom
    have hg₁ : g₁.comp (algebraMap R R₁) = algebraMap R K := by
      ext r
      change Ideal.Quotient.lift I₁ (algebraMap R K) (fun a ha ↦ RingHom.mem_ker.mp (hI1 ha))
        ((Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R R₁) hp₁_surj).symm
          (Algebra.ofId R R₁ r)) = algebraMap R K r
      rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply (f := Algebra.ofId R R₁) hp₁_surj r]
      rfl
    let _ : Algebra R₁ K := g₁.toAlgebra
    have _ : IsScalarTower R R₁ K := IsScalarTower.of_algebraMap_eq' hg₁.symm
    let eK : (K ⊗[R] B) ≃ₐ[K] (K ⊗[R₁] B₁) :=
      (Algebra.TensorProduct.cancelBaseChange R R₁ K K B).symm.trans
        (Algebra.TensorProduct.congr (.refl) e1)
    have _ : Algebra.FormallyUnramified K (K ⊗[R₁] B₁) := inferInstance
    exact Algebra.FormallyUnramified.of_equiv eK.symm
  · -- Subcase B: `I₂ ≤ P`, lift `P` to a prime `Q` of `R₂` along integral `R/I₂ ↪ R₂`
    let Rbar := R ⧸ I₂
    let ι : Rbar →+* R₂ :=
      Ideal.Quotient.lift I₂ (algebraMap R R₂) (fun r hr ↦ RingHom.mem_ker.mp hr)
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
    have hι_int : ι.IsIntegral := fun s ↦ by
      have hs : IsIntegral R s := Algebra.IsIntegral.isIntegral s
      obtain ⟨p, hp_monic, hp_eval⟩ := hs
      refine ⟨p.map (Ideal.Quotient.mk I₂), hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp_eval
    let Pbar : Ideal Rbar := P.map (Ideal.Quotient.mk I₂)
    have hPbar_comap : Pbar.comap (Ideal.Quotient.mk I₂) = P := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI2]
    have hPbar_prime : Pbar.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨fun htop ↦ hP_prime.ne_top (by rw [← hPbar_comap, htop, Ideal.comap_top]),
        fun {x y} hxy ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hab : a * b ∈ P := by
        rw [← hPbar_comap, Ideal.mem_comap, map_mul]; exact hxy
      rcases hP_prime.mem_or_mem hab with ha | hb
      · left; exact Ideal.mem_map_of_mem _ ha
      · right; exact Ideal.mem_map_of_mem _ hb
    obtain ⟨Q, hQ_comap⟩ := RingHom.IsIntegral.comap_surjective hι_int hι_inj ⟨Pbar, hPbar_prime⟩
    have hQ_under : Q.asIdeal.comap (algebraMap R R₂) = P := by
      have hcomp : ι.comp (Ideal.Quotient.mk I₂) = algebraMap R R₂ := by ext r; rfl
      rw [← hcomp, ← Ideal.comap_comap]
      change (PrimeSpectrum.comap ι Q).asIdeal.comap (Ideal.Quotient.mk I₂) = P
      rw [hQ_comap]
      exact hPbar_comap
    -- Build common field extension `L` of `K` and `k_Q = FractionRing (R₂ ⧸ Q)` over `k_P`
    let kP := FractionRing (R ⧸ P)
    let kQ := FractionRing (R₂ ⧸ Q.asIdeal)
    let jP : (R ⧸ P) →+* K := Ideal.Quotient.lift P (algebraMap R K) (fun _ hr ↦ hr)
    have hjP_inj : Function.Injective jP := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
    let fK : kP →+* K := IsFractionRing.lift hjP_inj
    let jQ : (R ⧸ P) →+* (R₂ ⧸ Q.asIdeal) :=
      Ideal.quotientMap Q.asIdeal (algebraMap R R₂) (by rw [← hQ_under])
    have hjQ_inj : Function.Injective jQ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hr : algebraMap R R₂ r ∈ Q.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hx
      have hrP : r ∈ P := by rw [← hQ_under]; exact hr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hrP
    have hjQ'_inj : Function.Injective ((algebraMap (R₂ ⧸ Q.asIdeal) kQ).comp jQ) :=
      (FaithfulSMul.algebraMap_injective (R₂ ⧸ Q.asIdeal) kQ).comp hjQ_inj
    let fQ : kP →+* kQ := IsFractionRing.lift hjQ'_inj
    let _ : Algebra kP K := fK.toAlgebra
    let _ : Algebra kP kQ := fQ.toAlgebra
    have _ : Nontrivial (kQ ⊗[kP] K) := by
      classical
      let bQ := Module.Basis.ofVectorSpace kP kQ
      let bK := Module.Basis.ofVectorSpace kP K
      have h1Q : bQ.repr (1 : kQ) ≠ 0 := fun h0 ↦
        one_ne_zero (bQ.repr.injective (h0.trans (map_zero _).symm))
      have h1K : bK.repr (1 : K) ≠ 0 := fun h0 ↦
        one_ne_zero (bK.repr.injective (h0.trans (map_zero _).symm))
      obtain ⟨i, hi⟩ : ∃ i, bQ.repr (1 : kQ) i ≠ 0 := by
        by_contra h; push Not at h; exact h1Q (Finsupp.ext h)
      obtain ⟨j, hj⟩ : ∃ j, bK.repr (1 : K) j ≠ 0 := by
        by_contra h; push Not at h; exact h1K (Finsupp.ext h)
      let φ : (kQ ⊗[kP] K) →ₗ[kP] kP :=
        TensorProduct.lift
          ((LinearMap.mul kP kP).compl₂ ((Finsupp.lapply j).comp bK.repr.toLinearMap)
            |>.comp ((Finsupp.lapply i).comp bQ.repr.toLinearMap))
      refine nontrivial_of_ne (1 : kQ ⊗[kP] K) 0 fun h10 ↦ ?_
      have hφ : φ (1 : kQ ⊗[kP] K) = bQ.repr (1 : kQ) i * bK.repr (1 : K) j := rfl
      rw [h10, map_zero] at hφ
      exact mul_ne_zero hi hj hφ.symm
    obtain ⟨M, hM_max⟩ := Ideal.exists_maximal (kQ ⊗[kP] K)
    let L : Type u := FerrandFieldQuot M
    let _ : Field L := Ideal.Quotient.field M
    let qM : (kQ ⊗[kP] K) →+* L := Ideal.Quotient.mk M
    let toL_K : K →+* L :=
      qM.comp (Algebra.TensorProduct.includeRight (R := kP) (A := kQ) (B := K)).toRingHom
    let toL_Q : kQ →+* L :=
      qM.comp (Algebra.TensorProduct.includeLeft (R := kP) (S := kP) (A := kQ) (B := K)).toRingHom
    let toL_R2 : R₂ →+* L :=
      toL_Q.comp ((algebraMap (R₂ ⧸ Q.asIdeal) kQ).comp (Ideal.Quotient.mk Q.asIdeal))
    let _ : Algebra K L := toL_K.toAlgebra
    let _ : Algebra R₂ L := toL_R2.toAlgebra
    let _ : Algebra R L := (toL_K.comp (algebraMap R K)).toAlgebra
    have _ : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
    have hR2L : toL_R2.comp (algebraMap R R₂) = toL_K.comp (algebraMap R K) := by
      ext r
      change Ideal.Quotient.mk M (algebraMap (R₂ ⧸ Q.asIdeal) kQ
        (Ideal.Quotient.mk Q.asIdeal (algebraMap R R₂ r)) ⊗ₜ[kP] 1) =
        Ideal.Quotient.mk M (1 ⊗ₜ[kP] algebraMap R K r)
      have h1 : algebraMap (R₂ ⧸ Q.asIdeal) kQ (Ideal.Quotient.mk Q.asIdeal (algebraMap R R₂ r)) =
          fQ (algebraMap (R ⧸ P) kP (Ideal.Quotient.mk P r)) := by
        symm
        exact IsFractionRing.lift_algebraMap _ (Ideal.Quotient.mk P r)
      have h2 : algebraMap R K r = fK (algebraMap (R ⧸ P) kP (Ideal.Quotient.mk P r)) := by
        symm
        exact IsFractionRing.lift_algebraMap _ (Ideal.Quotient.mk P r)
      rw [h1, h2]
      congr 1
      change algebraMap kP kQ (algebraMap (R ⧸ P) kP (Ideal.Quotient.mk P r)) ⊗ₜ[kP] (1 : K) =
        (1 : kQ) ⊗ₜ[kP] algebraMap kP K (algebraMap (R ⧸ P) kP (Ideal.Quotient.mk P r))
      rw [Algebra.algebraMap_eq_smul_one (R := kP), Algebra.algebraMap_eq_smul_one (R := kP),
        TensorProduct.smul_tmul]
    have _ : IsScalarTower R R₂ L := IsScalarTower.of_algebraMap_eq' hR2L.symm
    let eL : (L ⊗[K] (K ⊗[R] B)) ≃ₐ[L] (L ⊗[R₂] B₂) :=
      (Algebra.TensorProduct.cancelBaseChange R K L L B).trans
        ((Algebra.TensorProduct.cancelBaseChange R R₂ L L B).symm.trans
          (Algebra.TensorProduct.congr (.refl) e2))
    have _ : Algebra.FormallyUnramified L (L ⊗[R₂] B₂) := inferInstance
    have _ : Algebra.FormallyUnramified L (L ⊗[K] (K ⊗[R] B)) :=
      Algebra.FormallyUnramified.of_equiv eL.symm
    exact formallyUnramified_of_baseChange_field_ext (K := K) (L := L) (A := K ⊗[R] B)

end FerrandEtaleProof

/-- **Ferrand patching for étale algebras across Cartesian Noetherian ring squares.** -/
theorem ferrandPatchEtale
    {R R₁ R₂ R₀ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₀]
    [IsNoetherianRing R]
    [Algebra R R₁] [Algebra R R₂] [Algebra R R₀] [Algebra R₁ R₀] [Algebra R₂ R₀]
    [IsScalarTower R R₁ R₀] [IsScalarTower R R₂ R₀]
    [Module.Finite R R₂]
    (hp₁_surj : Function.Surjective (algebraMap R R₁))
    (hq₂_surj : Function.Surjective (algebraMap R₂ R₀))
    (hker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0)
    (hpb : ∀ r₁ r₂, algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
      ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂)
    {B₁ B₂ : Type u} [CommRing B₁] [Algebra R₁ B₁] [Algebra.Etale R₁ B₁]
    [CommRing B₂] [Algebra R₂ B₂] [Algebra.Etale R₂ B₂]
    (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Algebra.Etale R B ∧
      ∃ (e₁ : (R₁ ⊗[R] B) ≃ₐ[R₁] B₁) (e₂ : (R₂ ⊗[R] B) ≃ₐ[R₂] B₂),
        ∀ b : B, θ (1 ⊗ₜ[R₁] e₁ (1 ⊗ₜ[R] b)) = 1 ⊗ₜ[R₂] e₂ (1 ⊗ₜ[R] b) := by
  let _ : Algebra R B₁ := ((algebraMap R₁ B₁).comp (algebraMap R R₁)).toAlgebra
  have _ : IsScalarTower R R₁ B₁ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra R B₂ := ((algebraMap R₂ B₂).comp (algebraMap R R₂)).toAlgebra
  have _ : IsScalarTower R R₂ B₂ := IsScalarTower.of_algebraMap_eq' rfl
  let B := ferrandSubalgebra (R := R) θ
  have _ : Module.Flat R B := ferrand_flat θ hq₂_surj hker hpb
  have _ : Algebra.FiniteType R B := ferrand_finiteType θ hp₁_surj hq₂_surj hker hpb
  have _ : Algebra.FinitePresentation R B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have _ : Algebra.FormallyUnramified R B :=
    ferrand_formallyUnramified θ hp₁_surj hq₂_surj hker hpb
  have het : Algebra.Etale R B := Algebra.Etale.of_formallyUnramified_of_flat
  let e₁ : (R₁ ⊗[R] B) ≃ₐ[R₁] B₁ :=
    AlgEquiv.ofBijective (ferrandAlpha1 (R := R) θ)
      (ferrand_alpha1_bijective (R := R) θ hp₁_surj hq₂_surj hker hpb)
  let e₂ : (R₂ ⊗[R] B) ≃ₐ[R₂] B₂ :=
    AlgEquiv.ofBijective (ferrandAlpha2 (R := R) θ)
      (ferrand_alpha2_bijective (R := R) θ hp₁_surj hq₂_surj hker hpb)
  refine ⟨B, inferInstance, inferInstance, het, e₁, e₂, fun b ↦ ?_⟩
  have h1 : e₁ (1 ⊗ₜ[R] b) = b.1.1 := by
    change algebraMap R₁ B₁ 1 * b.1.1 = b.1.1; rw [map_one, one_mul]
  have h2 : e₂ (1 ⊗ₜ[R] b) = b.1.2 := by
    change algebraMap R₂ B₂ 1 * b.1.2 = b.1.2; rw [map_one, one_mul]
  rw [h1, h2]
  exact b.2

end AlgebraicGeometry.Scheme.Hom
