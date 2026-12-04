/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ExternalTensorRep
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution

import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Box Tensor Product Resolution and Power-Map Lift

Given pure-weight projective resolutions `W₁ : PureWeightRes R G` and `W₂ : PureWeightRes R H`
for commutative groups `G` and `H`, this module constructs the underlying box tensor product
projective resolution of `R` over `R[G × H]`:

* the augmentation `boxAug W₁ W₂` and contracting homotopy `(boxContractionS, boxContractionH)`,
* the finite free basis isomorphism `boxFreeIso W₁ W₂ n`, and
* the `zpowGroupHom (G × H) k`-semilinear chain lift `boxZpowLift W₁ W₂ k`.

## Main definitions

* `boxAug`: augmentation of the box complex.
* `boxContractionS`, `boxContractionH`:
  `R`-linear contracting homotopy of `boxAug`.
* `boxFreeIso`: degreewise free `R[G × H]`-basis.
* `boxZpowLift`: `zpow`-semilinear chain lift.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapter V, §1.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject Representation
open scoped TensorProduct

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ExternalTensorRep
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BoxResolution

/-! ### 1. Augmentation and contracting homotopy -/

/-- Identification of degree `0` of `single₀ (Rep.trivial R G R)` with `R`. -/
def singleRepZeroLin (R G : Type u) [CommRing R] [Group G] :
    ((ChainComplex.single₀ (Rep.{u} R G)).obj (Rep.trivial R G R)).X 0 →ₗ[R] R :=
  LinearMap.id

/-- Identification of degree `0` of `single₀ (ModuleCat.of R R)` with `R`. -/
def singleModZeroEquiv (R : Type u) [CommRing R] :
    ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).X 0 ≃ₗ[R] R :=
  LinearEquiv.refl R R

private theorem repCast_comp_zpow {R G : Type u} [CommRing R] [CommGroup G]
    (W : PureWeightRes R G) (k : ℤ) {i j : ℕ} (h : i = j) :
    ((W.α k).f j).hom.toLinearMap.comp (repCast W.P.complex h).hom.toLinearMap =
      (repCast W.P.complex h).hom.toLinearMap.comp ((W.α k).f i).hom.toLinearMap := by
  subst h
  rw [repCast_refl]
  rfl

private theorem fin_zero_eq (a : Fin (0 + 1)) : a = ⟨0, Nat.zero_lt_one⟩ :=
  Fin.ext (by omega)

/-- Bilinear augmentation map `(W₁.X 0) ⊗_R (W₂.X 0) → R`. -/
def boxAugBase {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    (W₁.P.complex.X 0).V ⊗[R] (W₂.P.complex.X 0).V →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y ↦ singleRepZeroLin R G ((W₁.P.π.f 0).hom x) *
      singleRepZeroLin R H ((W₂.P.π.f 0).hom y))
    (fun _ _ _ ↦ by rw [map_add, map_add, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, map_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, map_add, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, map_smul, mul_smul_comm])

@[simp]
theorem boxAugBase_tmul {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H)
    (x : (W₁.P.complex.X 0).V) (y : (W₂.P.complex.X 0).V) :
    boxAugBase W₁ W₂ (x ⊗ₜ[R] y) =
      singleRepZeroLin R G ((W₁.P.π.f 0).hom x) *
        singleRepZeroLin R H ((W₂.P.π.f 0).hom y) := by
  unfold boxAugBase
  rfl

private def boxAugZero {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    boxObj W₁.P.complex W₂.P.complex 0 ⟶ Rep.trivial R (G × H) R :=
  Rep.ofHom
    { toLinearMap := boxAugBase W₁ W₂ ∘ₗ LinearMap.proj (0 : Fin 1)
      isIntertwining' gh := by
        apply LinearMap.ext
        intro f
        change boxAugBase W₁ W₂
            ((extTensorRep (W₁.P.complex.X 0) (W₂.P.complex.X 0)).ρ gh (f 0)) =
          boxAugBase W₁ W₂ (f 0)
        induction f 0 using TensorProduct.inductionOn with
        | add a b ha hb =>
          simp only [map_add] at ha hb ⊢
          rw [ha, hb]
        | tmul x y =>
          change singleRepZeroLin R G ((W₁.P.π.f 0).hom ((W₁.P.complex.X 0).ρ gh.1 x)) *
              singleRepZeroLin R H ((W₂.P.π.f 0).hom ((W₂.P.complex.X 0).ρ gh.2 y)) =
            singleRepZeroLin R G ((W₁.P.π.f 0).hom x) *
              singleRepZeroLin R H ((W₂.P.π.f 0).hom y)
          rw [Rep.hom_comm_apply (W₁.P.π.f 0) gh.1 x, Rep.hom_comm_apply (W₂.P.π.f 0) gh.2 y]
          rfl }

private theorem pureWeightRes_aug_d1 {R G : Type u} [CommRing R] [CommGroup G]
    (W : PureWeightRes R G) (x : (W.P.complex.X 1).V) :
    singleRepZeroLin R G ((W.P.π.f 0).hom ((W.P.complex.d 1 0).hom x)) = 0 := by
  have hcomp : W.P.complex.d 1 0 ≫ W.P.π.f 0 = 0 := by
    have hc := (W.P.π.comm 1 0).symm
    have hd0 : ((ChainComplex.single₀ (Rep.{u} R G)).obj (Rep.trivial R G R)).d 1 0 = 0 :=
      (HomologicalComplex.isZero_single_obj_X _ 0 _ 1 (by omega)).eq_of_src _ _
    rw [hd0, comp_zero] at hc
    exact hc
  exact congrArg (fun φ : W.P.complex.X 1 ⟶ _ ↦ singleRepZeroLin R G (φ.hom x)) hcomp

/-- Augmentation chain map `boxComplex W₁.P.complex W₂.P.complex ⟶ single₀ (trivial R (G × H) R)`.
-/
def boxAug {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    boxComplex W₁.P.complex W₂.P.complex ⟶
      (ChainComplex.single₀ (Rep.{u} R (G × H))).obj (Rep.trivial R (G × H) R) where
  f n := match n with | 0 => boxAugZero W₁ W₂ | _ + 1 => 0
  comm' i j h := by
    obtain rfl : j + 1 = i := by simpa using h
    cases j with
    | zero =>
      rw [boxComplex_d_succ]
      simp only [zero_comp]
      symm
      refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext ?_))
      intro (f : (boxObj W₁.P.complex W₂.P.complex (0 + 1)).V)
      change boxAugBase W₁ W₂ ((boxD W₁.P.complex W₂.P.complex 0).hom f 0) = 0
      rw [boxD_apply]
      dsimp only [Fin.val_zero]
      rw [pow_zero, one_smul, map_add, repCast_refl]
      have h1 : ∀ t : (W₁.P.complex.X 1).V ⊗[R] (W₂.P.complex.X 0).V,
          boxAugBase W₁ W₂ (TensorProduct.map (W₁.P.complex.d 1 0).hom.toLinearMap
            LinearMap.id t) = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add a b ha hb => simp [ha, hb]
        | tmul x y =>
          change singleRepZeroLin R G ((W₁.P.π.f 0).hom ((W₁.P.complex.d 1 0).hom x)) *
            singleRepZeroLin R H ((W₂.P.π.f 0).hom y) = 0
          rw [pureWeightRes_aug_d1 W₁, zero_mul]
      have h2 : ∀ t : (W₁.P.complex.X 0).V ⊗[R] (W₂.P.complex.X 1).V,
          boxAugBase W₁ W₂ (TensorProduct.map LinearMap.id
            (W₂.P.complex.d 1 0).hom.toLinearMap t) = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add a b ha hb => simp [ha, hb]
        | tmul x y =>
          change singleRepZeroLin R G ((W₁.P.π.f 0).hom x) *
            singleRepZeroLin R H ((W₂.P.π.f 0).hom ((W₂.P.complex.d 1 0).hom y)) = 0
          rw [pureWeightRes_aug_d1 W₂, mul_zero]
      rw [h1, h2, add_zero]
    | succ j => simp

theorem boxAug_f_zero_apply {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H)
    (f : ((boxComplex W₁.P.complex W₂.P.complex).X 0).V) :
    ((boxAug W₁ W₂).f 0).hom f = boxAugBase W₁ W₂ (f 0) := by
  unfold boxAug boxAugZero
  rfl

/-- Degree-`0` `R`-linear section of `boxAug W₁ W₂`. -/
def boxContractionS {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    R →ₗ[R] ((boxComplex W₁.P.complex W₂.P.complex).X 0).V where
  toFun r a := match a with | ⟨0, _⟩ => W₁.s r ⊗ₜ[R] W₂.s 1
  map_add' r₁ r₂ := by
    funext a
    rw [fin_zero_eq a]
    exact (map_add W₁.s r₁ r₂ ▸ TensorProduct.add_tmul (W₁.s r₁) (W₁.s r₂) (W₂.s 1))
  map_smul' c r := by
    funext a
    rw [fin_zero_eq a]
    exact (map_smul W₁.s c r ▸ TensorProduct.smul_tmul' c (W₁.s r) (W₂.s 1))

theorem boxAug_boxContractionS {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (r : R) :
    ((boxAug W₁ W₂).f 0).hom (boxContractionS W₁ W₂ r) = r := by
  change singleRepZeroLin R G ((W₁.P.π.f 0).hom (W₁.s r)) *
    singleRepZeroLin R H ((W₂.P.π.f 0).hom (W₂.s 1)) = r
  have h1 : singleRepZeroLin R G ((W₁.P.π.f 0).hom (W₁.s r)) = r := W₁.ε_s r
  have h2 : singleRepZeroLin R H ((W₂.P.π.f 0).hom (W₂.s 1)) = 1 := W₂.ε_s 1
  rw [h1, h2, mul_one]

/-- Degree-`n` `R`-linear contracting homotopy for `boxComplex W₁.P.complex W₂.P.complex`. -/
def boxContractionH {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ) :
    ((boxComplex W₁.P.complex W₂.P.complex).X n).V →ₗ[R]
      ((boxComplex W₁.P.complex W₂.P.complex).X (n + 1)).V :=
  let sε₁ : (W₁.P.complex.X 0).V →ₗ[R] (W₁.P.complex.X 0).V :=
    W₁.s.comp ((singleRepZeroLin R G).comp (W₁.P.π.f 0).hom.toLinearMap)
  { toFun f a := Fin.cases
      (TensorProduct.map sε₁ (W₂.h n) (f 0))
      (fun b ↦ TensorProduct.map (W₁.h b.1)
        (repCast W₂.P.complex (Nat.succ_sub_succ n b.1).symm).hom.toLinearMap (f b)) a
    map_add' f g := by
      funext a
      refine Fin.cases ?_ (fun b ↦ ?_) a
      · dsimp only
        exact map_add _ (f 0) (g 0)
      · dsimp only
        exact map_add _ (f b) (g b)
    map_smul' r f := by
      funext a
      refine Fin.cases ?_ (fun b ↦ ?_) a
      · dsimp only
        exact map_smul _ r (f 0)
      · dsimp only
        exact map_smul _ r (f b) }

private theorem boxD_apply_X {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (P₁ : ChainComplex (Rep.{u} R G) ℕ) (P₂ : ChainComplex (Rep.{u} R H) ℕ) (n : ℕ)
    (f : ((boxComplex P₁ P₂).X (n + 1)).V) (a : Fin (n + 1)) :
    ((boxComplex P₁ P₂).d (n + 1) n).hom f a =
      TensorProduct.map (P₁.d (a.1 + 1) a.1).hom.toLinearMap
          (repCast P₂ (Nat.succ_sub_succ n a.1)).hom.toLinearMap (f a.succ) +
        (-1 : R) ^ a.1 •
          TensorProduct.map (LinearMap.id (R := R) (M := (P₁.X a.1).V))
            (P₂.d (n + 1 - a.1) (n - a.1)).hom.toLinearMap (f a.castSucc) := by
  have hf : ((boxComplex P₁ P₂).d (n + 1) n).hom f a = (boxD P₁ P₂ n).hom f a := by
    rw [boxComplex_d_succ]
    rfl
  exact hf.trans (boxD_apply P₁ P₂ n f a)

/-- Degree-`0` contracting homotopy identity `d₁ h₀ + s ε = id` on `boxComplex`. -/
theorem box_dh_zero {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H)
    (f : ((boxComplex W₁.P.complex W₂.P.complex).X 0).V) :
    ((boxComplex W₁.P.complex W₂.P.complex).d 1 0).hom (boxContractionH W₁ W₂ 0 f) +
      boxContractionS W₁ W₂ (((boxAug W₁ W₂).f 0).hom f) = f := by
  let sε₁ : (W₁.P.complex.X 0).V →ₗ[R] (W₁.P.complex.X 0).V :=
    W₁.s.comp ((singleRepZeroLin R G).comp (W₁.P.π.f 0).hom.toLinearMap)
  let sε₂ : (W₂.P.complex.X 0).V →ₗ[R] (W₂.P.complex.X 0).V :=
    W₂.s.comp ((singleRepZeroLin R H).comp (W₂.P.π.f 0).hom.toLinearMap)
  have hsε_eq : ∀ t : (W₁.P.complex.X 0).V ⊗[R] (W₂.P.complex.X 0).V,
      W₁.s (boxAugBase W₁ W₂ t) ⊗ₜ[R] W₂.s 1 = TensorProduct.map sε₁ sε₂ t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul x y =>
      change W₁.s (singleRepZeroLin R G ((W₁.P.π.f 0).hom x) *
          singleRepZeroLin R H ((W₂.P.π.f 0).hom y)) ⊗ₜ[R] W₂.s 1 =
        W₁.s (singleRepZeroLin R G ((W₁.P.π.f 0).hom x)) ⊗ₜ[R]
          W₂.s (singleRepZeroLin R H ((W₂.P.π.f 0).hom y))
      rw [show singleRepZeroLin R G ((W₁.P.π.f 0).hom x) *
            singleRepZeroLin R H ((W₂.P.π.f 0).hom y) =
          singleRepZeroLin R H ((W₂.P.π.f 0).hom y) •
            singleRepZeroLin R G ((W₁.P.π.f 0).hom x) by simp [mul_comm],
        map_smul, TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
  funext a
  rw [fin_zero_eq a]
  change ((boxComplex W₁.P.complex W₂.P.complex).d 1 0).hom (boxContractionH W₁ W₂ 0 f) 0 +
    boxContractionS W₁ W₂ (((boxAug W₁ W₂).f 0).hom f) 0 = f 0
  rw [boxD_apply_X, show (-1 : R) ^ (0 : Fin 1).1 = 1 by simp, one_smul, repCast_refl]
  change TensorProduct.map (W₁.P.complex.d 1 0).hom.toLinearMap LinearMap.id
        (TensorProduct.map (W₁.h 0)
          (repCast W₂.P.complex (Nat.succ_sub_succ 0 0).symm).hom.toLinearMap (f 0)) +
      TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
        (W₂.P.complex.d 1 0).hom.toLinearMap (TensorProduct.map sε₁ (W₂.h 0) (f 0)) +
      (W₁.s (boxAugBase W₁ W₂ (f 0)) ⊗ₜ[R] W₂.s 1) = f 0
  rw [repCast_refl, hsε_eq]
  suffices h0 : ∀ t : (W₁.P.complex.X 0).V ⊗[R] (W₂.P.complex.X 0).V,
      TensorProduct.map (W₁.P.complex.d 1 0).hom.toLinearMap LinearMap.id
          (TensorProduct.map (W₁.h 0) LinearMap.id t) +
        TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
          (W₂.P.complex.d 1 0).hom.toLinearMap (TensorProduct.map sε₁ (W₂.h 0) t) +
        TensorProduct.map sε₁ sε₂ t = t from h0 (f 0)
  intro t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add]
    calc _ = (TensorProduct.map (W₁.P.complex.d 1 0).hom.toLinearMap LinearMap.id
                (TensorProduct.map (W₁.h 0) LinearMap.id u) +
              TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
                (W₂.P.complex.d 1 0).hom.toLinearMap (TensorProduct.map sε₁ (W₂.h 0) u) +
              TensorProduct.map sε₁ sε₂ u) +
            (TensorProduct.map (W₁.P.complex.d 1 0).hom.toLinearMap LinearMap.id
                (TensorProduct.map (W₁.h 0) LinearMap.id v) +
              TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
                (W₂.P.complex.d 1 0).hom.toLinearMap (TensorProduct.map sε₁ (W₂.h 0) v) +
              TensorProduct.map sε₁ sε₂ v) := by abel
      _ = u + v := by rw [hu, hv]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.coe_comp,
      Function.comp_apply, sε₁, sε₂, add_assoc, ← TensorProduct.tmul_add]
    have h2 : (W₂.P.complex.d 1 0).hom.toLinearMap (W₂.h 0 y) +
        W₂.s (singleRepZeroLin R H ((W₂.P.π.f 0).hom.toLinearMap y)) = y := W₂.dh_zero y
    have h1 : (W₁.P.complex.d 1 0).hom.toLinearMap (W₁.h 0 x) +
        W₁.s (singleRepZeroLin R G ((W₁.P.π.f 0).hom.toLinearMap x)) = x := W₁.dh_zero x
    rw [h2, ← TensorProduct.add_tmul, h1]

private theorem box_dh_succ_aux {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ)
    (f : (boxObj W₁.P.complex W₂.P.complex (n + 1)).V) :
    ((boxComplex W₁.P.complex W₂.P.complex).d (n + 2) (n + 1)).hom
        (boxContractionH W₁ W₂ (n + 1) f) +
      boxContractionH W₁ W₂ n (((boxComplex W₁.P.complex W₂.P.complex).d (n + 1) n).hom f) =
        f := by
  let sε₁ : (W₁.P.complex.X 0).V →ₗ[R] (W₁.P.complex.X 0).V :=
    W₁.s.comp ((singleRepZeroLin R G).comp (W₁.P.π.f 0).hom.toLinearMap)
  have hd_n : ∀ a : Fin (n + 1),
      ((boxComplex W₁.P.complex W₂.P.complex).d (n + 1) n).hom f a =
        TensorProduct.map (W₁.P.complex.d (a.1 + 1) a.1).hom.toLinearMap
            (repCast W₂.P.complex (Nat.succ_sub_succ n a.1)).hom.toLinearMap (f a.succ) +
          (-1 : R) ^ a.1 •
            TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X a.1).V))
              (W₂.P.complex.d (n + 1 - a.1) (n - a.1)).hom.toLinearMap (f a.castSucc) :=
    fun a ↦ boxD_apply_X W₁.P.complex W₂.P.complex n f a
  funext a
  refine Fin.cases ?_ (fun b ↦ ?_) a
  · change ((boxComplex W₁.P.complex W₂.P.complex).d (n + 2) (n + 1)).hom
        (boxContractionH W₁ W₂ (n + 1) f) 0 +
      boxContractionH W₁ W₂ n (((boxComplex W₁.P.complex W₂.P.complex).d (n + 1) n).hom f) 0 = f 0
    rw [boxD_apply_X]
    change TensorProduct.map (W₁.P.complex.d (0 + 1) 0).hom.toLinearMap
          (repCast W₂.P.complex (Nat.succ_sub_succ (n + 1) 0)).hom.toLinearMap
          (TensorProduct.map (W₁.h 0)
            (repCast W₂.P.complex (Nat.succ_sub_succ (n + 1) 0).symm).hom.toLinearMap (f 0)) +
        (-1 : R) ^ (0 : Fin (n + 2)).1 •
          TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
            (W₂.P.complex.d (n + 2) (n + 1)).hom.toLinearMap
            (TensorProduct.map sε₁ (W₂.h (n + 1)) (f 0)) +
        TensorProduct.map sε₁ (W₂.h n)
          (((boxComplex W₁.P.complex W₂.P.complex).d (n + 1) n).hom f 0) = f 0
    rw [hd_n 0, show (-1 : R) ^ (0 : Fin (n + 2)).1 = 1 by simp,
      show (-1 : R) ^ (0 : Fin (n + 1)).1 = 1 by simp, one_smul, one_smul]
    let t0 : (W₁.P.complex.X 0).V ⊗[R] (W₂.P.complex.X (n + 1)).V := f 0
    let t1 : (W₁.P.complex.X 1).V ⊗[R] (W₂.P.complex.X n).V := f (0 : Fin (n + 1)).succ
    change TensorProduct.map (W₁.P.complex.d 1 0).hom.toLinearMap
          (repCast W₂.P.complex (Nat.succ_sub_succ (n + 1) 0)).hom.toLinearMap
          (TensorProduct.map (W₁.h 0)
            (repCast W₂.P.complex (Nat.succ_sub_succ (n + 1) 0).symm).hom.toLinearMap t0) +
        TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
          (W₂.P.complex.d (n + 2) (n + 1)).hom.toLinearMap
          (TensorProduct.map sε₁ (W₂.h (n + 1)) t0) +
        TensorProduct.map sε₁ (W₂.h n)
          (TensorProduct.map (W₁.P.complex.d 1 0).hom.toLinearMap
              (repCast W₂.P.complex (Nat.succ_sub_succ n 0)).hom.toLinearMap t1 +
            TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
              (W₂.P.complex.d (n + 1) n).hom.toLinearMap t0) = t0
    rw [map_add, tensorProduct_map_comp_apply, repCast_comp, repCast_refl]
    have hvan : ∀ t : (W₁.P.complex.X 1).V ⊗[R] (W₂.P.complex.X (n + 1 - 1)).V,
        TensorProduct.map sε₁ (W₂.h n)
          (TensorProduct.map (W₁.P.complex.d 1 0).hom.toLinearMap
            (repCast W₂.P.complex (Nat.succ_sub_succ n 0)).hom.toLinearMap t) = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add u v hu hv => simp [hu, hv]
      | tmul x y =>
        simp only [TensorProduct.map_tmul, sε₁, LinearMap.comp_apply]
        change W₁.s (singleRepZeroLin R G ((W₁.P.π.f 0).hom ((W₁.P.complex.d 1 0).hom x))) ⊗ₜ[R]
          _ = 0
        rw [pureWeightRes_aug_d1 W₁, map_zero, TensorProduct.zero_tmul]
    rw [hvan, zero_add]
    induction t0 using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [map_add]
      calc _ = (TensorProduct.map ((W₁.P.complex.d 1 0).hom.toLinearMap.comp (W₁.h 0))
                  LinearMap.id u +
                TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
                  (W₂.P.complex.d (n + 2) (n + 1)).hom.toLinearMap
                  (TensorProduct.map sε₁ (W₂.h (n + 1)) u) +
                TensorProduct.map sε₁ (W₂.h n)
                  (TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
                    (W₂.P.complex.d (n + 1) n).hom.toLinearMap u)) +
              (TensorProduct.map ((W₁.P.complex.d 1 0).hom.toLinearMap.comp (W₁.h 0))
                  LinearMap.id v +
                TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
                  (W₂.P.complex.d (n + 2) (n + 1)).hom.toLinearMap
                  (TensorProduct.map sε₁ (W₂.h (n + 1)) v) +
                TensorProduct.map sε₁ (W₂.h n)
                  (TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X 0).V))
                    (W₂.P.complex.d (n + 1) n).hom.toLinearMap v)) := by abel
        _ = u + v := by rw [hu, hv]
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, add_assoc,
        ← TensorProduct.tmul_add]
      have h2 : (W₂.P.complex.d (n + 2) (n + 1)).hom.toLinearMap (W₂.h (n + 1) y) +
          W₂.h n ((W₂.P.complex.d (n + 1) n).hom.toLinearMap y) = y := W₂.dh_succ n y
      have h1 : (W₁.P.complex.d 1 0).hom.toLinearMap (W₁.h 0 x) + sε₁ x = x := W₁.dh_zero x
      rw [h2, ← TensorProduct.add_tmul, h1]
  · change ((boxComplex W₁.P.complex W₂.P.complex).d (n + 2) (n + 1)).hom
        (boxContractionH W₁ W₂ (n + 1) f) b.succ +
      boxContractionH W₁ W₂ n (((boxComplex W₁.P.complex W₂.P.complex).d (n + 1) n).hom f)
        b.succ = f b.succ
    rw [boxD_apply_X]
    change TensorProduct.map (W₁.P.complex.d (b.1 + 2) (b.1 + 1)).hom.toLinearMap
          (repCast W₂.P.complex (Nat.succ_sub_succ (n + 1) (b.1 + 1))).hom.toLinearMap
          (TensorProduct.map (W₁.h (b.1 + 1))
            (repCast W₂.P.complex (Nat.succ_sub_succ (n + 1) (b.1 + 1)).symm).hom.toLinearMap
            (f b.succ)) +
        (-1 : R) ^ (b.1 + 1) •
          TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X (b.1 + 1)).V))
            (W₂.P.complex.d (n + 2 - (b.1 + 1)) (n + 1 - (b.1 + 1))).hom.toLinearMap
            (TensorProduct.map (W₁.h b.1)
              (repCast W₂.P.complex (Nat.succ_sub_succ (n + 1) b.1).symm).hom.toLinearMap
              (f b.castSucc)) +
        TensorProduct.map (W₁.h b.1)
          (repCast W₂.P.complex (Nat.succ_sub_succ n b.1).symm).hom.toLinearMap
          (((boxComplex W₁.P.complex W₂.P.complex).d (n + 1) n).hom f b) = f b.succ
    rw [hd_n b, map_add, map_smul, tensorProduct_map_comp_apply, repCast_comp, repCast_refl]
    have h3 : TensorProduct.map (W₁.h b.1)
          (repCast W₂.P.complex (Nat.succ_sub_succ n b.1).symm).hom.toLinearMap
          (TensorProduct.map (W₁.P.complex.d (b.1 + 1) b.1).hom.toLinearMap
            (repCast W₂.P.complex (Nat.succ_sub_succ n b.1)).hom.toLinearMap (f b.succ)) =
        TensorProduct.map ((W₁.h b.1).comp (W₁.P.complex.d (b.1 + 1) b.1).hom.toLinearMap)
          LinearMap.id (f b.succ) := by
      rw [tensorProduct_map_comp_apply, repCast_comp, repCast_refl]
    rw [h3]
    have hmid : TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X (b.1 + 1)).V))
          (W₂.P.complex.d (n + 2 - (b.1 + 1)) (n + 1 - (b.1 + 1))).hom.toLinearMap
          (TensorProduct.map (W₁.h b.1)
            (repCast W₂.P.complex (Nat.succ_sub_succ (n + 1) b.1).symm).hom.toLinearMap
            (f b.castSucc)) =
        TensorProduct.map (W₁.h b.1)
          (repCast W₂.P.complex (Nat.succ_sub_succ n b.1).symm).hom.toLinearMap
          (TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X b.1).V))
            (W₂.P.complex.d (n + 1 - b.1) (n - b.1)).hom.toLinearMap (f b.castSucc)) := by
      rw [tensorProduct_map_comp_apply, tensorProduct_map_comp_apply, LinearMap.id_comp,
        LinearMap.comp_id,
        repCast_comp_d W₂.P.complex (Nat.succ_sub_succ (n + 1) b.1).symm
          (Nat.succ_sub_succ n b.1).symm]
    rw [hmid]
    have hre : ∀ u v w : (W₁.P.complex.X (b.1 + 1)).V ⊗[R]
          (W₂.P.complex.X (n + 1 - (b.1 + 1))).V,
        u + v + (w + (-v)) = u + w := fun u v w ↦ by abel
    have hneg : (-1 : R) ^ b.1 •
          TensorProduct.map (W₁.h b.1)
            (repCast W₂.P.complex (Nat.succ_sub_succ n b.1).symm).hom.toLinearMap
            (TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X b.1).V))
              (W₂.P.complex.d (n + 1 - b.1) (n - b.1)).hom.toLinearMap (f b.castSucc)) =
        -((-1 : R) ^ (b.1 + 1) •
          TensorProduct.map (W₁.h b.1)
            (repCast W₂.P.complex (Nat.succ_sub_succ n b.1).symm).hom.toLinearMap
            (TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X b.1).V))
              (W₂.P.complex.d (n + 1 - b.1) (n - b.1)).hom.toLinearMap (f b.castSucc))) := by
      rw [pow_succ, mul_neg_one, neg_smul, neg_neg]
    rw [hneg, hre]
    suffices h0 : ∀ t : (W₁.P.complex.X (b.1 + 1)).V ⊗[R]
          (W₂.P.complex.X (n + 1 - (b.1 + 1))).V,
        TensorProduct.map ((W₁.P.complex.d (b.1 + 2) (b.1 + 1)).hom.toLinearMap.comp
            (W₁.h (b.1 + 1))) LinearMap.id t +
          TensorProduct.map ((W₁.h b.1).comp (W₁.P.complex.d (b.1 + 1) b.1).hom.toLinearMap)
            LinearMap.id t = t from h0 (f b.succ)
    intro t
    induction t using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [map_add]
      calc _ = (TensorProduct.map ((W₁.P.complex.d (b.1 + 2) (b.1 + 1)).hom.toLinearMap.comp
                    (W₁.h (b.1 + 1))) LinearMap.id u +
                  TensorProduct.map ((W₁.h b.1).comp (W₁.P.complex.d (b.1 + 1) b.1).hom.toLinearMap)
                    LinearMap.id u) +
                (TensorProduct.map ((W₁.P.complex.d (b.1 + 2) (b.1 + 1)).hom.toLinearMap.comp
                    (W₁.h (b.1 + 1))) LinearMap.id v +
                  TensorProduct.map ((W₁.h b.1).comp (W₁.P.complex.d (b.1 + 1) b.1).hom.toLinearMap)
                    LinearMap.id v) := by abel
        _ = u + v := by rw [hu, hv]
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        ← TensorProduct.add_tmul]
      have h1 : (W₁.P.complex.d (b.1 + 2) (b.1 + 1)).hom.toLinearMap (W₁.h (b.1 + 1) x) +
          W₁.h b.1 ((W₁.P.complex.d (b.1 + 1) b.1).hom.toLinearMap x) = x := W₁.dh_succ b.1 x
      rw [h1]

/-- Positive-degree contracting homotopy identity `d_{n+2} h_{n+1} + h_n d_{n+1} = id`. -/
theorem box_dh_succ {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ)
    (f : ((boxComplex W₁.P.complex W₂.P.complex).X (n + 1)).V) :
    ((boxComplex W₁.P.complex W₂.P.complex).d (n + 2) (n + 1)).hom
        (boxContractionH W₁ W₂ (n + 1) f) +
      boxContractionH W₁ W₂ n (((boxComplex W₁.P.complex W₂.P.complex).d (n + 1) n).hom f) =
        f :=
  box_dh_succ_aux W₁ W₂ n f

/-! ### 2. Finite free `R[G × H]`-basis -/

/-- Index type for the finite free basis of `boxObj W₁.P.complex W₂.P.complex n`. -/
def boxIdx {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ) : Type u :=
  Σ a : ULift.{u} (Fin (n + 1)), W₁.idx a.down.1 × W₂.idx (n - a.down.1)

/-- Fintype instance on `boxIdx W₁ W₂ n`. -/
@[instance_reducible]
def boxFintypeIdx {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ) : Fintype (boxIdx W₁ W₂ n) :=
  let _ : ∀ a : ULift.{u} (Fin (n + 1)),
      Fintype (W₁.idx a.down.1 × W₂.idx (n - a.down.1)) :=
    fun a ↦ @instFintypeProd _ _ (W₁.fintypeIdx a.down.1) (W₂.fintypeIdx (n - a.down.1))
  Sigma.instFintype

/-- Degreewise isomorphism identifying `boxObj W₁.P.complex W₂.P.complex n` with a free
`R[G × H]`-representation. -/
def boxFreeIso {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ) :
    boxObj W₁.P.complex W₂.P.complex n ≅ Rep.free R (G × H) (boxIdx W₁ W₂ n) :=
  let cellIso (a : Fin (n + 1)) :
      extTensorRep (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1)) ≅
        Rep.free R (G × H) (W₁.idx a.1 × W₂.idx (n - a.1)) :=
    { hom := extTensorMap (W₁.freeIso a.1).hom (W₂.freeIso (n - a.1)).hom ≫
        (extTensorFreeIso _ _).hom
      inv := (extTensorFreeIso _ _).inv ≫
        extTensorMap (W₁.freeIso a.1).inv (W₂.freeIso (n - a.1)).inv
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, extTensorMap_comp, Iso.hom_inv_id,
          Iso.hom_inv_id, extTensorMap_id]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (extTensorMap _ _), extTensorMap_comp,
          Iso.inv_hom_id, Iso.inv_hom_id, extTensorMap_id, Category.id_comp, Iso.inv_hom_id] }
  let step1 : boxObj W₁.P.complex W₂.P.complex n ≅
      piRep (fun a : Fin (n + 1) ↦ Rep.free R (G × H) (W₁.idx a.1 × W₂.idx (n - a.1))) :=
    { hom := Rep.ofHom
        { toFun f a := (cellIso a).hom.hom (f a)
          map_add' _ _ := by
            funext a
            exact map_add (cellIso a).hom.hom _ _
          map_smul' _ _ := by
            funext a
            exact map_smul (cellIso a).hom.hom _ _
          isIntertwining' gh := by
            apply LinearMap.ext
            intro f
            funext a
            exact Rep.hom_comm_apply (cellIso a).hom gh _ }
      inv := Rep.ofHom
        { toFun f a := (cellIso a).inv.hom (f a)
          map_add' _ _ := by
            funext a
            exact map_add (cellIso a).inv.hom _ _
          map_smul' _ _ := by
            funext a
            exact map_smul (cellIso a).inv.hom _ _
          isIntertwining' gh := by
            apply LinearMap.ext
            intro f
            funext a
            exact Rep.hom_comm_apply (cellIso a).inv gh _ }
      hom_inv_id := by
        refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun f ↦ funext fun a ↦ ?_))
        exact congrArg (fun φ : extTensorRep (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1)) ⟶
            extTensorRep (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1)) ↦ φ.hom (f a))
          (cellIso a).hom_inv_id
      inv_hom_id := by
        refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun f ↦ funext fun a ↦ ?_))
        exact congrArg (fun φ : Rep.free R (G × H) (W₁.idx a.1 × W₂.idx (n - a.1)) ⟶
            Rep.free R (G × H) (W₁.idx a.1 × W₂.idx (n - a.1)) ↦ φ.hom (f a))
          (cellIso a).inv_hom_id }
  step1 ≪≫ piFreeIso (fun a : Fin (n + 1) ↦ W₁.idx a.1 × W₂.idx (n - a.1))

/-! ### 3. `zpow`-semilinear chain lift `boxZpowLift` -/

private def boxZpowLiftF {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (k : ℤ) (n : ℕ) :
    boxObj W₁.P.complex W₂.P.complex n ⟶
      (Rep.resFunctor (zpowGroupHom (G × H) k)).obj (boxObj W₁.P.complex W₂.P.complex n) :=
  Rep.ofHom
    { toFun (f : (boxObj W₁.P.complex W₂.P.complex n).V) (a : Fin (n + 1)) :=
        (extTensorZpowMap k ((W₁.α k).f a.1) ((W₂.α k).f (n - a.1))).hom (f a)
      map_add' _ _ := by
        funext a
        exact map_add (extTensorZpowMap k ((W₁.α k).f a.1) ((W₂.α k).f (n - a.1))).hom _ _
      map_smul' _ _ := by
        funext a
        exact map_smul (extTensorZpowMap k ((W₁.α k).f a.1) ((W₂.α k).f (n - a.1))).hom _ _
      isIntertwining' gh := by
        apply LinearMap.ext
        intro f
        funext a
        exact Rep.hom_comm_apply
          (extTensorZpowMap k ((W₁.α k).f a.1) ((W₂.α k).f (n - a.1))) gh (f a) }

private theorem boxZpowLift_comm_left {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (k : ℤ) (j : ℕ) (a : Fin (j + 1))
    (t : (W₁.P.complex.X a.succ.1).V ⊗[R] (W₂.P.complex.X (j + 1 - a.succ.1)).V) :
    TensorProduct.map (W₁.P.complex.d (a.1 + 1) a.1).hom.toLinearMap
        (repCast W₂.P.complex (Nat.succ_sub_succ j a.1)).hom.toLinearMap
        (TensorProduct.map ((W₁.α k).f a.succ.1).hom.toLinearMap
          ((W₂.α k).f (j + 1 - a.succ.1)).hom.toLinearMap t) =
      TensorProduct.map ((W₁.α k).f a.1).hom.toLinearMap ((W₂.α k).f (j - a.1)).hom.toLinearMap
        (TensorProduct.map (W₁.P.complex.d (a.1 + 1) a.1).hom.toLinearMap
          (repCast W₂.P.complex (Nat.succ_sub_succ j a.1)).hom.toLinearMap t) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    simp only [TensorProduct.map_tmul]
    congr 1
    · exact congrArg (fun φ : W₁.P.complex.X (a.1 + 1) ⟶ _ ↦ φ.hom x)
        ((W₁.α k).comm (a.1 + 1) a.1)
    · exact (LinearMap.congr_fun
        (repCast_comp_zpow W₂ k (Nat.succ_sub_succ j a.1)) y).symm

private theorem boxZpowLift_comm_right {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (k : ℤ) (j : ℕ) (a : Fin (j + 1))
    (t : (W₁.P.complex.X a.castSucc.1).V ⊗[R] (W₂.P.complex.X (j + 1 - a.castSucc.1)).V) :
    TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X a.1).V))
        (W₂.P.complex.d (j + 1 - a.1) (j - a.1)).hom.toLinearMap
        (TensorProduct.map ((W₁.α k).f a.castSucc.1).hom.toLinearMap
          ((W₂.α k).f (j + 1 - a.castSucc.1)).hom.toLinearMap t) =
      TensorProduct.map ((W₁.α k).f a.1).hom.toLinearMap ((W₂.α k).f (j - a.1)).hom.toLinearMap
        (TensorProduct.map (LinearMap.id (R := R) (M := (W₁.P.complex.X a.1).V))
          (W₂.P.complex.d (j + 1 - a.1) (j - a.1)).hom.toLinearMap t) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    congr 1
    exact congrArg (fun φ : W₂.P.complex.X (j + 1 - a.1) ⟶ _ ↦ φ.hom y)
      ((W₂.α k).comm (j + 1 - a.1) (j - a.1))

/-- The `zpowGroupHom (G × H) k`-semilinear chain lift on `boxComplex W₁.P.complex W₂.P.complex`.
-/
def boxZpowLift {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (k : ℤ) :
    boxComplex W₁.P.complex W₂.P.complex ⟶
      ((Rep.resFunctor (zpowGroupHom (G × H) k)).mapHomologicalComplex _).obj
        (boxComplex W₁.P.complex W₂.P.complex) where
  f n := boxZpowLiftF W₁ W₂ k n
  comm' i j h := by
    obtain rfl : j + 1 = i := by simpa using h
    refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext ?_))
    intro (f : (boxObj W₁.P.complex W₂.P.complex (j + 1)).V)
    funext a
    simp only [Functor.mapHomologicalComplex_obj_d, boxComplex_d_succ]
    change (boxD W₁.P.complex W₂.P.complex j).hom
        (fun b : Fin (j + 2) ↦ (extTensorZpowMap k ((W₁.α k).f b.1)
          ((W₂.α k).f (j + 1 - b.1))).hom.toLinearMap (f b)) a =
      (extTensorZpowMap k ((W₁.α k).f a.1) ((W₂.α k).f (j - a.1))).hom.toLinearMap
        ((boxD W₁.P.complex W₂.P.complex j).hom f a)
    rw [boxD_apply, boxD_apply, extTensorZpowMap_hom, extTensorZpowMap_hom, extTensorZpowMap_hom]
    simp only [map_add, map_smul]
    rw [boxZpowLift_comm_left W₁ W₂ k j a (f a.succ),
      boxZpowLift_comm_right W₁ W₂ k j a (f a.castSucc)]

theorem boxZpowLift_f_apply {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (k : ℤ) (n : ℕ)
    (f : (boxObj W₁.P.complex W₂.P.complex n).V) (a : Fin (n + 1)) :
    ((boxZpowLift W₁ W₂ k).f n).hom f a =
      TensorProduct.map ((W₁.α k).f a.1).hom.toLinearMap ((W₂.α k).f (n - a.1)).hom.toLinearMap
        (f a) := by
  change (extTensorZpowMap k ((W₁.α k).f a.1) ((W₂.α k).f (n - a.1))).hom.toLinearMap (f a) = _
  rw [extTensorZpowMap_hom]

theorem boxZpowLift_aug {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (k : ℤ) :
    (boxZpowLift W₁ W₂ k).f 0 ≫
        (Rep.resFunctor (zpowGroupHom (G × H) k)).map ((boxAug W₁ W₂).f 0) =
      (boxAug W₁ W₂).f 0 ≫ trivialResHom R (zpowGroupHom (G × H) k) := by
  refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext ?_))
  intro (f : (boxObj W₁.P.complex W₂.P.complex 0).V)
  change boxAugBase W₁ W₂ (((boxZpowLift W₁ W₂ k).f 0).hom f 0) = boxAugBase W₁ W₂ (f 0)
  rw [boxZpowLift_f_apply]
  suffices h0 : ∀ t : (W₁.P.complex.X 0).V ⊗[R] (W₂.P.complex.X 0).V,
      boxAugBase W₁ W₂ (TensorProduct.map ((W₁.α k).f 0).hom.toLinearMap
        ((W₂.α k).f 0).hom.toLinearMap t) = boxAugBase W₁ W₂ t from h0 (f 0)
  intro t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    rw [TensorProduct.map_tmul, boxAugBase_tmul, boxAugBase_tmul]
    have h1 := congrArg (fun φ : W₁.P.complex.X 0 ⟶ _ ↦ singleRepZeroLin R G (φ.hom x))
      (W₁.α_zero k)
    have h2 := congrArg (fun φ : W₂.P.complex.X 0 ⟶ _ ↦ singleRepZeroLin R H (φ.hom y))
      (W₂.α_zero k)
    change singleRepZeroLin R G ((W₁.P.π.f 0).hom (((W₁.α k).f 0).hom x)) =
      singleRepZeroLin R G ((W₁.P.π.f 0).hom x) at h1
    change singleRepZeroLin R H ((W₂.P.π.f 0).hom (((W₂.α k).f 0).hom y)) =
      singleRepZeroLin R H ((W₂.P.π.f 0).hom y) at h2
    exact congrArg₂ (· * ·) h1 h2

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BoxResolution
