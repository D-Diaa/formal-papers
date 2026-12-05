/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
public import TauCeti.Algebra.Category.ModuleCat.Tower.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Graded Coalgebras, Bounded-Below Comodule Towers, and Tensor--Limit Equivariance

Layer 3 infrastructure for $\mathbb{Z}$-graded coalgebras and comodules, uniformly bounded-below
towers, finite-slice tensor commutation with degreewise inverse limits, Mittag--Leffler $\lim^1$
vanishing, canonical graded limit comodules, and comodule equivariance of tensor--limit commutation.

## Main declarations

* `TauCeti.InternalGrading.{IsBoundedBelow,IsNonneg,concentrated,degreeShift}`,
  `Coalgebra.IsGraded`, `TauCeti.Comodule.{IsGraded,isGraded_trivial,isGraded_tensor}`: graded
  coalgebra/comodule mixins.
* `TauCeti.InternalGrading.{directSumTensorEquiv,directSumSliceEquivPi,tensorProductPieceEquiv}`,
  `tensorProduct_piece_finite_free`, `finite_pi_shift_isBoundedBelow_finite_free`: slice reduction.
* `TauCeti.ModuleTower.{IsUniformlyBoundedBelow,gradedLevel,gradedLim,gradedTensorTower}`,
  `gradedTensorLimEquiv`, `gradedLimTensorEquiv`, `gradedLim_rTensor_jointly_injective`,
  `subsingleton_limOne_of_degreewise_surjective`, `exact_gradedLim_of_isMittagLeffler`.
* `TauCeti.ModuleTower.{gradedLimCoact,gradedLimComodule,isGraded_gradedLimComodule}`,
  `gradedLimπComodHom`, `gradedLimLiftComodHom`, `gradedLimπComodHom_comp_gradedLimLiftComodHom`,
  `gradedLimLiftComodHom_unique`: degreewise limit comodule and universal property.
* `TauCeti.ModuleTower.{gradedTensorLevelComodule,gradedTensorLevel_transition_compat}`,
  `isGraded_gradedTensorLevelComodule`, `gradedTensorLimComodule`,
  `map_coact_gradedLimTensorEquiv`, `gradedLimTensorComodHom`, `gradedLimTensorComodEquiv`.
-/

public section
open CategoryTheory Opposite
open scoped DirectSum TensorProduct
universe u v w

/-! ### Bounded-below internal gradings, graded coalgebras, and graded comodules -/

namespace TauCeti.InternalGrading
section BoundedBelow
variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]

/-- An internal `ℤ`-grading `G` on `M` is *bounded below* at `b` if `G.piece d = ⊥` for `d < b`. -/
def IsBoundedBelow (G : InternalGrading R M ℤ) (b : ℤ) : Prop := ∀ d : ℤ, d < b → G.piece d = ⊥

theorem isBoundedBelow_def (G : InternalGrading R M ℤ) (b : ℤ) :
    G.IsBoundedBelow b = (∀ d : ℤ, d < b → G.piece d = ⊥) := (rfl)

@[simp, grind =] theorem isBoundedBelow_iff (G : InternalGrading R M ℤ) (b : ℤ) :
    G.IsBoundedBelow b ↔ ∀ d : ℤ, d < b → G.piece d = ⊥ := Iff.rfl

/-- Homogeneous pieces strictly below the lower bound are subsingletons. -/
theorem IsBoundedBelow.subsingleton_piece {G : InternalGrading R M ℤ} {b d : ℤ}
    (hG : G.IsBoundedBelow b) (hd : d < b) : Subsingleton (G.piece d) := by
  rw [hG d hd]; infer_instance

/-- Lower bounds are monotone: any `b' ≤ b` remains a lower bound. -/
theorem IsBoundedBelow.mono {G : InternalGrading R M ℤ} {b b' : ℤ}
    (hG : G.IsBoundedBelow b) (hle : b' ≤ b) : G.IsBoundedBelow b' :=
  fun d hd ↦ hG d (lt_of_lt_of_le hd hle)

/-- An internal `ℤ`-grading is *nonnegative* if it is bounded below at `0`. -/
def IsNonneg (G : InternalGrading R M ℤ) : Prop := G.IsBoundedBelow 0

theorem isNonneg_def (G : InternalGrading R M ℤ) : G.IsNonneg = G.IsBoundedBelow 0 := (rfl)

@[simp, grind =] theorem isNonneg_iff (G : InternalGrading R M ℤ) :
    G.IsNonneg ↔ ∀ d : ℤ, d < 0 → G.piece d = ⊥ := Iff.rfl

/-- Every nonnegative grading is bounded below at `0`. -/
theorem IsNonneg.isBoundedBelow {G : InternalGrading R M ℤ} (hG : G.IsNonneg) :
    G.IsBoundedBelow 0 := hG

/-- Tensor products of gradings bounded below at `b₁`, `b₂` are bounded below at `b₁ + b₂`. -/
theorem IsBoundedBelow.tensorProduct {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}
    {b₁ b₂ : ℤ} (hG : G.IsBoundedBelow b₁) (hH : H.IsBoundedBelow b₂) :
    (G.tensorProduct H).IsBoundedBelow (b₁ + b₂) := fun d hd ↦ eq_bot_iff.mpr <|
  G.tensorProduct_piece_le H fun p _ hx _ hy ↦ by
    by_cases hp : p < b₁
    · rw [hG p hp, Submodule.mem_bot] at hx; simp [hx]
    · rw [hH (d - p) (by omega), Submodule.mem_bot] at hy; simp [hy]

/-- Shifting `G` by `k : ℤ` gives degree-`d` piece `G.piece (d - k)`. -/
def degreeShift (G : InternalGrading R M ℤ) (k : ℤ) : InternalGrading R M ℤ :=
  ⟨fun d ↦ G.piece (d - k), G.isInternal.comp_equiv (Equiv.subRight k)⟩

theorem degreeShift_def (G : InternalGrading R M ℤ) (k : ℤ) :
    G.degreeShift k = ⟨fun d ↦ G.piece (d - k), G.isInternal.comp_equiv (Equiv.subRight k)⟩ := (rfl)

@[simp, grind =] theorem degreeShift_piece (G : InternalGrading R M ℤ) (k d : ℤ) :
    (G.degreeShift k).piece d = G.piece (d - k) := (rfl)

/-- Shifting a grading bounded below at `b` by `k` is bounded below at `b + k`. -/
theorem IsBoundedBelow.shift {G : InternalGrading R M ℤ} {b : ℤ} (hG : G.IsBoundedBelow b) (k : ℤ) :
    (G.degreeShift k).IsBoundedBelow (b + k) := fun d hd ↦ hG (d - k) (by omega)
end BoundedBelow

section Concentrated
variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]
/-- Concentrate an `R`-module `M` in degree `0` as an internal `ℤ`-grading. -/
def concentrated : InternalGrading R M ℤ where
  piece d := if d = 0 then ⊤ else ⊥
  isInternal := by
    let P : ℤ → Submodule R M := fun d ↦ if d = 0 then ⊤ else ⊥
    have hcoe (z : ⨁ d : ℤ, P d) : DirectSum.coeAddMonoidHom P z = (z 0 : M) :=
      DirectSum.induction_on z (by simp) (fun j m ↦ by
        by_cases hj : j = 0
        · subst hj; simp
        · rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj),
            show (m : M) = 0 by simpa [P, hj] using m.2]; rfl) fun _ _ ha hb ↦ by simp [ha, hb]
    refine ⟨fun x y hxy ↦ DirectSum.ext fun d ↦ Subtype.ext ?_, fun m ↦
      ⟨DirectSum.of (fun d : ℤ ↦ P d) (0 : ℤ) (⟨m, by simp [P]⟩ : P 0),
        DirectSum.coeAddMonoidHom_of P (0 : ℤ) (⟨m, by simp [P]⟩ : P 0)⟩⟩
    by_cases hd : d = 0
    · subst hd; rwa [← hcoe x, ← hcoe y]
    · simp only [show (x d : M) = 0 by simpa [P, hd] using (x d).2,
        show (y d : M) = 0 by simpa [P, hd] using (y d).2]

theorem concentrated_piece_def (d : ℤ) :
    (concentrated R M).piece d = if d = 0 then ⊤ else ⊥ := (rfl)

@[simp, grind =] theorem concentrated_piece_zero : (concentrated R M).piece 0 = ⊤ := by
  simp [concentrated]

@[simp, grind =] theorem concentrated_piece_of_ne_zero {d : ℤ} (hd : d ≠ 0) :
    (concentrated R M).piece d = ⊥ := by simp [concentrated, hd]

/-- The degree-zero concentrated grading is nonnegative. -/
theorem isNonneg_concentrated : (concentrated R M).IsNonneg :=
  fun _ hd ↦ concentrated_piece_of_ne_zero R M (ne_of_lt hd)
end Concentrated
end TauCeti.InternalGrading

namespace Coalgebra
section Graded
variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
/-- A `ℤ`-graded coalgebra mixin: degree-`0` comultiplication and counit vanishing off `0`. -/
class IsGraded (G : TauCeti.InternalGrading R C ℤ) : Prop where
  /-- Comultiplication preserves homogeneous total degree. -/
  comul_isHomogeneous : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C))
    G.piece (G.tensorProduct G).piece 0
  /-- The counit vanishes on homogeneous elements of nonzero degree. -/
  counit_eq_zero_of_ne_zero :
    ∀ ⦃d : ℤ⦄, d ≠ 0 → ∀ ⦃c : C⦄, c ∈ G.piece d → Coalgebra.counit (R := R) (A := C) c = 0

theorem isGraded_iff (G : TauCeti.InternalGrading R C ℤ) :
    IsGraded G ↔ TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C))
      G.piece (G.tensorProduct G).piece 0 ∧
      ∀ ⦃d : ℤ⦄, d ≠ 0 → ∀ ⦃c : C⦄, c ∈ G.piece d → Coalgebra.counit (R := R) (A := C) c = 0 :=
  ⟨fun h ↦ ⟨h.comul_isHomogeneous, h.counit_eq_zero_of_ne_zero⟩, fun h ↦ ⟨h.1, h.2⟩⟩
end Graded

/-- Every coalgebra concentrated in degree `0` is a graded coalgebra. -/
theorem isGraded_concentrated (R : Type u) (C : Type v) [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] : IsGraded (TauCeti.InternalGrading.concentrated R C) where
  comul_isHomogeneous := TauCeti.LinearMap.isHomogeneous_def.mpr fun d c hc ↦ by
    by_cases hd : d = 0
    · subst hd; rw [add_zero]; let gC := TauCeti.InternalGrading.concentrated R C
      suffices (gC.tensorProduct gC).piece 0 = ⊤ by rw [this]; trivial
      refine eq_top_iff.mpr fun z _ ↦ z.inductionOn (fun x y ↦ ?_) fun _ _ ha hb ↦ add_mem ha hb
      simpa only [add_zero] using gC.tmul_mem_tensorProduct gC
        (show x ∈ gC.piece 0 by simp [gC]) (show y ∈ gC.piece 0 by simp [gC])
    · rw [TauCeti.InternalGrading.concentrated_piece_of_ne_zero R C hd, Submodule.mem_bot] at hc
      simp [hc]
  counit_eq_zero_of_ne_zero := fun d hd _ hc ↦ by
    rw [TauCeti.InternalGrading.concentrated_piece_of_ne_zero R C hd, Submodule.mem_bot] at hc
    simp [hc]
end Coalgebra

namespace TauCeti
namespace Comodule
section Graded
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R] [AddCommMonoid C] [Module R C]
variable [Coalgebra R C] [AddCommMonoid M] [Module R M]
/-- A `ℤ`-graded right `C`-comodule mixin: coaction is homogeneous of degree `0`. -/
class IsGraded (GC : InternalGrading R C ℤ) (GM : InternalGrading R M ℤ)
    [Comodule R C M] : Prop where
  /-- The coaction preserves homogeneous degree. -/
  coact_isHomogeneous : TauCeti.LinearMap.IsHomogeneous (coact (R := R) (C := C) (M := M))
    GM.piece (GM.tensorProduct GC).piece 0

theorem isGraded_iff (GC : InternalGrading R C ℤ) (GM : InternalGrading R M ℤ) [Comodule R C M] :
    IsGraded GC GM ↔ TauCeti.LinearMap.IsHomogeneous (coact (R := R) (C := C) (M := M))
      GM.piece (GM.tensorProduct GC).piece 0 :=
  ⟨fun h ↦ h.coact_isHomogeneous, fun h ↦ ⟨h⟩⟩

/-- The coaction of a graded right comodule maps degree `d` into degree `d` of `M ⊗ C`. -/
theorem IsGraded.coact_mem {GC : InternalGrading R C ℤ} {GM : InternalGrading R M ℤ}
    [Comodule R C M] [IsGraded GC GM] {d : ℤ} {m : M} (hm : m ∈ GM.piece d) :
    coact (R := R) (C := C) (M := M) m ∈ (GM.tensorProduct GC).piece d := by
  simpa only [add_zero] using (IsGraded.coact_isHomogeneous (GC := GC) (GM := GM)).map_mem hm
end Graded

section GradedBialgebra
variable {R : Type u} {C : Type v} {M : Type w} {N : Type*} [CommSemiring R] [Semiring C]
variable [Bialgebra R C] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
/-- The trivial comodule structure on any graded module is graded when `1 ∈ GC.piece 0`. -/
theorem isGraded_trivial (GC : InternalGrading R C ℤ) (GM : InternalGrading R M ℤ)
    (h1 : (1 : C) ∈ GC.piece 0) :
    let : Comodule R C M := Comodule.trivial (R := R) (C := C) (M := M); IsGraded GC GM := by
  let : Comodule R C M := Comodule.trivial (R := R) (C := C) (M := M)
  exact ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hm ↦ by
    rw [trivial_coact_apply]; exact GM.tmul_mem_tensorProduct GC hm h1⟩

/-- The tensor product of two graded right comodules over a graded bialgebra is graded. -/
theorem isGraded_tensor (GC : InternalGrading R C ℤ) (GM : InternalGrading R M ℤ)
    (GN : InternalGrading R N ℤ) [Comodule R C M] [Comodule R C N] [IsGraded GC GM] [IsGraded GC GN]
    (hmul : ∀ ⦃p q : ℤ⦄ ⦃x y : C⦄, x ∈ GC.piece p → y ∈ GC.piece q → x * y ∈ GC.piece (p + q)) :
    let : Comodule R C (M ⊗[R] N) := Comodule.tensor R C M N
    IsGraded GC (GM.tensorProduct GN) := by
  let : Comodule R C (M ⊗[R] N) := Comodule.tensor R C M N
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun d _ hz ↦ ?_⟩; rw [add_zero]
  let P := ((GM.tensorProduct GN).tensorProduct GC).piece d
  refine GM.tensorProduct_piece_le GN (C := P.comap (tensorCoact (R := R) (C := C)))
    (fun p m hm n hn ↦ ?_) hz; rw [Submodule.mem_comap, tensorCoact_tmul]
  refine GM.tensorProduct_piece_le GC (C := P.comap (tensorCombine (R := R) (C := C) ∘ₗ
    (TensorProduct.mk R (M ⊗[R] C) (N ⊗[R] C)).flip (coact n)))
    (fun i x hx c hc ↦ ?_) (IsGraded.coact_mem (GC := GC) (GM := GM) hm)
  rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  refine GN.tensorProduct_piece_le GC (C := P.comap (tensorCombine (R := R) (C := C) ∘ₗ
    TensorProduct.mk R (M ⊗[R] C) (N ⊗[R] C) (x ⊗ₜ[R] c)))
    (fun j y hy c' hc' ↦ ?_) (IsGraded.coact_mem (GC := GC) (GM := GN) hn)
  rw [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply, tensorCombine_tmul_tmul]
  change (x ⊗ₜ[R] y) ⊗ₜ[R] (c * c') ∈ ((GM.tensorProduct GN).tensorProduct GC).piece d
  rw [show d = (i + j) + ((p - i) + (d - p - j)) by ring]
  exact (GM.tensorProduct GN).tmul_mem_tensorProduct GC
    (GM.tmul_mem_tensorProduct GN hx hy) (hmul hc hc')
end GradedBialgebra
end Comodule

/-! ### Finite-degree slice tensor theorem and finite-free stability -/

namespace InternalGrading
section SliceEquiv
variable {R : Type u} [CommSemiring R]

private lemma directSum_lmap_of_mem_range {A B : ℤ → Type v} [∀ i, AddCommMonoid (A i)]
    [∀ i, Module R (A i)] [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)]
    (f : ∀ i, A i →ₗ[R] B i) {y : ⨁ i : ℤ, B i} (hy : ∀ i, y i ∈ Set.range (f i)) :
    y ∈ Set.range (DirectSum.lmap f) := by
  classical
  choose lift hlift using hy
  refine ⟨∑ i ∈ y.support, DirectSum.lof R ℤ A i (lift i), DirectSum.ext fun k ↦ ?_⟩
  rw [map_sum, DirectSum.sum_apply]; by_cases hk : k ∈ y.support
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ by
      rw [DirectSum.lmap_lof, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hik)])
      (fun h ↦ absurd hk h), DirectSum.lmap_lof, DirectSum.lof_eq_of, DirectSum.of_eq_same, hlift k]
  · rw [DFinsupp.notMem_support_iff.mp hk]; exact Finset.sum_eq_zero fun i hi ↦ by
      have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
      rw [DirectSum.lmap_lof, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hki]

private lemma subsingleton_tensor_of_not_mem_Icc {M N : ℤ → Type v}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ q, AddCommMonoid (N q)]
    [∀ q, Module R (N q)] {b₁ b₂ : ℤ} (d i : ℤ) (hM : ∀ j < b₁, Subsingleton (M j))
    (hN : ∀ q < b₂, Subsingleton (N q)) (hi : i ∉ Finset.Icc b₁ (d - b₂)) :
    Subsingleton (M i ⊗[R] N (d - i)) := by
  rw [Finset.mem_Icc] at hi; by_cases h1 : i < b₁
  · have := hM i h1; infer_instance
  · have := hN (d - i) (by omega); infer_instance

section DirectSumTensor
variable (X : ℤ → Type v) {N : Type w} [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)]
variable [AddCommMonoid N] [Module R N] (H : InternalGrading R N ℤ)

private lemma slice_lof_cast {i d k : ℤ} (hk : i + (d - i) = k) (x : X i) (y : H.piece (d - i)) :
    DirectSum.lof R ℤ (fun d ↦ ⨁ j : ℤ, X j ⊗[R] H.piece (d - j)) (i + (d - i))
      (DirectSum.lof R ℤ (fun j ↦ X j ⊗[R] H.piece ((i + (d - i)) - j)) i
        (x ⊗ₜ[R] ⟨(y : N), by simpa only [add_sub_cancel_left] using y.2⟩)) =
    DirectSum.lof R ℤ (fun d ↦ ⨁ j : ℤ, X j ⊗[R] H.piece (d - j)) k
      (DirectSum.lof R ℤ (fun j ↦ X j ⊗[R] H.piece (k - j)) i
        (x ⊗ₜ[R] ⟨(y : N), by rw [← hk, add_sub_cancel_left]; exact y.2⟩)) := by subst hk; rfl

private noncomputable def directSumTensorFwd :
    (⨁ i : ℤ, X i) ⊗[R] N →ₗ[R] ⨁ d : ℤ, ⨁ i : ℤ, X i ⊗[R] H.piece (d - i) :=
  TensorProduct.lift <| DirectSum.toModule R ℤ _ fun i ↦ LinearMap.flip <|
    (DirectSum.toModule R ℤ _ fun q ↦ LinearMap.flip <| TensorProduct.curry <|
      DirectSum.lof R ℤ (fun d ↦ ⨁ j : ℤ, X j ⊗[R] H.piece (d - j)) (i + q) ∘ₗ
        DirectSum.lof R ℤ (fun j ↦ X j ⊗[R] H.piece ((i + q) - j)) i ∘ₗ
        TensorProduct.map LinearMap.id
          (LinearEquiv.ofEq _ _ (congrArg H.piece (add_sub_cancel_left i q).symm)).toLinearMap) ∘ₗ
      (DirectSum.decomposeLinearEquiv H.piece).toLinearMap

private noncomputable def directSumTensorInv :
    (⨁ d : ℤ, ⨁ i : ℤ, X i ⊗[R] H.piece (d - i)) →ₗ[R] (⨁ i : ℤ, X i) ⊗[R] N :=
  DirectSum.toModule R ℤ _ fun d ↦ DirectSum.toModule R ℤ _ fun i ↦
    TensorProduct.map (DirectSum.lof R ℤ X i) (H.piece (d - i)).subtype

private lemma directSumTensorFwd_lof_tmul (i q : ℤ) (x : X i) (y : H.piece q) :
    directSumTensorFwd X H (DirectSum.lof R ℤ X i x ⊗ₜ[R] (y : N)) =
      DirectSum.lof R ℤ (fun d ↦ ⨁ j : ℤ, X j ⊗[R] H.piece (d - j)) (i + q)
        (DirectSum.lof R ℤ (fun j ↦ X j ⊗[R] H.piece ((i + q) - j)) i
          (x ⊗ₜ[R] ⟨(y : N), by simpa only [add_sub_cancel_left] using y.2⟩)) := by
  simp only [directSumTensorFwd, TensorProduct.lift.tmul, DirectSum.toModule_lof,
    LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply_coe, TensorProduct.curry_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]; rfl

private lemma directSumTensorInv_lof_lof (d i : ℤ) (x : X i) (y : H.piece (d - i)) :
    directSumTensorInv X H (DirectSum.lof R ℤ _ d (DirectSum.lof R ℤ _ i (x ⊗ₜ[R] y))) =
      DirectSum.lof R ℤ X i x ⊗ₜ[R] (y : N) := by
  simp only [directSumTensorInv, DirectSum.toModule_lof, TensorProduct.map_tmul,
    Submodule.coe_subtype]

/-- Reindex `(⨁ i : ℤ, X i) ⊗[R] N` by total degree `d` and left factor degree `i`. -/
noncomputable def directSumTensorEquiv :
    (⨁ i : ℤ, X i) ⊗[R] N ≃ₗ[R] ⨁ d : ℤ, ⨁ i : ℤ, X i ⊗[R] H.piece (d - i) :=
  LinearEquiv.ofLinearMap (directSumTensorFwd X H) (directSumTensorInv X H)
    (DirectSum.linearMap_ext R fun d ↦ DirectSum.linearMap_ext R fun i ↦ TensorProduct.ext'
      fun x y ↦ by simp only [LinearMap.comp_apply, LinearMap.id_apply, directSumTensorInv_lof_lof,
        directSumTensorFwd_lof_tmul]; exact slice_lof_cast X H (add_sub_cancel i d) x y)
    (TensorProduct.ext <| DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦
      H.linearMap_ext fun q y hy ↦ by
        simp only [LinearMap.comp_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
          LinearMap.id_apply]
        exact (congrArg (directSumTensorInv X H) (directSumTensorFwd_lof_tmul X H i q x ⟨y, hy⟩))
          |>.trans (directSumTensorInv_lof_lof X H (i + q) i x
            ⟨y, by simpa only [add_sub_cancel_left] using hy⟩))

@[simp, grind =] theorem directSumTensorEquiv_lof_tmul (i q : ℤ) (x : X i) (y : H.piece q) :
    directSumTensorEquiv X H (DirectSum.lof R ℤ X i x ⊗ₜ[R] (y : N)) =
      DirectSum.lof R ℤ (fun d ↦ ⨁ j : ℤ, X j ⊗[R] H.piece (d - j)) (i + q)
        (DirectSum.lof R ℤ (fun j ↦ X j ⊗[R] H.piece ((i + q) - j)) i
          (x ⊗ₜ[R] ⟨(y : N), by simpa only [add_sub_cancel_left] using y.2⟩)) :=
  directSumTensorFwd_lof_tmul X H i q x y

@[simp, grind =] theorem directSumTensorEquiv_symm_lof_lof (d i : ℤ) (x : X i)
    (y : H.piece (d - i)) : (directSumTensorEquiv X H).symm
      (DirectSum.lof R ℤ (fun d ↦ ⨁ j : ℤ, X j ⊗[R] H.piece (d - j)) d
        (DirectSum.lof R ℤ (fun j ↦ X j ⊗[R] H.piece (d - j)) i (x ⊗ₜ[R] y))) =
      DirectSum.lof R ℤ X i x ⊗ₜ[R] (y : N) := directSumTensorInv_lof_lof X H d i x y

/-- Naturality of `directSumTensorEquiv` with respect to degree-`0` maps on the left direct sum. -/
theorem directSumTensorEquiv_map_lmap {Y : ℤ → Type v} [∀ i, AddCommMonoid (Y i)]
    [∀ i, Module R (Y i)] (f : ∀ i, X i →ₗ[R] Y i) (z : (⨁ i : ℤ, X i) ⊗[R] N) (d : ℤ) :
    directSumTensorEquiv Y H (TensorProduct.map (DirectSum.lmap f) LinearMap.id z) d =
      DirectSum.lmap (fun i ↦ (f i).rTensor (H.piece (d - i))) (directSumTensorEquiv X H z d) := by
  refine LinearMap.congr_fun (f := DirectSum.component R ℤ _ d ∘ₗ
    (directSumTensorEquiv Y H).toLinearMap ∘ₗ TensorProduct.map (DirectSum.lmap f) LinearMap.id)
    (g := DirectSum.lmap (fun i ↦ (f i).rTensor (H.piece (d - i))) ∘ₗ
      DirectSum.component R ℤ _ d ∘ₗ (directSumTensorEquiv X H).toLinearMap) ?_ z
  refine TensorProduct.ext <| DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦
    H.linearMap_ext fun q y hy ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    TensorProduct.map_tmul, DirectSum.lmap_lof, LinearMap.id_apply, LinearEquiv.coe_coe]
  change directSumTensorEquiv Y H (DirectSum.lof R ℤ Y i (f i x) ⊗ₜ[R] (⟨y, hy⟩ : H.piece q).1) d =
    DirectSum.lmap (fun j ↦ (f j).rTensor (H.piece (d - j)))
      (directSumTensorEquiv X H (DirectSum.lof R ℤ X i x ⊗ₜ[R] (⟨y, hy⟩ : H.piece q).1) d)
  rw [directSumTensorEquiv_lof_tmul, directSumTensorEquiv_lof_tmul]
  by_cases h : i + q = d
  · subst h; simp [DirectSum.lof_eq_of, LinearMap.rTensor_tmul]
  · simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]

/-- An element of total degree `d` in `(⨁ i, X i) ⊗[R] N` has zero `k`-th slice for `k ≠ d`. -/
theorem directSumTensorEquiv_eq_zero_of_mem_piece_ne {d k : ℤ} (hdk : k ≠ d)
    {z : (⨁ i : ℤ, X i) ⊗[R] N}
    (hz : z ∈ ((⟨DirectSum.summand R X, DirectSum.isInternal_summand⟩ :
      InternalGrading R (⨁ i : ℤ, X i) ℤ).tensorProduct H).piece d) :
    directSumTensorEquiv X H z k = 0 := by
  let GX : InternalGrading R (⨁ i : ℤ, X i) ℤ :=
    ⟨DirectSum.summand R X, DirectSum.isInternal_summand⟩
  refine GX.tensorProduct_piece_le H (C := LinearMap.ker (DirectSum.component R ℤ
    (fun r ↦ ⨁ j : ℤ, X j ⊗[R] H.piece (r - j)) k ∘ₗ (directSumTensorEquiv X H).toLinearMap))
    (fun p _ hu v hv ↦ ?_) hz
  obtain ⟨x, rfl⟩ := DirectSum.mem_summand.mp hu
  change directSumTensorEquiv X H
    (DirectSum.lof R ℤ X p x ⊗ₜ[R] (⟨v, hv⟩ : H.piece (d - p)).1) k = 0
  rw [directSumTensorEquiv_lof_tmul, DirectSum.lof_eq_of,
    DirectSum.of_eq_of_ne _ _ _ (by omega : k ≠ p + (d - p))]
end DirectSumTensor

section FiniteSlice
variable (M N : ℤ → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
variable [∀ q, AddCommMonoid (N q)] [∀ q, Module R (N q)] {b₁ b₂ : ℤ}
variable (hM : ∀ i < b₁, Subsingleton (M i)) (hN : ∀ q < b₂, Subsingleton (N q))

/-- **Finite-Degree Slice Tensor Theorem**: if `M` vanishes below `b₁` and `N` vanishes below `b₂`,
only `i ∈ Finset.Icc b₁ (d - b₂)` contributes to `⨁ i, M i ⊗ N (d - i)`. -/
def directSumSliceEquivPi (d : ℤ) :
    (⨁ i : ℤ, M i ⊗[R] N (d - i)) ≃ₗ[R]
      ∀ i : Finset.Icc b₁ (d - b₂), M i.1 ⊗[R] N (d - i.1) where
  toFun x i := x i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ∑ i : Finset.Icc b₁ (d - b₂), DirectSum.lof R ℤ (fun j ↦ M j ⊗[R] N (d - j)) i.1 (y i)
  left_inv x := DirectSum.ext fun j ↦ by
    change (∑ i : Finset.Icc b₁ (d - b₂),
      DirectSum.lof R ℤ (fun k ↦ M k ⊗[R] N (d - k)) i.1 (x i.1)) j = x j
    rw [DirectSum.sum_apply]; by_cases hj : j ∈ Finset.Icc b₁ (d - b₂)
    · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hkj ↦ by
        simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hkj (Subtype.ext h.symm))])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [DirectSum.lof_eq_of]
    · have := subsingleton_tensor_of_not_mem_Icc (R := R) d j hM hN hj; exact Subsingleton.elim _ _
  right_inv y := funext fun i ↦ by
    change (∑ k : Finset.Icc b₁ (d - b₂),
      DirectSum.lof R ℤ (fun j ↦ M j ⊗[R] N (d - j)) k.1 (y k)) i.1 = y i
    rw [DirectSum.sum_apply, Finset.sum_eq_single i (fun k _ hki ↦ by
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hki (Subtype.ext h.symm))])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [DirectSum.lof_eq_of]

@[simp, grind =] theorem directSumSliceEquivPi_apply (d : ℤ) (x : ⨁ i : ℤ, M i ⊗[R] N (d - i))
    (i : Finset.Icc b₁ (d - b₂)) : directSumSliceEquivPi M N hM hN d x i = x i.1 := (rfl)

@[simp, grind =] theorem directSumSliceEquivPi_symm_apply (d : ℤ)
    (y : ∀ i : Finset.Icc b₁ (d - b₂), M i.1 ⊗[R] N (d - i.1)) :
    (directSumSliceEquivPi M N hM hN d).symm y =
      ∑ i : Finset.Icc b₁ (d - b₂), DirectSum.lof R ℤ (fun j ↦ M j ⊗[R] N (d - j)) i.1 (y i) :=
  (rfl)
end FiniteSlice

/-- Equivalence `(G.tensorProduct H).piece d ≃ₗ[R] ⨁ i, G.piece i ⊗[R] H.piece (d - i)`. -/
noncomputable def tensorProductPieceEquiv {M N : Type v} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (G : InternalGrading R M ℤ) (H : InternalGrading R N ℤ)
    (d : ℤ) :
    (G.tensorProduct H).piece d ≃ₗ[R] ⨁ i : ℤ, G.piece i ⊗[R] H.piece (d - i) := by
  let E := (TensorProduct.congr (DirectSum.decomposeLinearEquiv G.piece)
    (LinearEquiv.refl R N)).trans (directSumTensorEquiv (fun i ↦ G.piece i) H)
  refine LinearEquiv.ofLinearMap
    (DirectSum.component R ℤ _ d ∘ₗ E.toLinearMap ∘ₗ ((G.tensorProduct H).piece d).subtype)
    ((E.symm.toLinearMap ∘ₗ DirectSum.lof R ℤ _ d).codRestrict ((G.tensorProduct H).piece d)
      fun t ↦ DirectSum.induction_on t (by simp) (fun i u ↦ u.inductionOn (fun x y ↦ by
        change E.symm (DirectSum.lof R ℤ _ d (DirectSum.lof R ℤ _ i (x ⊗ₜ[R] y))) ∈ _
        simpa only [E, LinearEquiv.symm_trans_apply, directSumTensorEquiv_symm_lof_lof,
          TensorProduct.congr_symm, TensorProduct.congr_tmul, LinearEquiv.refl_symm,
          LinearEquiv.refl_apply, DirectSum.decomposeLinearEquiv_symm_lof, add_sub_cancel] using
          G.tmul_mem_tensorProduct H x.2 y.2)
        fun _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
        fun _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
    (DirectSum.linearMap_ext R fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp)
    (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| E.injective <| by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, Submodule.coe_subtype, LinearMap.id_apply]
      refine G.tensorProduct_piece_le H (C := LinearMap.eqLocus (DirectSum.lof R ℤ _ d ∘ₗ
        DirectSum.component R ℤ _ d ∘ₗ E.toLinearMap) E.toLinearMap) (fun p x hx y hy ↦ ?_) hz
      have h1 : E (x ⊗ₜ[R] y) = DirectSum.lof R ℤ _ d
          (DirectSum.lof R ℤ (fun j ↦ G.piece j ⊗[R] H.piece (d - j)) p (⟨x, hx⟩ ⊗ₜ[R] ⟨y, hy⟩)) :=
        Eq.trans (by
          simp only [E, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
          change directSumTensorEquiv (fun i ↦ G.piece i) H (DirectSum.decomposeLinearEquiv G.piece
            (⟨x, hx⟩ : G.piece p).1 ⊗ₜ[R] (⟨y, hy⟩ : H.piece (d - p)).1) = _
          rw [DirectSum.decomposeLinearEquiv_apply_coe, directSumTensorEquiv_lof_tmul])
          (slice_lof_cast (fun j ↦ G.piece j) H (add_sub_cancel p d) ⟨x, hx⟩ ⟨y, hy⟩)
      simp [LinearMap.mem_eqLocus, h1])

@[simp] theorem tensorProductPieceEquiv_symm_lof_tmul {M N : Type v} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (G : InternalGrading R M ℤ) (H : InternalGrading R N ℤ)
    (d i : ℤ) (x : G.piece i) (y : H.piece (d - i)) :
    ((tensorProductPieceEquiv G H d).symm
      (DirectSum.lof R ℤ (fun j ↦ G.piece j ⊗[R] H.piece (d - j)) i (x ⊗ₜ[R] y)) : M ⊗[R] N) =
      (x : M) ⊗ₜ[R] (y : N) := by simp [tensorProductPieceEquiv]
end SliceEquiv

section FiniteFreeStability
variable {R : Type u} [CommRing R]
/-- Tensoring two bounded-below degreewise finite-free graded modules is degreewise finite-free. -/
theorem tensorProduct_piece_finite_free {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}
    {b₁ b₂ : ℤ} (hG : G.IsBoundedBelow b₁) (hH : H.IsBoundedBelow b₂)
    [∀ i, Module.Finite R (G.piece i)] [∀ i, Module.Free R (G.piece i)]
    [∀ q, Module.Finite R (H.piece q)] [∀ q, Module.Free R (H.piece q)] (d : ℤ) :
    Module.Finite R ((G.tensorProduct H).piece d) ∧ Module.Free R ((G.tensorProduct H).piece d) :=
  let e := (tensorProductPieceEquiv G H d).trans (directSumSliceEquivPi (fun i ↦ G.piece i)
    (fun q ↦ H.piece q) (fun _ hi ↦ hG.subsingleton_piece hi)
    (fun _ hq ↦ hH.subsingleton_piece hq) d)
  ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

/-- Finite products of shifted bounded-below degreewise finite-free graded modules remain bounded
below and degreewise finite-free. -/
theorem finite_pi_shift_isBoundedBelow_finite_free {ι : Type*} [Finite ι] {M : ι → Type v}
    [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] (G : ∀ k, InternalGrading R (M k) ℤ)
    (s b : ι → ℤ) (hb : ∀ k, (G k).IsBoundedBelow (b k))
    [∀ k d, Module.Finite R ((G k).piece d)] [∀ k d, Module.Free R ((G k).piece d)] :
    ∃ B : ℤ, (∀ k, ((G k).degreeShift (s k)).IsBoundedBelow B) ∧
      ∀ d : ℤ, Module.Finite R (∀ k : ι, ((G k).degreeShift (s k)).piece d) ∧
        Module.Free R (∀ k : ι, ((G k).degreeShift (s k)).piece d) := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨if h : Nonempty ι then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr h)
      (fun k ↦ b k + s k) else 0, fun k ↦ ?_, fun d ↦ ?_⟩
  · have hne : Nonempty ι := ⟨k⟩; simp only [hne, ↓reduceDIte]
    exact ((hb k).shift (s k)).mono (Finset.inf'_le (f := fun j ↦ b j + s j) (Finset.mem_univ k))
  · have : ∀ k : ι, Module.Finite R (((G k).degreeShift (s k)).piece d) := fun k ↦ by
      rw [degreeShift_piece]; infer_instance
    have : ∀ k : ι, Module.Free R (((G k).degreeShift (s k)).piece d) := fun k ↦ by
      rw [degreeShift_piece]; infer_instance
    exact ⟨inferInstance, inferInstance⟩
end FiniteFreeStability
end InternalGrading

/-! ### Uniformly bounded-below graded towers, tensor--limit commutation, and Mittag--Leffler -/

namespace ModuleTower
section GradedTower
variable {R : Type u} [CommRing R]

section BasicGraded
variable (T : ℤ → ModuleTower.{v} R)
/-- Level `n` of a `ℤ`-graded tower `T : ℤ → ModuleTower R`. -/
abbrev gradedLevel (n : ℕ) : Type v := ⨁ d : ℤ, (T d).obj (op n)

/-- Canonical internal `ℤ`-grading on `gradedLevel T n`. -/
def gradedLevelGrading (n : ℕ) : InternalGrading R (gradedLevel T n) ℤ :=
  ⟨DirectSum.summand R (fun d ↦ (T d).obj (op n)), DirectSum.isInternal_summand⟩

theorem gradedLevelGrading_def (n : ℕ) : gradedLevelGrading T n =
    ⟨DirectSum.summand R (fun d ↦ (T d).obj (op n)), DirectSum.isInternal_summand⟩ := (rfl)

@[simp, grind =] theorem gradedLevelGrading_piece (n : ℕ) (d : ℤ) :
    (gradedLevelGrading T n).piece d = DirectSum.summand R (fun j ↦ (T j).obj (op n)) d := (rfl)

/-- Level-`n` graded transition map `gradedLevel T (n + 1) →ₗ[R] gradedLevel T n`. -/
noncomputable def gradedTransition (n : ℕ) : gradedLevel T (n + 1) →ₗ[R] gradedLevel T n :=
  DirectSum.lmap fun d ↦ (T d).transition n

theorem gradedTransition_def (n : ℕ) :
    gradedTransition T n = DirectSum.lmap fun d ↦ (T d).transition n := (rfl)

@[simp, grind =] theorem gradedTransition_lof (n : ℕ) (d : ℤ) (x : (T d).obj (op (n + 1))) :
    gradedTransition T n (DirectSum.lof R ℤ (fun j ↦ (T j).obj (op (n + 1))) d x) =
      DirectSum.lof R ℤ (fun j ↦ (T j).obj (op n)) d ((T d).transition n x) :=
  DirectSum.lmap_lof (fun j ↦ (T j).transition n) d x

/-- The degreewise inverse limit `⨁ d : ℤ, (T d).lim` of a `ℤ`-graded module tower. -/
abbrev gradedLim : Type v := ⨁ d : ℤ, (T d).lim

/-- Canonical internal `ℤ`-grading on `gradedLim T`. -/
def gradedLimGrading : InternalGrading R (gradedLim T) ℤ :=
  ⟨DirectSum.summand R (fun d ↦ (T d).lim), DirectSum.isInternal_summand⟩

theorem gradedLimGrading_def : gradedLimGrading T =
    ⟨DirectSum.summand R (fun d ↦ (T d).lim), DirectSum.isInternal_summand⟩ := (rfl)

@[simp, grind =] theorem gradedLimGrading_piece (d : ℤ) :
    (gradedLimGrading T).piece d = DirectSum.summand R (fun j ↦ (T j).lim) d := (rfl)

/-- Level-`n` projection `gradedLim T →ₗ[R] gradedLevel T n` from the degreewise limit. -/
noncomputable def gradedLimπ (n : ℕ) : gradedLim T →ₗ[R] gradedLevel T n :=
  DirectSum.lmap fun d ↦ (T d).limπ n

theorem gradedLimπ_def (n : ℕ) : gradedLimπ T n = DirectSum.lmap fun d ↦ (T d).limπ n := (rfl)

@[simp, grind =] theorem gradedLimπ_lof (n : ℕ) (d : ℤ) (x : (T d).lim) :
    gradedLimπ T n (DirectSum.lof R ℤ (fun j ↦ (T j).lim) d x) =
      DirectSum.lof R ℤ (fun j ↦ (T j).obj (op n)) d ((T d).limπ n x) :=
  DirectSum.lmap_lof (fun j ↦ (T j).limπ n) d x

@[simp] theorem gradedTransition_comp_gradedLimπ (n : ℕ) :
    gradedTransition T n ∘ₗ gradedLimπ T (n + 1) = gradedLimπ T n :=
  DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- Elements of `gradedLim T` are determined by their projections `gradedLimπ T n`. -/
theorem gradedLim_ext {T : ℤ → ModuleTower.{v} R} {x y : gradedLim T}
    (h : ∀ n, gradedLimπ T n x = gradedLimπ T n y) : x = y :=
  DirectSum.ext fun d ↦ (T d).lim_ext fun n ↦ by
    simpa [gradedLimπ, DirectSum.lmap_apply] using congrArg (fun f : gradedLevel T n ↦ f d) (h n)

/-- A `ℤ`-graded tower `T` is *uniformly bounded below* at `b` if `(T d)_n` is subsingleton for all
`d < b` and `n : ℕ`. -/
def IsUniformlyBoundedBelow (b : ℤ) : Prop :=
  ∀ d : ℤ, d < b → ∀ n : ℕ, Subsingleton ((T d).obj (op n))

theorem isUniformlyBoundedBelow_def (b : ℤ) :
    IsUniformlyBoundedBelow T b = (∀ d : ℤ, d < b → ∀ n : ℕ, Subsingleton ((T d).obj (op n))) :=
  (rfl)

@[simp, grind =] theorem isUniformlyBoundedBelow_iff (b : ℤ) :
    IsUniformlyBoundedBelow T b ↔ ∀ d : ℤ, d < b → ∀ n : ℕ, Subsingleton ((T d).obj (op n)) :=
  Iff.rfl

/-- In a uniformly bounded-below graded tower, the degreewise limit vanishes below `b`. -/
theorem IsUniformlyBoundedBelow.subsingleton_lim {T : ℤ → ModuleTower.{v} R} {b d : ℤ}
    (hT : IsUniformlyBoundedBelow T b) (hd : d < b) : Subsingleton (T d).lim :=
  ⟨fun _ _ ↦ (T d).lim_ext fun n ↦ have := hT d hd n; Subsingleton.elim _ _⟩

/-- The internal grading on `gradedLim T` is bounded below at `b`. -/
theorem IsUniformlyBoundedBelow.isBoundedBelow_gradedLim {T : ℤ → ModuleTower.{v} R} {b : ℤ}
    (hT : IsUniformlyBoundedBelow T b) : (gradedLimGrading T).IsBoundedBelow b := fun d hd ↦ by
  rw [eq_bot_iff]; intro x hx; obtain ⟨m, rfl⟩ := DirectSum.mem_summand.mp hx
  have := hT.subsingleton_lim hd; rw [Subsingleton.elim m 0, map_zero]; exact Submodule.zero_mem _

/-- Degreewise Mittag--Leffler implies vanishing of `lim¹` in every degree. -/
theorem subsingleton_limOne_of_degreewise_isMittagLeffler
    (hML : ∀ d : ℤ, (T d).IsMittagLeffler) (d : ℤ) : Subsingleton (T d).limOne :=
  (T d).subsingleton_limOne_of_isMittagLeffler (hML d)

/-- Degreewise surjective transition maps imply vanishing of `lim¹` in every degree. -/
theorem subsingleton_limOne_of_degreewise_surjective
    (hsurj : ∀ d : ℤ, ∀ n : ℕ, Function.Surjective ((T d).transition n)) (d : ℤ) :
    Subsingleton (T d).limOne :=
  (T d).subsingleton_limOne_of_isMittagLeffler ((T d).isMittagLeffler_of_surjective (hsurj d))

/-- Degreewise surjective transition maps imply surjective limit projections `gradedLimπ T n`. -/
theorem gradedLimπ_surjective_of_degreewise_surjective
    (hsurj : ∀ d : ℤ, ∀ n : ℕ, Function.Surjective ((T d).transition n)) (n : ℕ) :
    Function.Surjective (gradedLimπ T n) := fun y ↦
  InternalGrading.directSum_lmap_of_mem_range (fun d ↦ (T d).limπ n)
    fun d ↦ (T d).limπ_surjective (hsurj d) n (y d)
end BasicGraded

section TensorTower
variable (T : ℤ → ModuleTower.{v} R) (N : ℤ → Type v) [∀ q, AddCommGroup (N q)]
variable [∀ q, Module R (N q)]
/-- The degree-`d` tensor tower `n ↦ ⨁ i : ℤ, (T i)_n ⊗[R] N_{d - i}`. -/
noncomputable abbrev gradedTensorTower (d : ℤ) : ModuleTower.{v} R where
  obj n := ModuleCat.of R (⨁ i : ℤ, (T i).obj n ⊗[R] N (d - i))
  map f := ModuleCat.ofHom (DirectSum.lmap fun i ↦ ((T i).map f).hom.rTensor (N (d - i)))
  map_id _ := ModuleCat.hom_ext <| DirectSum.linearMap_ext R fun _ ↦
    TensorProduct.ext' fun _ _ ↦ by simp
  map_comp _ _ := ModuleCat.hom_ext <| DirectSum.linearMap_ext R fun _ ↦
    TensorProduct.ext' fun _ _ ↦ by simp [LinearMap.rTensor_tmul]

@[simp] theorem gradedTensorTower_transition (d : ℤ) (n : ℕ) :
    (gradedTensorTower T N d).transition n =
      DirectSum.lmap fun i ↦ ((T i).transition n).rTensor (N (d - i)) := by
  rw [transition_def]; exact DirectSum.linearMap_ext R fun i ↦ TensorProduct.ext' fun x y ↦ by
    simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, DirectSum.lmap_lof,
      LinearMap.rTensor_tmul]; rw [(T i).transition_def]

/-- Tensoring a uniformly bounded-below tower with a bounded-below graded family stays uniformly
bounded below at `b₁ + b₂`. -/
theorem IsUniformlyBoundedBelow.gradedTensorTower {T : ℤ → ModuleTower.{v} R} {b₁ b₂ : ℤ}
    (hT : IsUniformlyBoundedBelow T b₁) (hN : ∀ q < b₂, Subsingleton (N q)) :
    IsUniformlyBoundedBelow (gradedTensorTower T N) (b₁ + b₂) := fun d hd n ↦
  ⟨fun _ _ ↦ DirectSum.ext fun i ↦
    have := InternalGrading.subsingleton_tensor_of_not_mem_Icc (R := R) d i
      (fun j hj ↦ hT j hj n) hN (by rw [Finset.mem_Icc]; omega)
    Subsingleton.elim _ _⟩

/-- Canonical comparison map from the degree-`d` slice of `gradedLim T ⊗ N` to the inverse limit
of `gradedTensorTower T N d`. -/
noncomputable def gradedTensorLimComparison (d : ℤ) :
    (⨁ i : ℤ, (T i).lim ⊗[R] N (d - i)) →ₗ[R] (gradedTensorTower T N d).lim :=
  (gradedTensorTower T N d).limLift
    (fun n ↦ DirectSum.lmap fun i ↦ ((T i).limπ n).rTensor (N (d - i))) fun n ↦ by
      rw [gradedTensorTower_transition]
      exact DirectSum.linearMap_ext R fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp [LinearMap.rTensor_tmul]

@[simp, grind =] theorem limπ_gradedTensorLimComparison (d : ℤ) (n : ℕ)
    (x : ⨁ i : ℤ, (T i).lim ⊗[R] N (d - i)) :
    (gradedTensorTower T N d).limπ n (gradedTensorLimComparison T N d x) =
      DirectSum.lmap (fun i ↦ ((T i).limπ n).rTensor (N (d - i))) x := by
  rw [gradedTensorLimComparison, ← LinearMap.comp_apply, limπ_comp_limLift]

/-- Tensoring a tower with degreewise surjective transitions preserves degreewise surjectivity. -/
theorem gradedTensorTower_transition_surjective
    (hsurj : ∀ i : ℤ, ∀ n : ℕ, Function.Surjective ((T i).transition n)) (d : ℤ) (n : ℕ) :
    Function.Surjective ((gradedTensorTower T N d).transition n) := fun y ↦ by
  rw [gradedTensorTower_transition]
  exact InternalGrading.directSum_lmap_of_mem_range
    (fun i ↦ ((T i).transition n).rTensor (N (d - i)))
    fun i ↦ LinearMap.rTensor_surjective (N (d - i)) (hsurj i n) (y i)
end TensorTower

private noncomputable def rTensorLimEquiv (F : ModuleTower.{v} R) (K : Type v) [AddCommGroup K]
    [Module R K] [Module.Finite R K] [Module.Free R K] : F.lim ⊗[R] K ≃ₗ[R] (F.lTensor K).lim :=
  (TensorProduct.comm R F.lim K).trans (F.lTensorLimEquiv K)

private lemma comm_rTensor_eq_lTensor_comm {A B K : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup K] [Module R K] (f : A →ₗ[R] B) (u : A ⊗[R] K) :
    TensorProduct.comm R B K (f.rTensor K u) = f.lTensor K (TensorProduct.comm R A K u) :=
  u.inductionOn (fun _ _ ↦ by simp [LinearMap.rTensor_tmul]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]

section SliceLimit
variable (T : ℤ → ModuleTower.{v} R) (N : ℤ → Type v) [∀ q, AddCommGroup (N q)]
variable [∀ q, Module R (N q)] {b₁ b₂ : ℤ} (hT : IsUniformlyBoundedBelow T b₁)
variable (hN : ∀ q < b₂, Subsingleton (N q)) [hfin : ∀ q, Module.Finite R (N q)]
variable [hfree : ∀ q, Module.Free R (N q)]
include hT hN hfin hfree
/-- **Finite-Slice Tensor-Limit Commutation**: `gradedTensorLimComparison` is bijective in every
degree `d` for uniformly bounded-below `T` and bounded-below degreewise finite-free `N`. -/
theorem gradedTensorLimComparison_bijective (d : ℤ) :
    Function.Bijective (gradedTensorLimComparison T N d) := by
  refine ⟨fun x y hxy ↦ DirectSum.ext fun i ↦ ?_, fun y ↦ ?_⟩
  · by_cases hi : i ∈ Finset.Icc b₁ (d - b₂)
    · apply (rTensorLimEquiv (T i) (N (d - i))).injective
      apply ((T i).lTensor (N (d - i))).lim_ext; intro n
      have h1 := congrArg ((gradedTensorTower T N d).limπ n) hxy
      rw [limπ_gradedTensorLimComparison, limπ_gradedTensorLimComparison] at h1
      have hcoord := congrArg (fun f : ⨁ j : ℤ, (T j).obj (op n) ⊗[R] N (d - j) ↦ f i) h1
      simp only [DirectSum.lmap_apply] at hcoord
      simp only [rTensorLimEquiv, LinearEquiv.trans_apply, lTensorLimEquiv_apply,
        (T i).limπ_lTensorLim, ← comm_rTensor_eq_lTensor_comm, hcoord]
    · have := InternalGrading.subsingleton_tensor_of_not_mem_Icc (R := R) d i
        (fun _ h ↦ hT.subsingleton_lim h) hN hi; exact Subsingleton.elim _ _
  · let yi (i : Finset.Icc b₁ (d - b₂)) : ((T i.1).lTensor (N (d - i.1))).lim :=
      ⟨fun n ↦ TensorProduct.comm R _ _ (((gradedTensorTower T N d).limπ n y) i.1),
        ((T i.1).lTensor (N (d - i.1))).mem_lim.mpr fun n ↦ by
          have htr := congrArg (fun f : (gradedTensorTower T N d).obj (op n) ↦ f i.1)
            (LinearMap.congr_fun ((gradedTensorTower T N d).transition_comp_limπ n) y)
          simp only [LinearMap.comp_apply, gradedTensorTower_transition, DirectSum.lmap_apply]
            at htr; rw [lTensor_transition, ← comm_rTensor_eq_lTensor_comm, htr]⟩
    let slice := InternalGrading.directSumSliceEquivPi (R := R) (fun i ↦ (T i).lim) N
      (fun _ hi ↦ hT.subsingleton_lim hi) hN d
    let x := slice.symm fun i ↦ (rTensorLimEquiv (T i.1) (N (d - i.1))).symm (yi i)
    refine ⟨x, (gradedTensorTower T N d).lim_ext fun n ↦ DirectSum.ext fun j ↦ ?_⟩
    rw [limπ_gradedTensorLimComparison, DirectSum.lmap_apply]
    by_cases hj : j ∈ Finset.Icc b₁ (d - b₂)
    · have hx : x j = (rTensorLimEquiv (T j) (N (d - j))).symm (yi ⟨j, hj⟩) := by
        simpa [x, slice] using congrArg (fun f ↦ f ⟨j, hj⟩)
          (slice.apply_symm_apply fun i ↦ (rTensorLimEquiv (T i.1) (N (d - i.1))).symm (yi i))
      rw [hx]; apply (TensorProduct.comm R ((T j).obj (op n)) (N (d - j))).injective
      rw [comm_rTensor_eq_lTensor_comm]
      simp only [rTensorLimEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply,
        lTensor_limπ_lTensorLimEquiv_symm]; rfl
    · have := InternalGrading.subsingleton_tensor_of_not_mem_Icc (R := R) d j
        (fun k hk ↦ hT k hk n) hN hj
      exact Subsingleton.elim _ _

/-- Canonical degree-`d` `LinearEquiv` commuting tensoring with a bounded-below degreewise
finite-free graded module past a uniformly bounded-below degreewise inverse limit. -/
noncomputable def gradedTensorLimEquiv (d : ℤ) :
    (⨁ i : ℤ, (T i).lim ⊗[R] N (d - i)) ≃ₗ[R] (gradedTensorTower T N d).lim :=
  LinearEquiv.ofBijective (gradedTensorLimComparison T N d)
    (gradedTensorLimComparison_bijective T N hT hN d)

theorem gradedTensorLimEquiv_def (d : ℤ) : gradedTensorLimEquiv T N hT hN d =
    LinearEquiv.ofBijective (gradedTensorLimComparison T N d)
      (gradedTensorLimComparison_bijective T N hT hN d) := (rfl)

@[simp, grind =] theorem gradedTensorLimEquiv_apply (d : ℤ)
    (x : ⨁ i : ℤ, (T i).lim ⊗[R] N (d - i)) :
    gradedTensorLimEquiv T N hT hN d x = gradedTensorLimComparison T N d x := (rfl)
end SliceLimit

section TotalTensorEquiv
variable (T : ℤ → ModuleTower.{v} R) {N : Type v} [AddCommGroup N] [Module R N]
variable (H : InternalGrading R N ℤ) {b₁ b₂ : ℤ} (hT : IsUniformlyBoundedBelow T b₁)
variable (hH : H.IsBoundedBelow b₂) [hfin : ∀ q, Module.Finite R (H.piece q)]
variable [hfree : ∀ q, Module.Free R (H.piece q)]
include hT hH hfin hfree
/-- Total graded tensor-limit equivalence
`gradedLim T ⊗[R] N ≃ₗ[R] gradedLim (gradedTensorTower T (fun q ↦ H.piece q))`. -/
noncomputable def gradedLimTensorEquiv :
    gradedLim T ⊗[R] N ≃ₗ[R] gradedLim (gradedTensorTower T (fun q ↦ H.piece q)) :=
  (InternalGrading.directSumTensorEquiv (fun i ↦ (T i).lim) H).trans
    (DirectSum.congrLinearEquiv fun d ↦
      gradedTensorLimEquiv T (fun q ↦ H.piece q) hT (fun _ hq ↦ hH.subsingleton_piece hq) d)

theorem gradedLimTensorEquiv_def : gradedLimTensorEquiv T H hT hH =
    (InternalGrading.directSumTensorEquiv (fun i ↦ (T i).lim) H).trans
      (DirectSum.congrLinearEquiv fun d ↦
        gradedTensorLimEquiv T (fun q ↦ H.piece q) hT (fun _ hq ↦ hH.subsingleton_piece hq) d) :=
  (rfl)

/-- Level-`n` projection compatibility of `gradedLimTensorEquiv`. -/
@[simp, grind =] theorem gradedLimπ_gradedLimTensorEquiv (n : ℕ) (z : gradedLim T ⊗[R] N) :
    gradedLimπ (gradedTensorTower T (fun q ↦ H.piece q)) n (gradedLimTensorEquiv T H hT hH z) =
      InternalGrading.directSumTensorEquiv (fun i ↦ (T i).obj (op n)) H
        (TensorProduct.map (gradedLimπ T n) LinearMap.id z) := DirectSum.ext fun d ↦ by
  simp only [gradedLimπ, DirectSum.lmap_apply, gradedLimTensorEquiv, LinearEquiv.trans_apply,
    DirectSum.coe_congrLinearEquiv, LinearEquiv.coe_coe, gradedTensorLimEquiv_apply]
  rw [limπ_gradedTensorLimComparison]
  exact (InternalGrading.directSumTensorEquiv_map_lmap _ H (fun i ↦ (T i).limπ n) z d).symm

/-- **Joint Injectivity of Limit Projections after Tensoring**: the maps `gradedLimπ T n ⊗ id_N`
are jointly injective on `gradedLim T ⊗[R] N`. -/
theorem gradedLim_rTensor_jointly_injective {z₁ z₂ : gradedLim T ⊗[R] N}
    (h : ∀ n, TensorProduct.map (gradedLimπ T n) LinearMap.id z₁ =
      TensorProduct.map (gradedLimπ T n) LinearMap.id z₂) : z₁ = z₂ :=
  (gradedLimTensorEquiv T H hT hH).injective <| gradedLim_ext fun n ↦ by
    rw [gradedLimπ_gradedLimTensorEquiv, gradedLimπ_gradedLimTensorEquiv, h n]
end TotalTensorEquiv

/-- Exactness of `0 → gradedLim S → gradedLim T → gradedLim U → 0` for a levelwise short exact
sequence of graded towers whose kernel tower `S` is degreewise Mittag--Leffler. -/
theorem exact_gradedLim_of_isMittagLeffler {S T U : ℤ → ModuleTower.{v} R}
    (f : ∀ d, S d ⟶ T d) (g : ∀ d, T d ⟶ U d)
    (hf : ∀ d n, Function.Injective ((f d).app (op n)).hom)
    (hfg : ∀ d n, Function.Exact ((f d).app (op n)).hom ((g d).app (op n)).hom)
    (hg : ∀ d n, Function.Surjective ((g d).app (op n)).hom) (hML : ∀ d, (S d).IsMittagLeffler) :
    Function.Injective (DirectSum.lmap fun d ↦ limMap (f d)) ∧
      Function.Exact (DirectSum.lmap fun d ↦ limMap (f d)) (DirectSum.lmap fun d ↦ limMap (g d)) ∧
      Function.Surjective (DirectSum.lmap fun d ↦ limMap (g d)) :=
  ⟨fun _ _ hxy ↦ DirectSum.ext fun d ↦ limMap_injective (hf d)
      (by simpa [DirectSum.lmap_apply] using congrArg (fun h ↦ h d) hxy),
    Function.Exact.of_comp_of_mem_range (funext fun x ↦ DirectSum.ext fun d ↦ by
      simpa [DirectSum.lmap_apply] using (exact_limMap (hf d) (hfg d)).apply_apply_eq_zero (x d))
      fun y hy ↦ InternalGrading.directSum_lmap_of_mem_range (fun d ↦ limMap (f d)) fun d ↦
        (exact_limMap (hf d) (hfg d) (y d)).mp
          (by simpa [DirectSum.lmap_apply] using congrArg (fun h ↦ h d) hy),
    fun y ↦ InternalGrading.directSum_lmap_of_mem_range (fun d ↦ limMap (g d)) fun d ↦ by
      have : Subsingleton (S d).limOne := (S d).subsingleton_limOne_of_isMittagLeffler (hML d)
      exact limMap_surjective_of_subsingleton_limOne (hfg d) (hg d) (y d)⟩
end GradedTower

/-! ### Canonical comodule structure on degreewise inverse limits -/

section GradedComoduleLimit
variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
variable (T : ℤ → ModuleTower.{v} R) (GC : InternalGrading R C ℤ) {b : ℤ}
variable (hT : IsUniformlyBoundedBelow T b) (hGC : GC.IsNonneg)
variable [hfin : ∀ q, Module.Finite R (GC.piece q)] [hfree : ∀ q, Module.Free R (GC.piece q)]
variable [hcom : ∀ n, Comodule R C (gradedLevel T n)]
local notation "TC" => gradedTensorTower T (fun q ↦ GC.piece q)

omit hT hGC hfin hfree in
private noncomputable def levelCoactSlice (d : ℤ) (n : ℕ) : (T d).lim →ₗ[R] (TC d).obj (op n) :=
  DirectSum.component R ℤ (fun k ↦ ⨁ j : ℤ, (T j).obj (op n) ⊗[R] GC.piece (k - j)) d ∘ₗ
    (InternalGrading.directSumTensorEquiv (fun j ↦ (T j).obj (op n)) GC).toLinearMap ∘ₗ
    Comodule.coact (R := R) (C := C) (M := gradedLevel T n) ∘ₗ
    DirectSum.lof R ℤ (fun j ↦ (T j).obj (op n)) d ∘ₗ (T d).limπ n

omit hT hGC hfin hfree in
private lemma levelCoactSlice_compat
    (hcompat : ∀ n, TensorProduct.map (gradedTransition T n) (LinearMap.id : C →ₗ[R] C) ∘ₗ
      Comodule.coact (R := R) (C := C) (M := gradedLevel T (n + 1)) =
      Comodule.coact (R := R) (C := C) (M := gradedLevel T n) ∘ₗ gradedTransition T n)
    (d : ℤ) (n : ℕ) :
    (TC d).transition n ∘ₗ levelCoactSlice T GC d (n + 1) = levelCoactSlice T GC d n :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, gradedTensorTower_transition]
    simp only [levelCoactSlice, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change DirectSum.lmap (fun i ↦ ((T i).transition n).rTensor (GC.piece (d - i)))
      (InternalGrading.directSumTensorEquiv (fun j ↦ (T j).obj (op (n + 1))) GC
        (Comodule.coact (DirectSum.lof R ℤ _ d ((T d).limπ (n + 1) x))) d) = _
    rw [← InternalGrading.directSumTensorEquiv_map_lmap _ GC (fun i ↦ (T i).transition n)]
    have hcomp := LinearMap.congr_fun (hcompat n)
      (DirectSum.lof R ℤ (fun j ↦ (T j).obj (op (n + 1))) d ((T d).limπ (n + 1) x))
    simp only [LinearMap.comp_apply, gradedTransition_lof] at hcomp
    change InternalGrading.directSumTensorEquiv (fun j ↦ (T j).obj (op n)) GC
      (TensorProduct.map (gradedTransition T n) LinearMap.id
        (Comodule.coact (DirectSum.lof R ℤ _ d ((T d).limπ (n + 1) x)))) d = _
    rw [hcomp, ← LinearMap.comp_apply ((T d).transition n), (T d).transition_comp_limπ n]; rfl

section LimitCoact
variable (hcompat : ∀ n, TensorProduct.map (gradedTransition T n) (LinearMap.id : C →ₗ[R] C) ∘ₗ
  Comodule.coact (R := R) (C := C) (M := gradedLevel T (n + 1)) =
  Comodule.coact (R := R) (C := C) (M := gradedLevel T n) ∘ₗ gradedTransition T n)
include GC hT hGC hfin hfree hcom hcompat

/-- Canonical coaction `gradedLim T →ₗ[R] gradedLim T ⊗[R] C` on the degreewise inverse limit. -/
noncomputable def gradedLimCoact : gradedLim T →ₗ[R] gradedLim T ⊗[R] C :=
  (gradedLimTensorEquiv T GC hT hGC).symm.toLinearMap ∘ₗ DirectSum.lmap fun d ↦
    (TC d).limLift (levelCoactSlice T GC d) (levelCoactSlice_compat T GC hcompat d)

/-- Definitional slice-projection formula characterizing `gradedLimCoact`. -/
theorem gradedLimCoact_def (x : gradedLim T) (n : ℕ) (d : ℤ) :
    (TC d).limπ n (gradedLimTensorEquiv T GC hT hGC.isBoundedBelow
        (gradedLimCoact T GC hT hGC hcompat x) d) =
      InternalGrading.directSumTensorEquiv (fun j ↦ (T j).obj (op n)) GC
        (Comodule.coact (R := R) (C := C) (M := gradedLevel T n)
          (DirectSum.lof R ℤ (fun j ↦ (T j).obj (op n)) d ((T d).limπ n (x d)))) d := by
  simp only [gradedLimCoact, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply, DirectSum.lmap_apply, ← LinearMap.comp_apply,
    limπ_comp_limLift]; rfl

variable [hgr : ∀ n, Comodule.IsGraded GC (gradedLevelGrading T n)]
include hgr
/-- `gradedLimπ T n` intertwines `gradedLimCoact` with the level-`n` coaction. -/
@[simp, grind =] theorem map_gradedLimπ_comp_gradedLimCoact (n : ℕ) :
    TensorProduct.map (gradedLimπ T n) (LinearMap.id : C →ₗ[R] C) ∘ₗ
        gradedLimCoact T GC hT hGC hcompat =
      Comodule.coact (R := R) (C := C) (M := gradedLevel T n) ∘ₗ gradedLimπ T n := by
  refine DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun x ↦
    (InternalGrading.directSumTensorEquiv (fun j ↦ (T j).obj (op n)) GC).injective ?_
  simp only [LinearMap.comp_apply]; rw [← gradedLimπ_gradedLimTensorEquiv T GC hT hGC n]
  refine DirectSum.ext fun k ↦ ?_
  simp only [gradedLimCoact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, gradedLimπ, DirectSum.lmap_lof]
  by_cases hkd : k = d
  · subst hkd; simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    change ((TC k).limπ n ∘ₗ (TC k).limLift (levelCoactSlice T GC k) _) x = _
    rw [limπ_comp_limLift]; rfl
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hkd]
    exact (InternalGrading.directSumTensorEquiv_eq_zero_of_mem_piece_ne _ GC hkd
      (Comodule.IsGraded.coact_mem (GC := GC) (GM := gradedLevelGrading T n)
        (DirectSum.lof_mem_summand d ((T d).limπ n x)))).symm

/-- **Canonical Comodule Structure on the Degreewise Inverse Limit**: `gradedLim T` carries a
canonical right `C`-comodule structure compatible with all projections `gradedLimπ T n`. -/
@[instance_reducible]
noncomputable def gradedLimComodule : Comodule R C (gradedLim T) where
  coact := gradedLimCoact T GC hT hGC hcompat
  coassoc := by
    have hff (d : ℤ) := InternalGrading.tensorProduct_piece_finite_free hGC hGC d
    have : ∀ d : ℤ, Module.Finite R ((GC.tensorProduct GC).piece d) := fun d ↦ (hff d).1
    have : ∀ d : ℤ, Module.Free R ((GC.tensorProduct GC).piece d) := fun d ↦ (hff d).2
    refine LinearMap.ext fun x ↦ gradedLim_rTensor_jointly_injective T (GC.tensorProduct GC) hT
      (hGC.tensorProduct hGC) fun n ↦ ?_
    have h1 := LinearMap.congr_fun (map_gradedLimπ_comp_gradedLimCoact T GC hT hGC hcompat n) x
    simp only [LinearMap.comp_apply] at h1 ⊢
    have hL (w : gradedLim T ⊗[R] C) :
        TensorProduct.map (gradedLimπ T n) (LinearMap.id : C ⊗[R] C →ₗ[R] C ⊗[R] C)
            (TensorProduct.assoc R _ C C ((gradedLimCoact T GC hT hGC hcompat).rTensor C w)) =
          TensorProduct.assoc R _ C C ((Comodule.coact (R := R) (C := C) (M := gradedLevel T n))
            |>.rTensor C (TensorProduct.map (gradedLimπ T n) LinearMap.id w)) :=
      w.inductionOn (fun m c ↦ by
        have hm := LinearMap.congr_fun (map_gradedLimπ_comp_gradedLimCoact T GC hT hGC hcompat n) m
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply] at hm ⊢; rw [← hm]
        exact (gradedLimCoact T GC hT hGC hcompat m).inductionOn (fun _ _ ↦ by simp)
          fun _ _ h₁ h₂ ↦ by simp [TensorProduct.add_tmul, h₁, h₂])
        fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    have hR (w : gradedLim T ⊗[R] C) :
        TensorProduct.map (gradedLimπ T n) (LinearMap.id : C ⊗[R] C →ₗ[R] C ⊗[R] C)
            (Coalgebra.comul.lTensor (gradedLim T) w) = Coalgebra.comul.lTensor (gradedLevel T n)
              (TensorProduct.map (gradedLimπ T n) LinearMap.id w) :=
      w.inductionOn (fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    rw [LinearEquiv.coe_coe, hL, hR, h1, Comodule.coassoc_apply]
  lTensor_counit_comp_coact := LinearMap.ext fun x ↦
    (TensorProduct.rid R (gradedLim T)).injective <| gradedLim_ext fun n ↦ by
      have h1 := LinearMap.congr_fun (map_gradedLimπ_comp_gradedLimCoact T GC hT hGC hcompat n) x
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TensorProduct.rid_tmul, one_smul] at h1 ⊢
      have hcomm (w : gradedLim T ⊗[R] C) :
          gradedLimπ T n (TensorProduct.rid R (gradedLim T) (Coalgebra.counit.lTensor _ w)) =
            TensorProduct.rid R (gradedLevel T n)
              (Coalgebra.counit.lTensor _ (TensorProduct.map (gradedLimπ T n) LinearMap.id w)) :=
        w.inductionOn (fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
      rw [hcomm, h1, Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]

local notation "cLim" => gradedLimComodule T GC hT hGC hcompat

/-- The canonical limit comodule structure on `gradedLim T` is `ℤ`-graded. -/
theorem isGraded_gradedLimComodule :
    let : Comodule R C (gradedLim T) := cLim; Comodule.IsGraded GC (gradedLimGrading T) := by
  let : Comodule R C (gradedLim T) := cLim
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun d _ hx ↦ ?_⟩
  rw [add_zero]; obtain ⟨m, rfl⟩ := DirectSum.mem_summand.mp hx
  let t := (gradedTensorLimEquiv T (fun q ↦ GC.piece q) hT
    (fun _ hq ↦ hGC.subsingleton_piece hq) d).symm
      ((TC d).limLift (levelCoactSlice T GC d) (levelCoactSlice_compat T GC hcompat d) m)
  have hval : Comodule.coact (R := R) (C := C) (M := gradedLim T)
      (DirectSum.of (fun j ↦ (T j).lim) d m) =
      (InternalGrading.directSumTensorEquiv (fun j ↦ (T j).lim) GC).symm
        (DirectSum.lof R ℤ _ d t) := by
    change gradedLimCoact T GC hT hGC hcompat (DirectSum.lof R ℤ (fun j ↦ (T j).lim) d m) = _
    simp only [gradedLimCoact, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lmap_lof,
      gradedLimTensorEquiv, LinearEquiv.symm_trans_apply]
    congr 1; apply (DirectSum.congrLinearEquiv fun k ↦ gradedTensorLimEquiv T (fun q ↦ GC.piece q)
      hT (fun _ hq ↦ hGC.subsingleton_piece hq) k).injective
    rw [LinearEquiv.apply_symm_apply]; refine DirectSum.ext fun k ↦ ?_
    rw [DirectSum.coe_congrLinearEquiv]; by_cases hk : k = d
    · subst hk; simp [DirectSum.lof_eq_of, t]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hk]
  rw [hval]
  refine DirectSum.induction_on t (by simp) (fun i u ↦ u.inductionOn (fun a c ↦ by
    rw [← DirectSum.lof_eq_of R, InternalGrading.directSumTensorEquiv_symm_lof_lof]
    simpa only [add_sub_cancel] using
      (gradedLimGrading T).tmul_mem_tensorProduct GC (DirectSum.lof_mem_summand i a) c.2)
    fun _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
    fun _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb

/-- Each limit projection `gradedLimπ T n` is a morphism of right `C`-comodules. -/
noncomputable def gradedLimπComodHom (n : ℕ) :
    let : Comodule R C (gradedLim T) := cLim; Comodule.Hom R C (gradedLim T) (gradedLevel T n) :=
  let : Comodule R C (gradedLim T) := cLim
  ⟨gradedLimπ T n, map_gradedLimπ_comp_gradedLimCoact T GC hT hGC hcompat n⟩

theorem gradedLimπComodHom_def (n : ℕ) :
    let : Comodule R C (gradedLim T) := cLim
    (gradedLimπComodHom T GC hT hGC hcompat n).toLinearMap = gradedLimπ T n := (rfl)

@[simp] theorem gradedLimπComodHom_apply (n : ℕ) (x : gradedLim T) :
    let : Comodule R C (gradedLim T) := cLim
    gradedLimπComodHom T GC hT hGC hcompat n x = gradedLimπ T n x := (rfl)

omit GC hT hGC hfin hfree hcom hcompat hgr in
private noncomputable def gradedLimLiftLinear {P : Type v} [AddCommGroup P] [Module R P]
    (GP : InternalGrading R P ℤ) (f : ∀ n, P →ₗ[R] gradedLevel T n)
    (hf_compat : ∀ n, gradedTransition T n ∘ₗ f (n + 1) = f n) : P →ₗ[R] gradedLim T :=
  DirectSum.lmap (fun d ↦ (T d).limLift
    (fun n ↦ DirectSum.component R ℤ (fun j ↦ (T j).obj (op n)) d ∘ₗ f n ∘ₗ (GP.piece d).subtype)
    fun n ↦ LinearMap.ext fun p ↦ by
      change (T d).transition n ((f (n + 1) p.1) d) = (f n p.1) d
      simpa [gradedTransition, DirectSum.lmap_apply] using
        congrArg (fun u : gradedLevel T n ↦ u d) (LinearMap.congr_fun (hf_compat n) p.1)) ∘ₗ
    (DirectSum.decomposeLinearEquiv GP.piece).toLinearMap

omit GC hT hGC hfin hfree hcom hcompat hgr in
private lemma gradedLimπ_comp_gradedLimLiftLinear {P : Type v} [AddCommGroup P] [Module R P]
    (GP : InternalGrading R P ℤ) (f : ∀ n, P →ₗ[R] gradedLevel T n) (hf_homog : ∀ n,
      TauCeti.LinearMap.IsHomogeneous (f n) GP.piece (gradedLevelGrading T n).piece 0)
    (hf_compat : ∀ n, gradedTransition T n ∘ₗ f (n + 1) = f n) (n : ℕ) :
    gradedLimπ T n ∘ₗ gradedLimLiftLinear T GP f hf_compat = f n :=
  GP.linearMap_ext fun d p hp ↦ by
    obtain ⟨m, hm⟩ := DirectSum.mem_summand.mp (show f n p ∈
      DirectSum.summand R (fun j ↦ (T j).obj (op n)) d by simpa using (hf_homog n).map_mem hp)
    change gradedLimπ T n (DirectSum.lmap _ (DirectSum.decomposeLinearEquiv GP.piece
      (⟨p, hp⟩ : GP.piece d).1)) = f n p
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lmap_lof, gradedLimπ_lof, ← hm,
      DirectSum.lof_eq_of]; congr 1
    change ((T d).limπ n ∘ₗ (T d).limLift _ _) (⟨p, hp⟩ : GP.piece d) = m
    rw [limπ_comp_limLift]; change (f n p) d = m; rw [← hm, DirectSum.of_eq_same]

section Lift
variable {P : Type v} [AddCommGroup P] [Module R P] [Comodule R C P] (GP : InternalGrading R P ℤ)
variable (f : ∀ n, Comodule.Hom R C P (gradedLevel T n))
variable (hf_homog : ∀ n, TauCeti.LinearMap.IsHomogeneous (f n).toLinearMap
  GP.piece (gradedLevelGrading T n).piece 0)
variable (hf_compat : ∀ n, gradedTransition T n ∘ₗ (f (n + 1)).toLinearMap = (f n).toLinearMap)
/-- **Universal Property of the Degreewise Limit Comodule**: compatible degree-`0` comodule
morphisms from `(P, GP)` factor through `gradedLim T`. -/
noncomputable def gradedLimLiftComodHom :
    let : Comodule R C (gradedLim T) := cLim; Comodule.Hom R C P (gradedLim T) :=
  let : Comodule R C (gradedLim T) := cLim
  let liftTotal := gradedLimLiftLinear T GP (fun n ↦ (f n).toLinearMap) hf_compat
  have hfac :=
    gradedLimπ_comp_gradedLimLiftLinear T GP (fun n ↦ (f n).toLinearMap) hf_homog hf_compat
  { toLinearMap := liftTotal
    map_coact := LinearMap.ext fun p ↦ gradedLim_rTensor_jointly_injective T GC hT hGC fun n ↦ by
      have hcomp := LinearMap.congr_fun (map_gradedLimπ_comp_gradedLimCoact T GC hT hGC hcompat n)
        (liftTotal p)
      simp only [LinearMap.comp_apply] at hcomp ⊢
      change TensorProduct.map (gradedLimπ T n) LinearMap.id
          (TensorProduct.map liftTotal LinearMap.id (Comodule.coact p)) =
        TensorProduct.map (gradedLimπ T n) LinearMap.id
          (gradedLimCoact T GC hT hGC hcompat (liftTotal p))
      rw [hcomp, ← LinearMap.comp_apply (gradedLimπ T n), hfac n,
        ← LinearMap.comp_apply (TensorProduct.map (gradedLimπ T n) LinearMap.id),
        ← TensorProduct.map_comp, LinearMap.comp_id, hfac n, Comodule.Hom.map_coact_apply]; rfl }

/-- Pointwise projection formula for `gradedLimLiftComodHom`. -/
@[simp] theorem gradedLimπ_gradedLimLiftComodHom (n : ℕ) (p : P) :
    let : Comodule R C (gradedLim T) := cLim
    gradedLimπ T n (gradedLimLiftComodHom T GC hT hGC hcompat GP f hf_homog hf_compat p) =
      f n p :=
  LinearMap.congr_fun
    (gradedLimπ_comp_gradedLimLiftLinear T GP (fun k ↦ (f k).toLinearMap) hf_homog hf_compat n) p

/-- Factorization in the universal property of `gradedLimComodule`. -/
theorem gradedLimπComodHom_comp_gradedLimLiftComodHom (n : ℕ) :
    let : Comodule R C (gradedLim T) := cLim
    (gradedLimπComodHom T GC hT hGC hcompat n).comp
      (gradedLimLiftComodHom T GC hT hGC hcompat GP f hf_homog hf_compat) = f n :=
  let : Comodule R C (gradedLim T) := cLim
  Comodule.Hom.ext fun p ↦ gradedLimπ_gradedLimLiftComodHom T GC hT hGC hcompat GP f hf_homog
    hf_compat n p
end Lift

/-- Uniqueness in the universal property of `gradedLimComodule`. -/
theorem gradedLimLiftComodHom_unique {P : Type v} [AddCommGroup P] [Module R P] [Comodule R C P] :
    let : Comodule R C (gradedLim T) := cLim
    ∀ (g₁ g₂ : Comodule.Hom R C P (gradedLim T)),
      (∀ n, (gradedLimπComodHom T GC hT hGC hcompat n).comp g₁ =
        (gradedLimπComodHom T GC hT hGC hcompat n).comp g₂) → g₁ = g₂ :=
  let : Comodule R C (gradedLim T) := cLim
  fun _ _ h ↦ Comodule.Hom.ext fun p ↦ gradedLim_ext fun n ↦
    congrArg (fun k : Comodule.Hom R C P (gradedLevel T n) ↦ k p) (h n)
end LimitCoact
end GradedComoduleLimit

/-! ### Comodule equivariance of tensor--limit commutation -/

section GradedBialgebraTensorLimit
variable {R : Type u} [CommRing R] {C : Type v} [Ring C] [Bialgebra R C]
variable (T : ℤ → ModuleTower.{v} R) {N : Type v} [AddCommGroup N] [Module R N] [Comodule R C N]
variable (GN : InternalGrading R N ℤ) [hcom : ∀ n, Comodule R C (gradedLevel T n)]
local notation "TT" => gradedTensorTower T (fun q ↦ GN.piece q)

private lemma map_coact_transport_of_comm {M₁ M₂ P₁ P₂ : Type v} [AddCommGroup M₁] [Module R M₁]
    [Comodule R C M₁] [AddCommGroup M₂] [Module R M₂] [Comodule R C M₂] [AddCommGroup P₁]
    [Module R P₁] [AddCommGroup P₂] [Module R P₂] (e₂ : M₂ ≃ₗ[R] P₂) (g : M₁ →ₗ[R] P₁)
    (h : P₁ →ₗ[R] P₂) (f : Comodule.Hom R C M₁ M₂)
    (hcomm : h ∘ₗ g = e₂.toLinearMap ∘ₗ f.toLinearMap) (z : M₁) :
    TensorProduct.map h (LinearMap.id : C →ₗ[R] C)
        (TensorProduct.map g (LinearMap.id : C →ₗ[R] C) (Comodule.coact z)) =
      TensorProduct.map e₂.toLinearMap (LinearMap.id : C →ₗ[R] C)
        (Comodule.coact (e₂.symm (h (g z)))) := by
  have hfg : h (g z) = e₂ (f z) := LinearMap.congr_fun hcomm z
  rw [hfg, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply (TensorProduct.map h LinearMap.id),
    ← TensorProduct.map_comp, LinearMap.comp_id, hcomm,
    show TensorProduct.map (e₂.toLinearMap ∘ₗ f.toLinearMap) (LinearMap.id : C →ₗ[R] C) =
      TensorProduct.map e₂.toLinearMap LinearMap.id ∘ₗ TensorProduct.map f.toLinearMap LinearMap.id
      by rw [← TensorProduct.map_comp, LinearMap.comp_id]]
  exact congrArg (TensorProduct.map e₂.toLinearMap LinearMap.id) (f.map_coact_apply z)

/-- Right `C`-comodule structure on `gradedLevel (gradedTensorTower T (fun q ↦ GN.piece q)) n`
transported from `Comodule.tensor R C (gradedLevel T n) N` along `directSumTensorEquiv`. -/
@[instance_reducible]
noncomputable def gradedTensorLevelComodule (n : ℕ) : Comodule R C (gradedLevel TT n) :=
  let : Comodule R C (gradedLevel T n ⊗[R] N) := Comodule.tensor R C (gradedLevel T n) N
  Comodule.Transport (InternalGrading.directSumTensorEquiv (fun i ↦ (T i).obj (op n)) GN)

theorem gradedTensorLevelComodule_def (n : ℕ) :
    gradedTensorLevelComodule (C := C) T GN n =
      (let : Comodule R C (gradedLevel T n ⊗[R] N) := Comodule.tensor R C (gradedLevel T n) N
      Comodule.Transport (InternalGrading.directSumTensorEquiv (fun i ↦ (T i).obj (op n)) GN)) :=
  (rfl)

/-- Levelwise transitions of `gradedTensorTower T (fun q ↦ GN.piece q)` intertwine the transported
comodule coactions `gradedTensorLevelComodule`. -/
theorem gradedTensorLevel_transition_compat
    (hcompat : ∀ n, TensorProduct.map (gradedTransition T n) (LinearMap.id : C →ₗ[R] C) ∘ₗ
      Comodule.coact (R := R) (C := C) (M := gradedLevel T (n + 1)) =
      Comodule.coact (R := R) (C := C) (M := gradedLevel T n) ∘ₗ gradedTransition T n) (n : ℕ) :
    let : ∀ k, Comodule R C (gradedLevel TT k) := gradedTensorLevelComodule T GN
    TensorProduct.map (gradedTransition TT n) (LinearMap.id : C →ₗ[R] C) ∘ₗ
        Comodule.coact (R := R) (C := C) (M := gradedLevel TT (n + 1)) =
      Comodule.coact (R := R) (C := C) (M := gradedLevel TT n) ∘ₗ gradedTransition TT n := by
  let : ∀ k, Comodule R C (gradedLevel TT k) := gradedTensorLevelComodule T GN
  let e (k : ℕ) := InternalGrading.directSumTensorEquiv (fun i ↦ (T i).obj (op k)) GN
  let : Comodule R C (gradedLevel T (n + 1) ⊗[R] N) := Comodule.tensor R C (gradedLevel T (n + 1)) N
  let : Comodule R C (gradedLevel T n ⊗[R] N) := Comodule.tensor R C (gradedLevel T n) N
  refine LinearMap.ext fun y ↦ ?_; obtain ⟨z, rfl⟩ := (e (n + 1)).surjective y
  simp only [LinearMap.comp_apply, Comodule.transport_coact_apply]
  rw [LinearEquiv.symm_apply_apply]
  exact map_coact_transport_of_comm (e n) (e (n + 1)).toLinearMap (gradedTransition TT n)
    (Comodule.Hom.tensorMap ⟨gradedTransition T n, hcompat n⟩ (Comodule.Hom.id R C N))
    (LinearMap.ext fun u ↦ DirectSum.ext fun d ↦ by
      simp only [LinearMap.comp_apply, gradedTransition, DirectSum.lmap_apply,
        gradedTensorTower_transition, LinearEquiv.coe_coe, e]
      exact (InternalGrading.directSumTensorEquiv_map_lmap _ GN
        (fun i ↦ (T i).transition n) u d).symm) z

variable (GC : InternalGrading R C ℤ) [hgr : ∀ n, Comodule.IsGraded GC (gradedLevelGrading T n)]
variable [Comodule.IsGraded GC GN]
variable (hmul : ∀ ⦃p q : ℤ⦄ ⦃x y : C⦄, x ∈ GC.piece p → y ∈ GC.piece q → x * y ∈ GC.piece (p + q))
include hmul

/-- Each level of `gradedTensorTower T (fun q ↦ GN.piece q)` is a `ℤ`-graded right `C`-comodule
under `gradedTensorLevelComodule`. -/
theorem isGraded_gradedTensorLevelComodule (n : ℕ) :
    let : Comodule R C (gradedLevel TT n) := gradedTensorLevelComodule T GN n
    Comodule.IsGraded GC (gradedLevelGrading TT n) := by
  let : Comodule R C (gradedLevel T n ⊗[R] N) := Comodule.tensor R C (gradedLevel T n) N
  let : Comodule R C (gradedLevel TT n) := gradedTensorLevelComodule T GN n
  have : Comodule.IsGraded GC ((gradedLevelGrading T n).tensorProduct GN) :=
    Comodule.isGraded_tensor GC (gradedLevelGrading T n) GN hmul
  let e := InternalGrading.directSumTensorEquiv (fun i ↦ (T i).obj (op n)) GN
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun d _ hx ↦ ?_⟩
  rw [add_zero]; obtain ⟨t, rfl⟩ := DirectSum.mem_summand.mp hx
  have hsymm : e.symm (DirectSum.of _ d t) ∈ ((gradedLevelGrading T n).tensorProduct GN).piece d :=
    DirectSum.induction_on t (by simp) (fun i u ↦ u.inductionOn (fun a y ↦ by
      rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
        InternalGrading.directSumTensorEquiv_symm_lof_lof]
      simpa only [add_sub_cancel] using
        (gradedLevelGrading T n).tmul_mem_tensorProduct GN (DirectSum.lof_mem_summand i a) y.2)
      fun _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
      fun _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb
  rw [Comodule.transport_coact_apply]
  refine ((gradedLevelGrading T n).tensorProduct GN).tensorProduct_piece_le GC
    (C := ((gradedLevelGrading TT n).tensorProduct GC).piece d
      |>.comap (TensorProduct.map e.toLinearMap (LinearMap.id : C →ₗ[R] C)))
    (fun p u hu c hc ↦ ?_) (Comodule.IsGraded.coact_mem (GC := GC)
      (GM := (gradedLevelGrading T n).tensorProduct GN) hsymm)
  rw [Submodule.mem_comap, TensorProduct.map_tmul, LinearMap.id_apply]
  have heu : e u ∈ (gradedLevelGrading TT n).piece p := by
    rw [gradedLevelGrading_piece, DirectSum.mem_summand]
    refine ⟨e u p, DirectSum.ext fun k ↦ ?_⟩; by_cases hkp : k = p
    · subst hkp; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hkp]
      exact (InternalGrading.directSumTensorEquiv_eq_zero_of_mem_piece_ne _ GN hkp hu).symm
  change e u ⊗ₜ[R] c ∈ _
  simpa only [add_sub_cancel] using (gradedLevelGrading TT n).tmul_mem_tensorProduct GC heu hc

section TensorLimitEquivariance
variable {b bN : ℤ} (hT : IsUniformlyBoundedBelow T b) (hGC : GC.IsNonneg)
variable (hGN : GN.IsBoundedBelow bN) [hfinC : ∀ q, Module.Finite R (GC.piece q)]
variable [hfreeC : ∀ q, Module.Free R (GC.piece q)] [hfinN : ∀ q, Module.Finite R (GN.piece q)]
variable [hfreeN : ∀ q, Module.Free R (GN.piece q)]
variable (hcompat : ∀ n, TensorProduct.map (gradedTransition T n) (LinearMap.id : C →ₗ[R] C) ∘ₗ
  Comodule.coact (R := R) (C := C) (M := gradedLevel T (n + 1)) =
  Comodule.coact (R := R) (C := C) (M := gradedLevel T n) ∘ₗ gradedTransition T n)
include hT hGC hGN hfinC hfreeC hfinN hfreeN hcom hgr hcompat

/-- Canonical limit comodule structure on `gradedLim (gradedTensorTower T (fun q ↦ GN.piece q))`. -/
@[instance_reducible]
noncomputable def gradedTensorLimComodule : Comodule R C (gradedLim TT) :=
  let : ∀ n, Comodule R C (gradedLevel TT n) := gradedTensorLevelComodule T GN
  let : ∀ n, Comodule.IsGraded GC (gradedLevelGrading TT n) :=
    isGraded_gradedTensorLevelComodule T GN GC hmul
  gradedLimComodule TT GC
    (hT.gradedTensorTower (fun q ↦ GN.piece q) fun _ hq ↦ hGN.subsingleton_piece hq) hGC
    (gradedTensorLevel_transition_compat T GN hcompat)

local notation "cL" => gradedLimComodule T GC hT hGC hcompat
local notation "cT" => gradedTensorLimComodule T GN GC hmul hT hGC hGN hcompat
local notation "tL" => Comodule.tensor R C (gradedLim T) N

omit [Comodule.IsGraded GC GN] hmul in
/-- Tensoring `gradedLim T` with `N` projects at level `n` via
`Comodule.Hom.tensorMap (gradedLimπComodHom ... n) .id`. -/
theorem gradedLimπ_gradedLimTensorEquiv_comodHom (n : ℕ) (z : gradedLim T ⊗[R] N) :
    let : Comodule R C _ := cL; let : Comodule R C _ := tL
    let : Comodule R C _ := Comodule.tensor R C (gradedLevel T n) N
    gradedLimπ TT n (gradedLimTensorEquiv T GN hT hGN z) =
      InternalGrading.directSumTensorEquiv (fun i ↦ (T i).obj (op n)) GN
        (Comodule.Hom.tensorMap (gradedLimπComodHom T GC hT hGC hcompat n)
          (Comodule.Hom.id R C N) z) := by
  let : Comodule R C _ := cL; let : Comodule R C _ := tL
  let : Comodule R C _ := Comodule.tensor R C (gradedLevel T n) N
  rw [gradedLimπ_gradedLimTensorEquiv]; rfl

/-- **Comodule Equivariance of `gradedLimTensorEquiv`**: `gradedLimTensorEquiv` intertwines the
diagonal tensor coaction on `gradedLim T ⊗[R] N` with `gradedTensorLimComodule`. -/
theorem map_coact_gradedLimTensorEquiv :
    let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
    TensorProduct.map (gradedLimTensorEquiv T GN hT hGN).toLinearMap (LinearMap.id : C →ₗ[R] C) ∘ₗ
        Comodule.coact (R := R) (C := C) (M := gradedLim T ⊗[R] N) =
      Comodule.coact (R := R) (C := C) (M := gradedLim TT) ∘ₗ
        (gradedLimTensorEquiv T GN hT hGN).toLinearMap := by
  let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
  let : ∀ n, Comodule R C (gradedLevel TT n) := gradedTensorLevelComodule T GN
  let : ∀ n, Comodule.IsGraded GC (gradedLevelGrading TT n) :=
    isGraded_gradedTensorLevelComodule T GN GC hmul
  have hTT := hT.gradedTensorTower (fun q ↦ GN.piece q) fun _ hq ↦ hGN.subsingleton_piece hq
  refine LinearMap.ext fun z ↦ gradedLim_rTensor_jointly_injective TT GC hTT hGC fun n ↦ ?_
  let : Comodule R C _ := Comodule.tensor R C (gradedLevel T n) N
  have hpi := LinearMap.congr_fun (map_gradedLimπ_comp_gradedLimCoact TT GC hTT hGC
    (gradedTensorLevel_transition_compat T GN hcompat) n) (gradedLimTensorEquiv T GN hT hGN z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hpi ⊢
  change TensorProduct.map (gradedLimπ TT n) LinearMap.id
      (TensorProduct.map (gradedLimTensorEquiv T GN hT hGN).toLinearMap LinearMap.id
        (Comodule.coact z)) =
    TensorProduct.map (gradedLimπ TT n) LinearMap.id
      (gradedLimCoact TT GC hTT hGC _ (gradedLimTensorEquiv T GN hT hGN z))
  rw [hpi, Comodule.transport_coact_apply]
  exact map_coact_transport_of_comm
    (InternalGrading.directSumTensorEquiv (fun i ↦ (T i).obj (op n)) GN)
    (gradedLimTensorEquiv T GN hT hGN).toLinearMap (gradedLimπ TT n)
    (Comodule.Hom.tensorMap (gradedLimπComodHom T GC hT hGC hcompat n) (Comodule.Hom.id R C N))
    (LinearMap.ext (gradedLimπ_gradedLimTensorEquiv T GN hT hGN n)) z

/-- `gradedLimTensorEquiv` bundled as a morphism of right `C`-comodules. -/
noncomputable def gradedLimTensorComodHom :
    let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
    Comodule.Hom R C (gradedLim T ⊗[R] N) (gradedLim TT) :=
  let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
  ⟨(gradedLimTensorEquiv T GN hT hGN).toLinearMap,
    map_coact_gradedLimTensorEquiv T GN GC hmul hT hGC hGN hcompat⟩

theorem gradedLimTensorComodHom_def :
    let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
    (gradedLimTensorComodHom T GN GC hmul hT hGC hGN hcompat).toLinearMap =
      (gradedLimTensorEquiv T GN hT hGN).toLinearMap := (rfl)

@[simp] theorem gradedLimTensorComodHom_apply (z : gradedLim T ⊗[R] N) :
    let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
    gradedLimTensorComodHom T GN GC hmul hT hGC hGN hcompat z =
      gradedLimTensorEquiv T GN hT hGN z := (rfl)

/-- `gradedLimTensorEquiv` bundled as an isomorphism in `ComoduleCat R C`. -/
noncomputable def gradedLimTensorComodEquiv :
    let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
    ComoduleCat.of R C (gradedLim T ⊗[R] N) ≅ ComoduleCat.of R C (gradedLim TT) :=
  let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
  ComoduleCat.isoOfLinearEquiv R C (gradedLimTensorEquiv T GN hT hGN)
    (map_coact_gradedLimTensorEquiv T GN GC hmul hT hGC hGN hcompat)

@[simp] theorem gradedLimTensorComodEquiv_hom_apply (z : gradedLim T ⊗[R] N) :
    let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
    DFunLike.coe (F := Comodule.Hom R C (gradedLim T ⊗[R] N) (gradedLim TT))
      (gradedLimTensorComodEquiv T GN GC hmul hT hGC hGN hcompat).hom z =
      gradedLimTensorEquiv T GN hT hGN z := (rfl)

@[simp] theorem gradedLimTensorComodEquiv_inv_apply (z : gradedLim TT) :
    let : Comodule R C _ := cL; let : Comodule R C _ := tL; let : Comodule R C _ := cT
    DFunLike.coe (F := Comodule.Hom R C (gradedLim TT) (gradedLim T ⊗[R] N))
      (gradedLimTensorComodEquiv T GN GC hmul hT hGC hGN hcompat).inv z =
      (gradedLimTensorEquiv T GN hT hGN).symm z := (rfl)
end TensorLimitEquivariance
end GradedBialgebraTensorLimit

/-! ### Positive and negative sharpness witnesses -/

section Witnesses
/-- Constant nonnegatively graded tower over `ZMod 2`: `⊤` in `d ≥ 0` and `⊥` in `d < 0`. -/
noncomputable def zmodTwoConstTower (d : ℤ) : ModuleTower.{0} (ZMod 2) :=
  Functor.ofOpSequence (X := fun _ ↦ ModuleCat.of (ZMod 2)
    ↥(if 0 ≤ d then (⊤ : Submodule (ZMod 2) (ZMod 2)) else (⊥ : Submodule (ZMod 2) (ZMod 2))))
    fun _ ↦ 𝟙 _

theorem zmodTwoConstTower_def (d : ℤ) : zmodTwoConstTower d =
    Functor.ofOpSequence (X := fun _ ↦ ModuleCat.of (ZMod 2)
      ↥(if 0 ≤ d then (⊤ : Submodule (ZMod 2) (ZMod 2)) else (⊥ : Submodule (ZMod 2) (ZMod 2))))
      fun _ ↦ 𝟙 _ := (rfl)

/-- **Positive witness (`ZMod 2`)**: `zmodTwoConstTower` is uniformly bounded below at `0`, has
degreewise surjective transitions (hence vanishing `lim¹`), and has nontrivial `gradedLim`. -/
theorem zmodTwo_constGradedTower_witness :
    IsUniformlyBoundedBelow zmodTwoConstTower 0 ∧
      (∀ d n, Function.Surjective ((zmodTwoConstTower d).transition n)) ∧
      (∀ d, Subsingleton (zmodTwoConstTower d).limOne) ∧
      Nontrivial (gradedLim zmodTwoConstTower) := by
  have hbb : IsUniformlyBoundedBelow zmodTwoConstTower 0 := fun d hd _ ↦ by
    change Subsingleton ↥(if 0 ≤ d then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
    simp only [not_le.mpr hd, ↓reduceIte]; infer_instance
  have hsurj : ∀ d n, Function.Surjective ((zmodTwoConstTower d).transition n) := fun d n x ↦
    ⟨x, by simp only [zmodTwoConstTower, transition_def,
      Functor.ofOpSequence_map_homOfLE_succ]; rfl⟩
  refine ⟨hbb, hsurj, subsingleton_limOne_of_degreewise_surjective zmodTwoConstTower hsurj, ?_⟩
  let x0 : (zmodTwoConstTower 0).lim :=
    ⟨fun _ ↦ (⟨1, by simp⟩ : ↥(if (0 : ℤ) ≤ 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)),
      (zmodTwoConstTower 0).mem_lim.mpr fun _ ↦ by
        simp only [zmodTwoConstTower, transition_def, Functor.ofOpSequence_map_homOfLE_succ]; rfl⟩
  refine ⟨⟨DirectSum.lof (ZMod 2) ℤ (fun d ↦ (zmodTwoConstTower d).lim) 0 x0, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun f : gradedLim zmodTwoConstTower ↦
    ((f 0).1 0 : ↥(if (0 : ℤ) ≤ 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)).1) h
  simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.zero_apply, x0] at h0
  exact one_ne_zero (h0.trans rfl)

/-- **Negative witness (unbounded-below slice failure over `ℤ`)**: without a lower bound on `M`,
infinitely many summands `M i ⊗ N (0 - i)` are nontrivial in degree `0`. -/
theorem int_unbounded_slice_infinite :
    (¬ ∃ b : ℤ, ∀ i < b, Subsingleton ℤ) ∧
      Set.Infinite { i : ℤ | Nontrivial (ℤ ⊗[ℤ]
        ↥(if 0 ≤ (0 - i) then (⊤ : Submodule ℤ ℤ) else (⊥ : Submodule ℤ ℤ))) } := by
  refine ⟨fun ⟨b, hb⟩ ↦ not_subsingleton ℤ (hb (b - 1) (by omega)),
    (Set.Iic_infinite (0 : ℤ)).mono fun i hi ↦ ?_⟩
  change Nontrivial (ℤ ⊗[ℤ] ↥(if 0 ≤ (0 - i) then (⊤ : Submodule ℤ ℤ) else ⊥))
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Set.mem_Iic] at hi; omega) h]
  exact ((TensorProduct.lid ℤ (⊤ : Submodule ℤ ℤ)).trans
    (Submodule.topEquiv (R := ℤ) (M := ℤ))).symm.injective.nontrivial

/-- **Negative witness (non-Mittag--Leffler tower over `ℤ`)**: `smulTower ℤ 2` has non-surjective
transitions, is not Mittag--Leffler, and has nontrivial `lim¹`. -/
theorem nontrivial_limOne_smulTower_two :
    ¬ Function.Surjective ((smulTower ℤ (2 : ℤ)).transition 0) ∧
      ¬ (smulTower ℤ (2 : ℤ)).IsMittagLeffler ∧
      Nontrivial (smulTower ℤ (2 : ℤ)).limOne := by
  have hnsurj : ¬ Function.Surjective ((smulTower ℤ (2 : ℤ)).transition 0) := fun h ↦ by
    obtain ⟨x, hx⟩ := h (1 : ℤ); rw [smulTower_transition] at hx
    let x0 : ℤ := x; change (2 : ℤ) • x0 = 1 at hx; rw [smul_eq_mul] at hx; omega
  have hnt : Nontrivial (smulTower ℤ (2 : ℤ)).limOne := by
    let c0 : ℕ → ℤ := fun n ↦ if Even n then 1 else 0
    let c : (smulTower ℤ (2 : ℤ)).Product := c0
    refine ⟨⟨Submodule.Quotient.mk c, 0, fun h ↦ ?_⟩⟩
    rw [Submodule.Quotient.mk_eq_zero] at h; obtain ⟨x, hx⟩ := h; let y : ℕ → ℤ := x
    have hstep (n : ℕ) : y n - 2 * y (n + 1) = c0 n := by
      have hn := congrFun hx n; rw [shift_apply, smulTower_transition] at hn
      change y n - (2 : ℤ) • y (n + 1) = c0 n at hn; simpa [smul_eq_mul] using hn
    have hrec (k : ℕ) : 3 * y 0 + 1 = (4 : ℤ) ^ k * (3 * y (2 * k) + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have he := hstep (2 * k); have ho := hstep (2 * k + 1)
        have hco : c0 (2 * k + 1) = 0 := by simp [c0, (show ¬ Even (2 * k + 1) by simp)]
        simp only [c0, even_two, Even.mul_right, ↓reduceIte] at he
        rw [hco, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at ho
        rw [ih, show 3 * y (2 * k) + 1 = 4 * (3 * y (2 * (k + 1)) + 1) by omega, pow_succ]; ring
    have hne : 3 * y 0 + 1 ≠ 0 := by omega
    let K := (3 * y 0 + 1).natAbs + 1
    have hle : (4 : ℕ) ^ K ≤ (3 * y 0 + 1).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
      (by simpa using Int.natAbs_dvd_natAbs.mpr ⟨3 * y (2 * K) + 1, hrec K⟩)
    have hlt : K < (4 : ℕ) ^ K := Nat.lt_pow_self (by norm_num : 1 < 4); omega
  exact ⟨hnsurj, fun hML ↦ not_subsingleton_iff_nontrivial.mpr hnt
    ((smulTower ℤ (2 : ℤ)).subsingleton_limOne_of_isMittagLeffler hML), hnt⟩
end Witnesses
end ModuleTower
end TauCeti
