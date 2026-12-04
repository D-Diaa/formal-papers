module

public import PaperLib.Algebra.Bialgebra.ModuleCoalgebra.Adjoint
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Bialgebra.Quotient
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.Algebra.TensorProduct.Ideal

/-!
# Hopf-Ideal Kernels, Right Adjoint Action, and Quotient Bridges

This module connects `PaperLib.HopfAlgebra.rightAdjointMap` with `TauCeti.HopfIdeal` and bialgebra
morphism kernels, using only standard Lean axioms:

1. **Functoriality and naturality**: `PaperLib.HopfAlgebra.rightAdjointMap` commutes with every
   bialgebra morphism and equivalence (`bialgHom_map_rightAdjointMap`,
   `bialgEquiv_map_rightAdjointMap`), respects counit compatibility under morphisms
   (`rightAdjointMap_counit_compat_via_bialgHom`), and collapses to `Coalgebra.counit y • x`
   when the ambient Hopf algebra is commutative (`rightAdjointMap_eq_counit_smul_of_comm`).
2. **Hopf-ideal stability and quotient descent**: every `TauCeti.HopfIdeal` is stable under
   `PaperLib.HopfAlgebra.rightAdjointMap` in both arguments (`hopfIdeal_rightAdjointMap_mem_right`,
   `hopfIdeal_rightAdjointMap_mem_left`), with exact criteria via group-like elements,
   quotient maps (`hopfIdeal_mk_rightAdjointMap`), and right-adjoint invariance modulo `I`
   (`hopfIdeal_rightAdjointMap_invariance_iff`).
3. **Kernels of bialgebra morphisms**: stability of `BialgHom.kerOfComul`,
   `TauCeti.HopfIdeal.kerOfSurjective`, and `TauCeti.HopfIdeal.ker` under `rightAdjointMap`.
4. **Quotient factorizations**: universal factorization of `BialgHom.kerOfComul` through
   `kerOfComulLiftBialgHom`, nested Hopf-ideal quotient maps `hopfIdealQuotientFactorBialgHom`,
   and compatibility of `kerLiftBialgEquiv` with `rightAdjointMap`.
5. **Non-vacuity and sharpness witnesses**: concrete noncommutative group-algebra witnesses on
   `ℚ[S₃]` quotienting onto `ℚ[C₂]` via permutation sign, and a one-sided left coideal in
   `ℚ[S₃]` failing two-sidedness and `rightAdjointMap`-stability.
-/

public section

open scoped TensorProduct Coalgebra

namespace PaperLib.Algebra.HopfIdealComodTwistInterop

/-! ### 1. Functoriality and naturality of `PaperLib.HopfAlgebra.rightAdjointMap` -/

section Functoriality

/-- Any morphism in `BialgHomClass` intertwines `PaperLib.HopfAlgebra.rightAdjointMap`. -/
theorem bialgHomClass_map_rightAdjointMap {R H K F : Type*} [CommSemiring R] [Semiring H]
    [Semiring K] [HopfAlgebra R H] [HopfAlgebra R K] [FunLike F H K]
    [BialgHomClass F R H K] (f : F) (y x : H) :
    f (PaperLib.HopfAlgebra.rightAdjointMap R H y x) =
      PaperLib.HopfAlgebra.rightAdjointMap R K (f y) (f x) := by
  rw [PaperLib.HopfAlgebra.rightAdjointMap_apply_sum (ℛ R y) x, map_sum,
    PaperLib.HopfAlgebra.rightAdjointMap_apply_sum ((ℛ R y).induced f) (f x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Coalgebra.Repr.induced_left, Coalgebra.Repr.induced_right,
    Function.comp_apply, map_mul, BialgHomClass.map_antipode]

/-- Bialgebra homomorphisms intertwine `PaperLib.HopfAlgebra.rightAdjointMap`. -/
@[simp]
theorem bialgHom_map_rightAdjointMap {R H K : Type*} [CommSemiring R] [Semiring H]
    [Semiring K] [HopfAlgebra R H] [HopfAlgebra R K] (f : H →ₐc[R] K) (y x : H) :
    f (PaperLib.HopfAlgebra.rightAdjointMap R H y x) =
      PaperLib.HopfAlgebra.rightAdjointMap R K (f y) (f x) :=
  bialgHomClass_map_rightAdjointMap f y x

/-- Bialgebra equivalences intertwine `PaperLib.HopfAlgebra.rightAdjointMap`. -/
theorem bialgEquiv_map_rightAdjointMap {R H K : Type*} [CommSemiring R] [Semiring H]
    [Semiring K] [HopfAlgebra R H] [HopfAlgebra R K] (e : H ≃ₐc[R] K) (y x : H) :
    e (PaperLib.HopfAlgebra.rightAdjointMap R H y x) =
      PaperLib.HopfAlgebra.rightAdjointMap R K (e y) (e x) :=
  bialgHomClass_map_rightAdjointMap e y x

/-- Inverse of a bialgebra equivalence intertwines `PaperLib.HopfAlgebra.rightAdjointMap`. -/
theorem bialgEquiv_symm_map_rightAdjointMap {R H K : Type*} [CommSemiring R] [Semiring H]
    [Semiring K] [HopfAlgebra R H] [HopfAlgebra R K] (e : H ≃ₐc[R] K) (y x : K) :
    e.symm (PaperLib.HopfAlgebra.rightAdjointMap R K y x) =
      PaperLib.HopfAlgebra.rightAdjointMap R H (e.symm y) (e.symm x) :=
  bialgHomClass_map_rightAdjointMap e.symm y x

/-- Counit compatibility of `PaperLib.HopfAlgebra.rightAdjointMap` transported along a bialgebra
morphism. -/
theorem rightAdjointMap_counit_compat_via_bialgHom {R H K : Type*} [CommSemiring R]
    [Semiring H] [Semiring K] [HopfAlgebra R H] [HopfAlgebra R K]
    (f : H →ₐc[R] K) (y x : H) :
    Coalgebra.counit (R := R) (f (PaperLib.HopfAlgebra.rightAdjointMap R H y x)) =
      Coalgebra.counit (R := R) (f x) * Coalgebra.counit (R := R) (f y) := by
  rw [bialgHom_map_rightAdjointMap, PaperLib.HopfAlgebra.counit_rightAdjointMap]

/-- Counit of `PaperLib.HopfAlgebra.rightAdjointMap` on the image of a bialgebra morphism equals the
product of domain counits. -/
theorem counit_rightAdjointMap_map {R H K : Type*} [CommSemiring R] [Semiring H] [Semiring K]
    [HopfAlgebra R H] [HopfAlgebra R K] (f : H →ₐc[R] K) (y x : H) :
    Coalgebra.counit (R := R) (PaperLib.HopfAlgebra.rightAdjointMap R K (f y) (f x)) =
      Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y := by
  rw [PaperLib.HopfAlgebra.counit_rightAdjointMap, CoalgHomClass.counit_comp_apply,
    CoalgHomClass.counit_comp_apply]

/-- Over a commutative Hopf algebra `K`, `PaperLib.HopfAlgebra.rightAdjointMap` acts by scalar
multiplication by the counit. -/
theorem rightAdjointMap_eq_counit_smul_of_comm {R K : Type*} [CommSemiring R]
    [CommSemiring K] [HopfAlgebra R K] (a b : K) :
    PaperLib.HopfAlgebra.rightAdjointMap R K a b = Coalgebra.counit (R := R) a • b := by
  rw [PaperLib.HopfAlgebra.rightAdjointMap_apply_sum (ℛ R a) b]
  calc
    ∑ i ∈ (ℛ R a).index,
        HopfAlgebra.antipode R ((ℛ R a).left i) * b * (ℛ R a).right i
      = ∑ i ∈ (ℛ R a).index,
          b * (HopfAlgebra.antipode R ((ℛ R a).left i) * (ℛ R a).right i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = b * ∑ i ∈ (ℛ R a).index,
          HopfAlgebra.antipode R ((ℛ R a).left i) * (ℛ R a).right i := by
        rw [Finset.mul_sum]
    _ = b * (Coalgebra.counit (R := R) a • (1 : K)) := by
        rw [HopfAlgebra.sum_antipode_mul_eq_smul]
    _ = Coalgebra.counit (R := R) a • b := by
        rw [mul_smul_comm, mul_one]

end Functoriality

/-! ### 2. Hopf-ideal stability and quotient descent under `PaperLib.HopfAlgebra.rightAdjointMap` -/

section HopfIdealStability

section Semiring

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

private lemma rightAdjointAux_mem_of_mem_leftTensorIdeal (I : TauCeti.HopfIdeal R H)
    {u : H ⊗[R] H} (hu : u ∈ Ideal.leftTensorIdeal R H I.toIdeal) (x : H) :
    PaperLib.HopfAlgebra.rightAdjointAux R H u x ∈ I := by
  rcases (Ideal.mem_leftTensorIdeal_iff R H).mp hu with ⟨z, rfl⟩
  clear hu
  induction z using _root_.TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact add_mem ha hb
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype,
      PaperLib.HopfAlgebra.rightAdjointAux_tmul]
    have ha : (a : H) ∈ I := a.2
    exact I.mul_mem_right (I.mul_mem_right (I.antipode_mem ha) x) b

private lemma rightAdjointAux_mem_of_mem_rightTensorIdeal (I : TauCeti.HopfIdeal R H)
    {v : H ⊗[R] H} (hv : v ∈ Ideal.rightTensorIdeal R H I.toIdeal) (x : H) :
    PaperLib.HopfAlgebra.rightAdjointAux R H v x ∈ I := by
  rcases (Ideal.mem_rightTensorIdeal_iff R H).mp hv with ⟨z, rfl⟩
  clear hv
  induction z using _root_.TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact add_mem ha hb
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype,
      PaperLib.HopfAlgebra.rightAdjointAux_tmul]
    have hb : (b : H) ∈ I := b.2
    exact I.toIdeal.mul_mem_left (HopfAlgebra.antipode R a * x) hb

/-- The auxiliary right adjoint map sends elements of `I ⊗ H + H ⊗ I` into `I`. -/
theorem rightAdjointAux_mem_hopfIdeal_of_mem_sup (I : TauCeti.HopfIdeal R H)
    {w : H ⊗[R] H}
    (hw : w ∈ Ideal.leftTensorIdeal R H I.toIdeal ⊔ Ideal.rightTensorIdeal R H I.toIdeal)
    (x : H) :
    PaperLib.HopfAlgebra.rightAdjointAux R H w x ∈ I := by
  rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
  simp only [map_add, LinearMap.add_apply]
  exact add_mem (rightAdjointAux_mem_of_mem_leftTensorIdeal I hu x)
    (rightAdjointAux_mem_of_mem_rightTensorIdeal I hv x)

/-- A Hopf ideal `I` is stable under `PaperLib.HopfAlgebra.rightAdjointMap` in the acted-upon
argument. -/
theorem hopfIdeal_rightAdjointMap_mem_right (I : TauCeti.HopfIdeal R H) {y x : H}
    (hx : x ∈ I) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ I := by
  rw [PaperLib.HopfAlgebra.rightAdjointMap_apply_sum (ℛ R y) x]
  refine sum_mem fun i _ ↦ ?_
  exact I.mul_mem_right (I.toIdeal.mul_mem_left (HopfAlgebra.antipode R ((ℛ R y).left i)) hx)
    ((ℛ R y).right i)

/-- A Hopf ideal `I` is stable under `PaperLib.HopfAlgebra.rightAdjointMap` in the acting
argument. -/
theorem hopfIdeal_rightAdjointMap_mem_left (I : TauCeti.HopfIdeal R H) {y x : H}
    (hy : y ∈ I) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ I := by
  rw [PaperLib.HopfAlgebra.rightAdjointMap_def, LinearMap.comp_apply]
  exact rightAdjointAux_mem_hopfIdeal_of_mem_sup I (I.comul_mem hy) x

/-- An element `x` lies in `I` iff all of its right adjoint translates `ad_y(x)` lie in `I`. -/
theorem hopfIdeal_mem_iff_forall_rightAdjointMap_mem (I : TauCeti.HopfIdeal R H) (x : H) :
    (∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ I) ↔ x ∈ I := by
  refine ⟨fun h ↦ ?_, fun hx y ↦ hopfIdeal_rightAdjointMap_mem_right I hx⟩
  simpa only [PaperLib.HopfAlgebra.rightAdjointMap_one] using h 1

/-- Conjugation by a group-like element preserves membership in a Hopf ideal `I`. -/
theorem hopfIdeal_rightAdjointMap_groupLike_mem_iff (I : TauCeti.HopfIdeal R H)
    {g : H} (hg : IsGroupLikeElem R g) (x : H) :
    PaperLib.HopfAlgebra.rightAdjointMap R H g x ∈ I ↔ x ∈ I := by
  refine ⟨fun hmem ↦ ?_, fun hx ↦ hopfIdeal_rightAdjointMap_mem_right I hx⟩
  have hback : PaperLib.HopfAlgebra.rightAdjointMap R H (HopfAlgebra.antipode R g)
      (PaperLib.HopfAlgebra.rightAdjointMap R H g x) ∈ I :=
    hopfIdeal_rightAdjointMap_mem_right I hmem
  rwa [← PaperLib.HopfAlgebra.rightAdjointMap_mul, hg.mul_antipode_cancel,
    PaperLib.HopfAlgebra.rightAdjointMap_one] at hback

end Semiring

section Ring

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

/-- The quotient map by a Hopf ideal `I` intertwines `PaperLib.HopfAlgebra.rightAdjointMap`. -/
@[simp]
theorem hopfIdeal_mk_rightAdjointMap (I : TauCeti.HopfIdeal R H) (y x : H) :
    Ideal.Quotient.mk I.toIdeal (PaperLib.HopfAlgebra.rightAdjointMap R H y x) =
      PaperLib.HopfAlgebra.rightAdjointMap R (H ⧸ I.toIdeal)
        (Ideal.Quotient.mk I.toIdeal y) (Ideal.Quotient.mk I.toIdeal x) := by
  simpa only [Bialgebra.Quotient.mkBialgHom_apply] using
    bialgHom_map_rightAdjointMap (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal) y x

/-- Characterization of right-adjoint invariance modulo a Hopf ideal `I` in terms of
differences `ad_y(x) - ε(y) • x ∈ I`. -/
theorem hopfIdeal_rightAdjointMap_invariance_iff (I : TauCeti.HopfIdeal R H) (x : H) :
    (∀ q : H ⧸ I.toIdeal,
      PaperLib.HopfAlgebra.rightAdjointMap R (H ⧸ I.toIdeal) q (Ideal.Quotient.mk I.toIdeal x) =
        Coalgebra.counit (R := R) q • Ideal.Quotient.mk I.toIdeal x) ↔
      ∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R H y x - Coalgebra.counit (R :=
        R) y • x ∈ I := by
  constructor
  · intro hq y
    have hy := hq (Ideal.Quotient.mk I.toIdeal y)
    rw [← hopfIdeal_mk_rightAdjointMap, Bialgebra.Quotient.counit_mk] at hy
    have hsmul :
        Coalgebra.counit (R := R) y • Ideal.Quotient.mk I.toIdeal x =
          Ideal.Quotient.mk I.toIdeal (Coalgebra.counit (R := R) y • x) :=
      (map_smul (Ideal.Quotient.mkₐ R I.toIdeal) (Coalgebra.counit (R := R) y) x).symm
    rw [hsmul] at hy
    exact (TauCeti.HopfIdeal.mem_toIdeal).mp ((Ideal.Quotient.eq).mp hy)
  · intro hy q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← hopfIdeal_mk_rightAdjointMap, Bialgebra.Quotient.counit_mk]
    have hsmul :
        Coalgebra.counit (R := R) y • Ideal.Quotient.mk I.toIdeal x =
          Ideal.Quotient.mk I.toIdeal (Coalgebra.counit (R := R) y • x) :=
      (map_smul (Ideal.Quotient.mkₐ R I.toIdeal) (Coalgebra.counit (R := R) y) x).symm
    rw [hsmul]
    exact (Ideal.Quotient.eq).mpr ((TauCeti.HopfIdeal.mem_toIdeal).mpr (hy y))

end Ring

end HopfIdealStability

/-! ### 3. Kernels of bialgebra morphisms and `PaperLib.HopfAlgebra.rightAdjointMap` -/

section Kernels

section Semiring

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Semiring K]
variable [HopfAlgebra R H] [HopfAlgebra R K]

/-- `BialgHom.kerOfComul` is stable under `PaperLib.HopfAlgebra.rightAdjointMap` in the acted-upon
argument. -/
theorem kerOfComul_rightAdjoint_stable_right (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K)))
    {y x : H} (hx : x ∈ f.kerOfComul hcomul) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ f.kerOfComul hcomul :=
  hopfIdeal_rightAdjointMap_mem_right (f.kerOfComul hcomul) hx

/-- `BialgHom.kerOfComul` is stable under `PaperLib.HopfAlgebra.rightAdjointMap` in the acting
argument. -/
theorem kerOfComul_rightAdjoint_stable_left (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K)))
    {y x : H} (hy : y ∈ f.kerOfComul hcomul) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ f.kerOfComul hcomul :=
  hopfIdeal_rightAdjointMap_mem_left (f.kerOfComul hcomul) hy

/-- Membership of `ad_y(x)` in `f.kerOfComul` reduces to vanishing of `ad_{f y}(f x)` in `K`. -/
theorem kerOfComul_rightAdjoint_mem_iff_map (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K)))
    (y x : H) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ f.kerOfComul hcomul ↔
      PaperLib.HopfAlgebra.rightAdjointMap R K (f y) (f x) = 0 := by
  rw [BialgHom.mem_kerOfComul, bialgHom_map_rightAdjointMap]

end Semiring

section Ring

variable {R H K : Type*} [CommRing R] [Ring H] [Ring K]
variable [HopfAlgebra R H] [HopfAlgebra R K]

/-- The Hopf-ideal kernel `TauCeti.HopfIdeal.kerOfSurjective` is stable under
`PaperLib.HopfAlgebra.rightAdjointMap` in the acted-upon argument. -/
theorem kerOfSurjective_rightAdjoint_stable (f : H →ₐc[R] K)
    (hf : Function.Surjective f) {y x : H}
    (hx : x ∈ TauCeti.HopfIdeal.kerOfSurjective f hf) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ TauCeti.HopfIdeal.kerOfSurjective f hf :=
  hopfIdeal_rightAdjointMap_mem_right (TauCeti.HopfIdeal.kerOfSurjective f hf) hx

/-- The Hopf-ideal kernel `TauCeti.HopfIdeal.kerOfSurjective` is stable under
`PaperLib.HopfAlgebra.rightAdjointMap` in the acting argument. -/
theorem kerOfSurjective_rightAdjoint_stable_left (f : H →ₐc[R] K)
    (hf : Function.Surjective f) {y x : H}
    (hy : y ∈ TauCeti.HopfIdeal.kerOfSurjective f hf) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ TauCeti.HopfIdeal.kerOfSurjective f hf :=
  hopfIdeal_rightAdjointMap_mem_left (TauCeti.HopfIdeal.kerOfSurjective f hf) hy

/-- Membership of `ad_y(x)` in `TauCeti.HopfIdeal.kerOfSurjective` is vanishing of
`ad_{f y}(f x)` in `K`. -/
theorem kerOfSurjective_rightAdjoint_mem_iff_map (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (y x : H) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ TauCeti.HopfIdeal.kerOfSurjective f hf ↔
      PaperLib.HopfAlgebra.rightAdjointMap R K (f y) (f x) = 0 := by
  rw [TauCeti.HopfIdeal.mem_kerOfSurjective, bialgHom_map_rightAdjointMap]

/-- Right-adjoint invariance modulo `kerOfSurjective f hf` corresponds to centrality of `f x`
under the right adjoint action of `f y` in `K`. -/
theorem kerOfSurjective_rightAdjoint_invariance_iff (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (x : H) :
    (∀ q : H ⧸ (TauCeti.HopfIdeal.kerOfSurjective f hf).toIdeal,
      PaperLib.HopfAlgebra.rightAdjointMap R
          (H ⧸ (TauCeti.HopfIdeal.kerOfSurjective f hf).toIdeal) q
          (Ideal.Quotient.mk (TauCeti.HopfIdeal.kerOfSurjective f hf).toIdeal x) =
        Coalgebra.counit (R := R) q •
          Ideal.Quotient.mk (TauCeti.HopfIdeal.kerOfSurjective f hf).toIdeal x) ↔
      ∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R K (f y) (f x) =
        Coalgebra.counit (R := R) y • f x := by
  rw [hopfIdeal_rightAdjointMap_invariance_iff]
  refine forall_congr' fun y ↦ ?_
  rw [TauCeti.HopfIdeal.mem_kerOfSurjective, map_sub, bialgHom_map_rightAdjointMap,
    map_smul, sub_eq_zero]

section Flat

variable [Module.Flat R K]

/-- Under flatness hypotheses, `TauCeti.HopfIdeal.ker f` is stable under
`PaperLib.HopfAlgebra.rightAdjointMap` in the acted-upon argument. -/
theorem ker_rightAdjoint_stable (f : H →ₐc[R] K)
    [Module.Flat R (H ⧸ RingHom.ker f.toAlgHom)] {y x : H}
    (hx : x ∈ TauCeti.HopfIdeal.ker f) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ TauCeti.HopfIdeal.ker f :=
  hopfIdeal_rightAdjointMap_mem_right (TauCeti.HopfIdeal.ker f) hx

/-- Under flatness hypotheses, `TauCeti.HopfIdeal.ker f` is stable under
`PaperLib.HopfAlgebra.rightAdjointMap` in the acting argument. -/
theorem ker_rightAdjoint_stable_left (f : H →ₐc[R] K)
    [Module.Flat R (H ⧸ RingHom.ker f.toAlgHom)] {y x : H}
    (hy : y ∈ TauCeti.HopfIdeal.ker f) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y x ∈ TauCeti.HopfIdeal.ker f :=
  hopfIdeal_rightAdjointMap_mem_left (TauCeti.HopfIdeal.ker f) hy

end Flat

end Ring

end Kernels

/-! ### 4. Quotient factorizations of `BialgHom.kerOfComul` and nested `HopfIdeal`s -/

section QuotientFactorizations

variable {R H K : Type*} [CommRing R] [Ring H] [Ring K]
variable [HopfAlgebra R H] [HopfAlgebra R K]

/-- The underlying ideal of `f.kerOfComul hcomul` is contained in
`RingHom.ker f.toAlgHom.toRingHom`. -/
theorem kerOfComul_toIdeal_le_ker_ringHom (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K))) :
    (f.kerOfComul hcomul).toIdeal ≤ RingHom.ker f.toAlgHom.toRingHom := by
  intro x hx
  rw [TauCeti.HopfIdeal.mem_toIdeal, BialgHom.mem_kerOfComul] at hx
  simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    BialgHom.coe_toAlgHom] using hx

/-- Canonical bialgebra morphism out of `H ⧸ (f.kerOfComul hcomul).toIdeal` induced by
`f : H →ₐc[R] K`. -/
@[expose]
noncomputable def kerOfComulLiftBialgHom (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K))) :
    H ⧸ (f.kerOfComul hcomul).toIdeal →ₐc[R] K :=
  Bialgebra.Quotient.liftBialgHom (f.kerOfComul hcomul).toIdeal f
    (kerOfComul_toIdeal_le_ker_ringHom f hcomul)

/-- Definitional equation for `kerOfComulLiftBialgHom`. -/
theorem kerOfComulLiftBialgHom_def (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K))) :
    kerOfComulLiftBialgHom f hcomul =
      Bialgebra.Quotient.liftBialgHom (f.kerOfComul hcomul).toIdeal f
        (kerOfComul_toIdeal_le_ker_ringHom f hcomul) := rfl

/-- Evaluation of `kerOfComulLiftBialgHom` on quotient classes. -/
@[simp]
theorem kerOfComulLiftBialgHom_mk (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K)))
    (h : H) :
    kerOfComulLiftBialgHom f hcomul
      (Ideal.Quotient.mk (f.kerOfComul hcomul).toIdeal h) = f h := by
  rw [kerOfComulLiftBialgHom_def, Bialgebra.Quotient.liftBialgHom_mk]

/-- Precomposition of `kerOfComulLiftBialgHom` with the quotient morphism recovers `f`. -/
@[simp]
theorem kerOfComulLiftBialgHom_comp_mkBialgHom (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K))) :
    (kerOfComulLiftBialgHom f hcomul).comp
        (Bialgebra.Quotient.mkBialgHom (f.kerOfComul hcomul).toIdeal) = f := by
  rw [kerOfComulLiftBialgHom_def, Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom]

/-- `kerOfComulLiftBialgHom` is injective. -/
theorem kerOfComulLiftBialgHom_injective (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K))) :
    Function.Injective (kerOfComulLiftBialgHom f hcomul) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [kerOfComulLiftBialgHom_mk] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, TauCeti.HopfIdeal.mem_toIdeal, BialgHom.mem_kerOfComul]
  exact hq

/-- Universal factorization of `f : H →ₐc[R] K` through `H ⧸ (f.kerOfComul hcomul).toIdeal`:
factorization identity, injectivity, and uniqueness. -/
theorem kerOfComul_toIdeal_quotientFactor (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K))) :
    (kerOfComulLiftBialgHom f hcomul).comp
        (Bialgebra.Quotient.mkBialgHom (f.kerOfComul hcomul).toIdeal) = f ∧
      Function.Injective (kerOfComulLiftBialgHom f hcomul) ∧
      (∀ g : H ⧸ (f.kerOfComul hcomul).toIdeal →ₐc[R] K,
        g.comp (Bialgebra.Quotient.mkBialgHom (f.kerOfComul hcomul).toIdeal) = f →
          g = kerOfComulLiftBialgHom f hcomul) :=
  ⟨kerOfComulLiftBialgHom_comp_mkBialgHom f hcomul,
    kerOfComulLiftBialgHom_injective f hcomul,
    fun g hg ↦ Bialgebra.Quotient.liftBialgHom_unique _ _ _ g hg⟩

/-- `kerOfComulLiftBialgHom` intertwines `PaperLib.HopfAlgebra.rightAdjointMap`. -/
theorem kerOfComulLiftBialgHom_rightAdjointMap (f : H →ₐc[R] K)
    (hcomul : ∀ ⦃x : H⦄, x ∈ RingHom.ker (f : H →ₐ[R] K) →
      Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal (R := R) (B := H) (RingHom.ker (f : H →ₐ[R] K)) ⊔
          Ideal.rightTensorIdeal (R := R) (A := H) (RingHom.ker (f : H →ₐ[R] K)))
    (q r : H ⧸ (f.kerOfComul hcomul).toIdeal) :
    kerOfComulLiftBialgHom f hcomul
        (PaperLib.HopfAlgebra.rightAdjointMap R (H ⧸ (f.kerOfComul hcomul).toIdeal) q r) =
      PaperLib.HopfAlgebra.rightAdjointMap R K
        (kerOfComulLiftBialgHom f hcomul q) (kerOfComulLiftBialgHom f hcomul r) :=
  bialgHom_map_rightAdjointMap (kerOfComulLiftBialgHom f hcomul) q r

/-- `TauCeti.HopfIdeal.kerLiftBialgEquiv` intertwines `PaperLib.HopfAlgebra.rightAdjointMap`. -/
theorem kerLiftBialgEquiv_map_rightAdjointMap (f : H →ₐc[R] K)
    (hf : Function.Surjective f)
    (q r : H ⧸ (TauCeti.HopfIdeal.kerOfSurjective f hf).toIdeal) :
    TauCeti.HopfIdeal.kerLiftBialgEquiv f hf
        (PaperLib.HopfAlgebra.rightAdjointMap R
          (H ⧸ (TauCeti.HopfIdeal.kerOfSurjective f hf).toIdeal) q r) =
      PaperLib.HopfAlgebra.rightAdjointMap R K
        (TauCeti.HopfIdeal.kerLiftBialgEquiv f hf q)
        (TauCeti.HopfIdeal.kerLiftBialgEquiv f hf r) :=
  bialgEquiv_map_rightAdjointMap (TauCeti.HopfIdeal.kerLiftBialgEquiv f hf) q r

/-- The inverse of `TauCeti.HopfIdeal.kerLiftBialgEquiv` intertwines
`PaperLib.HopfAlgebra.rightAdjointMap`. -/
theorem kerLiftBialgEquiv_symm_map_rightAdjointMap (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (y x : K) :
    (TauCeti.HopfIdeal.kerLiftBialgEquiv f hf).symm
        (PaperLib.HopfAlgebra.rightAdjointMap R K y x) =
      PaperLib.HopfAlgebra.rightAdjointMap R
        (H ⧸ (TauCeti.HopfIdeal.kerOfSurjective f hf).toIdeal)
        ((TauCeti.HopfIdeal.kerLiftBialgEquiv f hf).symm y)
        ((TauCeti.HopfIdeal.kerLiftBialgEquiv f hf).symm x) :=
  bialgEquiv_symm_map_rightAdjointMap (TauCeti.HopfIdeal.kerLiftBialgEquiv f hf) y x

section NestedHopfIdeals

/-- An inclusion `I ≤ J` of Hopf ideals implies `I.toIdeal` lies in the kernel of the
quotient morphism onto `H ⧸ J.toIdeal`. -/
theorem hopfIdeal_toIdeal_le_ker_mkBialgHom {I J : TauCeti.HopfIdeal R H} (hIJ : I ≤ J) :
    I.toIdeal ≤
      RingHom.ker (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal).toAlgHom.toRingHom := by
  intro x hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    BialgHom.coe_toAlgHom, Bialgebra.Quotient.mkBialgHom_apply,
    Ideal.Quotient.eq_zero_iff_mem, TauCeti.HopfIdeal.mem_toIdeal]
  exact hIJ hx

/-- Canonical bialgebra morphism `H ⧸ I.toIdeal →ₐc[R] H ⧸ J.toIdeal` induced by an
inclusion `I ≤ J` of Hopf ideals. -/
@[expose]
noncomputable def hopfIdealQuotientFactorBialgHom {I J : TauCeti.HopfIdeal R H}
    (hIJ : I ≤ J) :
    H ⧸ I.toIdeal →ₐc[R] H ⧸ J.toIdeal :=
  BialgHom.ofAlgHom
    (Ideal.Quotient.factorₐ R (TauCeti.HopfIdeal.toIdeal_le_toIdeal.mpr hIJ))
    (by
      apply Ideal.Quotient.algHom_ext R
      ext x
      have hmk :
          Ideal.Quotient.factorₐ R (TauCeti.HopfIdeal.toIdeal_le_toIdeal.mpr hIJ)
              (Ideal.Quotient.mk I.toIdeal x) =
            Ideal.Quotient.mk J.toIdeal x := rfl
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hmk,
        Bialgebra.counitAlgHom_apply, Bialgebra.Quotient.counit_mk])
    (by
      apply Ideal.Quotient.algHom_ext R
      ext x
      have hmk :
          Ideal.Quotient.factorₐ R (TauCeti.HopfIdeal.toIdeal_le_toIdeal.mpr hIJ)
              (Ideal.Quotient.mk I.toIdeal x) =
            Ideal.Quotient.mk J.toIdeal x := rfl
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hmk,
        Bialgebra.comulAlgHom_apply, Bialgebra.Quotient.comul_mk]
      change _root_.TensorProduct.map
          (Ideal.Quotient.factorₐ R (TauCeti.HopfIdeal.toIdeal_le_toIdeal.mpr hIJ)).toLinearMap
          (Ideal.Quotient.factorₐ R (TauCeti.HopfIdeal.toIdeal_le_toIdeal.mpr hIJ)).toLinearMap
          (_root_.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap
            (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap (Coalgebra.comul (R := R) x)) =
        _root_.TensorProduct.map (Ideal.Quotient.mkₐ R J.toIdeal).toLinearMap
          (Ideal.Quotient.mkₐ R J.toIdeal).toLinearMap (Coalgebra.comul (R := R) x)
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
      have hfac :
          (Ideal.Quotient.factorₐ R (TauCeti.HopfIdeal.toIdeal_le_toIdeal.mpr hIJ)).toLinearMap ∘ₗ
              (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap =
            (Ideal.Quotient.mkₐ R J.toIdeal).toLinearMap := by
        rw [← AlgHom.comp_toLinearMap, Ideal.Quotient.factorₐ_comp_mk]
      rw [hfac])

/-- Underlying algebra homomorphism of `hopfIdealQuotientFactorBialgHom`. -/
theorem hopfIdealQuotientFactorBialgHom_def {I J : TauCeti.HopfIdeal R H} (hIJ : I ≤ J) :
    (hopfIdealQuotientFactorBialgHom (R := R) hIJ).toAlgHom =
      Ideal.Quotient.factorₐ R (TauCeti.HopfIdeal.toIdeal_le_toIdeal.mpr hIJ) := rfl

/-- Evaluation of `hopfIdealQuotientFactorBialgHom` on quotient classes. -/
@[simp]
theorem hopfIdealQuotientFactorBialgHom_mk {I J : TauCeti.HopfIdeal R H} (hIJ : I ≤ J)
    (x : H) :
    hopfIdealQuotientFactorBialgHom (R := R) hIJ (Ideal.Quotient.mk I.toIdeal x) =
      Ideal.Quotient.mk J.toIdeal x := rfl

/-- `hopfIdealQuotientFactorBialgHom` is surjective. -/
theorem hopfIdealQuotientFactorBialgHom_surjective {I J : TauCeti.HopfIdeal R H}
    (hIJ : I ≤ J) :
    Function.Surjective (hopfIdealQuotientFactorBialgHom (R := R) hIJ) := by
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨Ideal.Quotient.mk I.toIdeal x, hopfIdealQuotientFactorBialgHom_mk hIJ x⟩

/-- Precomposition of `hopfIdealQuotientFactorBialgHom` with the quotient morphism by `I`
recovers the quotient morphism by `J`. -/
@[simp]
theorem hopfIdealQuotientFactorBialgHom_comp {I J : TauCeti.HopfIdeal R H} (hIJ : I ≤ J) :
    (hopfIdealQuotientFactorBialgHom (R := R) hIJ).comp
        (Bialgebra.Quotient.mkBialgHom I.toIdeal) =
      Bialgebra.Quotient.mkBialgHom J.toIdeal := by
  ext x
  rw [BialgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_apply,
    hopfIdealQuotientFactorBialgHom_mk, Bialgebra.Quotient.mkBialgHom_apply]

/-- Uniqueness of `hopfIdealQuotientFactorBialgHom` among bialgebra morphisms out of
`H ⧸ I.toIdeal`. -/
theorem hopfIdealQuotientFactorBialgHom_unique {I J : TauCeti.HopfIdeal R H} (hIJ : I ≤ J)
    (g : H ⧸ I.toIdeal →ₐc[R] H ⧸ J.toIdeal)
    (hg : g.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal) =
      Bialgebra.Quotient.mkBialgHom J.toIdeal) :
    g = hopfIdealQuotientFactorBialgHom (R := R) hIJ := by
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simpa only [BialgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_apply,
    hopfIdealQuotientFactorBialgHom_mk] using BialgHom.congr_fun hg x

/-- Functoriality of `hopfIdealQuotientFactorBialgHom` under nested Hopf ideals
`I ≤ J ≤ L`. -/
theorem hopfIdealQuotientFactorBialgHom_comp_factor {I J L : TauCeti.HopfIdeal R H}
    (hIJ : I ≤ J) (hJL : J ≤ L) :
    (hopfIdealQuotientFactorBialgHom (R := R) hJL).comp
        (hopfIdealQuotientFactorBialgHom (R := R) hIJ) =
      hopfIdealQuotientFactorBialgHom (R := R) (hIJ.trans hJL) := by
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp

/-- `hopfIdealQuotientFactorBialgHom` intertwines `PaperLib.HopfAlgebra.rightAdjointMap`. -/
theorem hopfIdealQuotientFactorBialgHom_rightAdjointMap {I J : TauCeti.HopfIdeal R H}
    (hIJ : I ≤ J) (q r : H ⧸ I.toIdeal) :
    hopfIdealQuotientFactorBialgHom (R := R) hIJ
        (PaperLib.HopfAlgebra.rightAdjointMap R (H ⧸ I.toIdeal) q r) =
      PaperLib.HopfAlgebra.rightAdjointMap R (H ⧸ J.toIdeal)
        (hopfIdealQuotientFactorBialgHom (R := R) hIJ q)
        (hopfIdealQuotientFactorBialgHom (R := R) hIJ r) :=
  bialgHom_map_rightAdjointMap (hopfIdealQuotientFactorBialgHom (R := R) hIJ) q r

/-- Membership of a quotient class `[x]_I` in the kernel Hopf ideal of
`hopfIdealQuotientFactorBialgHom` is membership of `x` in `J`. -/
theorem mem_kerOfSurjective_hopfIdealQuotientFactorBialgHom
    {I J : TauCeti.HopfIdeal R H} (hIJ : I ≤ J) (x : H) :
    Ideal.Quotient.mk I.toIdeal x ∈
        TauCeti.HopfIdeal.kerOfSurjective (hopfIdealQuotientFactorBialgHom (R := R) hIJ)
          (hopfIdealQuotientFactorBialgHom_surjective (R := R) hIJ) ↔
      x ∈ J := by
  rw [TauCeti.HopfIdeal.mem_kerOfSurjective, hopfIdealQuotientFactorBialgHom_mk,
    Ideal.Quotient.eq_zero_iff_mem, TauCeti.HopfIdeal.mem_toIdeal]

/-- The underlying ideal of the kernel Hopf ideal of `hopfIdealQuotientFactorBialgHom` is the
image of `J.toIdeal` in `H ⧸ I.toIdeal`. -/
theorem kerOfSurjective_hopfIdealQuotientFactorBialgHom {I J : TauCeti.HopfIdeal R H}
    (hIJ : I ≤ J) :
    (TauCeti.HopfIdeal.kerOfSurjective (hopfIdealQuotientFactorBialgHom (R := R) hIJ)
        (hopfIdealQuotientFactorBialgHom_surjective (R := R) hIJ)).toIdeal =
      Ideal.map (Ideal.Quotient.mk I.toIdeal) J.toIdeal := by
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [TauCeti.HopfIdeal.mem_toIdeal, mem_kerOfSurjective_hopfIdealQuotientFactorBialgHom]
  constructor
  · intro hx
    exact Ideal.mem_map_of_mem _ ((TauCeti.HopfIdeal.mem_toIdeal).mpr hx)
  · intro hx
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hsub : y - x ∈ I := (TauCeti.HopfIdeal.mem_toIdeal).mp ((Ideal.Quotient.eq).mp hyx)
    have hyJ : y ∈ J := (TauCeti.HopfIdeal.mem_toIdeal).mp hy
    have hxy : y - (y - x) ∈ J :=
      (TauCeti.HopfIdeal.mem_toIdeal).mp (J.toIdeal.sub_mem hyJ (hIJ hsub))
    simpa only [sub_sub_cancel] using hxy

/-- The kernel Hopf ideal of `hopfIdealQuotientFactorBialgHom` is trivial iff `I = J`. -/
theorem kerOfSurjective_hopfIdealQuotientFactorBialgHom_eq_bot_iff
    {I J : TauCeti.HopfIdeal R H} (hIJ : I ≤ J) :
    TauCeti.HopfIdeal.kerOfSurjective (hopfIdealQuotientFactorBialgHom (R := R) hIJ)
        (hopfIdealQuotientFactorBialgHom_surjective (R := R) hIJ) = ⊥ ↔ I = J := by
  constructor
  · intro hbot
    refine le_antisymm hIJ fun x hxJ ↦ ?_
    have hmem := (mem_kerOfSurjective_hopfIdealQuotientFactorBialgHom hIJ x).mpr hxJ
    rw [hbot, TauCeti.HopfIdeal.mem_bot, Ideal.Quotient.eq_zero_iff_mem,
      TauCeti.HopfIdeal.mem_toIdeal] at hmem
    exact hmem
  · intro hEq
    subst hEq
    ext q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [mem_kerOfSurjective_hopfIdealQuotientFactorBialgHom, TauCeti.HopfIdeal.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem, TauCeti.HopfIdeal.mem_toIdeal]

end NestedHopfIdeals

end QuotientFactorizations

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private def signParityHom : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 2) where
  toFun σ := Multiplicative.ofAdd (if Equiv.Perm.sign σ = 1 then (0 : ZMod 2) else 1)
  map_one' := by simp
  map_mul' σ τ := by
    rw [Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
      simp only [hσ, hτ, mul_one, mul_neg, neg_neg, ↓reduceIte]
    · rfl
    · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp [h1]
    · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp [h1]
    · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [h1, ↓reduceIte]
      have hz : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← ofAdd_add, hz]

private lemma signParityHom_surjective : Function.Surjective signParityHom := by
  intro y
  obtain ⟨z, rfl⟩ : ∃ z : ZMod 2, Multiplicative.ofAdd z = y :=
    ⟨Multiplicative.toAdd y, rfl⟩
  fin_cases z
  · exact ⟨1, rfl⟩
  · refine ⟨Equiv.swap 0 1, ?_⟩
    have hne : (0 : Fin 3) ≠ 1 := by decide
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    change Multiplicative.ofAdd
      (if Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 then (0 : ZMod 2) else 1) = _
    rw [Equiv.Perm.sign_swap hne, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
    rfl

private noncomputable def permSignBialgHom :
    MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₐc[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.mapDomainBialgHom ℚ signParityHom

private lemma permSignBialgHom_surjective : Function.Surjective permSignBialgHom := by
  intro k
  induction k using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, map_add _ _ _⟩
  | single c r =>
    obtain ⟨σ, rfl⟩ := signParityHom_surjective c
    refine ⟨MonoidAlgebra.single σ r, ?_⟩
    simp [permSignBialgHom, MonoidAlgebra.mapDomainBialgHom_single]

private lemma monoidAlgebra_single_one_sub_one_rightAdjointMap
    {G : Type*} [Group G] (g h : G) :
    PaperLib.HopfAlgebra.rightAdjointMap ℚ (MonoidAlgebra ℚ G)
        (MonoidAlgebra.single g (1 : ℚ)) (MonoidAlgebra.single h (1 : ℚ) - 1) =
      MonoidAlgebra.single (g⁻¹ * h * g) (1 : ℚ) - 1 := by
  rw [map_sub, PaperLib.HopfAlgebra.rightAdjointMap_groupLike
      (MonoidAlgebra.isGroupLikeElem_single_one g),
    MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one (A := ℚ),
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    PaperLib.HopfAlgebra.rightAdjointMap_apply_one, MonoidAlgebra.counit_single,
    Bialgebra.counit_one, one_smul]

private lemma coeff_single_sub_one {G : Type*} [Group G] [DecidableEq G] (g x : G) :
    (MonoidAlgebra.single g (1 : ℚ) - 1).coeff x =
      (if g = x then (1 : ℚ) else 0) - (if (1 : G) = x then 1 else 0) := by
  rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.single_apply, Finsupp.single_apply]

private lemma coeff_single_sub_one_self {G : Type*} [Group G]
    {g : G} (hg : g ≠ 1) :
    (MonoidAlgebra.single g (1 : ℚ) - 1).coeff g = 1 := by
  classical
  rw [coeff_single_sub_one, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hg h.symm)), sub_zero]

private lemma coeff_single_sub_one_at_one {G : Type*} [Group G]
    {g : G} (hg : g ≠ 1) :
    (MonoidAlgebra.single g (1 : ℚ) - 1).coeff 1 = -1 := by
  classical
  rw [coeff_single_sub_one, ite_eq_right_iff.mpr (fun h ↦ False.elim (hg h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), zero_sub]

private lemma coeff_single_sub_one_of_ne {G : Type*} [Group G]
    {g x : G} (hg : g ≠ x) (hx : (1 : G) ≠ x) :
    (MonoidAlgebra.single g (1 : ℚ) - 1).coeff x = 0 := by
  classical
  rw [coeff_single_sub_one, ite_eq_right_iff.mpr (fun h ↦ False.elim (hg h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h)), sub_zero]

/-- Concrete non-vacuity witness on `ℚ[S₃] →ₐc[ℚ] ℚ[C₂]` via permutation sign:
the kernel `kerOfSurjective` is nontrivial and proper, supports a nontrivial `rightAdjointMap`
action, and admits an element `x ∉ I` that is non-invariant under `rightAdjointMap` in `H`
while becoming right-adjoint invariant modulo `I`. -/
private theorem exists_surjective_bialgHom_noncomm_rightAdjoint_witness :
    ∃ (R H K : Type) (_ : CommRing R) (_ : Ring H) (_ : Ring K)
      (_ : HopfAlgebra R H) (_ : HopfAlgebra R K)
      (f : H →ₐc[R] K) (hf : Function.Surjective f),
      let I := TauCeti.HopfIdeal.kerOfSurjective f hf
      I ≠ ⊥ ∧
        (∃ z : H, z ∉ I) ∧
        (∃ y k : H, k ∈ I ∧ k ≠ 0 ∧
          PaperLib.HopfAlgebra.rightAdjointMap R H y k ∈ I ∧
          PaperLib.HopfAlgebra.rightAdjointMap R H y k ≠ 0 ∧
          PaperLib.HopfAlgebra.rightAdjointMap R H y k ≠ Coalgebra.counit (R := R) y • k) ∧
        (∃ x y : H, x ∉ I ∧
          PaperLib.HopfAlgebra.rightAdjointMap R H y x ≠ Coalgebra.counit (R := R) y • x ∧
          ∀ q : H ⧸ I.toIdeal,
            PaperLib.HopfAlgebra.rightAdjointMap R (H ⧸ I.toIdeal) q
              (Ideal.Quotient.mk I.toIdeal x) =
              Coalgebra.counit (R := R) q • Ideal.Quotient.mk I.toIdeal x) := by
  let G := Equiv.Perm (Fin 3)
  let H := MonoidAlgebra ℚ G
  let C := Multiplicative (ZMod 2)
  let K := MonoidAlgebra ℚ C
  let f : H →ₐc[ℚ] K := permSignBialgHom
  have hf : Function.Surjective f := permSignBialgHom_surjective
  let I := TauCeti.HopfIdeal.kerOfSurjective f hf
  let σ01 : G := Equiv.swap 0 1
  let τ12 : G := Equiv.swap 1 2
  let c3 : G := σ01 * τ12
  let k : H := MonoidAlgebra.single c3 (1 : ℚ) - 1
  have hc3Sign : signParityHom c3 = 1 := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hs : Equiv.Perm.sign c3 = 1 := by
      rw [show c3 = σ01 * τ12 from rfl, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
      decide
    change Multiplicative.ofAdd (if Equiv.Perm.sign c3 = 1 then (0 : ZMod 2) else 1) = 1
    rw [hs]
    rfl
  have hkMem : k ∈ I := by
    rw [TauCeti.HopfIdeal.mem_kerOfSurjective]
    change permSignBialgHom (MonoidAlgebra.single c3 (1 : ℚ) - 1) = 0
    rw [map_sub, map_one, permSignBialgHom, MonoidAlgebra.mapDomainBialgHom_single, hc3Sign,
      ← MonoidAlgebra.one_def, sub_self]
  have hc3Ne1 : c3 ≠ 1 := by decide
  have hkNe0 : k ≠ 0 := by
    intro h0
    have heval := congrArg (fun p : H ↦ p.coeff c3) h0
    rw [show k = MonoidAlgebra.single c3 (1 : ℚ) - 1 from rfl,
      coeff_single_sub_one_self hc3Ne1, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at heval
    exact one_ne_zero heval
  have hIneBot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, TauCeti.HopfIdeal.mem_bot] at hkMem
    exact hkNe0 hkMem
  have h1NotMem : (1 : H) ∉ I := by
    rw [TauCeti.HopfIdeal.mem_kerOfSurjective, map_one]
    exact one_ne_zero
  let yk : H := MonoidAlgebra.single σ01 (1 : ℚ)
  have hykMem : PaperLib.HopfAlgebra.rightAdjointMap ℚ H yk k ∈ I :=
    kerOfSurjective_rightAdjoint_stable f hf hkMem
  have hadyk : PaperLib.HopfAlgebra.rightAdjointMap ℚ H yk k =
      MonoidAlgebra.single (σ01⁻¹ * c3 * σ01) (1 : ℚ) - 1 :=
    monoidAlgebra_single_one_sub_one_rightAdjointMap σ01 c3
  have hConjNe1 : σ01⁻¹ * c3 * σ01 ≠ 1 := by decide
  have hConjNec3 : σ01⁻¹ * c3 * σ01 ≠ c3 := by decide
  have hykNe0 : PaperLib.HopfAlgebra.rightAdjointMap ℚ H yk k ≠ 0 := by
    intro h0
    rw [hadyk] at h0
    have heval := congrArg (fun p : H ↦ p.coeff (σ01⁻¹ * c3 * σ01)) h0
    rw [coeff_single_sub_one_self hConjNe1, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at heval
    exact one_ne_zero heval
  have hykNeSmul :
      PaperLib.HopfAlgebra.rightAdjointMap ℚ H yk k ≠ Coalgebra.counit (R := ℚ) yk • k := by
    intro heq
    rw [hadyk, MonoidAlgebra.counit_single, Bialgebra.counit_one, one_smul] at heq
    have hsingle :
        MonoidAlgebra.single (σ01⁻¹ * c3 * σ01) (1 : ℚ) = MonoidAlgebra.single c3 (1 : ℚ) :=
      sub_left_inj.mp heq
    exact hConjNec3 (MonoidAlgebra.single_left_injective one_ne_zero hsingle)
  let x : H := MonoidAlgebra.single σ01 (1 : ℚ)
  let yx : H := MonoidAlgebra.single τ12 (1 : ℚ)
  have hxNotMem : x ∉ I := by
    rw [TauCeti.HopfIdeal.mem_kerOfSurjective]
    intro h0
    have heval := congrArg (fun p : K ↦ p.coeff (Multiplicative.ofAdd (1 : ZMod 2))) h0
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    have hsign : signParityHom σ01 = Multiplicative.ofAdd (1 : ZMod 2) := by
      change Multiplicative.ofAdd (if Equiv.Perm.sign σ01 = 1 then (0 : ZMod 2) else 1) = _
      rw [show σ01 = Equiv.swap 0 1 from rfl, Equiv.Perm.sign_swap h01,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    change (permSignBialgHom (MonoidAlgebra.single σ01 (1 : ℚ))).coeff
      (Multiplicative.ofAdd (1 : ZMod 2)) = (0 : K).coeff _ at heval
    rw [permSignBialgHom, MonoidAlgebra.mapDomainBialgHom_single, hsign,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero, Finsupp.single_eq_same,
      Finsupp.coe_zero, Pi.zero_apply] at heval
    exact one_ne_zero heval
  have hxNonInv :
      PaperLib.HopfAlgebra.rightAdjointMap ℚ H yx x ≠ Coalgebra.counit (R := ℚ) yx • x := by
    rw [PaperLib.HopfAlgebra.rightAdjointMap_groupLike
        (MonoidAlgebra.isGroupLikeElem_single_one τ12),
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one (A := ℚ),
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      MonoidAlgebra.counit_single, Bialgebra.counit_one, one_smul]
    intro heq
    have hne : τ12⁻¹ * σ01 * τ12 ≠ σ01 := by decide
    exact hne (MonoidAlgebra.single_left_injective one_ne_zero heq)
  have hxQuotInv :
      ∀ q : H ⧸ I.toIdeal,
        PaperLib.HopfAlgebra.rightAdjointMap ℚ (H ⧸ I.toIdeal) q (Ideal.Quotient.mk I.toIdeal x) =
          Coalgebra.counit (R := ℚ) q • Ideal.Quotient.mk I.toIdeal x := by
    rw [hopfIdeal_rightAdjointMap_invariance_iff]
    intro y
    rw [TauCeti.HopfIdeal.mem_kerOfSurjective, map_sub, bialgHom_map_rightAdjointMap,
      rightAdjointMap_eq_counit_smul_of_comm, CoalgHomClass.counit_comp_apply, map_smul,
      sub_self]
  exact ⟨ℚ, H, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f, hf, hIneBot, ⟨1, h1NotMem⟩, ⟨yk, k, hkMem, hkNe0, hykMem, hykNe0, hykNeSmul⟩,
    ⟨x, yx, hxNotMem, hxNonInv, hxQuotInv⟩⟩

private noncomputable def leftCosetSum :
    MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →+ ℚ where
  toFun z := z.coeff 1 + z.coeff (Equiv.swap (0 : Fin 3) 1)
  map_zero' := by
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero]
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    ring

private lemma leftCosetSum_mul_swap01_sub_one
    (c : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) :
    leftCosetSum (c * (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) - 1)) = 0 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [add_mul, map_add, hf, hg, add_zero]
  | single g r =>
    rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one, map_sub]
    simp only [leftCosetSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hσ2 : σ * σ = 1 := Equiv.swap_mul_self 0 1
    have hg1 : g * σ = 1 ↔ g = σ := by
      constructor
      · intro h
        calc g = g * (σ * σ) := by rw [hσ2, mul_one]
          _ = (g * σ) * σ := by rw [mul_assoc]
          _ = σ := by rw [h, one_mul]
      · rintro rfl; exact hσ2
    have hgσ : g * σ = σ ↔ g = 1 :=
      ⟨fun h ↦ by simpa using congrArg (· * σ⁻¹) h, fun h ↦ by rw [h, one_mul]⟩
    by_cases h1 : g = σ
    · subst h1
      have hne : σ ≠ 1 := by decide
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hσ2)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne (hσ2.symm.trans h).symm)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      ring
    · by_cases h2 : g = 1
      · subst h2
        have hne : σ ≠ 1 := by decide
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne ((one_mul σ).symm.trans h))),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (one_mul σ))),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.symm))]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 (hg1.mp h))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 (hgσ.mp h))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
        ring

/-- Sharpness witness: two-sidedness of `TauCeti.HopfIdeal` cannot be dropped for
`hopfIdeal_rightAdjointMap_mem_right`. In `ℚ[S₃]`, the one-sided left ideal `L` generated by
`[swap 0 1] - 1` vanishes under the counit and satisfies the comultiplication condition
`Δ(L) ⊆ L ⊗ H + H ⊗ L`, yet fails both two-sidedness and `rightAdjointMap`-stability. -/
theorem exists_oneSidedIdeal_not_rightAdjoint_stable :
    ∃ (R H : Type) (_ : CommRing R) (_ : Ring H) (_ : HopfAlgebra R H) (L : Ideal H),
      ¬ L.IsTwoSided ∧
      (∀ x ∈ L, Coalgebra.counit (R := R) x = 0) ∧
      (∀ x ∈ L, Coalgebra.comul (R := R) x ∈
        Ideal.leftTensorIdeal R H L ⊔ Ideal.rightTensorIdeal R H L) ∧
      ∃ y x : H, x ∈ L ∧ PaperLib.HopfAlgebra.rightAdjointMap R H y x ∉ L := by
  let G := Equiv.Perm (Fin 3)
  let H := MonoidAlgebra ℚ G
  let σ : G := Equiv.swap 0 1
  let τ : G := Equiv.swap 1 2
  let a : H := MonoidAlgebra.single σ (1 : ℚ) - 1
  let L : Ideal H := Ideal.span {a}
  have haMem : a ∈ L := Ideal.subset_span (Set.mem_singleton a)
  let y : H := MonoidAlgebra.single τ (1 : ℚ)
  have hnotMem : PaperLib.HopfAlgebra.rightAdjointMap ℚ H y a ∉ L := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [smul_eq_mul] at hc
    have hsum := leftCosetSum_mul_swap01_sub_one c
    rw [hc, monoidAlgebra_single_one_sub_one_rightAdjointMap τ σ] at hsum
    have hne1 : τ⁻¹ * σ * τ ≠ 1 := by decide
    have hneσ : τ⁻¹ * σ * τ ≠ σ := by decide
    have h1neσ : (1 : G) ≠ σ := by decide
    change (MonoidAlgebra.single (τ⁻¹ * σ * τ) (1 : ℚ) - 1).coeff 1 +
      (MonoidAlgebra.single (τ⁻¹ * σ * τ) (1 : ℚ) - 1).coeff σ = 0 at hsum
    rw [coeff_single_sub_one_at_one hne1, coeff_single_sub_one_of_ne hneσ h1neσ] at hsum
    norm_num at hsum
  have hnotTwoSided : ¬ L.IsTwoSided := by
    intro htwo
    have : L.IsTwoSided := htwo
    have hay : a * y ∈ L := L.mul_mem_right y haMem
    have hleft : HopfAlgebra.antipode ℚ y * (a * y) ∈ L :=
      L.mul_mem_left (HopfAlgebra.antipode ℚ y) hay
    rw [← mul_assoc, ← PaperLib.HopfAlgebra.rightAdjointMap_groupLike
      (MonoidAlgebra.isGroupLikeElem_single_one τ)] at hleft
    exact hnotMem hleft
  have hcounit : ∀ x ∈ L, Coalgebra.counit (R := ℚ) x = 0 := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [smul_eq_mul, Bialgebra.counit_mul]
    have haEps : Coalgebra.counit (R := ℚ) a = 0 := by
      change Coalgebra.counit (R := ℚ) (MonoidAlgebra.single σ (1 : ℚ) - 1) = 0
      rw [map_sub, Bialgebra.counit_one (R := ℚ) (A := H), MonoidAlgebra.counit_single,
        Bialgebra.counit_one (R := ℚ) (A := ℚ), sub_self]
    rw [haEps, mul_zero]
  have hcomul : ∀ x ∈ L, Coalgebra.comul (R := ℚ) x ∈
      Ideal.leftTensorIdeal ℚ H L ⊔ Ideal.rightTensorIdeal ℚ H L := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [smul_eq_mul, Bialgebra.comul_mul]
    have haComul : Coalgebra.comul (R := ℚ) a =
        a ⊗ₜ[ℚ] MonoidAlgebra.single σ (1 : ℚ) + 1 ⊗ₜ[ℚ] a := by
      change Coalgebra.comul (R := ℚ) (MonoidAlgebra.single σ (1 : ℚ) - 1) =
        (MonoidAlgebra.single σ (1 : ℚ) - 1) ⊗ₜ[ℚ] MonoidAlgebra.single σ (1 : ℚ) +
          1 ⊗ₜ[ℚ] (MonoidAlgebra.single σ (1 : ℚ) - 1)
      rw [map_sub, (MonoidAlgebra.isGroupLikeElem_single_one σ).comul_eq_tmul_self,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        _root_.TensorProduct.sub_tmul, _root_.TensorProduct.tmul_sub, sub_add_sub_cancel]
    have haMemSup : Coalgebra.comul (R := ℚ) a ∈
        Ideal.leftTensorIdeal ℚ H L ⊔ Ideal.rightTensorIdeal ℚ H L := by
      rw [haComul]
      exact add_mem
        (Ideal.mem_sup_left (Ideal.tmul_mem_leftTensorIdeal ℚ H haMem _))
        (Ideal.mem_sup_right (Ideal.tmul_mem_rightTensorIdeal ℚ H 1 haMem))
    exact Ideal.mul_mem_left (Ideal.leftTensorIdeal ℚ H L ⊔ Ideal.rightTensorIdeal ℚ H L)
      (Coalgebra.comul (R := ℚ) c) haMemSup
  exact ⟨ℚ, H, inferInstance, inferInstance, inferInstance, L, hnotTwoSided, hcounit, hcomul,
    y, a, haMem, hnotMem⟩

end Witnesses

end PaperLib.Algebra.HopfIdealComodTwistInterop
