/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Submodule.CauchyRiemannSubspace
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Phase

/-!
# Canonical Quotient Reduction, Division-Ring Excess Bounds, Maximal Extension, and Duals

This module extends `TauCeti.LinearAlgebra.TotallyReal` and
`PaperLib.LinearAlgebra.Submodule.CauchyRiemannSubspace` with canonical quotient total-reality
reduction over arbitrary rings, Grassmann--Wells excess dimension bounds over division rings when
`J|_W` is injective, arbitrary-dimension maximal totally real extensions, real-valued complex dual
subspaces with Maslov phase inversion, and an integral rank-`2` separation witness showing that
half-rank total reality does not imply maximal total reality over `ℤ`:

1. **Canonical quotient and restriction descent (`PaperLib.Submodule.complexCore`,
   `PaperLib.Submodule.complexHull`)**: Over a ring `R` with `J ∘ₗ J = -LinearMap.id`, `J` descends
   to quotients and restricts to `J`-invariant submodules preserving `J² = -id`, and the quotient
   image `W.map (PaperLib.Submodule.complexCore J W).mkQ` is totally real in
   `E ⧸ PaperLib.Submodule.complexCore J W` (complementing the subquotient edge reduction
   `S_J(W) / H_J(W)` in `PaperLib.LinearAlgebra.Submodule.CauchyRiemannEdge`).
2. **Division-ring Grassmann--Wells excess bounds**: Over a division ring `D` on a
   finite-dimensional `D`-vector space `E` when `J.domRestrict W` is injective (without requiring
   `J² = -id` or global invertibility of `J`), `finrank D (PaperLib.Submodule.complexCore J W) +
   finrank D (PaperLib.Submodule.complexHull J W) = 2 * finrank D W` and `2 * finrank D W ≤
   finrank D (PaperLib.Submodule.complexCore J W) + finrank D E`, with equality iff
   `PaperLib.Submodule.IsGenericSubspace J W` (complementing
   `TauCeti.IsTotallyReal.two_mul_finrank_le` and
   `TauCeti.IsTotallyReal.isMaximalTotallyReal_iff_two_mul_finrank_eq` from
   `TauCeti.LinearAlgebra.TotallyReal.Finrank`).
3. **Arbitrary-dimension maximal extension, dual real subspaces, and Maslov phase inversion**: For
   any `ℂ`-basis `b` of `E`, `Submodule.span ℝ (Set.range b)` is maximal totally real; every
   totally real subspace `L ⊆ E` extends to a maximal totally real subspace `M ⊆ E` with
   `M ⊓ (Submodule.span ℂ (L : Set E)).restrictScalars ℝ = L`; for maximal totally real `L ⊆ E`,
   `PaperLib.Submodule.dualRealSubspace L` is isomorphic via
   `PaperLib.IsMaximalTotallyReal.dualRealSubspaceEquiv hL` to `Module.Dual ℝ L` and is maximal
   totally real in `Module.Dual ℂ E`, inverting (and conjugating) `maslovPhase` when
   `FiniteDimensional ℂ E`.
4. **Integral half-rank separation on `ℤ × ℤ`**: For
   `(LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap`, `ℤ × ℤ` is not totally real, and the diagonal
   `{(x, x)}` is free of half ambient rank (`finrank = 1`) and totally real yet omits `(1, 0)` from
   its complex hull (`Even (p.1 + p.2)`) and is not maximal totally real.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Submodule.dualRealSubspace`: the real-valued dual `ℝ`-subspace
  `{α ∈ Module.Dual ℂ E | ∀ x ∈ L, (α x).im = 0}`.
* `PaperLib.IsMaximalTotallyReal.dualRealSubspaceEquiv`: canonical `ℝ`-linear isomorphism
  `PaperLib.Submodule.dualRealSubspace L ≃ₗ[ℝ] Module.Dual ℝ L`.

## Main results

* `PaperLib.LinearEquiv.skewSwap_toLinearMap_comp_self`: over any ring `R`,
  `LinearEquiv.skewSwap R E E` satisfies `skewSwap ∘ₗ skewSwap = -LinearMap.id`.
* `PaperLib.Submodule.mapQ_comp_self_eq_neg_id`, `PaperLib.LinearMap.restrict_comp_self_eq_neg_id`,
  `PaperLib.LinearMap.injective_of_comp_self_eq_neg_id`,
  `PaperLib.Submodule.isTotallyReal_map_mkQ_complexCore`,
  `PaperLib.Submodule.restrict_complexHull_comp_self_eq_neg_id`: quotient/restriction descent and
  ambient quotient total-reality reduction under `J ∘ₗ J = -LinearMap.id`.
* `PaperLib.Submodule.finrank_complexCore_add_finrank_complexHull`,
  `PaperLib.Submodule.two_mul_finrank_le_finrank_complexCore_add_finrank`,
  `PaperLib.Submodule.two_mul_finrank_eq_finrank_complexCore_add_finrank_iff`: division-ring
  Grassmann--Wells dimension identities and equality characterizations under
  `Function.Injective (J.domRestrict W)`.
* `PaperLib.Module.Basis.isMaximalTotallyReal_span_real`,
  `PaperLib.IsTotallyReal.exists_isMaximalTotallyReal_le`,
  `PaperLib.IsMaximalTotallyReal.isMaximalTotallyReal_dualRealSubspace`,
  `PaperLib.IsMaximalTotallyReal.maslovPhase_dualRealSubspace`,
  `PaperLib.IsMaximalTotallyReal.maslovPhase_dualRealSubspace_eq_conj`: real spans of complex bases,
  arbitrary-dimension maximal totally real extensions, real-valued dual subspaces, and dual Maslov
  phase inversion.
* `PaperLib.Submodule.not_isTotallyReal_top_skewSwap_int`,
  `PaperLib.Submodule.free_range_diag_int`, `PaperLib.Submodule.finrank_range_diag_int`,
  `PaperLib.Submodule.two_mul_finrank_range_diag_int_eq`,
  `PaperLib.Submodule.isTotallyReal_range_diag_skewSwap_int`,
  `PaperLib.Submodule.mem_complexHull_range_diag_skewSwap_int_iff`,
  `PaperLib.Submodule.one_zero_notMem_complexHull_range_diag_skewSwap_int`,
  `PaperLib.Submodule.not_isMaximalTotallyReal_range_diag_skewSwap_int`: integral half-rank
  separation witness on `ℤ × ℤ`.

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Graduate Texts in
  Mathematics **65**, Springer, 2008, `doi:10.1007/978-0-387-73892-5`.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, `doi:10.1016/s0924-6509(08)x7016-3`.
* M. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser, 2006,
  `doi:10.1007/3-7643-7575-2`.
* V. I. Arnol'd, *Characteristic class entering in quantization conditions*, Funct. Anal. Appl.
  **1** (1967), 1–13, `doi:10.1007/bf01075861`.

## Tags

totally real subspace, holomorphic core, complex hull, Grassmann-Wells bound, dual real subspace,
Maslov phase
-/

public section

open scoped ComplexConjugate

namespace PaperLib

/-! ### 1. Canonical Quotient and Subquotient Reduction under `J² = -id` -/

section Ring

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Over any ring `R`, the skew-swap endomorphism `(x, y) ↦ (-y, x)` on `E × E` satisfies
`skewSwap ∘ₗ skewSwap = -LinearMap.id`. -/
theorem LinearEquiv.skewSwap_toLinearMap_comp_self :
    (_root_.LinearEquiv.skewSwap R E E).toLinearMap ∘ₗ
      (_root_.LinearEquiv.skewSwap R E E).toLinearMap = -_root_.LinearMap.id := by
  apply _root_.LinearMap.ext; rintro ⟨x, y⟩; ext <;> simp

/-- Restricting an endomorphism `J` satisfying `J ∘ₗ J = -LinearMap.id` to a `J`-invariant
submodule `U` preserves the identity `J_U ∘ₗ J_U = -LinearMap.id`. -/
theorem LinearMap.restrict_comp_self_eq_neg_id {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) {U : _root_.Submodule R E} (hU : ∀ x ∈ U, J x ∈ U) :
    (J.restrict hU) ∘ₗ (J.restrict hU) = -_root_.LinearMap.id := by
  ext ⟨x, _⟩
  exact _root_.LinearMap.congr_fun hJ x

/-- Any endomorphism `J` satisfying `J ∘ₗ J = -LinearMap.id` is injective (with left inverse
`-J`). -/
theorem LinearMap.injective_of_comp_self_eq_neg_id {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) : Function.Injective J :=
  Function.LeftInverse.injective (g := -J) fun x ↦ by
    simp [← _root_.LinearMap.comp_apply, hJ]

namespace Submodule

variable {J : E →ₗ[R] E}

/-- Quotient descent of an endomorphism satisfying `J ∘ₗ J = -LinearMap.id` along a `J`-invariant
submodule `U` (`U ≤ U.comap J`) preserves the identity `J̄ ∘ₗ J̄ = -LinearMap.id`. -/
theorem mapQ_comp_self_eq_neg_id (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    {U : _root_.Submodule R E} (hU : U ≤ U.comap J) :
    (_root_.Submodule.mapQ U U J hU) ∘ₗ (_root_.Submodule.mapQ U U J hU) =
      -_root_.LinearMap.id := by
  refine U.quot_hom_ext _ _ fun x ↦ ?_
  have hx : J (J x) = -x := _root_.LinearMap.congr_fun hJ x
  simp [hx]

/-- Passing to the quotient `E ⧸ PaperLib.Submodule.complexCore J W` makes the image of `W`
totally real with respect to the induced quotient endomorphism of `J`. -/
theorem isTotallyReal_map_mkQ_complexCore (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (W : _root_.Submodule R E) :
    TauCeti.IsTotallyReal
      (_root_.Submodule.mapQ (complexCore J W) (complexCore J W) J
        (_root_.Submodule.map_le_iff_le_comap.mp (map_complexCore_of_sq_eq_neg hJ W).le))
      (W.map (complexCore J W).mkQ) := by
  set H := complexCore J W
  have hH : H ≤ _root_.Submodule.comap J H :=
    _root_.Submodule.map_le_iff_le_comap.mp (map_complexCore_of_sq_eq_neg hJ W).le
  have hmap : (W.map H.mkQ).map (_root_.Submodule.mapQ H H J hH) = (W.map J).map H.mkQ := by
    rw [← _root_.Submodule.map_comp, _root_.Submodule.mapQ_mkQ, _root_.Submodule.map_comp]
  rw [TauCeti.isTotallyReal_iff, hmap, disjoint_iff,
    ← (_root_.Submodule.comap_injective_of_surjective H.mkQ_surjective).eq_iff,
    _root_.Submodule.comap_inf, _root_.Submodule.comap_map_mkQ, _root_.Submodule.comap_map_mkQ,
    _root_.Submodule.comap_bot, _root_.Submodule.ker_mkQ,
    sup_of_le_right (complexCore_le J W),
    sup_of_le_right (complexCore_le_map J W),
    ← complexCore_def]

/-- Restricting `J` to the `J`-complex hull `PaperLib.Submodule.complexHull J W` preserves
`J ∘ₗ J = -LinearMap.id`. -/
theorem restrict_complexHull_comp_self_eq_neg_id (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (W : _root_.Submodule R E) :
    (J.restrict (fun x hx ↦ (map_complexHull_of_sq_eq_neg hJ W).le ⟨x, hx, rfl⟩)) ∘ₗ
      (J.restrict (fun x hx ↦ (map_complexHull_of_sq_eq_neg hJ W).le ⟨x, hx, rfl⟩)) =
      -_root_.LinearMap.id :=
  PaperLib.LinearMap.restrict_comp_self_eq_neg_id hJ _

end Submodule

end Ring

/-! ### 2. Division-Ring Grassmann--Wells Excess Bounds under Restricted Injectivity -/

section DivisionRing

variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E] [FiniteDimensional D E]
variable {J : E →ₗ[D] E} {W : _root_.Submodule D E}

namespace Submodule

/-- Modular dimension formula for the `J`-complex core and `J`-complex hull over a division ring
`D` when `J|_W` is injective:
`finrank D (complexCore J W) + finrank D (complexHull J W) = 2 * finrank D W`. -/
theorem finrank_complexCore_add_finrank_complexHull
    (hJ : Function.Injective (J.domRestrict W)) :
    _root_.Module.finrank D (complexCore J W) +
      _root_.Module.finrank D (complexHull J W) =
      2 * _root_.Module.finrank D W := by
  have hdim := _root_.Submodule.finrank_sup_add_finrank_inf_eq W (W.map J)
  rw [← complexHull_def, ← complexCore_def,
    ← _root_.LinearMap.range_domRestrict, _root_.LinearMap.finrank_range_of_inj hJ] at hdim
  omega

/-- Excess dimension inequality over a division ring `D` when `J|_W` is injective:
`2 * finrank D W ≤ finrank D (complexCore J W) + finrank D E`. -/
theorem two_mul_finrank_le_finrank_complexCore_add_finrank
    (hJ : Function.Injective (J.domRestrict W)) :
    2 * _root_.Module.finrank D W ≤
      _root_.Module.finrank D (complexCore J W) + _root_.Module.finrank D E := by
  have hdim := finrank_complexCore_add_finrank_complexHull hJ
  have hle : _root_.Module.finrank D (complexHull J W) ≤ _root_.Module.finrank D E :=
    _root_.Submodule.finrank_le (complexHull J W)
  omega

/-- Equality `2 * finrank D W = finrank D (complexCore J W) + finrank D E` holds under injective
`J|_W` if and only if `W` is `J`-generic (`PaperLib.Submodule.IsGenericSubspace J W`). -/
theorem two_mul_finrank_eq_finrank_complexCore_add_finrank_iff
    (hJ : Function.Injective (J.domRestrict W)) :
    2 * _root_.Module.finrank D W =
        _root_.Module.finrank D (complexCore J W) + _root_.Module.finrank D E ↔
      IsGenericSubspace J W := by
  rw [isGenericSubspace_iff_complexHull_eq_top,
    ← finrank_complexCore_add_finrank_complexHull hJ,
    Nat.add_left_cancel_iff]
  exact ⟨_root_.Submodule.eq_top_of_finrank_eq, fun h ↦ by rw [h, finrank_top]⟩

end Submodule

end DivisionRing

/-! ### 3. Arbitrary-Dimension Maximal Extension, Dual Real Subspaces, and Dual Maslov Phase -/

section MaximalExtension

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- For every `ℂ`-basis `b` of a complex vector space `E` (of arbitrary dimension), its `ℝ`-linear
span `Submodule.span ℝ (Set.range b)` is a maximal totally real `ℝ`-subspace of `E`. -/
theorem Module.Basis.isMaximalTotallyReal_span_real {ι : Type*} (b : _root_.Module.Basis ι ℂ E) :
    TauCeti.IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      (_root_.Submodule.span ℝ (Set.range b)) := by
  rw [TauCeti.isMaximalTotallyReal_iff]
  constructor
  · rw [_root_.Submodule.disjoint_def]
    rintro x hxM ⟨y, hyM, rfl⟩
    rw [b.mem_span_iff_repr_mem ℝ] at hxM
    have hyM' : y ∈ _root_.Submodule.span ℝ (Set.range b) := hyM
    rw [b.mem_span_iff_repr_mem ℝ] at hyM'
    apply b.ext_elem
    intro i
    obtain ⟨rx, hrx⟩ := hxM i
    obtain ⟨ry, hry⟩ := hyM' i
    have hcalc : (rx : ℂ) = Complex.I * (ry : ℂ) := by
      calc (rx : ℂ) = algebraMap ℝ ℂ rx := rfl
        _ = b.repr (Complex.I • y) i := hrx
        _ = Complex.I * b.repr y i := by simp
        _ = Complex.I * (ry : ℂ) := by rw [← hry]; rfl
    have hrx0 : rx = 0 := by simpa using congrArg Complex.re hcalc
    rw [map_zero, Finsupp.zero_apply, ← hrx, hrx0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    set vr : E := b.repr.symm ((b.repr v).mapRange (fun c ↦ (c.re : ℂ)) (by simp))
    set vi : E := b.repr.symm ((b.repr v).mapRange (fun c ↦ (c.im : ℂ)) (by simp))
    have hvr : vr ∈ _root_.Submodule.span ℝ (Set.range b) := by
      rw [b.mem_span_iff_repr_mem ℝ]
      intro i
      exact ⟨(b.repr v i).re, by simp [vr]⟩
    have hvi : vi ∈ _root_.Submodule.span ℝ (Set.range b) := by
      rw [b.mem_span_iff_repr_mem ℝ]
      intro i
      exact ⟨(b.repr v i).im, by simp [vi]⟩
    refine _root_.Submodule.mem_sup.mpr ⟨vr, hvr, Complex.I • vi, ⟨vi, hvi, rfl⟩, ?_⟩
    apply b.ext_elem
    intro i
    simp [vr, vi, mul_comm Complex.I]

/-- Every totally real `ℝ`-subspace `L` of a complex vector space `E` (without assuming
finite-dimensionality) extends to a maximal totally real `ℝ`-subspace `M ⊆ E` whose intersection
with `Submodule.span ℂ (L : Set E)` is `L`. -/
theorem IsTotallyReal.exists_isMaximalTotallyReal_le {L : _root_.Submodule ℝ E}
    (hL : TauCeti.IsTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) :
    ∃ M : _root_.Submodule ℝ E, L ≤ M ∧
      TauCeti.IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) M ∧
      M ⊓ (_root_.Submodule.span ℂ (L : Set E)).restrictScalars ℝ = L := by
  classical
  let bL := _root_.Module.Free.chooseBasis ℝ L
  let u := L.subtype ∘ bL
  have hliR : LinearIndependent ℝ u := bL.linearIndependent.map' L.subtype L.ker_subtype
  have hliC : LinearIndependent ℂ u := hL.linearIndependent_complex hliR fun i ↦ (bL i).2
  have hind : LinearIndepOn ℂ id (Set.range u) := hliC.linearIndepOn_id
  let B := _root_.Module.Basis.extend hind
  have hsub : Set.range u ⊆ hind.extend (Set.subset_univ _) :=
    hind.subset_extend (Set.subset_univ _)
  have hrangeB : Set.range B = hind.extend (Set.subset_univ _) := by
    rw [_root_.Module.Basis.coe_extend, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have hspanL : _root_.Submodule.span ℝ (Set.range u) = L := by
    rw [Set.range_comp, _root_.Submodule.span_image, bL.span_eq, _root_.Submodule.map_subtype_top]
  have hLM : L ≤ _root_.Submodule.span ℝ (Set.range B) := by
    refine hspanL.symm.trans_le ?_
    rw [hrangeB]
    exact _root_.Submodule.span_mono hsub
  refine ⟨_root_.Submodule.span ℝ (Set.range B), hLM,
    PaperLib.Module.Basis.isMaximalTotallyReal_span_real B, ?_⟩
  apply le_antisymm
  · rintro x ⟨hxM, hxC⟩
    have hxC_span : x ∈ _root_.Submodule.span ℂ (Set.range u) := by
      have hLC : (L : Set E) ⊆ (_root_.Submodule.span ℂ (Set.range u) : Set E) := fun z hz ↦ by
        have hz' : z ∈ _root_.Submodule.span ℝ (Set.range u) := hspanL.symm ▸ hz
        exact _root_.Submodule.span_le_restrictScalars ℝ ℂ _ hz'
      exact _root_.Submodule.span_le.mpr hLC hxC
    let sB : Set (hind.extend (Set.subset_univ _)) := {i | (i : E) ∈ Set.range u}
    have hB_coe (i : hind.extend (Set.subset_univ _)) : B i = (i : E) := by
      rw [_root_.Module.Basis.coe_extend]
    have himg : B '' sB = Set.range u := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hB_coe]
        exact hi
      · intro hy
        exact ⟨⟨y, hsub hy⟩, hy, hB_coe ⟨y, hsub hy⟩⟩
    rw [← himg, B.mem_span_image] at hxC_span
    have hxM' : x ∈ _root_.Submodule.span ℝ (Set.range B) := hxM
    rw [B.mem_span_iff_repr_mem ℝ] at hxM'
    suffices hx_span : x ∈ _root_.Submodule.span ℝ (B '' sB) by
      rwa [himg, hspanL] at hx_span
    rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine _root_.Submodule.sum_mem _ fun i hi ↦ ?_
    obtain ⟨ri, hri⟩ := hxM' i
    have hBi : B i ∈ B '' sB := ⟨i, hxC_span hi, rfl⟩
    dsimp only
    rw [← hri, algebraMap_smul]
    exact _root_.Submodule.smul_mem _ ri (_root_.Submodule.subset_span hBi)
  · exact le_inf hLM fun x hx ↦ _root_.Submodule.subset_span hx

end MaximalExtension

namespace Submodule

section DualRealSubspaceDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]

/-- The real-valued dual `ℝ`-subspace `L^{∨_ℝ} = {α ∈ E^*_ℂ | ∀ x ∈ L, Im (α x) = 0}` inside the
complex algebraic dual `Module.Dual ℂ E`. -/
def dualRealSubspace (L : _root_.Submodule ℝ E) :
    _root_.Submodule ℝ (_root_.Module.Dual ℂ E) where
  carrier := {α : _root_.Module.Dual ℂ E | ∀ x ∈ L, (α x).im = 0}
  add_mem' {α β} hα hβ x hx := by simp [hα x hx, hβ x hx]
  zero_mem' x _ := by simp
  smul_mem' r {α} hα x hx := by
    change ((r • α) x).im = 0
    simp [Complex.real_smul, hα x hx]

/-- Underlying carrier set of `PaperLib.Submodule.dualRealSubspace`. -/
theorem dualRealSubspace_def (L : _root_.Submodule ℝ E) :
    (dualRealSubspace L : Set (_root_.Module.Dual ℂ E)) =
      {α : _root_.Module.Dual ℂ E | ∀ x ∈ L, (α x).im = 0} := by
  rfl

/-- A complex linear functional `α : Module.Dual ℂ E` lies in
`PaperLib.Submodule.dualRealSubspace L` if and only if `α` takes purely real values on `L`. -/
@[grind =]
theorem mem_dualRealSubspace_iff {L : _root_.Submodule ℝ E} {α : _root_.Module.Dual ℂ E} :
    α ∈ dualRealSubspace L ↔ ∀ x ∈ L, (α x).im = 0 := by
  rfl

/-- The real-valued dual subspace of the zero submodule `⊥` is all of `Module.Dual ℂ E`. -/
@[simp]
theorem dualRealSubspace_bot : dualRealSubspace (⊥ : _root_.Submodule ℝ E) = ⊤ := by
  ext α
  simp [mem_dualRealSubspace_iff]

/-- `PaperLib.Submodule.dualRealSubspace` is antitone with respect to subspace inclusion. -/
theorem dualRealSubspace_anti :
    Antitone (dualRealSubspace : _root_.Submodule ℝ E →
      _root_.Submodule ℝ (_root_.Module.Dual ℂ E)) :=
  fun _ _ h _ hα x hx ↦ hα x (h hx)

end DualRealSubspaceDef

end Submodule

namespace IsMaximalTotallyReal

section DualRealSubspace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

private noncomputable def liftDualReal {L : _root_.Submodule ℝ E}
    (hL : TauCeti.IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    (ℓ : _root_.Module.Dual ℝ L) : _root_.Module.Dual ℂ E :=
  let J_I : E →ₗ[ℝ] E := (_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
  let P : E →ₗ[ℝ] L := L.projectionOnto (L.map J_I) hL.isCompl
  PaperLib.LinearMap.complexifyRealDual (ℓ.comp P)

/-- For any maximal totally real `ℝ`-subspace `L` of a complex vector space `E` (of arbitrary
dimension), restricting to `L` and taking real parts yields a canonical `ℝ`-linear isomorphism
`PaperLib.Submodule.dualRealSubspace L ≃ₗ[ℝ] Module.Dual ℝ L`. -/
noncomputable def dualRealSubspaceEquiv {L : _root_.Submodule ℝ E}
    (hL : TauCeti.IsMaximalTotallyReal
      ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) :
    PaperLib.Submodule.dualRealSubspace L ≃ₗ[ℝ] _root_.Module.Dual ℝ L where
  toFun α := Complex.reLm.comp ((α.1.restrictScalars ℝ).comp L.subtype)
  map_add' α β := by ext x; rfl
  map_smul' r α := by
    ext x
    change ((r • α.1) x).re = r * (α.1 x).re
    simp [Complex.real_smul]
  invFun ℓ := ⟨liftDualReal hL ℓ, fun x hx ↦ by
    let J_I : E →ₗ[ℝ] E := (_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
    have hPIx : L.projectionOnto (L.map J_I) hL.isCompl (Complex.I • x) = 0 :=
      _root_.Submodule.projectionOnto_apply_of_mem_right hL.isCompl ⟨x, hx, rfl⟩
    simp [liftDualReal, J_I, hPIx]⟩
  left_inv α := by
    ext v
    let J_I : E →ₗ[ℝ] E := (_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
    let P := L.projection (L.map J_I) hL.isCompl
    have hv : v = P v - Complex.I • P (Complex.I • v) :=
      (hL.sub_map_projection_map (TauCeti.lsmul_I_comp_lsmul_I E) v).symm
    have hPv : (α.1 (P v)).im = 0 :=
      α.2 (P v) (_root_.Submodule.projection_apply_mem hL.isCompl v)
    have hPIv : (α.1 (P (Complex.I • v))).im = 0 :=
      α.2 (P (Complex.I • v)) (_root_.Submodule.projection_apply_mem hL.isCompl (Complex.I • v))
    have h1 : α.1 (P v) = ((α.1 (P v)).re : ℂ) := by
      apply Complex.ext <;> simp [hPv]
    have h2 : α.1 (P (Complex.I • v)) = ((α.1 (P (Complex.I • v))).re : ℂ) := by
      apply Complex.ext <;> simp [hPIv]
    conv_rhs => rw [hv]
    rw [map_sub, map_smul, h1, h2]
    simp [liftDualReal, J_I, P]
  right_inv ℓ := by
    ext ⟨x, hx⟩
    let J_I : E →ₗ[ℝ] E := (_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
    have hPx : L.projectionOnto (L.map J_I) hL.isCompl x = ⟨x, hx⟩ :=
      _root_.Submodule.projectionOnto_apply_of_mem_left hL.isCompl hx
    have hPIx : L.projectionOnto (L.map J_I) hL.isCompl (Complex.I • x) = 0 :=
      _root_.Submodule.projectionOnto_apply_of_mem_right hL.isCompl ⟨x, hx, rfl⟩
    simp [liftDualReal, J_I, hPx, hPIx]

/-- Evaluating `dualRealSubspaceEquiv hL α` on `x : L` takes the real part `(α.1 x).re`. -/
@[simp]
theorem dualRealSubspaceEquiv_apply {L : _root_.Submodule ℝ E}
    (hL : TauCeti.IsMaximalTotallyReal
      ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    (α : PaperLib.Submodule.dualRealSubspace L) (x : L) :
    dualRealSubspaceEquiv hL α x = (α.1 x).re := by
  rfl

/-- Explicit complexified projection formula for the inverse
`(dualRealSubspaceEquiv hL).symm ℓ`. -/
@[simp]
theorem dualRealSubspaceEquiv_symm_apply {L : _root_.Submodule ℝ E}
    (hL : TauCeti.IsMaximalTotallyReal
      ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    (ℓ : _root_.Module.Dual ℝ L) (v : E) :
    ((dualRealSubspaceEquiv hL).symm ℓ : _root_.Module.Dual ℂ E) v =
      (ℓ (L.projectionOnto (L.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))
        hL.isCompl v) : ℂ) -
      Complex.I * (ℓ (L.projectionOnto
        (L.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))
        hL.isCompl (Complex.I • v)) : ℂ) := by
  simp [dualRealSubspaceEquiv, liftDualReal]

/-- For every maximal totally real `ℝ`-subspace `L` of a complex vector space `E` (of arbitrary
dimension), `PaperLib.Submodule.dualRealSubspace L` is maximal totally real in
`Module.Dual ℂ E`. -/
theorem isMaximalTotallyReal_dualRealSubspace {L : _root_.Submodule ℝ E}
    (hL : TauCeti.IsMaximalTotallyReal
      ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) :
    TauCeti.IsMaximalTotallyReal
      ((_root_.LinearMap.lsmul ℂ (_root_.Module.Dual ℂ E) Complex.I).restrictScalars ℝ)
      (PaperLib.Submodule.dualRealSubspace L) := by
  rw [TauCeti.isMaximalTotallyReal_iff]
  constructor
  · rw [_root_.Submodule.disjoint_def]
    rintro _ hα ⟨β, hβ, rfl⟩
    have hα0 : dualRealSubspaceEquiv hL ⟨_, hα⟩ = 0 := by
      ext ⟨x, hx⟩
      have hβx : (β x).im = 0 := hβ x hx
      rw [dualRealSubspaceEquiv_apply, _root_.LinearMap.zero_apply]
      change (Complex.I * β x).re = 0
      simp [hβx]
    have hsub := (dualRealSubspaceEquiv hL).injective (hα0.trans (map_zero _).symm)
    exact congrArg Subtype.val hsub
  · rw [codisjoint_iff, eq_top_iff]
    intro α _
    let ℓ₁ : _root_.Module.Dual ℝ L := Complex.reLm.comp ((α.restrictScalars ℝ).comp L.subtype)
    let ℓ₂ : _root_.Module.Dual ℝ L := Complex.imLm.comp ((α.restrictScalars ℝ).comp L.subtype)
    let α₁ := (dualRealSubspaceEquiv hL).symm ℓ₁
    let α₂ := (dualRealSubspaceEquiv hL).symm ℓ₂
    refine _root_.Submodule.mem_sup.mpr ⟨α₁.1, α₁.2, Complex.I • α₂.1, ⟨α₂.1, α₂.2, rfl⟩, ?_⟩
    ext v
    let J_I : E →ₗ[ℝ] E := (_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
    let P := L.projection (L.map J_I) hL.isCompl
    have hv : v = P v - Complex.I • P (Complex.I • v) :=
      (hL.sub_map_projection_map (TauCeti.lsmul_I_comp_lsmul_I E) v).symm
    conv_rhs => rw [hv]
    rw [map_sub, map_smul]
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.smul_apply, smul_eq_mul,
      α₁, α₂, dualRealSubspaceEquiv_symm_apply, ℓ₁, ℓ₂]
    apply Complex.ext <;> simp <;> ring

private lemma map_dualRealSubspace_symm_dualMap {L : _root_.Submodule ℝ E} (A : E ≃ₗ[ℂ] E) :
    (PaperLib.Submodule.dualRealSubspace L).map
        ((A.symm.dualMap : _root_.Module.Dual ℂ E →ₗ[ℂ] _root_.Module.Dual ℂ E).restrictScalars ℝ) =
      PaperLib.Submodule.dualRealSubspace (L.map ((A : E →ₗ[ℂ] E).restrictScalars ℝ)) := by
  ext β
  simp only [_root_.Submodule.mem_map, _root_.LinearMap.restrictScalars_apply,
    _root_.LinearEquiv.coe_coe, PaperLib.Submodule.mem_dualRealSubspace_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩ _ ⟨x, hx, rfl⟩
    change (α (A.symm (A x))).im = 0
    rw [A.symm_apply_apply]
    exact hα x hx
  · intro hβ
    refine ⟨A.dualMap β, fun x hx ↦ hβ (A x) ⟨x, hx, rfl⟩, ?_⟩
    ext v
    change β (A (A.symm v)) = β v
    rw [A.apply_symm_apply]

section DualMaslov

variable [FiniteDimensional ℂ E]

/-- Passing to dual maximal totally real subspaces in `Module.Dual ℂ E` inverts the Maslov phase:
`ρ_{E^*_ℂ}(L₀^{∨_ℝ}, L₁^{∨_ℝ}) = ρ_E(L₀, L₁)⁻¹`. -/
theorem maslovPhase_dualRealSubspace {L₀ L₁ : _root_.Submodule ℝ E}
    (hL₀ : TauCeti.IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      L₀)
    (hL₁ : TauCeti.IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      L₁) :
    (isMaximalTotallyReal_dualRealSubspace hL₀).maslovPhase
      (isMaximalTotallyReal_dualRealSubspace hL₁) = (hL₀.maslovPhase hL₁)⁻¹ := by
  obtain ⟨A, rfl⟩ := hL₀.exists_linearEquiv_map_eq hL₁
  have hmap := map_dualRealSubspace_symm_dualMap (L := L₀) A
  have hdet_dual : _root_.LinearMap.det
      (A.symm.dualMap : _root_.Module.Dual ℂ E →ₗ[ℂ] _root_.Module.Dual ℂ E) =
      (_root_.LinearMap.det (A : E →ₗ[ℂ] E))⁻¹ := by
    change _root_.LinearMap.det (A.symm : E →ₗ[ℂ] E).dualMap = _
    rw [_root_.LinearMap.det_dualMap, A.det_coe_symm]
  rw [(isMaximalTotallyReal_dualRealSubspace hL₀).maslovPhase_congr
      (isMaximalTotallyReal_dualRealSubspace hL₁)
      ((isMaximalTotallyReal_dualRealSubspace hL₀).map_linearEquiv A.symm.dualMap) hmap.symm,
    (isMaximalTotallyReal_dualRealSubspace hL₀).maslovPhase_map,
    hdet_dual, hL₀.maslovPhase_map, map_inv₀, inv_div_inv, inv_div]

/-- Because `maslovPhase` has unit modulus, the dual Maslov phase also equals the complex conjugate
`conj (hL₀.maslovPhase hL₁)`. -/
theorem maslovPhase_dualRealSubspace_eq_conj {L₀ L₁ : _root_.Submodule ℝ E}
    (hL₀ : TauCeti.IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      L₀)
    (hL₁ : TauCeti.IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      L₁) :
    (isMaximalTotallyReal_dualRealSubspace hL₀).maslovPhase
      (isMaximalTotallyReal_dualRealSubspace hL₁) = conj (hL₀.maslovPhase hL₁) := by
  rw [maslovPhase_dualRealSubspace hL₀ hL₁]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Complex.mul_conj', hL₀.norm_maslovPhase hL₁, Complex.ofReal_one, one_pow]

end DualMaslov

end DualRealSubspace

end IsMaximalTotallyReal

/-! ### 4. Integral Half-Rank Separation Witness on `ℤ × ℤ` -/

namespace Submodule

section IntegralDiagonalWitness

/-- The full module `ℤ × ℤ` is not totally real for the skew-swap endomorphism. -/
theorem not_isTotallyReal_top_skewSwap_int :
    ¬ TauCeti.IsTotallyReal (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap
      (⊤ : _root_.Submodule ℤ (ℤ × ℤ)) := by
  rw [TauCeti.isTotallyReal_iff, _root_.Submodule.disjoint_def]
  push Not
  exact ⟨(1, 0), trivial, ⟨(0, -1), trivial, by simp⟩, by simp⟩

/-- The diagonal submodule `{(x, x) | x ∈ ℤ}` of `ℤ × ℤ` is a free `ℤ`-module. -/
theorem free_range_diag_int :
    _root_.Module.Free ℤ
      (_root_.LinearMap.range (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)) :=
  _root_.Module.Free.of_equiv
    (_root_.LinearEquiv.ofInjective
      (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)
      (fun _ _ h ↦ congrArg Prod.fst h))

/-- The diagonal submodule `{(x, x) | x ∈ ℤ}` of `ℤ × ℤ` has `ℤ`-finrank `1`. -/
theorem finrank_range_diag_int :
    _root_.Module.finrank ℤ
      (_root_.LinearMap.range (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)) =
      1 := by
  have hinj : Function.Injective
      (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ) :=
    fun _ _ h ↦ congrArg Prod.fst h
  rw [_root_.LinearMap.finrank_range_of_inj hinj, _root_.Module.finrank_self]

/-- The diagonal submodule `{(x, x) | x ∈ ℤ}` of `ℤ × ℤ` has half the ambient `ℤ`-finrank:
`2 * finrank ℤ Δ = finrank ℤ (ℤ × ℤ)`. -/
theorem two_mul_finrank_range_diag_int_eq :
    2 * _root_.Module.finrank ℤ
        (_root_.LinearMap.range (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)) =
      _root_.Module.finrank ℤ (ℤ × ℤ) := by
  rw [finrank_range_diag_int, _root_.Module.finrank_prod, _root_.Module.finrank_self]

/-- The diagonal submodule `{(x, x) | x ∈ ℤ}` of `ℤ × ℤ` is totally real for the skew-swap
endomorphism. -/
theorem isTotallyReal_range_diag_skewSwap_int :
    TauCeti.IsTotallyReal (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap
      (_root_.LinearMap.range (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)) := by
  rw [TauCeti.isTotallyReal_iff, _root_.Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ ⟨_, ⟨y, rfl⟩, hxy⟩
  have h1 : -y = x := congrArg Prod.fst hxy
  have h2 : y = x := congrArg Prod.snd hxy
  have hx0 : x = 0 := by omega
  subst hx0
  rfl

/-- Exact parity characterization of the skew-swap complex hull of the diagonal submodule
`Δ = {(x, x) | x ∈ ℤ}`: a pair `p ∈ ℤ × ℤ` belongs to `Δ ⊔ J(Δ)` if and only if `p.1 + p.2` is
even. -/
theorem mem_complexHull_range_diag_skewSwap_int_iff (p : ℤ × ℤ) :
    p ∈ complexHull (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap
        (_root_.LinearMap.range (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)) ↔
      Even (p.1 + p.2) := by
  rw [complexHull_def, _root_.Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    change (x + -y) + (x + y) = x + x
    ring
  · rintro ⟨k, hk⟩
    refine ⟨(k, k), ⟨k, rfl⟩, (p.1 - k, k - p.1), ⟨(k - p.1, k - p.1), ⟨k - p.1, rfl⟩, ?_⟩, ?_⟩
    · ext <;> simp
    · ext <;> dsimp <;> omega

/-- The point `(1, 0)` is omitted from the skew-swap complex hull of the diagonal submodule
`{(x, x) | x ∈ ℤ}` in `ℤ × ℤ`. -/
theorem one_zero_notMem_complexHull_range_diag_skewSwap_int :
    ((1 : ℤ), (0 : ℤ)) ∉
      complexHull (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap
        (_root_.LinearMap.range
          (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)) := by
  rw [mem_complexHull_range_diag_skewSwap_int_iff]
  rintro ⟨k, hk⟩
  omega

/-- Although free of half the ambient rank and totally real, the diagonal submodule
`{(x, x) | x ∈ ℤ}` in `ℤ × ℤ` is not maximal totally real for the skew-swap endomorphism. -/
theorem not_isMaximalTotallyReal_range_diag_skewSwap_int :
    ¬ TauCeti.IsMaximalTotallyReal (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap
      (_root_.LinearMap.range (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)) := by
  intro hmax
  have htop : complexHull (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap
      (_root_.LinearMap.range (_root_.LinearMap.id.prod _root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ)) =
      ⊤ :=
    (IsMaximalTotallyReal.isGenericSubspace hmax).complexHull_eq_top
  exact one_zero_notMem_complexHull_range_diag_skewSwap_int (htop.symm ▸ _root_.Submodule.mem_top)

end IntegralDiagonalWitness

end Submodule

end PaperLib
