/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import PaperLib.LinearAlgebra.Submodule.Relation
public import TauCeti.LinearAlgebra.BilinearForm.Prod

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import PaperLib.LinearAlgebra.BilinearForm.SymplecticSplitting
import TauCeti.LinearAlgebra.BilinearForm.LagrangianBasis
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Product Symplectic Bilinear Forms, Tower Dimensions, and Goursat Duality

This module develops product symplectic bilinear forms `prodSymplectic`, the symplectic coordinate
swap `symplecticSwap`, the characteristic-free alternating four-layer tower dimension formulas,
and the Goursat subquotient duality of orthogonal complements under `prodSymplectic`. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.BilinForm.prodSymplectic`: product symplectic bilinear form on `M × M`
  sending `((a, b), (c, d))` to `B b c - B a d`.
* `PaperLib.LinearMap.BilinForm.symplecticSwap`: linear automorphism `(M × M) ≃ₗ[R] (M × M)`
  sending `(a, b)` to `(b, -a)`.
* `PaperLib.LinearMap.BilinForm.orthogonalQuotEquiv`: canonical identification of
  `B.orthogonal N ⧸ (B.orthogonal E).submoduleOf (B.orthogonal N)` with
  `Module.Dual K (E ⧸ N.submoduleOf E)` for `N ≤ E` when `B` is symmetric and nondegenerate.
* `PaperLib.LinearMap.BilinForm.orthogonalQuotBasisEquiv`: basis-induced identification of
  `B.orthogonal N ⧸ (B.orthogonal E).submoduleOf (B.orthogonal N)` with `E ⧸ N.submoduleOf E`.

## Main results

* `PaperLib.LinearMap.BilinForm.orthogonal_prod_bilin`: componentwise orthogonal complement
  `(B₁.prod B₂).orthogonal (W₁.prod W₂) = (B₁.orthogonal W₁).prod (B₂.orthogonal W₂)` for the
  orthogonal direct sum `B₁.prod B₂` from `TauCeti`.
* `PaperLib.LinearMap.BilinForm.isAlt_prodSymplectic_iff`,
  `PaperLib.LinearMap.BilinForm.nondegenerate_prodSymplectic`,
  `PaperLib.LinearMap.BilinForm.orthogonal_prod_prodSymplectic`: alternating criterion,
  nondegeneracy from nondegeneracy of `B`, and swapped orthogonal complements.
* `PaperLib.LinearMap.BilinForm.prod_symplecticSwap_symplecticSwap`,
  `PaperLib.LinearMap.BilinForm.prod_symplecticSwap_left`,
  `PaperLib.LinearMap.BilinForm.prodSymplectic_symplecticSwap_right`,
  `PaperLib.LinearMap.BilinForm.prodSymplectic_symplecticSwap_symplecticSwap`,
  `PaperLib.LinearMap.BilinForm.orthogonal_map_symplecticSwap_prod`,
  `PaperLib.LinearMap.BilinForm.orthogonal_map_symplecticSwap_prodSymplectic`,
  `PaperLib.LinearMap.BilinForm.orthogonal_prodSymplectic_eq_orthogonal_map_symplecticSwap`,
  `PaperLib.LinearMap.BilinForm.orthogonal_prod_eq_orthogonal_map_symplecticSwap`: isometry and
  orthogonal-complement intertwining identities connecting `B.prod B` and `prodSymplectic B`.
* `PaperLib.LinearMap.BilinForm.IsAlt.even_finrank_quot_inf_orthogonal`,
  `PaperLib.LinearMap.BilinForm.IsAlt.even_finrank_sup_orthogonal_quot`,
  `PaperLib.LinearMap.BilinForm.IsAlt.tower_finrank_formulas`: characteristic-free even-dimension
  and four-layer tower dimension formulas relative to an arbitrary subspace `H ≤ V`.
* `PaperLib.LinearMap.BilinForm.orthogonal_prodSymplectic_relKer`,
  `PaperLib.LinearMap.BilinForm.orthogonal_prodSymplectic_relIndet`,
  `PaperLib.LinearMap.BilinForm.orthogonal_prodSymplectic_relDom`,
  `PaperLib.LinearMap.BilinForm.orthogonal_prodSymplectic_relRange`,
  `PaperLib.LinearMap.BilinForm.orthogonal_prodSymplectic_goursat_spec`: kernel, indeterminacy,
  domain, range, and Goursat duality specification for `(prodSymplectic B).orthogonal H`.
* `PaperLib.LinearMap.BilinForm.exists_isAlt_nondegenerate_even_finrank_zmod_two`,
  `PaperLib.LinearMap.BilinForm.exists_isSymm_not_isAlt_nondegenerate_odd_finrank_zmod_two`:
  characteristic-`2` witnesses for nondegenerate alternating `prodSymplectic` spaces versus
  non-alternating odd-dimensional symmetric spaces.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, doi:10.1093/oso/9780198794899.001.0001.
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer, Berlin, 2007, ISBN 978-3-540-35338-6.
* L. C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics **39**,
  American Mathematical Society, 2002, doi:10.1090/gsm/039.

## Tags

bilinear form, product symplectic form, symplectic swap, alternating space, characteristic 2,
Goursat duality
-/

public section

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.Module _root_.Submodule

/-! ### Part 1: Product Orthogonal Direct-Sum Orthogonal Complements -/

section ProdOrthSum

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The orthogonal complement of a product submodule `W₁.prod W₂` under the orthogonal direct sum
`B₁.prod B₂` is `(B₁.orthogonal W₁).prod (B₂.orthogonal W₂)`. -/
theorem orthogonal_prod_bilin (B₁ : BilinForm R M) (B₂ : BilinForm R N)
    (W₁ : Submodule R M) (W₂ : Submodule R N) :
    (B₁.prod B₂).orthogonal (W₁.prod W₂) =
      (B₁.orthogonal W₁).prod (B₂.orthogonal W₂) := by
  ext x
  simp only [_root_.LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_prod,
    _root_.LinearMap.BilinForm.prod_apply]
  refine ⟨fun h ↦ ⟨fun y₁ hy₁ ↦ ?_, fun y₂ hy₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  · simpa using h (y₁, 0) ⟨hy₁, W₂.zero_mem⟩
  · simpa using h (0, y₂) ⟨W₁.zero_mem, hy₂⟩
  · rw [h₁ y.1 hy₁, h₂ y.2 hy₂, add_zero]

end ProdOrthSum

/-! ### Part 2: Product Symplectic Bilinear Form -/

section ProdSymplectic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The product symplectic bilinear form on `M × M` induced by `B : BilinForm R M`, sending
`((a, b), (c, d))` to `B b c - B a d`. -/
@[expose]
def prodSymplectic (B : BilinForm R M) : BilinForm R (M × M) :=
  B.comp (_root_.LinearMap.snd R M M) (_root_.LinearMap.fst R M M) -
    B.comp (_root_.LinearMap.fst R M M) (_root_.LinearMap.snd R M M)

/-- Explicit definition of `PaperLib.LinearMap.BilinForm.prodSymplectic`. -/
lemma prodSymplectic_def (B : BilinForm R M) :
    prodSymplectic B =
      B.comp (_root_.LinearMap.snd R M M) (_root_.LinearMap.fst R M M) -
        B.comp (_root_.LinearMap.fst R M M) (_root_.LinearMap.snd R M M) := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.BilinForm.prodSymplectic`. -/
@[simp, grind =]
lemma prodSymplectic_apply (B : BilinForm R M) (x y : M × M) :
    prodSymplectic B x y = B x.2 y.1 - B x.1 y.2 := rfl

/-- For any symmetric bilinear form `B` over a commutative ring (including characteristic `2`),
`prodSymplectic B` is alternating. -/
theorem isAlt_prodSymplectic {B : BilinForm R M} (hB : B.IsSymm) :
    (prodSymplectic B).IsAlt := fun x ↦ by
  simp [hB.eq x.2 x.1]

/-- `prodSymplectic B` is alternating if and only if `B` is symmetric. -/
theorem isAlt_prodSymplectic_iff {B : BilinForm R M} :
    (prodSymplectic B).IsAlt ↔ B.IsSymm := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, isAlt_prodSymplectic⟩
  have hab := h (a, b)
  simp only [prodSymplectic_apply, sub_eq_zero] at hab
  exact hab.symm

/-- If `B` is nondegenerate, then `prodSymplectic B` is nondegenerate. -/
theorem nondegenerate_prodSymplectic {B : BilinForm R M}
    (hnd : B.Nondegenerate) : (prodSymplectic B).Nondegenerate := by
  refine ⟨fun x hx ↦ Prod.ext (hnd.1 x.1 fun y₁ ↦ ?_) (hnd.1 x.2 fun y₂ ↦ ?_),
    fun y hy ↦ Prod.ext (hnd.2 y.1 fun x₂ ↦ ?_) (hnd.2 y.2 fun x₁ ↦ ?_)⟩
  · have h0 := hx (0, y₁)
    simpa using h0
  · have h0 := hx (y₂, 0)
    simpa using h0
  · have h0 := hy (0, x₂)
    simpa using h0
  · have h0 := hy (x₁, 0)
    simpa using h0

/-- The orthogonal complement of a product submodule `W₁.prod W₂` under `prodSymplectic B` is
`(B.orthogonal W₂).prod (B.orthogonal W₁)`. -/
theorem orthogonal_prod_prodSymplectic (B : BilinForm R M)
    (W₁ W₂ : Submodule R M) :
    (prodSymplectic B).orthogonal (W₁.prod W₂) =
      (B.orthogonal W₂).prod (B.orthogonal W₁) := by
  ext x
  simp only [_root_.LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_prod,
    prodSymplectic_apply]
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩, fun ⟨hx, hy⟩ y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  · simpa using h (0, v) ⟨W₁.zero_mem, hv⟩
  · simpa using h (u, 0) ⟨hu, W₂.zero_mem⟩
  · rw [hx y.2 hy₂, hy y.1 hy₁, sub_zero]

end ProdSymplectic

/-! ### Part 3: Symplectic Coordinate Swap -/

section SymplecticSwap

/-- The symplectic coordinate swap `(M × M) ≃ₗ[R] (M × M)` sending `(a, b)` to `(b, -a)`,
with inverse `(c, d) ↦ (-d, c)`. -/
@[expose]
def symplecticSwap (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    (M × M) ≃ₗ[R] (M × M) where
  toFun p := (p.2, -p.1)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' r p := by ext <;> simp
  invFun q := (-q.2, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Pointwise evaluation formula for `PaperLib.LinearMap.BilinForm.symplecticSwap`. -/
@[simp, grind =]
lemma symplecticSwap_apply (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (p : M × M) :
    symplecticSwap R M p = (p.2, -p.1) := rfl

/-- Pointwise evaluation formula for `(PaperLib.LinearMap.BilinForm.symplecticSwap R M).symm`. -/
@[simp, grind =]
lemma symplecticSwap_symm_apply (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (q : M × M) :
    (symplecticSwap R M).symm q = (-q.2, q.1) := rfl

section SymplecticSwapIdentities

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `symplecticSwap R M` preserves `B.prod B` for any bilinear form `B`. -/
theorem prod_symplecticSwap_symplecticSwap (B : BilinForm R M) (u v : M × M) :
    (B.prod B) (symplecticSwap R M u) (symplecticSwap R M v) = (B.prod B) u v := by
  simp only [_root_.LinearMap.BilinForm.prod_apply, symplecticSwap_apply, map_neg,
    _root_.LinearMap.neg_apply, neg_neg]
  rw [add_comm]

/-- Left composition with `symplecticSwap R M` turns `B.prod B` into `prodSymplectic B`. -/
theorem prod_symplecticSwap_left (B : BilinForm R M) (u v : M × M) :
    (B.prod B) (symplecticSwap R M u) v = prodSymplectic B u v := by
  simp [_root_.LinearMap.BilinForm.prod_apply, sub_eq_add_neg]

/-- Right composition with `symplecticSwap R M` turns `prodSymplectic B` into `B.prod B`. -/
theorem prodSymplectic_symplecticSwap_right (B : BilinForm R M) (u v : M × M) :
    prodSymplectic B u (symplecticSwap R M v) = (B.prod B) u v := by
  simp only [prodSymplectic_apply, symplecticSwap_apply, map_neg, sub_neg_eq_add,
    _root_.LinearMap.BilinForm.prod_apply]
  rw [add_comm]

/-- `symplecticSwap R M` preserves `prodSymplectic B` for any bilinear form `B`. -/
theorem prodSymplectic_symplecticSwap_symplecticSwap (B : BilinForm R M) (u v : M × M) :
    prodSymplectic B (symplecticSwap R M u) (symplecticSwap R M v) = prodSymplectic B u v := by
  calc
    prodSymplectic B (symplecticSwap R M u) (symplecticSwap R M v)
        = (B.prod B) (symplecticSwap R M u) v :=
          prodSymplectic_symplecticSwap_right B (symplecticSwap R M u) v
    _ = prodSymplectic B u v := prod_symplecticSwap_left B u v

/-- Taking the `B.prod B`-orthogonal complement commutes with mapping a submodule along
`symplecticSwap R M`. -/
theorem orthogonal_map_symplecticSwap_prod (B : BilinForm R M)
    (H : Submodule R (M × M)) :
    (B.prod B).orthogonal (H.map (symplecticSwap R M).toLinearMap) =
      ((B.prod B).orthogonal H).map (symplecticSwap R M).toLinearMap := by
  let iso : (B.prod B).IsometryEquiv (B.prod B) :=
    ⟨symplecticSwap R M, fun x y ↦ prod_symplecticSwap_symplecticSwap B x y⟩
  exact PaperLib.LinearMap.BilinForm.IsometryEquiv.orthogonal_map iso H

/-- Taking the `prodSymplectic B`-orthogonal complement commutes with mapping a submodule along
`symplecticSwap R M`. -/
theorem orthogonal_map_symplecticSwap_prodSymplectic (B : BilinForm R M)
    (H : Submodule R (M × M)) :
    (prodSymplectic B).orthogonal (H.map (symplecticSwap R M).toLinearMap) =
      ((prodSymplectic B).orthogonal H).map (symplecticSwap R M).toLinearMap := by
  let iso : (prodSymplectic B).IsometryEquiv (prodSymplectic B) :=
    ⟨symplecticSwap R M, fun x y ↦ prodSymplectic_symplecticSwap_symplecticSwap B x y⟩
  exact PaperLib.LinearMap.BilinForm.IsometryEquiv.orthogonal_map iso H

/-- The `prodSymplectic B`-orthogonal complement of `H` equals the `B.prod B`-orthogonal
complement of `H.map (symplecticSwap R M).toLinearMap`. -/
theorem orthogonal_prodSymplectic_eq_orthogonal_map_symplecticSwap (B : BilinForm R M)
    (H : Submodule R (M × M)) :
    (prodSymplectic B).orthogonal H =
      (B.prod B).orthogonal (H.map (symplecticSwap R M).toLinearMap) := by
  ext y
  simp only [_root_.LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map,
    LinearEquiv.coe_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    prod_symplecticSwap_left]

/-- The `B.prod B`-orthogonal complement of `H` equals the `prodSymplectic B`-orthogonal
complement of `H.map (symplecticSwap R M).toLinearMap`. -/
theorem orthogonal_prod_eq_orthogonal_map_symplecticSwap (B : BilinForm R M)
    (H : Submodule R (M × M)) :
    (B.prod B).orthogonal H =
      (prodSymplectic B).orthogonal (H.map (symplecticSwap R M).toLinearMap) := by
  ext y
  simp only [_root_.LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map,
    LinearEquiv.coe_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun u _ ↦ ?_
  simp only [symplecticSwap_apply, prodSymplectic_apply, _root_.LinearMap.BilinForm.prod_apply,
    map_neg, _root_.LinearMap.neg_apply]
  constructor <;> intro h
  · linear_combination -h
  · linear_combination -h

end SymplecticSwapIdentities

end SymplecticSwap

/-! ### Part 4: Characteristic-Free Alternating Even-Dimension and Tower Theorem -/

section AlternatingTower

private lemma quotient_submoduleOf_finrank_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A C W : Submodule K V}
    (hCW : C ≤ W) (hW : W = A ⊔ C) (hAC : Disjoint A C) :
    Module.finrank K (W ⧸ A.submoduleOf W) = Module.finrank K C := by
  let f : C →ₗ[K] W ⧸ A.submoduleOf W :=
    (A.submoduleOf W).mkQ ∘ₗ Submodule.inclusion hCW
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [← _root_.LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨c, hc⟩ hker
      rw [_root_.LinearMap.mem_ker, _root_.LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hker
      change c ∈ A at hker
      exact Subtype.ext (Submodule.disjoint_def.mp hAC c hker hc)
    · intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp (hW ▸ hx)
      refine ⟨⟨c, hc⟩, ?_⟩
      change (Submodule.Quotient.mk ⟨c, hCW hc⟩ : W ⧸ A.submoduleOf W) =
        Submodule.Quotient.mk ⟨a + c, hx⟩
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      change c - (a + c) ∈ A
      simpa using A.neg_mem ha
  exact (LinearEquiv.ofBijective f hbij).symm.finrank_eq

private lemma sup_orthogonal_eq_and_disjoint_of_four_decomp {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {B : BilinForm K V}
    {H S R' T : Submodule K V}
    (hH : H = S ⊔ (H ⊓ B.orthogonal H))
    (hHo : B.orthogonal H = (H ⊓ B.orthogonal H) ⊔ T)
    (hInt4 : DirectSum.IsInternal ![S, H ⊓ B.orthogonal H, R', T]) :
    H ⊔ B.orthogonal H = H ⊔ T ∧ Disjoint H T := by
  have hsup_eq : H ⊔ B.orthogonal H = H ⊔ T := by
    calc
      H ⊔ B.orthogonal H = (S ⊔ (H ⊓ B.orthogonal H)) ⊔ ((H ⊓ B.orthogonal H) ⊔ T) := by
        rw [← hH, ← hHo]
      _ = (S ⊔ (H ⊓ B.orthogonal H)) ⊔ T := by
        rw [← sup_assoc, sup_assoc S (H ⊓ B.orthogonal H) (H ⊓ B.orthogonal H), sup_idem]
      _ = H ⊔ T := by rw [← hH]
  have hind : iSupIndep ![S, H ⊓ B.orthogonal H, R', T] :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hInt4 |>.1
  have hHT_disj : Disjoint H T := by
    have hT3 : Disjoint T (⨆ j ≠ (3 : Fin 4), ![S, H ⊓ B.orthogonal H, R', T] j) := hind 3
    have hle : H ≤ ⨆ j ≠ (3 : Fin 4), ![S, H ⊓ B.orthogonal H, R', T] j := by
      conv_lhs => rw [hH]
      exact sup_le
        (le_iSup_of_le (0 : Fin 4) (le_iSup (fun _ : (0 : Fin 4) ≠ 3 ↦ S) (by decide)))
        (le_iSup_of_le (1 : Fin 4)
          (le_iSup (fun _ : (1 : Fin 4) ≠ 3 ↦ H ⊓ B.orthogonal H) (by decide)))
    exact (hT3.mono_right hle).symm
  exact ⟨hsup_eq, hHT_disj⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For any subspace `H` of a finite-dimensional alternating space `(V, B)` in arbitrary
characteristic (without assuming `B` is nondegenerate), the quotient `H ⧸ (H ⊓ B.orthogonal H)`
has even dimension. -/
theorem IsAlt.even_finrank_quot_inf_orthogonal {B : BilinForm K V} (hB : B.IsAlt)
    (H : Submodule K V) :
    Even (Module.finrank K (H ⧸ (H ⊓ B.orthogonal H).submoduleOf H)) := by
  obtain ⟨S, hSH, hSR_disj, hsup⟩ := _root_.LinearMap.BilinForm.exists_compl_inf_orthogonal B H
  have hS_nd : (B.restrict S).Nondegenerate :=
    hB.isRefl.nondegenerate_restrict_compl_of_inf_orthogonal hSH hSR_disj hsup
  have hS_alt : (B.restrict S).IsAlt := fun x ↦ hB x.1
  have hS_even : Even (Module.finrank K S) := hS_alt.even_finrank hS_nd
  have hfin_eq : Module.finrank K (H ⧸ (H ⊓ B.orthogonal H).submoduleOf H) =
      Module.finrank K S :=
    quotient_submoduleOf_finrank_eq hSH (hsup.symm.trans (sup_comm S _)) hSR_disj.symm
  rwa [hfin_eq]

/-- For any subspace `H` of a finite-dimensional nondegenerate alternating space `(V, B)` in
arbitrary characteristic, the quotient `(H ⊔ B.orthogonal H) ⧸ H` has even dimension. -/
theorem IsAlt.even_finrank_sup_orthogonal_quot {B : BilinForm K V} (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (H : Submodule K V) :
    Even (Module.finrank K (↥(H ⊔ B.orthogonal H) ⧸ H.submoduleOf (H ⊔ B.orthogonal H))) := by
  obtain ⟨S, R', T, hH, _, hHo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT_nd, hT_alt, _,
    hInt4⟩ := hB.exists_symplectic_isotropic_decomp hnd H
  have hT_even : Even (Module.finrank K T) := hT_alt.even_finrank hT_nd
  obtain ⟨hsup_eq, hHT_disj⟩ := sup_orthogonal_eq_and_disjoint_of_four_decomp hH hHo hInt4
  have hT_le : T ≤ H ⊔ B.orthogonal H := hsup_eq ▸ le_sup_right
  have hfin_eq : Module.finrank K (↥(H ⊔ B.orthogonal H) ⧸ H.submoduleOf (H ⊔ B.orthogonal H)) =
      Module.finrank K T :=
    quotient_submoduleOf_finrank_eq hT_le hsup_eq hHT_disj
  rwa [hfin_eq]

/-- **Characteristic-free four-layer tower dimension formulas**: for any subspace `H` of a
`2n`-dimensional nondegenerate alternating space `(V, B)` over an arbitrary field `K`, letting
`2r = dim (H ⧸ (H ⊓ B.orthogonal H))` and `2k = dim ((H ⊔ B.orthogonal H) ⧸ H)`, we have
`dim (H ⊓ B.orthogonal H) = dim (V ⧸ (H ⊔ B.orthogonal H)) = n - k - r` and `k + r ≤ n`. -/
theorem IsAlt.tower_finrank_formulas {B : BilinForm K V} (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (H : Submodule K V) {n : ℕ}
    (hdim : Module.finrank K V = 2 * n) :
    let r := Module.finrank K (H ⧸ (H ⊓ B.orthogonal H).submoduleOf H) / 2
    let k := Module.finrank K (↥(H ⊔ B.orthogonal H) ⧸ H.submoduleOf (H ⊔ B.orthogonal H)) / 2
    Module.finrank K (H ⧸ (H ⊓ B.orthogonal H).submoduleOf H) = 2 * r ∧
      Module.finrank K (↥(H ⊔ B.orthogonal H) ⧸ H.submoduleOf (H ⊔ B.orthogonal H)) = 2 * k ∧
      Module.finrank K (↥(H ⊓ B.orthogonal H)) = n - k - r ∧
      Module.finrank K (V ⧸ (H ⊔ B.orthogonal H)) = n - k - r ∧
      k + r ≤ n := by
  intro r k
  obtain ⟨S, R', T, hH, hSR_disj, hHo, _, _, _, hRR'_fin, _, _, _, _, hS_nd, hS_alt, _, _, _, _,
    hT_nd, hT_alt, _, hInt4⟩ := hB.exists_symplectic_isotropic_decomp hnd H
  let R := H ⊓ B.orthogonal H
  obtain ⟨hsup_eq, hHT_disj⟩ := sup_orthogonal_eq_and_disjoint_of_four_decomp hH hHo hInt4
  have hd_quot_inf : Module.finrank K (H ⧸ R.submoduleOf H) = Module.finrank K S :=
    quotient_submoduleOf_finrank_eq (hH ▸ le_sup_left) (hH.trans (sup_comm S _)) hSR_disj.symm
  have hd_sup_quot : Module.finrank K (↥(H ⊔ B.orthogonal H) ⧸ H.submoduleOf (H ⊔ B.orthogonal H)) =
      Module.finrank K T :=
    quotient_submoduleOf_finrank_eq (hsup_eq ▸ le_sup_right) hsup_eq hHT_disj
  obtain ⟨r', hr'⟩ := hS_alt.even_finrank hS_nd
  obtain ⟨k', hk'⟩ := hT_alt.even_finrank hT_nd
  have hr_eq : r = r' := by
    change Module.finrank K (H ⧸ R.submoduleOf H) / 2 = r'
    rw [hd_quot_inf, hr', ← two_mul]
    exact Nat.mul_div_right r' (by decide)
  have hk_eq : k = k' := by
    change Module.finrank K (↥(H ⊔ B.orthogonal H) ⧸ H.submoduleOf (H ⊔ B.orthogonal H)) / 2 = k'
    rw [hd_sup_quot, hk', ← two_mul]
    exact Nat.mul_div_right k' (by decide)
  have h2r : Module.finrank K (H ⧸ R.submoduleOf H) = 2 * r := by
    rw [hd_quot_inf, hr', hr_eq, two_mul]
  have h2k : Module.finrank K (↥(H ⊔ B.orthogonal H) ⧸ H.submoduleOf (H ⊔ B.orthogonal H)) =
      2 * k := by
    rw [hd_sup_quot, hk', hk_eq, two_mul]
  have hV_sum : Module.finrank K S + Module.finrank K R + Module.finrank K R' +
      Module.finrank K T = Module.finrank K V := by
    have heq := (LinearEquiv.ofBijective (DirectSum.coeLinearMap ![S, R, R', T]) hInt4).finrank_eq
    rw [Module.finrank_directSum, Fin.sum_univ_four] at heq
    exact heq
  have hS2 : Module.finrank K S = 2 * r := hd_quot_inf.symm.trans h2r
  have hT2 : Module.finrank K T = 2 * k := hd_sup_quot.symm.trans h2k
  clear_value r k
  change Module.finrank K R' = Module.finrank K R at hRR'_fin
  have hH_sum : Module.finrank K H = 2 * r + Module.finrank K R := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S R
    rw [← hH, hSR_disj.eq_bot, finrank_bot, add_zero] at hsup
    omega
  have hsup_sum : Module.finrank K (↥(H ⊔ B.orthogonal H)) =
      2 * k + 2 * r + Module.finrank K R := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq H T
    rw [← hsup_eq, hHT_disj.eq_bot, finrank_bot, add_zero] at hsup
    omega
  have hquot_sup : Module.finrank K (V ⧸ (H ⊔ B.orthogonal H)) = n - k - r := by
    have hq := Submodule.finrank_quotient_add_finrank (H ⊔ B.orthogonal H)
    omega
  have hR_eq : Module.finrank K ↥R = n - k - r := by omega
  exact ⟨h2r, h2k, hR_eq, hquot_sup, by omega⟩

end AlternatingTower

/-! ### Part 5: Orthogonal Complement Goursat Duality for `prodSymplectic B` -/

section OrthogonalGoursat

variable {K G : Type*} [Field K] [AddCommGroup G] [Module K G] [FiniteDimensional K G]

/-- Canonical linear equivalence identifying
`B.orthogonal N ⧸ (B.orthogonal E).submoduleOf (B.orthogonal N)` with
`Module.Dual K (E ⧸ N.submoduleOf E)` via the pairing `(x + E^⊥, y + N) ↦ B y x` and double-dual
evaluation `Module.evalEquiv`. -/
noncomputable def orthogonalQuotEquiv {B : BilinForm K G} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {N E : Submodule K G} (hNE : N ≤ E) :
    (B.orthogonal N ⧸ (B.orthogonal E).submoduleOf (B.orthogonal N)) ≃ₗ[K]
      Module.Dual K (E ⧸ N.submoduleOf E) := by
  let pairing : (B.orthogonal N ⧸ (B.orthogonal E).submoduleOf (B.orthogonal N)) →ₗ[K]
      Module.Dual K (E ⧸ N.submoduleOf E) :=
    Submodule.liftQ ((B.orthogonal E).submoduleOf (B.orthogonal N))
      (_root_.LinearMap.flip (Submodule.liftQ (N.submoduleOf E)
        (B.compl₁₂ E.subtype (B.orthogonal N).subtype)
        fun y hy ↦ _root_.LinearMap.ext fun x ↦
          _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp x.2 y.1 hy))
      fun x hx ↦ _root_.LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hx y.1 y.2
  have hpair_mk : ∀ {x : G} (hx : x ∈ B.orthogonal N) {y : G} (hy : y ∈ E),
      pairing (Submodule.Quotient.mk ⟨x, hx⟩) (Submodule.Quotient.mk ⟨y, hy⟩) = B y x :=
    fun {_} _ {_} _ ↦ rfl
  refine LinearEquiv.ofBijective pairing ⟨?_, ?_⟩
  · rw [← _root_.LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hker
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hxE : x ∈ B.orthogonal E :=
      _root_.LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ by
        have h0 := DFunLike.congr_fun hker (Submodule.Quotient.mk ⟨y, hy⟩)
        simpa [hpair_mk hx hy] using h0
    have hsub : (⟨x, hx⟩ : B.orthogonal N) =
        Submodule.inclusion (B.orthogonal_le hNE) ⟨x, hxE⟩ := rfl
    rw [Submodule.Quotient.mk_eq_zero, hsub]
    exact hxE
  · rw [← _root_.LinearMap.dualMap_injective_iff]
    have hinj : Function.Injective
        (pairing.dualMap ∘ₗ
          (Module.evalEquiv K (E ⧸ N.submoduleOf E)).toLinearMap) := by
      rw [← _root_.LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hker
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.Quotient.mk_eq_zero]
      change y ∈ N
      have hyNN : y ∈ B.orthogonal (B.orthogonal N) :=
        _root_.LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
          have h0 := DFunLike.congr_fun hker (Submodule.Quotient.mk ⟨x, hx⟩)
          change pairing (Submodule.Quotient.mk ⟨x, hx⟩) (Submodule.Quotient.mk ⟨y, hy⟩) = 0 at h0
          rw [hpair_mk hx hy] at h0
          exact hB.eq y x ▸ h0
      rwa [B.orthogonal_orthogonal hnd hB.isRefl N] at hyNN
    exact (Function.Injective.of_comp_iff' pairing.dualMap
      (Module.evalEquiv K (E ⧸ N.submoduleOf E)).bijective).mp hinj

/-- Evaluating `orthogonalQuotEquiv hB hnd hNE` on quotient representatives `x + E^⊥` and `y + N`
returns `B y x`. -/
@[simp, grind =]
theorem orthogonalQuotEquiv_apply_mk {B : BilinForm K G} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {N E : Submodule K G} (hNE : N ≤ E) {x : G} (hx : x ∈ B.orthogonal N)
    {y : G} (hy : y ∈ E) :
    orthogonalQuotEquiv hB hnd hNE (Submodule.Quotient.mk ⟨x, hx⟩)
      (Submodule.Quotient.mk ⟨y, hy⟩) = B y x := by rfl

/-- Basis expansion of `orthogonalQuotEquiv hB hnd hNE` relative to any basis `{e j + N}` of
`E ⧸ N.submoduleOf E`. -/
theorem orthogonalQuotEquiv_basis_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : BilinForm K G} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {N E : Submodule K G} (hNE : N ≤ E) (b : Basis ι K (E ⧸ N.submoduleOf E))
    (e : ι → G) (he : ∀ j, e j ∈ E)
    (hb : ∀ j, b j = Submodule.Quotient.mk ⟨e j, he j⟩)
    {x : G} (hx : x ∈ B.orthogonal N) :
    orthogonalQuotEquiv hB hnd hNE (Submodule.Quotient.mk ⟨x, hx⟩) =
      ∑ j, B (e j) x • b.dualBasis j := by
  apply b.ext
  intro i
  simp only [_root_.LinearMap.sum_apply, _root_.LinearMap.smul_apply, smul_eq_mul,
    b.dualBasis_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  simp [hb i, orthogonalQuotEquiv_apply_mk hB hnd hNE hx (he i)]

/-- Basis-induced linear equivalence
`(B.orthogonal N ⧸ (B.orthogonal E).submoduleOf (B.orthogonal N)) ≃ₗ[K] (E ⧸ N.submoduleOf E)`
associated with a basis `b` of `E ⧸ N.submoduleOf E`. -/
@[expose]
noncomputable def orthogonalQuotBasisEquiv {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : BilinForm K G} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {N E : Submodule K G} (hNE : N ≤ E) (b : Basis ι K (E ⧸ N.submoduleOf E)) :
    (B.orthogonal N ⧸ (B.orthogonal E).submoduleOf (B.orthogonal N)) ≃ₗ[K]
      (E ⧸ N.submoduleOf E) :=
  (orthogonalQuotEquiv hB hnd hNE).trans b.toDualEquiv.symm

/-- Explicit coordinate formula for `orthogonalQuotBasisEquiv` relative to `{e j + N}`:
`x + E^⊥ ↦ ∑ j, B (e j) x • (e j + N)`. -/
theorem orthogonalQuotBasisEquiv_apply_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : BilinForm K G} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {N E : Submodule K G} (hNE : N ≤ E) (b : Basis ι K (E ⧸ N.submoduleOf E))
    (e : ι → G) (he : ∀ j, e j ∈ E)
    (hb : ∀ j, b j = Submodule.Quotient.mk ⟨e j, he j⟩)
    {x : G} (hx : x ∈ B.orthogonal N) :
    orthogonalQuotBasisEquiv hB hnd hNE b (Submodule.Quotient.mk ⟨x, hx⟩) =
      ∑ j, B (e j) x • Submodule.Quotient.mk ⟨e j, he j⟩ := by
  rw [orthogonalQuotBasisEquiv, LinearEquiv.trans_apply,
    orthogonalQuotEquiv_basis_eq hB hnd hNE b e he hb hx, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← hb j]
  exact congr_arg (B (e j) x • ·) (b.toDualEquiv.symm_apply_apply (b j))

/-- The kernel slice of `(prodSymplectic B).orthogonal H` is `B.orthogonal H.relRange`. -/
theorem orthogonal_prodSymplectic_relKer {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : BilinForm R M) (H : Submodule R (M × M)) :
    ((prodSymplectic B).orthogonal H).relKer = B.orthogonal H.relRange := by
  ext x
  rw [Submodule.mem_relKer, _root_.LinearMap.BilinForm.mem_orthogonal_iff,
    _root_.LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨u, huv⟩ := Submodule.mem_relRange.mp hv
    simpa using h (u, v) huv
  · have hy2 : y.2 ∈ H.relRange := Submodule.mem_relRange.mpr ⟨y.1, hy⟩
    simp [h y.2 hy2]

/-- The indeterminacy slice of `(prodSymplectic B).orthogonal H` is `B.orthogonal H.relDom`. -/
theorem orthogonal_prodSymplectic_relIndet {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : BilinForm R M) (H : Submodule R (M × M)) :
    ((prodSymplectic B).orthogonal H).relIndet = B.orthogonal H.relDom := by
  ext z
  rw [Submodule.mem_relIndet, _root_.LinearMap.BilinForm.mem_orthogonal_iff,
    _root_.LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h u hu ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨v, huv⟩ := Submodule.mem_relDom.mp hu
    simpa using h (u, v) huv
  · have hy1 : y.1 ∈ H.relDom := Submodule.mem_relDom.mpr ⟨y.2, hy⟩
    simp [h y.1 hy1]

private lemma exists_dual_pair_of_relDom_orthogonal_relIndet {B : BilinForm K G}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (H : Submodule K (G × G))
    {x : G} (hx : x ∈ B.orthogonal H.relIndet) :
    ∃ z : G, ∀ u v : G, (u, v) ∈ H → B v x = B u z := by
  let ℓ : H.relDom →ₗ[K] K :=
    { toFun := fun u ↦ B (Submodule.mem_relDom.mp u.2).choose x
      map_add' := fun u₁ u₂ ↦ by
        have h1 : (u₁.1, (Submodule.mem_relDom.mp u₁.2).choose) ∈ H :=
          (Submodule.mem_relDom.mp u₁.2).choose_spec
        have h2 : (u₂.1, (Submodule.mem_relDom.mp u₂.2).choose) ∈ H :=
          (Submodule.mem_relDom.mp u₂.2).choose_spec
        have h12 : ((u₁ + u₂).1, (Submodule.mem_relDom.mp (u₁ + u₂).2).choose) ∈ H :=
          (Submodule.mem_relDom.mp (u₁ + u₂).2).choose_spec
        have hdiff : ((0 : G), (Submodule.mem_relDom.mp (u₁ + u₂).2).choose -
            ((Submodule.mem_relDom.mp u₁.2).choose +
              (Submodule.mem_relDom.mp u₂.2).choose)) ∈ H := by
          convert H.sub_mem h12 (H.add_mem h1 h2) using 1
          ext <;> simp
        have h0 : B ((Submodule.mem_relDom.mp (u₁ + u₂).2).choose -
            ((Submodule.mem_relDom.mp u₁.2).choose +
              (Submodule.mem_relDom.mp u₂.2).choose)) x = 0 :=
          _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hx _ (Submodule.mem_relIndet.mpr hdiff)
        simp only [map_sub, map_add, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply,
          sub_eq_zero] at h0
        exact h0
      map_smul' := fun c u ↦ by
        have h1 : (u.1, (Submodule.mem_relDom.mp u.2).choose) ∈ H :=
          (Submodule.mem_relDom.mp u.2).choose_spec
        have hc : ((c • u).1, (Submodule.mem_relDom.mp (c • u).2).choose) ∈ H :=
          (Submodule.mem_relDom.mp (c • u).2).choose_spec
        have hdiff : ((0 : G), (Submodule.mem_relDom.mp (c • u).2).choose -
            c • (Submodule.mem_relDom.mp u.2).choose) ∈ H := by
          convert H.sub_mem hc (H.smul_mem c h1) using 1
          ext <;> simp
        have h0 : B ((Submodule.mem_relDom.mp (c • u).2).choose -
            c • (Submodule.mem_relDom.mp u.2).choose) x = 0 :=
          _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hx _ (Submodule.mem_relIndet.mpr hdiff)
        simp only [map_sub, map_smul, _root_.LinearMap.sub_apply, _root_.LinearMap.smul_apply,
          sub_eq_zero] at h0
        exact h0 }
  obtain ⟨z, hz⟩ := (B.toDual hnd).surjective (Subspace.dualLift H.relDom ℓ)
  refine ⟨z, fun u v huv ↦ ?_⟩
  have hu : u ∈ H.relDom := Submodule.mem_relDom.mpr ⟨v, huv⟩
  have hdiff : ((0 : G), v - (Submodule.mem_relDom.mp hu).choose) ∈ H := by
    convert H.sub_mem huv (Submodule.mem_relDom.mp hu).choose_spec using 1
    ext <;> simp
  have hBv : B v x = B (Submodule.mem_relDom.mp hu).choose x := by
    have h0 : B (v - (Submodule.mem_relDom.mp hu).choose) x = 0 :=
      _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hx _ (Submodule.mem_relIndet.mpr hdiff)
    simp only [map_sub, _root_.LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  have hBz : B u z = B (Submodule.mem_relDom.mp hu).choose x := by
    have hzu : B z u = Subspace.dualLift H.relDom ℓ u := DFunLike.congr_fun hz u
    rw [Subspace.dualLift_of_mem hu] at hzu
    rw [hB.eq u z, hzu]
    rfl
  rw [hBv, hBz]

/-- The domain projection of `(prodSymplectic B).orthogonal H` is `B.orthogonal H.relIndet`. -/
theorem orthogonal_prodSymplectic_relDom {B : BilinForm K G} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (H : Submodule K (G × G)) :
    ((prodSymplectic B).orthogonal H).relDom = B.orthogonal H.relIndet := by
  ext x
  rw [Submodule.mem_relDom, _root_.LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨z, hz⟩ v hv
    rw [Submodule.mem_relIndet] at hv
    simpa using _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hz (0, v) hv
  · obtain ⟨z, hz⟩ := exists_dual_pair_of_relDom_orthogonal_relIndet hB hnd H hx
    exact ⟨z, _root_.LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ by
      rw [prodSymplectic_apply, hz y.1 y.2 hy, sub_self]⟩

/-- The range projection of `(prodSymplectic B).orthogonal H` is `B.orthogonal H.relKer`. -/
theorem orthogonal_prodSymplectic_relRange {B : BilinForm K G} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (H : Submodule K (G × G)) :
    ((prodSymplectic B).orthogonal H).relRange = B.orthogonal H.relKer := by
  ext z
  rw [Submodule.mem_relRange, _root_.LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, hx⟩ u hu
    rw [Submodule.mem_relKer] at hu
    simpa using _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hx (u, 0) hu
  · have hz' : z ∈ B.orthogonal H.relInv.relIndet := by
      rwa [Submodule.relIndet_relInv]
    obtain ⟨x, hx⟩ := exists_dual_pair_of_relDom_orthogonal_relIndet hB hnd H.relInv hz'
    exact ⟨x, _root_.LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ by
      rw [prodSymplectic_apply, hx y.2 y.1 (Submodule.mem_relInv.mpr hy), sub_self]⟩

/-- **Goursat duality specification for `(prodSymplectic B).orthogonal H`**: for any submodule
`H ≤ G × G`, setting `E_X = H.relDom`, `E_Z = H.relRange`, `N_X = H.relKer`, `N_Z = H.relIndet`,
and `φ = H.relSubquotientEquiv`, the orthogonal complement `(prodSymplectic B).orthogonal H` lies
between `(B.orthogonal E_Z).prod (B.orthogonal E_X)` and
`(B.orthogonal N_Z).prod (B.orthogonal N_X)`, and `(x, z) ∈ (prodSymplectic B).orthogonal H`
if and only if `x ∈ B.orthogonal N_Z`, `z ∈ B.orthogonal N_X`, and their quotient classes are
matched by the dual Goursat equivalence `φ_omega`. -/
theorem orthogonal_prodSymplectic_goursat_spec {B : BilinForm K G} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (H : Submodule K (G × G)) :
    let E_X := H.relDom
    let E_Z := H.relRange
    let N_X := H.relKer
    let N_Z := H.relIndet
    let φ := H.relSubquotientEquiv
    let φ_omega :=
      (orthogonalQuotEquiv hB hnd H.relIndet_le_relRange).trans
        (φ.dualMap.trans (orthogonalQuotEquiv hB hnd H.relKer_le_relDom).symm)
    (prodSymplectic B).orthogonal H ≤ (B.orthogonal N_Z).prod (B.orthogonal N_X) ∧
      (B.orthogonal E_Z).prod (B.orthogonal E_X) ≤ (prodSymplectic B).orthogonal H ∧
      ∀ (x z : G), (x, z) ∈ (prodSymplectic B).orthogonal H ↔
        ∃ (hx : x ∈ B.orthogonal N_Z) (hz : z ∈ B.orthogonal N_X),
          φ_omega (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨z, hz⟩ := by
  intro E_X E_Z N_X N_Z φ φ_omega
  have hle_prod : (prodSymplectic B).orthogonal H ≤ (B.orthogonal N_Z).prod (B.orthogonal N_X) := by
    rintro ⟨x, z⟩ hxz
    refine ⟨_root_.LinearMap.BilinForm.mem_orthogonal_iff.mpr fun v hv ↦ ?_,
      _root_.LinearMap.BilinForm.mem_orthogonal_iff.mpr fun u hu ↦ ?_⟩
    · rw [Submodule.mem_relIndet] at hv
      simpa using _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hxz (0, v) hv
    · rw [Submodule.mem_relKer] at hu
      simpa using _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hxz (u, 0) hu
  have hprod_le : (B.orthogonal E_Z).prod (B.orthogonal E_X) ≤ (prodSymplectic B).orthogonal H := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    rw [_root_.LinearMap.BilinForm.mem_orthogonal_iff]
    rintro ⟨u, v⟩ huv
    have hu : u ∈ E_X := Submodule.mem_relDom.mpr ⟨v, huv⟩
    have hv : v ∈ E_Z := Submodule.mem_relRange.mpr ⟨u, huv⟩
    rw [prodSymplectic_apply, _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hx v hv,
      _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hz u hu, sub_self]
  refine ⟨hle_prod, hprod_le, fun x z ↦ ?_⟩
  constructor
  · intro hxz
    obtain ⟨hx, hz⟩ := hle_prod hxz
    refine ⟨hx, hz, ?_⟩
    dsimp only [φ_omega]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
    refine _root_.LinearMap.ext fun q ↦ ?_
    obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v, huv⟩ := Submodule.mem_relDom.mp hu
    have hv : v ∈ E_Z := Submodule.mem_relRange.mpr ⟨u, huv⟩
    have hφ : φ (Submodule.Quotient.mk ⟨u, hu⟩) = Submodule.Quotient.mk ⟨v, hv⟩ :=
      Submodule.relSubquotientEquiv_mk_of_mem huv
    rw [LinearEquiv.dualMap_apply, hφ]
    change B v x = B u z
    have h0 := _root_.LinearMap.BilinForm.mem_orthogonal_iff.mp hxz (u, v) huv
    simpa [sub_eq_zero] using h0
  · rintro ⟨hx, hz, hφ_eq⟩
    rw [_root_.LinearMap.BilinForm.mem_orthogonal_iff]
    rintro ⟨u, v⟩ huv
    have hu : u ∈ E_X := Submodule.mem_relDom.mpr ⟨v, huv⟩
    have hv : v ∈ E_Z := Submodule.mem_relRange.mpr ⟨u, huv⟩
    have hφ : φ (Submodule.Quotient.mk ⟨u, hu⟩) = Submodule.Quotient.mk ⟨v, hv⟩ :=
      Submodule.relSubquotientEquiv_mk_of_mem huv
    dsimp only [φ_omega] at hφ_eq
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq] at hφ_eq
    have hev := DFunLike.congr_fun hφ_eq (Submodule.Quotient.mk ⟨u, hu⟩)
    rw [LinearEquiv.dualMap_apply, hφ] at hev
    change B v x = B u z at hev
    rw [prodSymplectic_apply, hev, sub_self]

end OrthogonalGoursat

/-! ### Part 6: Concrete Characteristic-`2` Witnesses -/

section ZModTwoWitnesses

private def dotBilinZModTwo (m : ℕ) : BilinForm (ZMod 2) (Fin m → ZMod 2) :=
  _root_.LinearMap.mk₂ (ZMod 2) (fun x y : Fin m → ZMod 2 ↦ ∑ i, x i * y i)
    (fun x₁ x₂ y ↦ by dsimp; simp only [add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by dsimp; simp only [mul_assoc, ← Finset.mul_sum])
    (fun x y₁ y₂ ↦ by dsimp; simp only [mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by dsimp; simp only [mul_left_comm, ← Finset.mul_sum])

@[simp]
private lemma dotBilinZModTwo_apply (m : ℕ) (x y : Fin m → ZMod 2) :
    dotBilinZModTwo m x y = ∑ i, x i * y i := rfl

private lemma isSymm_dotBilinZModTwo (m : ℕ) : (dotBilinZModTwo m).IsSymm :=
  ⟨fun x y ↦ Fintype.sum_congr _ _ fun i ↦ mul_comm (x i) (y i)⟩

private lemma nondegenerate_dotBilinZModTwo (m : ℕ) : (dotBilinZModTwo m).Nondegenerate := by
  refine ⟨fun x hx ↦ funext fun i ↦ ?_, fun y hy ↦ funext fun i ↦ ?_⟩
  · have h0 := hx (Pi.single i 1)
    simpa [Pi.single_apply, mul_ite, mul_one, mul_zero] using h0
  · have h0 := hy (Pi.single i 1)
    simpa [Pi.single_apply, ite_mul, one_mul, zero_mul] using h0

/-- **Characteristic-`2` alternating nondegenerate even-dimension witness**: over `ZMod 2`,
`(ZMod 2 × ZMod 2, prodSymplectic (LinearMap.mul (ZMod 2) (ZMod 2)))` is a `2`-dimensional
nondegenerate alternating bilinear space (even though `LinearMap.mul (ZMod 2) (ZMod 2)` is not
alternating). -/
theorem exists_isAlt_nondegenerate_even_finrank_zmod_two :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V) (_ : Module.Finite (ZMod 2) V)
      (B : BilinForm (ZMod 2) V),
      B.IsAlt ∧ B.Nondegenerate ∧ Even (Module.finrank (ZMod 2) V) ∧
        Module.finrank (ZMod 2) V = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B₀ : BilinForm (ZMod 2) (ZMod 2) := _root_.LinearMap.mul (ZMod 2) (ZMod 2)
  have hB₀_symm : B₀.IsSymm := ⟨fun x y ↦ mul_comm x y⟩
  have hB₀_nd : B₀.Nondegenerate :=
    ⟨fun x hx ↦ by simpa [B₀] using hx 1, fun y hy ↦ by simpa [B₀] using hy 1⟩
  refine ⟨ZMod 2 × ZMod 2, inferInstance, inferInstance, inferInstance, prodSymplectic B₀,
    isAlt_prodSymplectic hB₀_symm, nondegenerate_prodSymplectic hB₀_nd, ?_, ?_⟩
  · simp
  · simp [Module.finrank_prod, Module.finrank_self]

/-- **Characteristic-`2` symmetric non-alternating odd-dimension witness**: over `ZMod 2`,
`(Fin 3 → ZMod 2, dotBilinZModTwo 3)` is a `3`-dimensional nondegenerate symmetric bilinear space
that is not alternating, demonstrating that nondegenerate symmetric forms in characteristic `2`
need not be alternating or even-dimensional. -/
theorem exists_isSymm_not_isAlt_nondegenerate_odd_finrank_zmod_two :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V) (_ : Module.Finite (ZMod 2) V)
      (B : BilinForm (ZMod 2) V),
      B.IsSymm ∧ ¬ B.IsAlt ∧ B.Nondegenerate ∧ Odd (Module.finrank (ZMod 2) V) ∧
        Module.finrank (ZMod 2) V = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Fin 3 → ZMod 2, inferInstance, inferInstance, inferInstance, dotBilinZModTwo 3,
    isSymm_dotBilinZModTwo 3, fun halt ↦ ?_, nondegenerate_dotBilinZModTwo 3, ?_, ?_⟩
  · have h0 := halt ![1, 0, 0]
    revert h0
    decide
  · rw [Module.finrank_fin_fun]
    decide
  · simp

/-- **Characteristic-`2` Lagrangian tower witness**: on `V = ZMod 2 × ZMod 2` with
`B = prodSymplectic (LinearMap.mul (ZMod 2) (ZMod 2))` (`n = 1`) and `H = ZMod 2 ∙ ((1, 0))`,
both `H ⊓ B.orthogonal H` and `V ⧸ (H ⊔ B.orthogonal H)` have dimension `1` over `ZMod 2`. -/
private theorem exists_tower_finrank_witness_zmod_two :
    ∃ (B : BilinForm (ZMod 2) (ZMod 2 × ZMod 2)) (H : Submodule (ZMod 2) (ZMod 2 × ZMod 2)),
      B.IsAlt ∧ B.Nondegenerate ∧
        Module.finrank (ZMod 2) (↥(H ⊓ B.orthogonal H)) = 1 ∧
        Module.finrank (ZMod 2) ((ZMod 2 × ZMod 2) ⧸ (H ⊔ B.orthogonal H)) = 1 := by
  let B₀ : BilinForm (ZMod 2) (ZMod 2) := _root_.LinearMap.mul (ZMod 2) (ZMod 2)
  have hB₀_symm : B₀.IsSymm := ⟨fun x y ↦ mul_comm x y⟩
  have hB₀_nd : B₀.Nondegenerate :=
    ⟨fun x hx ↦ by simpa [B₀] using hx 1, fun y hy ↦ by simpa [B₀] using hy 1⟩
  let B : BilinForm (ZMod 2) (ZMod 2 × ZMod 2) := prodSymplectic B₀
  have hB_alt : B.IsAlt := isAlt_prodSymplectic hB₀_symm
  have hB_nd : B.Nondegenerate := nondegenerate_prodSymplectic hB₀_nd
  let H : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
    Submodule.span (ZMod 2) {((1 : ZMod 2), (0 : ZMod 2))}
  have hH_eq : B.orthogonal H = H := by
    ext ⟨x, z⟩
    rw [_root_.LinearMap.BilinForm.mem_orthogonal_iff]
    dsimp only [H]
    simp_rw [Submodule.mem_span_singleton]
    refine ⟨fun h ↦ ⟨x, ?_⟩, fun ⟨a, ha⟩ y ⟨b, hb⟩ ↦ ?_⟩
    · have h0 := h (1, 0) ⟨1, rfl⟩
      simp only [B, B₀, prodSymplectic_apply, _root_.LinearMap.mul_apply', one_mul, zero_mul,
        zero_sub, neg_eq_zero] at h0
      ext <;> simp [h0]
    · rw [← ha, ← hb]
      simp [B, B₀]
  let eInf : ZMod 2 ≃ₗ[ZMod 2] ↥(H ⊓ B.orthogonal H) :=
    { toFun := fun x ↦ ⟨(x, 0), by
        rw [hH_eq, inf_idem]
        exact Submodule.mem_span_singleton.mpr ⟨x, by ext <;> simp⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (by
        have hp : (p : ZMod 2 × ZMod 2) ∈ H := p.2.1
        rw [Submodule.mem_span_singleton] at hp
        obtain ⟨a, ha⟩ := hp
        ext <;> simp [← ha]) }
  let eSup : ((ZMod 2 × ZMod 2) ⧸ (H ⊔ B.orthogonal H)) ≃ₗ[ZMod 2] ZMod 2 :=
    { toFun := Submodule.liftQ (H ⊔ B.orthogonal H)
        (_root_.LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) (fun p hp ↦ by
          rw [hH_eq, sup_idem, Submodule.mem_span_singleton] at hp
          obtain ⟨a, rfl⟩ := hp
          simp)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _
      invFun := fun z ↦ Submodule.Quotient.mk (0, z)
      left_inv := fun q ↦ by
        obtain ⟨⟨x, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp only [Submodule.liftQ_apply, _root_.LinearMap.snd_apply]
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
          hH_eq, sup_idem, Submodule.mem_span_singleton]
        exact ⟨-x, by ext <;> simp⟩
      right_inv := fun _ ↦ rfl }
  exact ⟨B, H, hB_alt, hB_nd,
    eInf.symm.finrank_eq.trans (Module.finrank_self (ZMod 2)),
    eSup.finrank_eq.trans (Module.finrank_self (ZMod 2))⟩

end ZModTwoWitnesses

end PaperLib.LinearMap.BilinForm
