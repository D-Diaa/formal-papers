/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.OrthogonalBivector.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

import PaperLib.Algebra.Lie.OrthogonalBivector.GaloisDescent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Generation of Orthogonal Lie Algebras by Eichler Radicals

Commutator generation of decomposable bivectors in `skewAdjointLieSubalgebra B` (`𝔰𝔬(V, B)`)
from isotropic horospherical subalgebras and Eichler radicals `r_B(L, u) = u ∧_B (L + K u)^⊥`,
codimension-`0`, `-1`, and `-2` generation lemmas, rational generation of `𝔰𝔬(V, B)` along
algebraically closed extensions `Ω / K` (specialized to `ℚ ⊆ ℂ`), and the anisotropic-vector
stabilizer generation corollary. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.LinearMap.BilinForm.bivectorLie_lie_of_ortho_right`,
  `PaperLib.LinearMap.BilinForm.bivectorLie_lie_of_ortho_cross`,
  `PaperLib.LinearMap.BilinForm.bivectorLie_lie_of_ortho_shared`,
  `PaperLib.LinearMap.BilinForm.bivectorLie_lie_of_ortho_left`: specialized bivector commutator
  identities under orthogonality hypotheses.
* `PaperLib.LinearMap.BilinForm.bivectorLie_mem_of_common_anisotropic`,
  `PaperLib.LinearMap.BilinForm.bivectorLie_mem_of_isotropicHorospherical_anisotropic`,
  `PaperLib.LinearMap.BilinForm.eq_top_of_span_eq_top_of_forall_bivectorLie_mem`: commutator
  generation from common anisotropic vectors and spanning sets.
* `PaperLib.LinearMap.BilinForm.bivectorLie_mem_of_forall_mem_orthogonal`,
  `PaperLib.LinearMap.BilinForm.eq_top_of_span_eq_top_of_forall_mem_orthogonal`,
  `PaperLib.LinearMap.BilinForm.bivectorLie_mem_of_finrank_le_one`,
  `PaperLib.LinearMap.BilinForm.bivectorLie_mem_of_finrank_eq_one_nondegenerate`,
  `PaperLib.LinearMap.BilinForm.bivectorLie_mem_or_exists_mem_orthogonal_notMem_of_finrank_eq_two`:
  codimension-`0`, `-1`, and `-2` bivector generation lemmas.
* `PaperLib.LinearMap.BilinForm.isSymm_baseChange`,
  `PaperLib.LinearMap.BilinForm.skewAdjointBaseChangeSubalgebra`,
  `PaperLib.LinearMap.BilinForm.bivectorLie_tensorMap_mem_skewAdjointBaseChangeSubalgebra`,
  `PaperLib.LinearMap.BilinForm.eq_top_of_skewAdjointBaseChangeSubalgebra_eq_top`,
  `PaperLib.LinearMap.BilinForm.orthogonalStabilizer`,
  `PaperLib.LinearMap.BilinForm.extendOrthogonalLieHom`,
  `PaperLib.LinearMap.BilinForm.range_extendOrthogonalLieHom_eq_orthogonalStabilizer`: scalar
  extension of orthogonal Lie subalgebras, stabilizers, and orthogonal-complement embeddings.
* `PaperLib.LinearMap.BilinForm.eq_top_of_eichlerRadical_le_baseChange`,
  `PaperLib.LinearMap.BilinForm.orthogonalStabilizer_le_of_eichlerRadical_le_baseChange`,
  `PaperLib.LinearMap.BilinForm.eq_top_of_eichlerRadical_le_complexBaseChange`,
  `PaperLib.LinearMap.BilinForm.orthogonalStabilizer_le_of_eichlerRadical_le_complexBaseChange`:
  unipotent bivector generation of `𝔰𝔬(V, B)` and anisotropic-vector stabilizers over algebraically
  closed extensions and `ℂ / ℚ`.

## References

* Martin Eichler, *Quadratische Formen und orthogonale Gruppen*, Grundlehren der mathematischen
  Wissenschaften **63**, Springer-Verlag, Berlin, 1974, DOI `10.1007/978-3-642-80764-0`.
* V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Graduate Texts in
  Mathematics **102**, Springer-Verlag, New York, 1984, DOI `10.1007/978-1-4612-1126-6`.
-/

public section

open scoped TensorProduct
open Module

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm (mem_orthogonal_iff isSymm_iff
  orthogonal_span_singleton_eq_toLin_ker)
open PaperLib.IsAlgClosed
open PaperLib.Submodule
open PaperLib.LieSubalgebra
open PaperLib.LinearMap

/-! ### Commutator identities and anisotropic-vector bivector generation -/

section BracketIdentities

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `v ⊥ u₁, u₂`, `[u₁ ∧_B v, u₂ ∧_B v] = -B v v • (u₁ ∧_B u₂)`. -/
theorem bivectorLie_lie_of_ortho_right {B : BilinForm R M} (hB : B.IsSymm) {u₁ u₂ v : M}
    (h₁ : B u₁ v = 0) (h₂ : B u₂ v = 0) :
    ⁅bivectorLie B hB u₁ v, bivectorLie B hB u₂ v⁆ = -B v v • bivectorLie B hB u₁ u₂ := by
  rw [bivectorLie_lie B hB, hB.eq v u₂, h₂, h₁, bivectorLie_self B hB v]; simp

/-- If `B u₁ x = B u₂ y = B y x = 0`, `[u₁ ∧_B y, u₂ ∧_B x] = B u₁ u₂ • (x ∧_B y)`. -/
theorem bivectorLie_lie_of_ortho_cross {B : BilinForm R M} (hB : B.IsSymm) {u₁ u₂ x y : M}
    (h₁ : B u₁ x = 0) (h₂ : B u₂ y = 0) (hxy : B y x = 0) :
    ⁅bivectorLie B hB u₁ y, bivectorLie B hB u₂ x⁆ = B u₁ u₂ • bivectorLie B hB x y := by
  rw [bivectorLie_lie B hB, hB.eq y u₂, h₂, h₁, hxy, bivectorLie_swap B hB y x]; simp

/-- If `B u x = B u y = B x y = 0`, `[u ∧_B x, x ∧_B y] = B x x • (u ∧_B y)`. -/
theorem bivectorLie_lie_of_ortho_shared {B : BilinForm R M} (hB : B.IsSymm) {u x y : M}
    (hux : B u x = 0) (huy : B u y = 0) (hxy : B x y = 0) :
    ⁅bivectorLie B hB u x, bivectorLie B hB x y⁆ = B x x • bivectorLie B hB u y := by
  rw [bivectorLie_lie B hB, hux, huy, hxy]; simp

/-- If `B u₁ u₂ = B y u₂ = 0`, `[u₁ ∧_B y, u₂ ∧_B x] = u₂ ∧_B (B y x • u₁ - B u₁ x • y)`. -/
theorem bivectorLie_lie_of_ortho_left {B : BilinForm R M} (hB : B.IsSymm) {u₁ u₂ x y : M}
    (h₁₂ : B u₁ u₂ = 0) (hy₂ : B y u₂ = 0) :
    ⁅bivectorLie B hB u₁ y, bivectorLie B hB u₂ x⁆ =
      bivectorLie B hB u₂ (B y x • u₁ - B u₁ x • y) := by
  rw [bivectorLie_lie B hB, hy₂, h₁₂, bivectorLie_sub_right B hB, bivectorLie_smul_right B hB,
    bivectorLie_smul_right B hB, bivectorLie_swap B hB y u₂, bivectorLie_swap B hB u₁ u₂]
  simp only [zero_smul, sub_zero, zero_add, smul_neg, sub_neg_eq_add]; abel

private theorem nondegenerate_of_symm_left {B : BilinForm R M} (hB : B.IsSymm)
    (h : ∀ x : M, (∀ y : M, B x y = 0) → x = 0) : B.Nondegenerate :=
  ⟨h, fun x hx ↦ h x fun y ↦ by rw [hB.eq]; exact hx y⟩

private theorem mem_ortho_sup_iff {B : BilinForm R M} {U W : Submodule R M} {x : M} :
    x ∈ B.orthogonal (U ⊔ W) ↔ x ∈ B.orthogonal U ∧ x ∈ B.orthogonal W :=
  ⟨fun h ↦ ⟨B.orthogonal_le le_sup_left h, B.orthogonal_le le_sup_right h⟩,
    fun ⟨hU, hW⟩ z hz ↦ by
      obtain ⟨u, hu, w, hw, rfl⟩ := _root_.Submodule.mem_sup.mp hz
      rw [map_add, _root_.LinearMap.add_apply, hU u hu, hW w hw, add_zero]⟩

end BracketIdentities

section FieldBracket

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem mem_ortho_span_iff {B : BilinForm K V} {u x : V} :
    x ∈ B.orthogonal (K ∙ u) ↔ B u x = 0 := by
  rw [orthogonal_span_singleton_eq_toLin_ker, _root_.LinearMap.mem_ker]; rfl

/-- **Commutator generation from a common anisotropic vector**: if `v ∈ u₁^⊥ ∩ u₂^⊥` with
`B v v ≠ 0` and `u₁ ∧_B v, u₂ ∧_B v ∈ g`, then `u₁ ∧_B u₂ ∈ g`. -/
theorem bivectorLie_mem_of_common_anisotropic {B : BilinForm K V} (hB : B.IsSymm)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {u₁ u₂ v : V}
    (h₁ : B u₁ v = 0) (h₂ : B u₂ v = 0) (hv : B v v ≠ 0)
    (hm₁ : bivectorLie B hB u₁ v ∈ g) (hm₂ : bivectorLie B hB u₂ v ∈ g) :
    bivectorLie B hB u₁ u₂ ∈ g := by
  have hbr : -B v v • bivectorLie B hB u₁ u₂ ∈ g :=
    (bivectorLie_lie_of_ortho_right hB h₁ h₂) ▸ g.lie_mem hm₁ hm₂
  exact (g.smul_mem_iff (neg_ne_zero.mpr hv)).mp (by simpa [neg_smul] using hbr)

/-- **Horospherical commutator generation**: if `g` contains `u₁ ∧_B W₁` and `u₂ ∧_B W₂` with a
common anisotropic vector `v ∈ W₁ ∩ W₂`, then `u₁ ∧_B u₂ ∈ g`. -/
theorem bivectorLie_mem_of_isotropicHorospherical_anisotropic {B : BilinForm K V} (hB : B.IsSymm)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {W₁ W₂ : Submodule K V} {u₁ u₂ v : V}
    (hu₁ : B u₁ u₁ = 0) (hu₂ : B u₂ u₂ = 0)
    (hW₁ : W₁ ≤ B.orthogonal (K ∙ u₁)) (hW₂ : W₂ ≤ B.orthogonal (K ∙ u₂))
    (hg₁ : isotropicHorospherical B hB W₁ u₁ hu₁ hW₁ ≤ g)
    (hg₂ : isotropicHorospherical B hB W₂ u₂ hu₂ hW₂ ≤ g)
    (hv₁ : v ∈ W₁) (hv₂ : v ∈ W₂) (hv : B v v ≠ 0) : bivectorLie B hB u₁ u₂ ∈ g :=
  bivectorLie_mem_of_common_anisotropic hB
    (mem_ortho_span_iff.mp (hW₁ hv₁)) (mem_ortho_span_iff.mp (hW₂ hv₂)) hv
    (hg₁ (bivectorLie_mem_isotropicHorospherical B hB W₁ u₁ hu₁ hW₁ hv₁))
    (hg₂ (bivectorLie_mem_isotropicHorospherical B hB W₂ u₂ hu₂ hW₂ hv₂))

/-- Any `g ≤ 𝔰𝔬(V, B)` containing `u ∧_B v` for all `u, v` in a spanning set `S` equals `⊤`. -/
theorem eq_top_of_span_eq_top_of_forall_bivectorLie_mem [FiniteDimensional K V]
    [Invertible (2 : K)] {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {S : Set V}
    (hS : _root_.Submodule.span K S = ⊤)
    (hbiv : ∀ u ∈ S, ∀ v ∈ S, bivectorLie B hB u v ∈ g) : g = ⊤ := by
  have hr : ∀ u ∈ S, ∀ w : V, bivectorLie B hB u w ∈ g := fun u hu w ↦
    _root_.Submodule.span_induction (fun v hv ↦ hbiv u hu v hv)
      (by rw [bivectorLie_zero_right B hB]; exact g.zero_mem)
      (fun _ _ _ _ ha hb ↦ by rw [bivectorLie_add_right B hB]; exact g.add_mem ha hb)
      (fun c _ _ ha ↦ by rw [bivectorLie_smul_right B hB]; exact g.smul_mem c ha)
      (hS ▸ _root_.Submodule.mem_top : w ∈ _root_.Submodule.span K S)
  have hall : ∀ v w : V, bivectorLie B hB v w ∈ g := fun v w ↦
    _root_.Submodule.span_induction (fun u hu ↦ hr u hu w)
      (by rw [bivectorLie_zero_left B hB]; exact g.zero_mem)
      (fun _ _ _ _ ha hb ↦ by rw [bivectorLie_add_left B hB]; exact g.add_mem ha hb)
      (fun c _ _ ha ↦ by rw [bivectorLie_smul_left B hB]; exact g.smul_mem c ha)
      (hS ▸ _root_.Submodule.mem_top : v ∈ _root_.Submodule.span K S)
  rw [eq_top_iff]; intro X _
  exact _root_.Submodule.span_le.mpr (by rintro _ ⟨⟨v, w⟩, rfl⟩; exact hall v w)
    ((span_bivectorLie_eq_top hB hnd).symm ▸ _root_.Submodule.mem_top)

end FieldBracket

/-! ### Codimension-`0`, `-1`, and `-2` bivector generation lemmas -/

section CodimensionLemmas

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem finrank_span_singleton_le (x : V) : finrank K (K ∙ x) ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, _root_.Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
  · rw [finrank_span_singleton hx]

private theorem disjoint_span_singleton_of_notMem {W : Submodule K V} {u : V} (hu : u ∉ W) :
    Disjoint (K ∙ u) W := by
  rw [_root_.Submodule.disjoint_def]; intro x hxu hxW
  obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hxu
  by_cases hc : c = 0
  · simp [hc]
  · exact (hu ((_root_.Submodule.smul_mem_iff W hc).mp hxW)).elim

private theorem finrank_inf_ge [FiniteDimensional K V] (U W : Submodule K V) :
    finrank K U + finrank K W ≤ finrank K V + finrank K ↥(U ⊓ W) := by
  have := _root_.Submodule.finrank_sup_add_finrank_inf_eq U W
  have := _root_.Submodule.finrank_le (U ⊔ W); omega

private theorem finrank_ortho_sup_le_one_ge [FiniteDimensional K V] {B : BilinForm K V}
    (hnd : B.Nondegenerate) {L : Submodule K V} (hL : finrank K L ≤ 1) (u : V) :
    finrank K V - 2 ≤ finrank K (B.orthogonal (L ⊔ K ∙ u)) := by
  rw [B.finrank_orthogonal hnd]
  have := _root_.Submodule.finrank_sup_add_finrank_inf_eq L (K ∙ u)
  have := finrank_span_singleton_le (K := K) u; omega

private theorem exists_anisotropic_of_ortho_subspace [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) {H W : Submodule K V}
    (hH0 : ∀ h ∈ H, B h h = 0) (hHW : ∀ h ∈ H, ∀ w ∈ W, B h w = 0)
    (hdisj : Disjoint H W) (hgt : finrank K V < 2 * (finrank K H + finrank K W)) :
    ∃ v ∈ W, B v v ≠ 0 := by
  by_contra! hW0
  have hZ0 : ∀ z ∈ H ⊔ W, B z z = 0 := fun z hz ↦ by
    obtain ⟨h, hh, w, hw, rfl⟩ := _root_.Submodule.mem_sup.mp hz
    simp [hH0 h hh, hW0 w hw, hHW h hh w hw, hB.eq w h]
  have hle : H ⊔ W ≤ B.orthogonal (H ⊔ W) := fun x hx y hy ↦ by
    have h2 : (2 : K) * B y x = 0 := by
      have hxy := hZ0 (x + y) ((H ⊔ W).add_mem hx hy)
      simp only [map_add, _root_.LinearMap.add_apply, hZ0 x hx, hZ0 y hy, hB.eq x y] at hxy
      linear_combination hxy
    exact (mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero (2 : K))
  have hm := _root_.Submodule.finrank_mono hle; rw [B.finrank_orthogonal hnd] at hm
  have hdim := _root_.Submodule.finrank_sup_add_finrank_inf_eq H W
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim
  have := _root_.Submodule.finrank_le (H ⊔ W); omega

private theorem finrank_orthogonal_sup_span_eq [FiniteDimensional K V] {B : BilinForm K V}
    (hnd : B.Nondegenerate) {L : Submodule K V} {u : V} (hu0 : u ≠ 0) (huL : u ∉ L) :
    finrank K (B.orthogonal (L ⊔ K ∙ u)) = finrank K V - (finrank K L + 1) := by
  rw [B.finrank_orthogonal hnd]
  have hsup := _root_.Submodule.finrank_sup_add_finrank_inf_eq L (K ∙ u)
  rw [(disjoint_span_singleton_of_notMem huL).symm.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hu0] at hsup; rw [hsup]

private theorem exists_nonzero_isotropic_of_finrank_eq_two [IsAlgClosed K] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsSymm) {L : Submodule K V} (hL : finrank K L = 2) :
    ∃ x ∈ L, x ≠ 0 ∧ B x x = 0 := by
  let b := Module.finBasisOfFinrankEq K L hL; let a : V := b 0; let c : V := b 1
  by_cases haa : B a a = 0
  · exact ⟨a, (b 0).2, fun h ↦ b.ne_zero 0 (Subtype.ext h), haa⟩
  · let p : Polynomial K := Polynomial.C (B a a) * Polynomial.X ^ 2 +
      (Polynomial.C (2 * B a c) * Polynomial.X + Polynomial.C (B c c))
    have h2 : (Polynomial.C (B a a) * Polynomial.X ^ 2 : Polynomial K).degree = 2 :=
      Polynomial.degree_C_mul_X_pow 2 haa
    have h1 : (Polynomial.C (2 * B a c) * Polynomial.X + Polynomial.C (B c c) :
        Polynomial K).degree < 2 := lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide))
        (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
    obtain ⟨t, ht⟩ := _root_.IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_add_eq_left_of_degree_lt (h2.symm ▸ h1), h2]; decide)
    refine ⟨t • a + c, L.add_mem (L.smul_mem t (b 0).2) (b 1).2, fun h0 ↦ ?_, ?_⟩
    · have h1' : b.repr (t • b 0 + b 1) 1 = 1 := by simp
      rw [show t • b 0 + b 1 = 0 from Subtype.ext h0, map_zero, Finsupp.zero_apply] at h1'
      exact zero_ne_one h1'
    · have hev : B a a * t ^ 2 + (2 * B a c * t + B c c) = 0 := by
        simpa [p, Polynomial.IsRoot] using ht
      simp only [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
        smul_eq_mul, hB.eq c a]; linear_combination hev

/-- **Codimension-zero bivector generation**: for `5 ≤ dim V`, `u₁ ∧_B u₁^⊥, u₂ ∧_B u₂^⊥ ⊆ g`
implies `u₁ ∧_B u₂ ∈ g`. -/
theorem bivectorLie_mem_of_forall_mem_orthogonal [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 5 ≤ finrank K V)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {u₁ u₂ : V}
    (h₁ : ∀ y ∈ B.orthogonal (K ∙ u₁), bivectorLie B hB u₁ y ∈ g)
    (h₂ : ∀ y ∈ B.orthogonal (K ∙ u₂), bivectorLie B hB u₂ y ∈ g) :
    bivectorLie B hB u₁ u₂ ∈ g := by
  have := B.finrank_orthogonal hnd (K ∙ u₁); have := B.finrank_orthogonal hnd (K ∙ u₂)
  have := finrank_span_singleton_le (K := K) u₁; have := finrank_span_singleton_le (K := K) u₂
  have := finrank_inf_ge (B.orthogonal (K ∙ u₁)) (B.orthogonal (K ∙ u₂))
  obtain ⟨v, hv, hvv⟩ := exists_anisotropic_of_ortho_subspace hB hnd (H := ⊥)
    (W := B.orthogonal (K ∙ u₁) ⊓ B.orthogonal (K ∙ u₂))
    (fun _ h ↦ by simp [(_root_.Submodule.mem_bot K).mp h])
    (fun _ h _ _ ↦ by simp [(_root_.Submodule.mem_bot K).mp h]) disjoint_bot_left
    (by rw [finrank_bot]; omega)
  exact bivectorLie_mem_of_common_anisotropic hB
    (mem_ortho_span_iff.mp hv.1) (mem_ortho_span_iff.mp hv.2) hvv (h₁ v hv.1) (h₂ v hv.2)

/-- **Codimension-zero full generation**: for `5 ≤ dim V`, if `g` contains `u ∧_B u^⊥` for all
`u` in a spanning set `S`, then `g = ⊤`. -/
theorem eq_top_of_span_eq_top_of_forall_mem_orthogonal [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 5 ≤ finrank K V)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {S : Set V}
    (hS : _root_.Submodule.span K S = ⊤)
    (hhor : ∀ u ∈ S, ∀ y ∈ B.orthogonal (K ∙ u), bivectorLie B hB u y ∈ g) : g = ⊤ :=
  eq_top_of_span_eq_top_of_forall_bivectorLie_mem hB hnd hS fun u₁ hu₁ u₂ hu₂ ↦
    bivectorLie_mem_of_forall_mem_orthogonal hB hnd hd (hhor u₁ hu₁) (hhor u₂ hu₂)

/-- **Codimension-one bivector generation (`dim V ≥ 7`)**: for `dim L₁, dim L₂ ≤ 1` and isotropic
`u₁ ≠ 0`, `u₁ ∧_B (L₁ + K u₁)^⊥, u₂ ∧_B (L₂ + K u₂)^⊥ ⊆ g` implies `u₁ ∧_B u₂ ∈ g`. -/
theorem bivectorLie_mem_of_finrank_le_one [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 7 ≤ finrank K V)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {L₁ L₂ : Submodule K V} {u₁ u₂ : V}
    (hL₁ : finrank K L₁ ≤ 1) (hL₂ : finrank K L₂ ≤ 1) (hu₁0 : u₁ ≠ 0) (hu₁ : B u₁ u₁ = 0)
    (h₁ : ∀ y ∈ B.orthogonal (L₁ ⊔ K ∙ u₁), bivectorLie B hB u₁ y ∈ g)
    (h₂ : ∀ y ∈ B.orthogonal (L₂ ⊔ K ∙ u₂), bivectorLie B hB u₂ y ∈ g) :
    bivectorLie B hB u₁ u₂ ∈ g := by
  set W₁ := B.orthogonal (L₁ ⊔ K ∙ u₁); set W₂ := B.orthogonal (L₂ ⊔ K ∙ u₂)
  by_cases hu₁W₂ : u₁ ∈ W₂
  · rw [bivectorLie_swap B hB]; exact g.neg_mem (h₂ u₁ hu₁W₂)
  · have hW₁ : finrank K V - 2 ≤ finrank K W₁ := finrank_ortho_sup_le_one_ge hnd hL₁ u₁
    have hW₂ : finrank K V - 2 ≤ finrank K W₂ := finrank_ortho_sup_le_one_ge hnd hL₂ u₂
    have hinf := finrank_inf_ge W₁ W₂
    have hKu₁ := finrank_span_singleton (K := K) hu₁0
    obtain ⟨v, hv, hvv⟩ := exists_anisotropic_of_ortho_subspace hB hnd (H := K ∙ u₁)
      (W := W₁ ⊓ W₂)
      (fun _ h ↦ by obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp h; simp [hu₁])
      (fun h hh w hw ↦ (mem_orthogonal_iff.mp (B.orthogonal_le le_sup_right hw.1)) h hh)
      (disjoint_span_singleton_of_notMem fun h ↦ hu₁W₂ h.2) (by omega)
    exact bivectorLie_mem_of_common_anisotropic hB
      (mem_ortho_span_iff.mp (B.orthogonal_le le_sup_right hv.1))
      (mem_ortho_span_iff.mp (B.orthogonal_le le_sup_right hv.2)) hvv (h₁ v hv.1) (h₂ v hv.2)

/-- **Codimension-one bivector generation (`dim V ≥ 6`, nondegenerate `L₁`)**: for `dim L₁ = 1`
with `B|_{L₁}` nondegenerate, `dim L₂ ≤ 1`, and isotropic `u₁ ∈ L₁^⊥ \ {0}`,
`u₁ ∧_B (L₁ + K u₁)^⊥, u₂ ∧_B (L₂ + K u₂)^⊥ ⊆ g` implies `u₁ ∧_B u₂ ∈ g`. -/
theorem bivectorLie_mem_of_finrank_eq_one_nondegenerate [FiniteDimensional K V]
    [Invertible (2 : K)] {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hd : 6 ≤ finrank K V) {g : LieSubalgebra K (skewAdjointLieSubalgebra B)}
    {L₁ L₂ : Submodule K V} {u₁ u₂ : V} (hL₁ : finrank K L₁ = 1)
    (hL₁_nd : (B.restrict L₁).Nondegenerate) (hL₂ : finrank K L₂ ≤ 1)
    (hu₁_orth : u₁ ∈ B.orthogonal L₁) (hu₁0 : u₁ ≠ 0) (hu₁ : B u₁ u₁ = 0)
    (h₁ : ∀ y ∈ B.orthogonal (L₁ ⊔ K ∙ u₁), bivectorLie B hB u₁ y ∈ g)
    (h₂ : ∀ y ∈ B.orthogonal (L₂ ⊔ K ∙ u₂), bivectorLie B hB u₂ y ∈ g) :
    bivectorLie B hB u₁ u₂ ∈ g := by
  set W₁ := B.orthogonal (L₁ ⊔ K ∙ u₁); set W₂ := B.orthogonal (L₂ ⊔ K ∙ u₂)
  by_cases hu₁W₂ : u₁ ∈ W₂
  · rw [bivectorLie_swap B hB]; exact g.neg_mem (h₂ u₁ hu₁W₂)
  · have hW₁ : finrank K V - 2 ≤ finrank K W₁ :=
      finrank_ortho_sup_le_one_ge hnd (le_of_eq hL₁) u₁
    have hW₂ : finrank K V - 2 ≤ finrank K W₂ := finrank_ortho_sup_le_one_ge hnd hL₂ u₂
    have hinf := finrank_inf_ge W₁ W₂
    set S := B.orthogonal L₁; set W' : Submodule K S := (W₁ ⊓ W₂).comap S.subtype
    have hS_dim : finrank K S = finrank K V - 1 := by rw [B.finrank_orthogonal hnd, hL₁]
    have hW'_dim : finrank K W' = finrank K ↥(W₁ ⊓ W₂) := by
      have hm : W'.map S.subtype = W₁ ⊓ W₂ := by
        rw [_root_.Submodule.map_comap_eq, _root_.Submodule.range_subtype,
          inf_eq_right.mpr (inf_le_left.trans (B.orthogonal_le le_sup_left))]
      rw [← hm, _root_.Submodule.finrank_map_subtype_eq]
    have hS_nd : (B.restrict S).Nondegenerate := by
      rw [B.restrict_nondegenerate_iff_isCompl_orthogonal hB.isRefl,
        B.orthogonal_orthogonal hnd hB.isRefl]
      exact (B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hL₁_nd).symm
    let u₁' : S := ⟨u₁, hu₁_orth⟩
    have hKu₁' := finrank_span_singleton (K := K) (fun h : u₁' = 0 ↦ hu₁0 (congrArg Subtype.val h))
    obtain ⟨v', hv', hvv'⟩ := exists_anisotropic_of_ortho_subspace (B := B.restrict S)
      ⟨fun x y ↦ hB.eq x.1 y.1⟩ hS_nd (H := K ∙ u₁') (W := W')
      (fun _ h ↦ by
        obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp h; simp [u₁', hu₁])
      (fun _ hh w hw ↦ by
        obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hh
        rw [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul,
          _root_.LinearMap.BilinForm.restrict_apply]
        exact mul_eq_zero.mpr (Or.inr (mem_ortho_span_iff.mp (B.orthogonal_le le_sup_right hw.1))))
      (disjoint_span_singleton_of_notMem fun h ↦ hu₁W₂ h.2) (by omega)
    exact bivectorLie_mem_of_common_anisotropic hB
      (mem_ortho_span_iff.mp (B.orthogonal_le le_sup_right hv'.1))
      (mem_ortho_span_iff.mp (B.orthogonal_le le_sup_right hv'.2)) hvv'
      (h₁ v'.1 hv'.1) (h₂ v'.1 hv'.2)

private theorem bivectorLie_mem_codim2_case1 [IsAlgClosed K] [FiniteDimensional K V]
    [Invertible (2 : K)] {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hd : 7 ≤ finrank K V) {g : LieSubalgebra K (skewAdjointLieSubalgebra B)}
    {L₁ L₂ : Submodule K V} {u₁ u₂ : V} (hL₁ : finrank K L₁ = 2)
    (hL₁_nd : (B.restrict L₁).Nondegenerate) (hu₁_orth : u₁ ∈ B.orthogonal L₁) (hu₁0 : u₁ ≠ 0)
    (hu₁ : B u₁ u₁ = 0) (hu₁_not_L₁ : u₁ ∉ L₁) (hu₁W₂ : u₁ ∉ B.orthogonal (L₂ ⊔ K ∙ u₂))
    (hcase1 : finrank K V - 5 ≤
      finrank K ↥(B.orthogonal (L₁ ⊔ K ∙ u₁) ⊓ B.orthogonal (L₂ ⊔ K ∙ u₂)))
    (h₁ : ∀ y ∈ B.orthogonal (L₁ ⊔ K ∙ u₁), bivectorLie B hB u₁ y ∈ g)
    (h₂ : ∀ y ∈ B.orthogonal (L₂ ⊔ K ∙ u₂), bivectorLie B hB u₂ y ∈ g) :
    bivectorLie B hB u₁ u₂ ∈ g := by
  set W₁ := B.orthogonal (L₁ ⊔ K ∙ u₁); set W₂ := B.orthogonal (L₂ ⊔ K ∙ u₂)
  obtain ⟨u₁', hu₁'_L₁, hu₁'_ne, hu₁'_iso⟩ := exists_nonzero_isotropic_of_finrank_eq_two hB hL₁
  set H₁ : Submodule K V := (K ∙ u₁') ⊔ (K ∙ u₁)
  have hH₁_dim : finrank K H₁ = 2 := by
    have hsup := _root_.Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u₁') (K ∙ u₁)
    have hdj : Disjoint (K ∙ u₁') (K ∙ u₁) := (disjoint_span_singleton_of_notMem fun h ↦
      hu₁_not_L₁ (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₁'_L₁) h)).symm
    rw [hdj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu₁'_ne,
      finrank_span_singleton hu₁0] at hsup; exact hsup
  have hdisj : Disjoint H₁ (W₁ ⊓ W₂) := by
    rw [_root_.Submodule.disjoint_def]; intro x hxH₁ ⟨hxW₁, hxW₂⟩; by_contra hx0
    obtain ⟨l, hl, y, hy, rfl⟩ := _root_.Submodule.mem_sup.mp hxH₁
    obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hy
    have hl_orth : l ∈ B.orthogonal L₁ := by
      simpa using (B.orthogonal L₁).sub_mem (B.orthogonal_le le_sup_left hxW₁)
        ((B.orthogonal L₁).smul_mem c hu₁_orth)
    have hl0 : l = 0 := (_root_.Submodule.mem_bot K).mp <|
      (B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hL₁_nd).disjoint.eq_bot ▸
        _root_.Submodule.mem_inf.mpr
          ⟨_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₁'_L₁) hl, hl_orth⟩
    rw [hl0, zero_add] at hx0 hxW₂
    exact hu₁W₂ ((_root_.Submodule.smul_mem_iff W₂ fun hc ↦ hx0 (by simp [hc])).mp hxW₂)
  obtain ⟨v, hv, hvv⟩ := exists_anisotropic_of_ortho_subspace hB hnd (H := H₁) (W := W₁ ⊓ W₂)
    (fun h hh ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := _root_.Submodule.mem_sup.mp hh
      obtain ⟨a, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hx
      obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hy
      have h0 : B u₁' u₁ = 0 := (mem_orthogonal_iff.mp hu₁_orth) u₁' hu₁'_L₁
      simp [hu₁'_iso, hu₁, h0, hB.eq u₁ u₁'])
    (fun h hh w hw ↦ (mem_orthogonal_iff.mp hw.1) h
      (sup_le_sup (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₁'_L₁)) le_rfl hh))
    hdisj (by omega)
  exact bivectorLie_mem_of_common_anisotropic hB
    (mem_ortho_span_iff.mp (B.orthogonal_le le_sup_right hv.1))
    (mem_ortho_span_iff.mp (B.orthogonal_le le_sup_right hv.2)) hvv (h₁ v hv.1) (h₂ v hv.2)

/-- **Codimension-two generation alternative (`dim V ≥ 7`, algebraically closed `K`)**: for
nondegenerate `2`-planes `L₁, L₂`, isotropic `u₁ ∈ L₁^⊥ \ {0}`, and `u₂ ∈ L₂^⊥ \ {0}`, if `g`
contains `u₁ ∧_B W₁` and `u₂ ∧_B W₂` (`Wᵢ = (Lᵢ + K uᵢ)^⊥`), then either `u₁ ∧_B u₂ ∈ g`, or
there exists `v ∈ u₂^⊥ \ W₂` with `u₂ ∧_B v ∈ g`. -/
theorem bivectorLie_mem_or_exists_mem_orthogonal_notMem_of_finrank_eq_two
    [IsAlgClosed K] [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 7 ≤ finrank K V)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {L₁ L₂ : Submodule K V} {u₁ u₂ : V}
    (hL₁ : finrank K L₁ = 2) (hL₁_nd : (B.restrict L₁).Nondegenerate)
    (hL₂ : finrank K L₂ = 2) (hL₂_nd : (B.restrict L₂).Nondegenerate)
    (hu₁_orth : u₁ ∈ B.orthogonal L₁) (hu₁0 : u₁ ≠ 0) (hu₁ : B u₁ u₁ = 0)
    (hu₂_orth : u₂ ∈ B.orthogonal L₂) (hu₂0 : u₂ ≠ 0)
    (h₁ : ∀ y ∈ B.orthogonal (L₁ ⊔ K ∙ u₁), bivectorLie B hB u₁ y ∈ g)
    (h₂ : ∀ y ∈ B.orthogonal (L₂ ⊔ K ∙ u₂), bivectorLie B hB u₂ y ∈ g) :
    bivectorLie B hB u₁ u₂ ∈ g ∨
      ∃ v ∈ B.orthogonal (K ∙ u₂),
        v ∉ B.orthogonal (L₂ ⊔ K ∙ u₂) ∧ bivectorLie B hB u₂ v ∈ g := by
  set W₁ := B.orthogonal (L₁ ⊔ K ∙ u₁); set W₂ := B.orthogonal (L₂ ⊔ K ∙ u₂)
  have hu₁_not_L₁ : u₁ ∉ L₁ := fun h ↦ hu₁0 <| (_root_.Submodule.mem_bot K).mp <|
    (B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hL₁_nd).disjoint.eq_bot ▸
      _root_.Submodule.mem_inf.mpr ⟨h, hu₁_orth⟩
  have hu₂_not_L₂ : u₂ ∉ L₂ := fun h ↦ hu₂0 <| (_root_.Submodule.mem_bot K).mp <|
    (B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hL₂_nd).disjoint.eq_bot ▸
      _root_.Submodule.mem_inf.mpr ⟨h, hu₂_orth⟩
  have hW₁_dim : finrank K W₁ = finrank K V - 3 := by
    rw [finrank_orthogonal_sup_span_eq hnd hu₁0 hu₁_not_L₁, hL₁]
  have hW₂_dim : finrank K W₂ = finrank K V - 3 := by
    rw [finrank_orthogonal_sup_span_eq hnd hu₂0 hu₂_not_L₂, hL₂]
  by_cases hu₁W₂ : u₁ ∈ W₂
  · exact Or.inl (by rw [bivectorLie_swap B hB]; exact g.neg_mem (h₂ u₁ hu₁W₂))
  by_cases hcase1 : finrank K V - 5 ≤ finrank K ↥(W₁ ⊓ W₂)
  · exact Or.inl (bivectorLie_mem_codim2_case1 hB hnd hd hL₁ hL₁_nd hu₁_orth hu₁0 hu₁
      hu₁_not_L₁ hu₁W₂ hcase1 h₁ h₂)
  push Not at hcase1
  have hu₂_dim : finrank K (B.orthogonal (K ∙ u₂)) = finrank K V - 1 := by
    rw [B.finrank_orthogonal hnd, finrank_span_singleton hu₂0]
  by_cases hu₁u₂ : B u₁ u₂ = 0
  · have hnot_W₂ : ¬ W₂ ≤ B.orthogonal (K ∙ u₁) := fun hle ↦ by
      have hsub : W₂ ⊓ B.orthogonal L₁ ≤ W₁ ⊓ W₂ :=
        fun z ⟨hzW₂, hzL₁⟩ ↦ ⟨mem_ortho_sup_iff.mpr ⟨hzL₁, hle hzW₂⟩, hzW₂⟩
      have := finrank_inf_ge W₂ (B.orthogonal L₁); have := _root_.Submodule.finrank_mono hsub
      have := B.finrank_orthogonal hnd L₁; omega
    obtain ⟨x, hxW₂, hx_ne⟩ : ∃ x ∈ W₂, B u₁ x ≠ 0 := by
      obtain ⟨x, hxW₂, hxn⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_W₂
      exact ⟨x, hxW₂, fun h ↦ hxn (mem_ortho_span_iff.mpr h)⟩
    set A := W₁ ⊓ B.orthogonal (K ∙ u₂)
    have hnot_A : ¬ A ≤ W₂ ⊔ K ∙ u₁ := fun hle ↦ by
      have hA : finrank K W₁ + finrank K (B.orthogonal (K ∙ u₂)) ≤ finrank K V + finrank K A :=
        finrank_inf_ge W₁ (B.orthogonal (K ∙ u₂))
      have hls : finrank K ↥(A ⊔ W₂) ≤ finrank K ↥(W₂ ⊔ K ∙ u₁) :=
        _root_.Submodule.finrank_mono (sup_le hle le_sup_left)
      have := _root_.Submodule.finrank_sup_add_finrank_inf_eq W₂ (K ∙ u₁)
      have := finrank_span_singleton_le (K := K) u₁
      have hli : finrank K ↥(A ⊓ W₂) ≤ finrank K ↥(W₁ ⊓ W₂) :=
        _root_.Submodule.finrank_mono (inf_le_inf_right W₂ inf_le_left)
      have := _root_.Submodule.finrank_sup_add_finrank_inf_eq A W₂; omega
    obtain ⟨y, ⟨hyW₁, hy_orth_u₂⟩, hy_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_A
    set v := B y x • u₁ - B u₁ x • y
    refine Or.inr ⟨v, mem_ortho_span_iff.mpr ?_, fun hvW₂ ↦ hy_not ?_, ?_⟩
    · simp [v, hB.eq u₂ u₁, hu₁u₂, mem_ortho_span_iff.mp hy_orth_u₂]
    · exact (_root_.Submodule.smul_mem_iff (W₂ ⊔ K ∙ u₁) hx_ne).mp (by
        simpa [v] using (W₂ ⊔ K ∙ u₁).sub_mem (_root_.Submodule.mem_sup_right
          (_root_.Submodule.smul_mem _ (B y x) (_root_.Submodule.mem_span_singleton_self u₁)))
          (_root_.Submodule.mem_sup_left hvW₂))
    · rw [← bivectorLie_lie_of_ortho_left hB hu₁u₂
        (by rw [hB.eq y u₂]; exact mem_ortho_span_iff.mp hy_orth_u₂)]
      exact g.lie_mem (h₁ y hyW₁) (h₂ x hxW₂)
  · set C := W₂ ⊓ B.orthogonal (K ∙ u₁)
    have hC_dim : finrank K V - 4 ≤ finrank K C := by
      have hC : finrank K W₂ + finrank K (B.orthogonal (K ∙ u₁)) ≤ finrank K V + finrank K C :=
        finrank_inf_ge W₂ (B.orthogonal (K ∙ u₁))
      have := B.finrank_orthogonal hnd (K ∙ u₁); have := finrank_span_singleton (K := K) hu₁0; omega
    have := finrank_span_singleton (K := K) hu₁0
    obtain ⟨x, ⟨hxW₂, hx_orth_u₁⟩, hxx⟩ := exists_anisotropic_of_ortho_subspace hB hnd
      (H := K ∙ u₁) (W := C)
      (fun _ h ↦ by obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp h; simp [hu₁])
      (fun h hh w hw ↦ (mem_orthogonal_iff.mp hw.2) h hh)
      (disjoint_span_singleton_of_notMem fun h ↦ hu₁W₂ h.1) (by omega)
    set D := W₁ ⊓ B.orthogonal (K ∙ u₂) ⊓ B.orthogonal (K ∙ x)
    have hnot_D : ¬ D ≤ W₂ := fun hle ↦ by
      have := finrank_inf_ge W₁ (B.orthogonal (K ∙ u₂))
      have hD : finrank K ↥(W₁ ⊓ B.orthogonal (K ∙ u₂)) + finrank K (B.orthogonal (K ∙ x)) ≤
          finrank K V + finrank K D :=
        finrank_inf_ge (W₁ ⊓ B.orthogonal (K ∙ u₂)) (B.orthogonal (K ∙ x))
      have := B.finrank_orthogonal hnd (K ∙ x); have := finrank_span_singleton_le (K := K) x
      have := _root_.Submodule.finrank_mono
        (le_inf (inf_le_left.trans inf_le_left) hle : D ≤ W₁ ⊓ W₂)
      omega
    obtain ⟨y, ⟨⟨hyW₁, hy_orth_u₂⟩, hy_orth_x⟩, hy_not_W₂⟩ :=
      IsConcreteLE.not_le_iff_exists.mp hnot_D
    have hxy_mem : bivectorLie B hB x y ∈ g := (g.smul_mem_iff hu₁u₂).mp <| by
      rw [← bivectorLie_lie_of_ortho_cross hB (mem_ortho_span_iff.mp hx_orth_u₁)
        (mem_ortho_span_iff.mp hy_orth_u₂) (by rw [hB.eq]; exact mem_ortho_span_iff.mp hy_orth_x)]
      exact g.lie_mem (h₁ y hyW₁) (h₂ x hxW₂)
    exact Or.inr ⟨y, hy_orth_u₂, hy_not_W₂, (g.smul_mem_iff hxx).mp <| by
      rw [← bivectorLie_lie_of_ortho_shared hB
        (mem_ortho_span_iff.mp (B.orthogonal_le le_sup_right hxW₂))
        (mem_ortho_span_iff.mp hy_orth_u₂) (mem_ortho_span_iff.mp hy_orth_x)]
      exact g.lie_mem (h₂ x hxW₂) hxy_mem⟩

end CodimensionLemmas

/-! ### Scalar extension of `𝔰𝔬(M, B)` and anisotropic-vector stabilizers -/

section SkewAdjointBaseChange

section RingBaseChange

variable {R : Type*} (A : Type*) {M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Symmetry of a base-changed bilinear form `B.baseChange A`. -/
theorem isSymm_baseChange {B : BilinForm R M} (hB : B.IsSymm) : (B.baseChange A).IsSymm :=
  isSymm_iff.mpr (_root_.LinearMap.BilinForm.IsSymm.baseChange A (isSymm_iff.mp hB))

/-- Scalar extension of `g : LieSubalgebra R (skewAdjointLieSubalgebra B)` inside
`skewAdjointLieSubalgebra (B.baseChange A)`. -/
@[expose]
def skewAdjointBaseChangeSubalgebra (B : BilinForm R M)
    (g : LieSubalgebra R (skewAdjointLieSubalgebra B)) :
    LieSubalgebra A (skewAdjointLieSubalgebra (B.baseChange A)) :=
  (_root_.LieSubalgebra.lieSpan A (Module.End A (A ⊗[R] M))
    (Set.range fun f : g.map (skewAdjointLieSubalgebra B).incl ↦
      (f : Module.End R M).baseChange A)).comap (skewAdjointLieSubalgebra (B.baseChange A)).incl

theorem skewAdjointBaseChangeSubalgebra_def (B : BilinForm R M)
    (g : LieSubalgebra R (skewAdjointLieSubalgebra B)) :
    skewAdjointBaseChangeSubalgebra A B g =
      (_root_.LieSubalgebra.lieSpan A (Module.End A (A ⊗[R] M))
        (Set.range fun f : g.map (skewAdjointLieSubalgebra B).incl ↦
          (f : Module.End R M).baseChange A)).comap
        (skewAdjointLieSubalgebra (B.baseChange A)).incl := rfl

@[simp]
theorem mem_skewAdjointBaseChangeSubalgebra_iff (B : BilinForm R M)
    (g : LieSubalgebra R (skewAdjointLieSubalgebra B))
    (X : skewAdjointLieSubalgebra (B.baseChange A)) :
    X ∈ skewAdjointBaseChangeSubalgebra A B g ↔
      (X : Module.End A (A ⊗[R] M)) ∈
        _root_.LieSubalgebra.lieSpan A (Module.End A (A ⊗[R] M))
          (Set.range fun f : g.map (skewAdjointLieSubalgebra B).incl ↦
            (f : Module.End R M).baseChange A) := Iff.rfl

variable {A}

private theorem tensorMap_algEquiv_smul (σ : A ≃ₐ[R] A) (c : A) (x : A ⊗[R] M) :
    TensorProduct.map σ.toLinearMap _root_.LinearMap.id (c • x) =
      σ c • TensorProduct.map σ.toLinearMap _root_.LinearMap.id x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul']
  | add _ _ hx hy => simp only [smul_add, map_add, hx, hy]

private theorem tensorMap_algEquiv_symm_apply (σ : A ≃ₐ[R] A) (x : A ⊗[R] M) :
    TensorProduct.map σ.symm.toLinearMap _root_.LinearMap.id
      (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem tensorMap_algEquiv_apply_symm (σ : A ≃ₐ[R] A) (x : A ⊗[R] M) :
    TensorProduct.map σ.toLinearMap _root_.LinearMap.id
      (TensorProduct.map σ.symm.toLinearMap _root_.LinearMap.id x) = x :=
  tensorMap_algEquiv_symm_apply σ.symm x

private theorem endConj_bivectorEnd (B : BilinForm R M) (σ : A ≃ₐ[R] A) (u w : A ⊗[R] M) :
    endConj σ (bivectorEnd (B.baseChange A) u w) =
      bivectorEnd (B.baseChange A) (TensorProduct.map σ.toLinearMap _root_.LinearMap.id u)
        (TensorProduct.map σ.toLinearMap _root_.LinearMap.id w) := _root_.LinearMap.ext fun x ↦ by
  simp only [endConj_apply, bivectorEnd_apply, map_sub, tensorMap_algEquiv_smul]
  have h1 : ∀ z, σ (B.baseChange A (TensorProduct.map σ.symm.toLinearMap _root_.LinearMap.id x) z) =
      B.baseChange A x (TensorProduct.map σ.toLinearMap _root_.LinearMap.id z) := fun z ↦ by
    rw [← baseChange_tensorMap_algEquiv B σ, tensorMap_algEquiv_apply_symm]
  rw [h1 w, h1 u]

/-- `Aut(A / R)`-equivariance of `skewAdjointBaseChangeSubalgebra` on decomposable bivectors. -/
theorem bivectorLie_tensorMap_mem_skewAdjointBaseChangeSubalgebra {B : BilinForm R M}
    (hB : B.IsSymm) (g : LieSubalgebra R (skewAdjointLieSubalgebra B)) (σ : A ≃ₐ[R] A)
    {u w : A ⊗[R] M}
    (hm : bivectorLie (B.baseChange A) (isSymm_baseChange A hB) u w ∈
      skewAdjointBaseChangeSubalgebra A B g) :
    bivectorLie (B.baseChange A) (isSymm_baseChange A hB)
        (TensorProduct.map σ.toLinearMap _root_.LinearMap.id u)
        (TensorProduct.map σ.toLinearMap _root_.LinearMap.id w) ∈
      skewAdjointBaseChangeSubalgebra A B g := by
  rw [mem_skewAdjointBaseChangeSubalgebra_iff] at hm ⊢
  simpa only [coe_bivectorLie, ← endConj_bivectorEnd B σ u w] using
    endConj_mem_lieSpan_baseChange (g.map (skewAdjointLieSubalgebra B).incl) σ hm

end RingBaseChange

section StabilizerDef

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Orthogonal stabilizer Lie subalgebra** `{X ∈ 𝔰𝔬(M, B) | X v = 0}` of `v : M`. -/
@[expose]
def orthogonalStabilizer (B : BilinForm R M) (v : M) :
    LieSubalgebra R (skewAdjointLieSubalgebra B) where
  toSubmodule :=
    { carrier := {X : skewAdjointLieSubalgebra B | (X : Module.End R M) v = 0}
      add_mem' := fun {X Y} hX hY ↦ by
        change (X : Module.End R M) v + (Y : Module.End R M) v = 0; rw [hX, hY, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {X} hX ↦ by
        change r • (X : Module.End R M) v = 0; rw [hX, smul_zero] }
  lie_mem' := fun {X Y} hX hY ↦ by
    change (X : Module.End R M) ((Y : Module.End R M) v) -
      (Y : Module.End R M) ((X : Module.End R M) v) = 0
    rw [hX, hY, map_zero, map_zero, sub_self]

theorem orthogonalStabilizer_def (B : BilinForm R M) (v : M) :
    (orthogonalStabilizer B v : Set (skewAdjointLieSubalgebra B)) =
      {X : skewAdjointLieSubalgebra B | (X : Module.End R M) v = 0} := rfl

@[simp, grind =]
theorem mem_orthogonalStabilizer_iff (B : BilinForm R M) (v : M)
    (X : skewAdjointLieSubalgebra B) :
    X ∈ orthogonalStabilizer B v ↔ (X : Module.End R M) v = 0 := Iff.rfl

end StabilizerDef

section FieldMaps

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any field extension `L / K`, `skewAdjointBaseChangeSubalgebra L B g = ⊤` implies
`g = ⊤`. -/
theorem eq_top_of_skewAdjointBaseChangeSubalgebra_eq_top {B : BilinForm K V}
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)}
    (heq : skewAdjointBaseChangeSubalgebra L B g = ⊤) : g = ⊤ := by
  let 𝔥 := g.map (skewAdjointLieSubalgebra B).incl
  have h𝔥_eq := eq_skewAdjointLieSubalgebra_of_lieSpan_baseChange_eq (L := L) (B := B)
    (by rintro _ ⟨X, _, rfl⟩; exact X.2 : 𝔥 ≤ skewAdjointLieSubalgebra B)
    (le_antisymm (_root_.LieSubalgebra.lieSpan_le.mpr <| by
      rintro _ ⟨⟨_, X, _, rfl⟩, rfl⟩
      exact (baseChange_mem_skewAdjointLieSubalgebra_iff (A := L) B X.1).mpr X.2)
      fun T hT ↦ show (⟨T, hT⟩ : skewAdjointLieSubalgebra (B.baseChange L)) ∈
        skewAdjointBaseChangeSubalgebra L B g from heq.symm ▸ trivial)
  rw [eq_top_iff]; intro X _
  obtain ⟨Y, hYg, hYX⟩ : (X : Module.End K V) ∈ 𝔥 := h𝔥_eq.symm ▸ X.2
  exact Subtype.ext hYX ▸ hYg

private theorem mem_skewAdjointBaseChangeSubalgebra_inf_stabilizer {B : BilinForm K V}
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {v : V}
    {X : skewAdjointLieSubalgebra (B.baseChange L)}
    (hX : X ∈ skewAdjointBaseChangeSubalgebra L B g)
    (hv : (X : Module.End L (L ⊗[K] V)) (1 ⊗ₜ[K] v) = 0) :
    X ∈ skewAdjointBaseChangeSubalgebra L B (g ⊓ orthogonalStabilizer B v) := by
  classical
  let 𝔥 := g.map (skewAdjointLieSubalgebra B).incl
  have hX' : (X : Module.End L (L ⊗[K] V)) ∈
      _root_.Submodule.span L (Set.range fun f : 𝔥 ↦ (f : Module.End K V).baseChange L) :=
    (toSubmodule_lieSpan_baseChange (A := L) 𝔥) ▸
      ((mem_skewAdjointBaseChangeSubalgebra_iff L B g X).mp hX)
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := L)).mp hX'
  let bL := Module.Free.chooseBasis K L; let ιL := Module.Free.ChooseBasisIndex K L
  let t : Finset ιL := c.support.biUnion fun f ↦ (bL.repr (c f)).support
  let Y_of (i : ιL) : Module.End K V := ∑ f ∈ c.support, bL.repr (c f) i • (f : Module.End K V)
  have hbc_smul : ∀ (r : K) (f : Module.End K V),
      (r • f).baseChange L = algebraMap K L r • f.baseChange L := fun r f ↦ by
    ext m; simp [Algebra.smul_def, TensorProduct.smul_tmul']
  have hbc_sum : ∀ (u : Finset 𝔥) (F : 𝔥 → Module.End K V),
      (∑ f ∈ u, F f).baseChange L = ∑ f ∈ u, (F f).baseChange L := fun u F ↦ by
    ext m; simp [_root_.LinearMap.sum_apply, TensorProduct.tmul_sum]
  have hX_eq : (X : Module.End L (L ⊗[K] V)) = ∑ i ∈ t, bL i • (Y_of i).baseChange L := by
    rw [← hc, Finsupp.sum]
    calc ∑ f ∈ c.support, c f • (f : Module.End K V).baseChange L
        = ∑ f ∈ c.support, ∑ i ∈ (bL.repr (c f)).support,
            bL i • (bL.repr (c f) i • (f : Module.End K V)).baseChange L :=
          Finset.sum_congr rfl fun f _ ↦ by
            have hr : ∑ i ∈ (bL.repr (c f)).support, bL.repr (c f) i • bL i = c f := by
              simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
                bL.linearCombination_repr (c f)
            conv_lhs => rw [← hr, Finset.sum_smul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [hbc_smul, smul_smul, Algebra.smul_def (R := K) (A := L), mul_comm]
      _ = ∑ f ∈ c.support, ∑ i ∈ t,
            bL i • (bL.repr (c f) i • (f : Module.End K V)).baseChange L :=
          Finset.sum_congr rfl fun f hf ↦ Finset.sum_subset
            (Finset.subset_biUnion_of_mem (fun k ↦ (bL.repr (c k)).support) hf)
            fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
      _ = ∑ i ∈ t, bL i • (Y_of i).baseChange L := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [Y_of, hbc_sum, Finset.smul_sum]
  have hYv : ∀ i ∈ t, Y_of i v = 0 := fun i hi ↦ by
    let e := TensorProduct.equivFinsuppOfBasisLeft (N := V) bL
    have hev : e ((X : Module.End L (L ⊗[K] V)) (1 ⊗ₜ[K] v)) i = Y_of i v := by
      rw [hX_eq, show (∑ j ∈ t, bL j • (Y_of j).baseChange L) (1 ⊗ₜ[K] v) =
        ∑ j ∈ t, bL j ⊗ₜ[K] Y_of j v by simp [_root_.LinearMap.sum_apply, TensorProduct.smul_tmul'],
        map_sum]
      change (Finsupp.applyAddHom i) (∑ j ∈ t, e (bL j ⊗ₜ[K] Y_of j v)) = Y_of i v
      rw [map_sum]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ absurd hi hni)).trans ?_
      · simp [e, Finsupp.single_eq_of_ne (Ne.symm hji)]
      · simp [e]
    rw [hv, map_zero, Finsupp.zero_apply] at hev; exact hev.symm
  rw [mem_skewAdjointBaseChangeSubalgebra_iff, hX_eq]
  refine _root_.Submodule.sum_mem (_root_.LieSubalgebra.lieSpan L _ _).toSubmodule fun i hi ↦
    _root_.LieSubalgebra.smul_mem _ (bL i) ?_
  obtain ⟨Z, hZg, hZY⟩ :=
    _root_.Submodule.sum_mem 𝔥.toSubmodule fun f _ ↦ 𝔥.smul_mem (bL.repr (c f) i) f.2
  have hZv : Z ∈ orthogonalStabilizer B v := (mem_orthogonalStabilizer_iff B v Z).mpr <| by
    have h1 : (Z : Module.End K V) v = Y_of i v := congrArg (fun T : Module.End K V ↦ T v) hZY
    exact h1.trans (hYv i hi)
  exact _root_.LieSubalgebra.subset_lieSpan ⟨⟨Y_of i, Z, ⟨hZg, hZv⟩, hZY⟩, rfl⟩

private def orthoProjSpan (B : BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    V →ₗ[K] B.orthogonal (K ∙ v) where
  toFun x := ⟨x - (B v x / B v v) • v, mem_ortho_span_iff.mpr <| by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [map_add, add_div, add_smul, _root_.Submodule.coe_add]; abel
  map_smul' _ _ := Subtype.ext <| by
    simp only [map_smul, smul_eq_mul, mul_div_assoc, smul_sub, mul_smul, RingHom.id_apply,
      SetLike.val_smul]

private theorem orthoProjSpan_apply_mem (B : BilinForm K V) {v : V} (hv : B v v ≠ 0)
    (x : B.orthogonal (K ∙ v)) : orthoProjSpan B hv x.1 = x :=
  Subtype.ext <| by simp [orthoProjSpan, mem_ortho_span_iff.mp x.2]

/-- Canonical `K`-Lie algebra embedding `𝔰𝔬(v^⊥, B|_{v^⊥}) ↪ 𝔰𝔬(V, B)` extending by `0` on
anisotropic `v` (`B v v ≠ 0`). -/
def extendOrthogonalLieHom (B : BilinForm K V) (hB : B.IsSymm) {v : V} (hv : B v v ≠ 0) :
    skewAdjointLieSubalgebra (B.restrict (B.orthogonal (K ∙ v))) →ₗ⁅K⁆
      skewAdjointLieSubalgebra B where
  toFun X :=
    ⟨(B.orthogonal (K ∙ v)).subtype.comp ((X : Module.End K _).comp (orthoProjSpan B hv)), by
      change _ ∈ B.skewAdjointSubmodule; rw [_root_.LinearMap.mem_skewAdjointSubmodule]; intro x y
      have h1 : B (((X : Module.End K _) (orthoProjSpan B hv x)).1) v = 0 := by
        rw [hB.eq]; exact mem_ortho_span_iff.mp ((X : Module.End K _) (orthoProjSpan B hv x)).2
      have h2 : B v (((X : Module.End K _) (orthoProjSpan B hv y)).1) = 0 :=
        mem_ortho_span_iff.mp ((X : Module.End K _) (orthoProjSpan B hv y)).2
      have hskew := skewAdjointLieSubalgebra.apply_left X
        (orthoProjSpan B hv x) (orthoProjSpan B hv y)
      simp only [_root_.LinearMap.comp_apply, _root_.Submodule.coe_subtype, Pi.neg_apply, map_neg]
      conv_lhs =>
        rw [show y = (B v y / B v v) • v + (orthoProjSpan B hv y).1 by simp [orthoProjSpan]]
      conv_rhs =>
        rw [show x = (B v x / B v v) • v + (orthoProjSpan B hv x).1 by simp [orthoProjSpan]]
      simp only [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
        smul_eq_mul, h1, h2, mul_zero, zero_add]; simpa using hskew⟩
  map_add' _ _ := Subtype.ext <| by ext x; rfl
  map_smul' _ _ := Subtype.ext <| by ext x; rfl
  map_lie' {X Y} := Subtype.ext <| _root_.LinearMap.ext fun x ↦ by
    change ((X : Module.End K _) ((Y : Module.End K _) (orthoProjSpan B hv x)) -
        (Y : Module.End K _) ((X : Module.End K _) (orthoProjSpan B hv x))).1 =
      ((X : Module.End K _) (orthoProjSpan B hv ((Y : Module.End K _) (orthoProjSpan B hv x)).1) -
        (Y : Module.End K _) (orthoProjSpan B hv ((X : Module.End K _) (orthoProjSpan B hv x)).1)).1
    rw [orthoProjSpan_apply_mem, orthoProjSpan_apply_mem]

@[simp]
theorem extendOrthogonalLieHom_apply_mem (B : BilinForm K V) (hB : B.IsSymm) {v : V}
    (hv : B v v ≠ 0) (X : skewAdjointLieSubalgebra (B.restrict (B.orthogonal (K ∙ v))))
    (x : B.orthogonal (K ∙ v)) :
    ((extendOrthogonalLieHom B hB hv X : skewAdjointLieSubalgebra B) : Module.End K V) x.1 =
      ((X : Module.End K _) x).1 := by
  change ((X : Module.End K _) (orthoProjSpan B hv x.1)).1 = _; rw [orthoProjSpan_apply_mem]

@[simp]
theorem extendOrthogonalLieHom_apply_self (B : BilinForm K V) (hB : B.IsSymm) {v : V}
    (hv : B v v ≠ 0) (X : skewAdjointLieSubalgebra (B.restrict (B.orthogonal (K ∙ v)))) :
    ((extendOrthogonalLieHom B hB hv X : skewAdjointLieSubalgebra B) : Module.End K V) v = 0 := by
  change ((X : Module.End K _) (orthoProjSpan B hv v)).1 = 0
  rw [show orthoProjSpan B hv v = 0 from Subtype.ext (by simp [orthoProjSpan, div_self hv]),
    map_zero, ZeroMemClass.coe_zero]

/-- The image of `extendOrthogonalLieHom` is precisely `orthogonalStabilizer B v`. -/
theorem range_extendOrthogonalLieHom_eq_orthogonalStabilizer (B : BilinForm K V) (hB : B.IsSymm)
    {v : V} (hv : B v v ≠ 0) :
    (extendOrthogonalLieHom B hB hv).range = orthogonalStabilizer B v := by
  ext X; simp only [LieHom.mem_range, mem_orthogonalStabilizer_iff]
  refine ⟨fun ⟨Y, hY⟩ ↦ hY ▸ extendOrthogonalLieHom_apply_self B hB hv Y, fun hXv ↦ ?_⟩
  let V' := B.orthogonal (K ∙ v)
  have hinv : ∀ x : V', (X : Module.End K V) x.1 ∈ V' := fun x ↦ mem_ortho_span_iff.mpr <| by
    rw [hB.eq, skewAdjointLieSubalgebra.apply_left X, hB.eq, hXv, map_zero,
      _root_.LinearMap.zero_apply, neg_zero]
  let f' : Module.End K V' := ((X : Module.End K V).comp V'.subtype).codRestrict V' hinv
  have hf'_mem : f' ∈ skewAdjointLieSubalgebra (B.restrict V') := by
    change f' ∈ (B.restrict V').skewAdjointSubmodule
    rw [_root_.LinearMap.mem_skewAdjointSubmodule]
    intro a b
    simp only [_root_.LinearMap.BilinForm.restrict_apply, Pi.neg_apply, map_neg]
    exact skewAdjointLieSubalgebra.apply_left X a.1 b.1
  refine ⟨⟨f', hf'_mem⟩, Subtype.ext <| _root_.LinearMap.ext fun z ↦ ?_⟩
  change (f' (orthoProjSpan B hv z)).1 = (X : Module.End K V) z
  conv_rhs => rw [show z = (B v z / B v v) • v + (orthoProjSpan B hv z).1 by simp [orthoProjSpan]]
  simp only [map_add, map_smul, hXv, smul_zero, zero_add]; rfl

end FieldMaps

end SkewAdjointBaseChange

/-! ### Rational generation of `𝔰𝔬(V, B)` and anisotropic-stabilizer corollary -/

section RationalGeneration

section AutHelpers

variable {K Ω V : Type*} [Field K] [Field Ω] [Algebra K Ω] [AddCommGroup V] [Module K V]

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem tensorMap_algEquiv_mem_ortho_scalarAutMap {B : BilinForm K V}
    (σ : Ω ≃ₐ[K] Ω) {W : Submodule Ω (Ω ⊗[K] V)} {x : Ω ⊗[K] V}
    (hx : x ∈ (B.baseChange Ω).orthogonal W) :
    TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈
      (B.baseChange Ω).orthogonal (scalarAutMap σ W) := by
  rw [mem_orthogonal_iff]; rintro _ ⟨w, hw, rfl⟩
  rw [baseChange_tensorMap_algEquiv B σ, (mem_orthogonal_iff.mp hx) w hw, map_zero]

private theorem tensorMap_algEquiv_ne_zero (σ : Ω ≃ₐ[K] Ω) {x : Ω ⊗[K] V} (hx : x ≠ 0) :
    TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ≠ 0 := fun h ↦ hx <| by
  simpa [tensorMap_algEquiv_symm_apply] using
    congrArg (TensorProduct.map σ.symm.toLinearMap _root_.LinearMap.id) h

private theorem scalarAutMap_bivector_mem_of_eichler {B : BilinForm K V} (hB : B.IsSymm)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {L : Submodule Ω (Ω ⊗[K] V)}
    {u : Ω ⊗[K] V} (hu : B.baseChange Ω u u = 0)
    (hEich : eichlerRadical (B.baseChange Ω) (isSymm_baseChange Ω hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra Ω B g) (σ : Ω ≃ₐ[K] Ω) {y : Ω ⊗[K] V}
    (hy : y ∈ (B.baseChange Ω).orthogonal
      (scalarAutMap σ L ⊔ Ω ∙ TensorProduct.map σ.toLinearMap _root_.LinearMap.id u)) :
    bivectorLie (B.baseChange Ω) (isSymm_baseChange Ω hB)
        (TensorProduct.map σ.toLinearMap _root_.LinearMap.id u) y ∈
      skewAdjointBaseChangeSubalgebra Ω B g := by
  let y₀ := TensorProduct.map σ.symm.toLinearMap _root_.LinearMap.id y
  have hy₀ : y₀ ∈ (B.baseChange Ω).orthogonal (L ⊔ Ω ∙ u) := mem_ortho_sup_iff.mpr
    ⟨mem_orthogonal_iff.mpr fun l hl ↦ by
      have h0 := (mem_orthogonal_iff.mp (mem_ortho_sup_iff.mp hy).1) _ ⟨l, hl, rfl⟩
      rw [← tensorMap_algEquiv_apply_symm σ y, baseChange_tensorMap_algEquiv B σ] at h0
      exact σ.injective (by simpa [y₀] using h0),
     mem_ortho_span_iff.mpr <| by
      have h0 := mem_ortho_span_iff.mp (mem_ortho_sup_iff.mp hy).2
      rw [← tensorMap_algEquiv_apply_symm σ y, baseChange_tensorMap_algEquiv B σ] at h0
      exact σ.injective (by simpa [y₀] using h0)⟩
  simpa [y₀, tensorMap_algEquiv_apply_symm] using
    bivectorLie_tensorMap_mem_skewAdjointBaseChangeSubalgebra hB g σ
      (hEich (bivectorLie_mem_eichlerRadical (B.baseChange Ω)
        (isSymm_baseChange Ω hB) L u hu hy₀))

private theorem pull_stabilizer_baseChange {B : BilinForm K V} (hB : B.IsSymm)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {v : V} (hv : B v v ≠ 0)
    {Z : skewAdjointLieSubalgebra (B.baseChange Ω)}
    (hZ : Z ∈ skewAdjointBaseChangeSubalgebra Ω B (g ⊓ orthogonalStabilizer B v)) :
    let V' := B.orthogonal (K ∙ v)
    let ι : Ω ⊗[K] V' →ₗ[Ω] Ω ⊗[K] V := TensorProduct.AlgebraTensorModule.lTensor Ω Ω V'.subtype
    ∃ Z' ∈ _root_.LieSubalgebra.lieSpan Ω (Module.End Ω (Ω ⊗[K] V'))
        (Set.range fun f : (g.comap (extendOrthogonalLieHom B hB hv)).map
            (skewAdjointLieSubalgebra (B.restrict V')).incl ↦
          (f : Module.End K V').baseChange Ω),
      (Z : Module.End Ω (Ω ⊗[K] V)) ∘ₗ ι = ι ∘ₗ Z' := by
  intro V' ι; set φ := extendOrthogonalLieHom B hB hv
  let target := _root_.LieSubalgebra.lieSpan Ω (Module.End Ω (Ω ⊗[K] V'))
    (Set.range fun f : (g.comap φ).map (skewAdjointLieSubalgebra (B.restrict V')).incl ↦
      (f : Module.End K V').baseChange Ω)
  let S : LieSubalgebra Ω (Module.End Ω (Ω ⊗[K] V)) :=
    { toSubmodule :=
        { carrier := {T | ∃ T' ∈ target, T ∘ₗ ι = ι ∘ₗ T'}
          add_mem' := fun {T₁ T₂} ⟨T₁', h1, he1⟩ ⟨T₂', h2, he2⟩ ↦
            ⟨T₁' + T₂', target.add_mem h1 h2, _root_.LinearMap.ext fun x ↦ by
              have h1x : T₁ (ι x) = ι (T₁' x) := DFunLike.congr_fun he1 x
              have h2x : T₂ (ι x) = ι (T₂' x) := DFunLike.congr_fun he2 x
              simp only [_root_.LinearMap.comp_apply, _root_.LinearMap.add_apply, map_add,
                h1x, h2x]⟩
          zero_mem' := ⟨0, target.zero_mem, _root_.LinearMap.ext fun _ ↦ by simp⟩
          smul_mem' := fun c {T} ⟨T', hT', he⟩ ↦
            ⟨c • T', target.smul_mem c hT', _root_.LinearMap.ext fun x ↦ by
              have hx : T (ι x) = ι (T' x) := DFunLike.congr_fun he x
              simp only [_root_.LinearMap.comp_apply, _root_.LinearMap.smul_apply, map_smul, hx]⟩ }
      lie_mem' := fun {T₁ T₂} ⟨T₁', h1, he1⟩ ⟨T₂', h2, he2⟩ ↦
        ⟨⁅T₁', T₂'⁆, target.lie_mem h1 h2, _root_.LinearMap.ext fun x ↦ by
          change T₁ (T₂ (ι x)) - T₂ (T₁ (ι x)) = ι (T₁' (T₂' x) - T₂' (T₁' x))
          have h1x : ∀ z, T₁ (ι z) = ι (T₁' z) := DFunLike.congr_fun he1
          have h2x : ∀ z, T₂ (ι z) = ι (T₂' z) := DFunLike.congr_fun he2
          rw [h2x, h1x, h1x, h2x, map_sub]⟩ }
  exact (_root_.LieSubalgebra.lieSpan_le (K := S)).mpr (by
    rintro _ ⟨⟨_, X, ⟨hXg, hXv⟩, rfl⟩, rfl⟩
    obtain ⟨X', rfl⟩ : X ∈ φ.range :=
      range_extendOrthogonalLieHom_eq_orthogonalStabilizer B hB hv ▸ hXv
    exact ⟨(X' : Module.End K V').baseChange Ω,
      _root_.LieSubalgebra.subset_lieSpan ⟨⟨X'.1, X', hXg, rfl⟩, rfl⟩, by ext w; simp [ι, φ]⟩) hZ

private theorem eichlerRadical_reduce_codim2 [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 7 ≤ finrank K V)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {L : Submodule Ω (Ω ⊗[K] V)}
    {u v : Ω ⊗[K] V} (hL2 : finrank Ω L = 2)
    (hL2_nd : ((B.baseChange Ω).restrict L).Nondegenerate)
    (hu_orth : u ∈ (B.baseChange Ω).orthogonal L) (hu0 : u ≠ 0) (hu : B.baseChange Ω u u = 0)
    (hEich : eichlerRadical (B.baseChange Ω) (isSymm_baseChange Ω hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra Ω B g)
    (hv_orth : v ∈ (B.baseChange Ω).orthogonal (Ω ∙ u))
    (hv_not : v ∉ (B.baseChange Ω).orthogonal (L ⊔ Ω ∙ u))
    (hv_mem : bivectorLie (B.baseChange Ω) (isSymm_baseChange Ω hB) u v ∈
      skewAdjointBaseChangeSubalgebra Ω B g) :
    ∃ L' : Submodule Ω (Ω ⊗[K] V), finrank Ω L' = 1 ∧
      eichlerRadical (B.baseChange Ω) (isSymm_baseChange Ω hB) L' u hu ≤
        skewAdjointBaseChangeSubalgebra Ω B g := by
  have hBΩ := isSymm_baseChange Ω hB; have hndΩ := hnd.baseChange Ω
  have hfinΩ : finrank Ω (Ω ⊗[K] V) = finrank K V := Module.finrank_baseChange
  set L' := L ⊓ (B.baseChange Ω).orthogonal (Ω ∙ v)
  have hv_not_L : ¬ L ≤ (B.baseChange Ω).orthogonal (Ω ∙ v) := fun hle ↦ hv_not <|
    mem_ortho_sup_iff.mpr ⟨fun l hl ↦ by rw [hBΩ.eq]; exact mem_ortho_span_iff.mp (hle hl), hv_orth⟩
  have hL'_dim : finrank Ω L' = 1 := by
    have hlt : finrank Ω L' < finrank Ω L := _root_.Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_left fun (h : L' = L) ↦ hv_not_L (h ▸ inf_le_right))
    have hinf : finrank Ω L + finrank Ω ((B.baseChange Ω).orthogonal (Ω ∙ v)) ≤
        finrank Ω (Ω ⊗[K] V) + finrank Ω L' :=
      finrank_inf_ge L ((B.baseChange Ω).orthogonal (Ω ∙ v))
    have := (B.baseChange Ω).finrank_orthogonal hndΩ (Ω ∙ v)
    have := finrank_span_singleton_le (K := Ω) v; omega
  have hu_not_L : u ∉ L := fun h ↦ hu0 <| (_root_.Submodule.mem_bot Ω).mp <|
    ((B.baseChange Ω).isCompl_orthogonal_of_restrict_nondegenerate hBΩ.isRefl
      hL2_nd).disjoint.eq_bot ▸ _root_.Submodule.mem_inf.mpr ⟨h, hu_orth⟩
  have hW'_eq : (B.baseChange Ω).orthogonal (L ⊔ Ω ∙ u) ⊔ Ω ∙ v =
      (B.baseChange Ω).orthogonal (L' ⊔ Ω ∙ u) := by
    refine _root_.Submodule.eq_of_le_of_finrank_eq
      (sup_le ((B.baseChange Ω).orthogonal_le (sup_le_sup inf_le_left le_rfl))
        (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_ortho_sup_iff.mpr
          ⟨fun l hl ↦ by rw [hBΩ.eq]; exact mem_ortho_span_iff.mp hl.2, hv_orth⟩)))) ?_
    have := finrank_orthogonal_sup_span_eq hndΩ hu0 hu_not_L
    have := finrank_orthogonal_sup_span_eq hndΩ hu0 (fun (h : u ∈ L') ↦ hu_not_L h.1)
    have hsup := _root_.Submodule.finrank_sup_add_finrank_inf_eq
      ((B.baseChange Ω).orthogonal (L ⊔ Ω ∙ u)) (Ω ∙ v)
    rw [(disjoint_span_singleton_of_notMem hv_not).symm.eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun (h : v = 0) ↦ hv_not (h ▸ _root_.Submodule.zero_mem _))] at hsup
    omega
  refine ⟨L', hL'_dim, fun X hX ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := (mem_eichlerRadical_iff (B.baseChange Ω) hBΩ L' u hu X).mp hX
  rw [← hW'_eq] at hw
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := _root_.Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hw₂
  rw [bivectorLie_add_right (B.baseChange Ω) hBΩ, bivectorLie_smul_right (B.baseChange Ω) hBΩ]
  exact _root_.LieSubalgebra.add_mem _
    (hEich (bivectorLie_mem_eichlerRadical (B.baseChange Ω) hBΩ L u hu hw₁))
    (_root_.LieSubalgebra.smul_mem _ c hv_mem)

end AutHelpers

section MainTheorems

variable {K Ω V : Type*} [Field K] [PerfectField K] [Invertible (2 : K)]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [AddCommGroup V] [Module K V]

/-- **Unipotent bivector generation of `𝔰𝔬(V, B)`**: over a perfect field `K` (`2` invertible)
and algebraically closed `Ω / K`, let `(V, B)` be symmetric nondegenerate, `L ≤ Ω ⊗[K] V`, and
`u ∈ L^⊥ \ {0}` isotropic with `u^⊥` avoiding nonzero `K`-rational vectors. If `g ≤ 𝔰𝔬(V, B)`
satisfies `r_{B_Ω}(L, u) ≤ g_Ω` and `(L = ⊥, dim V ≥ 5)`, `(dim L = 1, nd, dim V ≥ 6)`, or
`(dim L = 2, nd, dim V ≥ 7)`, then `g = ⊤`. -/
theorem eq_top_of_eichlerRadical_le_baseChange [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {L : Submodule Ω (Ω ⊗[K] V)}
    {u : Ω ⊗[K] V} (hu_orth : u ∈ (B.baseChange Ω).orthogonal L) (hu0 : u ≠ 0)
    (hu : B.baseChange Ω u u = 0)
    (hno : (((B.baseChange Ω).orthogonal (Ω ∙ u)).restrictScalars K).comap
      (TensorProduct.mk K Ω V 1) = ⊥)
    (hEich : eichlerRadical (B.baseChange Ω) (isSymm_baseChange Ω hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra Ω B g)
    (hdim : (L = ⊥ ∧ 5 ≤ finrank K V) ∨
      (finrank Ω L = 1 ∧ ((B.baseChange Ω).restrict L).Nondegenerate ∧ 6 ≤ finrank K V) ∨
      (finrank Ω L = 2 ∧ ((B.baseChange Ω).restrict L).Nondegenerate ∧ 7 ≤ finrank K V)) :
    g = ⊤ := by
  let _ : Invertible (2 : Ω) := ⟨algebraMap K Ω (⅟(2 : K)),
    by rw [← map_ofNat (algebraMap K Ω) 2, ← map_mul, invOf_mul_self, map_one],
    by rw [← map_ofNat (algebraMap K Ω) 2, ← map_mul, mul_invOf_self, map_one]⟩
  have hBΩ := isSymm_baseChange Ω hB; have hndΩ := hnd.baseChange Ω
  have hfinΩ : finrank Ω (Ω ⊗[K] V) = finrank K V := Module.finrank_baseChange
  let act (σ : Ω ≃ₐ[K] Ω) := TensorProduct.map σ.toLinearMap (_root_.LinearMap.id : V →ₗ[K] V)
  have hspan : _root_.Submodule.span Ω (Set.range fun σ : Ω ≃ₐ[K] Ω ↦ act σ u) = ⊤ :=
    span_algEquiv_orbit_eq_top_of_orthogonal_comap_eq_bot hnd
      fun v hv ↦ (_root_.Submodule.eq_bot_iff _).mp hno v hv
  apply eq_top_of_skewAdjointBaseChangeSubalgebra_eq_top (L := Ω)
  apply eq_top_of_span_eq_top_of_forall_bivectorLie_mem hBΩ hndΩ hspan
  rcases hdim with ⟨hL0, hd5⟩ | ⟨hL1, hL1_nd, hd6⟩ | ⟨hL2, hL2_nd, hd7⟩
  · rintro _ ⟨σ₁, rfl⟩ _ ⟨σ₂, rfl⟩
    have hhor : ∀ σ : Ω ≃ₐ[K] Ω, ∀ y ∈ (B.baseChange Ω).orthogonal (Ω ∙ act σ u),
        bivectorLie (B.baseChange Ω) hBΩ (act σ u) y ∈ skewAdjointBaseChangeSubalgebra Ω B g :=
      fun σ y hy ↦ scalarAutMap_bivector_mem_of_eichler hB hu hEich σ (by
        have hLbot : scalarAutMap σ L = ⊥ := by
          rw [hL0]; ext z; simp only [mem_scalarAutMap_iff, _root_.Submodule.mem_bot]
          exact ⟨fun hz ↦ by
            simpa [act, tensorMap_algEquiv_apply_symm] using congrArg (act σ) hz,
            fun hz ↦ by simp [hz]⟩
        simpa [hLbot] using hy)
    exact bivectorLie_mem_of_forall_mem_orthogonal hBΩ hndΩ (by omega)
      (hhor σ₁) (hhor σ₂)
  · rintro _ ⟨σ₁, rfl⟩ _ ⟨σ₂, rfl⟩
    exact bivectorLie_mem_of_finrank_eq_one_nondegenerate hBΩ hndΩ (by omega)
      (by rw [finrank_scalarAutMap, hL1])
      (nondegenerate_restrict_scalarAutMap hB σ₁ hL1_nd)
      (by rw [finrank_scalarAutMap, hL1])
      (tensorMap_algEquiv_mem_ortho_scalarAutMap σ₁ hu_orth) (tensorMap_algEquiv_ne_zero σ₁ hu0)
      (by rw [baseChange_tensorMap_algEquiv, hu, map_zero])
      (fun _ hy ↦ scalarAutMap_bivector_mem_of_eichler hB hu hEich σ₁ hy)
      (fun _ hy ↦ scalarAutMap_bivector_mem_of_eichler hB hu hEich σ₂ hy)
  · by_cases hall : ∀ σ₁ σ₂ : Ω ≃ₐ[K] Ω,
        bivectorLie (B.baseChange Ω) hBΩ (act σ₁ u) (act σ₂ u) ∈
          skewAdjointBaseChangeSubalgebra Ω B g
    · rintro _ ⟨σ₁, rfl⟩ _ ⟨σ₂, rfl⟩; exact hall σ₁ σ₂
    · push Not at hall; obtain ⟨σ₁, σ₂, hnot⟩ := hall
      set u₂ := act σ₂ u; set L₂ := scalarAutMap σ₂ L
      have hu₂ : B.baseChange Ω u₂ u₂ = 0 := by rw [baseChange_tensorMap_algEquiv, hu, map_zero]
      obtain ⟨v, hv_orth, hv_not, hv_mem⟩ :=
        (bivectorLie_mem_or_exists_mem_orthogonal_notMem_of_finrank_eq_two
          hBΩ hndΩ (by omega) (by rw [finrank_scalarAutMap, hL2])
          (nondegenerate_restrict_scalarAutMap hB σ₁ hL2_nd)
          (by rw [finrank_scalarAutMap, hL2])
          (nondegenerate_restrict_scalarAutMap hB σ₂ hL2_nd)
          (tensorMap_algEquiv_mem_ortho_scalarAutMap σ₁ hu_orth)
          (tensorMap_algEquiv_ne_zero σ₁ hu0)
          (by rw [baseChange_tensorMap_algEquiv, hu, map_zero])
          (tensorMap_algEquiv_mem_ortho_scalarAutMap σ₂ hu_orth)
          (tensorMap_algEquiv_ne_zero σ₂ hu0)
          (fun _ hy ↦ scalarAutMap_bivector_mem_of_eichler hB hu hEich σ₁ hy)
          (fun _ hy ↦ scalarAutMap_bivector_mem_of_eichler hB hu hEich σ₂ hy)).resolve_left hnot
      obtain ⟨L₂', hL₂'_dim, hEich'⟩ := eichlerRadical_reduce_codim2 hB hnd hd7
        (by rw [finrank_scalarAutMap, hL2])
        (nondegenerate_restrict_scalarAutMap hB σ₂ hL2_nd)
        (tensorMap_algEquiv_mem_ortho_scalarAutMap σ₂ hu_orth)
        (tensorMap_algEquiv_ne_zero σ₂ hu0) hu₂
        (fun X hX ↦ by
          obtain ⟨w, hw, rfl⟩ := (mem_eichlerRadical_iff (B.baseChange Ω) hBΩ L₂ u₂ hu₂ X).mp hX
          exact scalarAutMap_bivector_mem_of_eichler hB hu hEich σ₂ hw)
        hv_orth hv_not hv_mem
      rintro _ ⟨τ₁, rfl⟩ _ ⟨τ₂, rfl⟩; dsimp only
      have hρ : ∀ τ : Ω ≃ₐ[K] Ω, act (σ₂.symm.trans τ) u₂ = act τ u := fun τ ↦ by
        rw [show act (σ₂.symm.trans τ) = (act τ).comp (act σ₂.symm) by ext a v; rfl,
          _root_.LinearMap.comp_apply]
        exact congrArg (act τ) (tensorMap_algEquiv_symm_apply σ₂ u)
      rw [← hρ τ₁, ← hρ τ₂]
      exact bivectorLie_mem_of_finrank_le_one hBΩ hndΩ (by omega)
        (by rw [finrank_scalarAutMap, hL₂'_dim])
        (by rw [finrank_scalarAutMap, hL₂'_dim])
        (tensorMap_algEquiv_ne_zero _ (tensorMap_algEquiv_ne_zero σ₂ hu0))
        (by rw [baseChange_tensorMap_algEquiv, hu₂, map_zero])
        (fun _ hy ↦ scalarAutMap_bivector_mem_of_eichler hB hu₂ hEich' (σ₂.symm.trans τ₁) hy)
        (fun _ hy ↦ scalarAutMap_bivector_mem_of_eichler hB hu₂ hEich' (σ₂.symm.trans τ₂) hy)

/-- **Anisotropic-vector stabilizer generation**: for symmetric nondegenerate `(V, B)` of
dimension `≥ 7`, anisotropic `v ∈ V`, nondegenerate `2`-plane `L ∋ 1 ⊗ₜ v`, and isotropic
`u ∈ L^⊥ \ {0}` with `(Ω ∙ u + Ω ∙ (1 ⊗ₜ v))^⊥` avoiding nonzero `K`-rational vectors,
`r_{B_Ω}(L, u) ≤ g_Ω` implies `orthogonalStabilizer B v ≤ g`. -/
theorem orthogonalStabilizer_le_of_eichlerRadical_le_baseChange [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 7 ≤ finrank K V)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {v : V} (hv : B v v ≠ 0)
    {L : Submodule Ω (Ω ⊗[K] V)} (hL_dim : finrank Ω L = 2)
    (hL_nd : ((B.baseChange Ω).restrict L).Nondegenerate) (hvL : (1 : Ω) ⊗ₜ[K] v ∈ L)
    {u : Ω ⊗[K] V} (hu_orth : u ∈ (B.baseChange Ω).orthogonal L) (hu0 : u ≠ 0)
    (hu : B.baseChange Ω u u = 0)
    (hno : (((B.baseChange Ω).orthogonal (Ω ∙ u ⊔ Ω ∙ ((1 : Ω) ⊗ₜ[K] v))).restrictScalars
      K).comap (TensorProduct.mk K Ω V 1) = ⊥)
    (hEich : eichlerRadical (B.baseChange Ω) (isSymm_baseChange Ω hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra Ω B g) : orthogonalStabilizer B v ≤ g := by
  have hBΩ := isSymm_baseChange Ω hB; set V' := B.orthogonal (K ∙ v); set B' := B.restrict V'
  have hB' : B'.IsSymm := ⟨fun a b ↦ hB.eq a.1 b.1⟩
  have hnd' := B.restrict_nondegenerate_orthogonal_spanSingleton hnd hB.isRefl hv
  have hd' : 6 ≤ finrank K V' := by
    rw [B.finrank_orthogonal hnd, finrank_span_singleton (fun h ↦ hv (by simp [h]))]; omega
  let ι : Ω ⊗[K] V' →ₗ[Ω] Ω ⊗[K] V := TensorProduct.AlgebraTensorModule.lTensor Ω Ω V'.subtype
  have hι_inj : Function.Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap V'.subtype Subtype.val_injective
  have hι_bilin : ∀ x y : Ω ⊗[K] V',
      B.baseChange Ω (ι x) (ι y) = B'.baseChange Ω x y := fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul _ _ => induction y using TensorProduct.inductionOn with
      | tmul _ _ => simp [ι, B']
      | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | add _ _ hx₁ hx₂ => simp only [map_add, _root_.LinearMap.add_apply, hx₁, hx₂]
  have hι_range : _root_.LinearMap.range ι =
      (B.baseChange Ω).orthogonal (Ω ∙ ((1 : Ω) ⊗ₜ[K] v)) := by
    change V'.baseChange Ω = _
    rw [← orthogonal_baseChange Ω B, _root_.Submodule.baseChange_span, Set.image_singleton,
      TensorProduct.mk_apply]
  obtain ⟨u', hu'⟩ : u ∈ _root_.LinearMap.range ι := hι_range.symm ▸ (B.baseChange Ω).orthogonal_le
    (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)) hu_orth
  set L'₀ := L ⊓ (B.baseChange Ω).orthogonal (Ω ∙ ((1 : Ω) ⊗ₜ[K] v)); set L' := L'₀.comap ι
  have hL'_map : L'.map ι = L'₀ := by
    rw [_root_.Submodule.map_comap_eq, hι_range, inf_eq_right.mpr inf_le_right]
  have hv_aniso : B.baseChange Ω ((1 : Ω) ⊗ₜ[K] v) ((1 : Ω) ⊗ₜ[K] v) ≠ 0 := by
    simp only [_root_.LinearMap.BilinForm.baseChange_tmul, one_mul,
      ← Algebra.algebraMap_eq_smul_one]
    simpa using (FaithfulSMul.algebraMap_injective K Ω).ne hv
  have hL_decomp : L = (Ω ∙ ((1 : Ω) ⊗ₜ[K] v)) ⊔ L'₀ := by
    refine le_antisymm (fun x hx ↦ ?_)
      (sup_le (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)) inf_le_left)
    let c := B.baseChange Ω ((1 : Ω) ⊗ₜ[K] v) x /
      B.baseChange Ω ((1 : Ω) ⊗ₜ[K] v) ((1 : Ω) ⊗ₜ[K] v)
    exact (by abel : x = c • ((1 : Ω) ⊗ₜ[K] v) + (x - c • ((1 : Ω) ⊗ₜ[K] v))) ▸
      _root_.Submodule.add_mem_sup
        (_root_.Submodule.smul_mem _ c (_root_.Submodule.mem_span_singleton_self _))
        ⟨L.sub_mem hx (L.smul_mem c hvL), mem_ortho_span_iff.mpr (by
          rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv_aniso, sub_self])⟩
  have hL'_dim : finrank Ω L' = 1 := by
    have : finrank Ω L' = finrank Ω L'₀ := by
      rw [← hL'_map]; exact (_root_.Submodule.equivMapOfInjective ι hι_inj L').finrank_eq
    have hsup := _root_.Submodule.finrank_sup_add_finrank_inf_eq (Ω ∙ ((1 : Ω) ⊗ₜ[K] v)) L'₀
    have hdisj : Disjoint (Ω ∙ ((1 : Ω) ⊗ₜ[K] v)) L'₀ :=
      disjoint_span_singleton_of_notMem fun h ↦ hv_aniso (mem_ortho_span_iff.mp h.2)
    rw [← hL_decomp, hdisj.eq_bot, finrank_bot, add_zero, hL_dim,
      finrank_span_singleton (fun h ↦ hv_aniso (by simp [h]))] at hsup; omega
  have hL'_symm : ((B'.baseChange Ω).restrict L').IsSymm :=
    ⟨fun a b ↦ (isSymm_baseChange Ω hB').eq a.1 b.1⟩
  have hL'_nd : ((B'.baseChange Ω).restrict L').Nondegenerate := by
    refine nondegenerate_of_symm_left hL'_symm ?_
    rintro ⟨x, hxL, hxo⟩ h
    apply Subtype.ext; apply hι_inj
    change ι x = ι 0; rw [map_zero]
    exact congrArg Subtype.val (hL_nd.1 ⟨ι x, hxL⟩ fun ⟨y, hyL⟩ ↦ by
      rw [hL_decomp] at hyL; obtain ⟨a, ha, b, hb, rfl⟩ := _root_.Submodule.mem_sup.mp hyL
      obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp ha
      obtain ⟨b', hb', rfl⟩ : b ∈ L'.map ι := hL'_map.symm ▸ hb
      have hxv : B.baseChange Ω (ι x) ((1 : Ω) ⊗ₜ[K] v) = 0 := by
        rw [hBΩ.eq]; exact mem_ortho_span_iff.mp hxo
      have hxb : B.baseChange Ω (ι x) (ι b') = 0 := by rw [hι_bilin]; exact h ⟨b', hb'⟩
      simp [hxv, hxb])
  have hu'_orth : u' ∈ (B'.baseChange Ω).orthogonal L' := mem_orthogonal_iff.mpr fun z hz ↦ by
    rw [← hι_bilin, hu']; exact (mem_orthogonal_iff.mp hu_orth) (ι z) hz.1
  have hu'0 : u' ≠ 0 := fun h ↦ hu0 (by rw [← hu', h, map_zero])
  have hu'iso : B'.baseChange Ω u' u' = 0 := by rw [← hι_bilin, hu', hu]
  have hno' : (((B'.baseChange Ω).orthogonal (Ω ∙ u')).restrictScalars K).comap
      (TensorProduct.mk K Ω V' 1) = ⊥ := by
    rw [_root_.Submodule.eq_bot_iff]; intro w hw
    have hwu : B.baseChange Ω u ((1 : Ω) ⊗ₜ[K] w.1) = 0 := by
      rw [← hu', show (1 : Ω) ⊗ₜ[K] w.1 = ι (1 ⊗ₜ[K] w) from rfl, hι_bilin]
      exact mem_ortho_span_iff.mp hw
    exact Subtype.ext ((_root_.Submodule.eq_bot_iff _).mp hno w.1 (mem_ortho_sup_iff.mpr
      ⟨mem_ortho_span_iff.mpr hwu, mem_ortho_span_iff.mpr (by simp [mem_ortho_span_iff.mp w.2])⟩))
  set g' := g.comap (extendOrthogonalLieHom B hB hv)
  have hEich' : eichlerRadical (B'.baseChange Ω) (isSymm_baseChange Ω hB') L' u' hu'iso ≤
      skewAdjointBaseChangeSubalgebra Ω B' g' := by
    intro X hX
    obtain ⟨w', hw', rfl⟩ :=
      (mem_eichlerRadical_iff (B'.baseChange Ω) (isSymm_baseChange Ω hB') L' u' hu'iso X).mp hX
    have hιw'_orth : ι w' ∈ (B.baseChange Ω).orthogonal (L ⊔ Ω ∙ u) := mem_ortho_sup_iff.mpr
      ⟨by rw [hL_decomp]; exact mem_ortho_sup_iff.mpr ⟨hι_range ▸ ⟨w', rfl⟩,
            mem_orthogonal_iff.mpr fun b hb ↦ by
              obtain ⟨b', hb', rfl⟩ : b ∈ L'.map ι := hL'_map.symm ▸ hb
              rw [hι_bilin]; exact (mem_orthogonal_iff.mp (mem_ortho_sup_iff.mp hw').1) b' hb'⟩,
       mem_ortho_span_iff.mpr (by
         rw [← hu', hι_bilin]; exact mem_ortho_span_iff.mp (mem_ortho_sup_iff.mp hw').2)⟩
    have hX_ann : (bivectorLie (B.baseChange Ω) hBΩ u (ι w') : Module.End Ω (Ω ⊗[K] V))
        ((1 : Ω) ⊗ₜ[K] v) = 0 := by
      have hw'_orth : ι w' ∈ (B.baseChange Ω).orthogonal (Ω ∙ ((1 : Ω) ⊗ₜ[K] v)) :=
        hι_range ▸ _root_.LinearMap.mem_range_self ι w'
      have hu_orth_v : u ∈ (B.baseChange Ω).orthogonal (Ω ∙ ((1 : Ω) ⊗ₜ[K] v)) :=
        hι_range ▸ (⟨u', hu'⟩ : u ∈ _root_.LinearMap.range ι)
      simp [mem_ortho_span_iff.mp hw'_orth, mem_ortho_span_iff.mp hu_orth_v]
    obtain ⟨Z', hZ'_mem, hZ'_eq⟩ := pull_stabilizer_baseChange hB hv
      (mem_skewAdjointBaseChangeSubalgebra_inf_stabilizer
        (hEich (bivectorLie_mem_eichlerRadical (B.baseChange Ω) hBΩ L u hu hιw'_orth)) hX_ann)
    have hZ'_is : Z' = (bivectorLie (B'.baseChange Ω) (isSymm_baseChange Ω hB') u' w' :
        Module.End Ω (Ω ⊗[K] V')) := _root_.LinearMap.ext fun x ↦ hι_inj <| by
      have h1 := DFunLike.congr_fun hZ'_eq x
      simp only [_root_.LinearMap.comp_apply, bivectorLie_apply] at h1 ⊢
      rw [← h1, ← hu', map_sub, map_smul, map_smul, hι_bilin, hι_bilin]
    rw [mem_skewAdjointBaseChangeSubalgebra_iff, ← hZ'_is]
    exact hZ'_mem
  have hg'_top : g' = ⊤ := eq_top_of_eichlerRadical_le_baseChange hB' hnd' hu'_orth hu'0
    hu'iso hno' hEich' (Or.inr (Or.inl ⟨hL'_dim, hL'_nd, hd'⟩))
  rw [← range_extendOrthogonalLieHom_eq_orthogonalStabilizer B hB hv]
  rintro _ ⟨X', rfl⟩; exact (hg'_top ▸ trivial : X' ∈ g')

end MainTheorems

section ComplexSpecializations

/-- **Complexification specialization (`ℚ ⊆ ℂ`) of unipotent bivector generation**. -/
theorem eq_top_of_eichlerRadical_le_complexBaseChange {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {B : BilinForm ℚ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {g : LieSubalgebra ℚ (skewAdjointLieSubalgebra B)} {L : Submodule ℂ (ℂ ⊗[ℚ] V)}
    {u : ℂ ⊗[ℚ] V} (hu_orth : u ∈ (B.baseChange ℂ).orthogonal L) (hu0 : u ≠ 0)
    (hu : B.baseChange ℂ u u = 0)
    (hno : (((B.baseChange ℂ).orthogonal (ℂ ∙ u)).restrictScalars ℚ).comap
      (TensorProduct.mk ℚ ℂ V 1) = ⊥)
    (hEich : eichlerRadical (B.baseChange ℂ) (isSymm_baseChange ℂ hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra ℂ B g)
    (hdim : (L = ⊥ ∧ 5 ≤ finrank ℚ V) ∨
      (finrank ℂ L = 1 ∧ ((B.baseChange ℂ).restrict L).Nondegenerate ∧ 6 ≤ finrank ℚ V) ∨
      (finrank ℂ L = 2 ∧ ((B.baseChange ℂ).restrict L).Nondegenerate ∧ 7 ≤ finrank ℚ V)) :
    g = ⊤ := eq_top_of_eichlerRadical_le_baseChange hB hnd hu_orth hu0 hu hno hEich hdim

/-- **Complexification specialization (`ℚ ⊆ ℂ`) of anisotropic-stabilizer generation**. -/
theorem orthogonalStabilizer_le_of_eichlerRadical_le_complexBaseChange {V : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {B : BilinForm ℚ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hd : 7 ≤ finrank ℚ V)
    {g : LieSubalgebra ℚ (skewAdjointLieSubalgebra B)} {v : V} (hv : B v v ≠ 0)
    {L : Submodule ℂ (ℂ ⊗[ℚ] V)} (hL_dim : finrank ℂ L = 2)
    (hL_nd : ((B.baseChange ℂ).restrict L).Nondegenerate) (hvL : (1 : ℂ) ⊗ₜ[ℚ] v ∈ L)
    {u : ℂ ⊗[ℚ] V} (hu_orth : u ∈ (B.baseChange ℂ).orthogonal L) (hu0 : u ≠ 0)
    (hu : B.baseChange ℂ u u = 0)
    (hno : (((B.baseChange ℂ).orthogonal (ℂ ∙ u ⊔ ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] v))).restrictScalars
      ℚ).comap (TensorProduct.mk ℚ ℂ V 1) = ⊥)
    (hEich : eichlerRadical (B.baseChange ℂ) (isSymm_baseChange ℂ hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra ℂ B g) : orthogonalStabilizer B v ≤ g :=
  orthogonalStabilizer_le_of_eichlerRadical_le_baseChange hB hnd hd hv hL_dim hL_nd hvL
    hu_orth hu0 hu hno hEich

end ComplexSpecializations

end RationalGeneration

/-! ### Concrete `[Nontrivial]` witnesses over `ℚ ⊆ ℂ` in dimensions `5`, `6`, and `7` -/

section ConcreteWitnesses

private theorem nondegenerate_dotProductBilin_rat {n : ℕ} :
    (dotProductBilin ℚ ℚ : BilinForm ℚ (Fin n → ℚ)).Nondegenerate :=
  nondegenerate_of_symm_left ⟨fun x y ↦ dotProduct_comm x y⟩ fun x hx ↦ funext fun i ↦ by
    simpa [dotProductBilin] using hx (Pi.single i 1)

private theorem rat_eq_zero_of_add_mul_sqrt {n : ℕ} (hn : ¬ IsSquare n) {a b : ℚ}
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt n = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0; exact (irrational_sqrt_natCast_iff.mpr hn) ⟨-a / b, by
      push_cast; field_simp [Rat.cast_ne_zero.mpr hb0]; linarith⟩
  subst hb; exact ⟨by simpa using h, rfl⟩

private theorem rat_linIndep_1_2_3 {a b c : ℚ}
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hns : ∀ n ∈ ({2, 3, 6} : Finset ℕ), ¬ IsSquare n := by
    intro n hn ⟨k, hk⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3 <;>
      nlinarith
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := rat_eq_zero_of_add_mul_sqrt (hns 2 (by simp))
    (show ((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 : ℚ) : ℝ) + ((2 * a * b : ℚ) : ℝ) * Real.sqrt 2 = 0 by
      push_cast; linear_combination ((a : ℝ) + b * Real.sqrt 2 - c * Real.sqrt 3) * h -
        (b : ℝ) ^ 2 * hsq2 + (c : ℝ) ^ 2 * hsq3)
  have hrat : ∀ n ∈ ({3, 6} : Finset ℕ), ∀ r : ℚ, r ^ 2 = n → False := fun n hn r hr ↦
    (irrational_sqrt_natCast_iff.mpr (hns n (by simp at hn ⊢; tauto))) ⟨|r|, by
      have hsq : ((|r| : ℚ) : ℝ) ^ 2 = (n : ℝ) := by push_cast; rw [sq_abs]; exact_mod_cast hr
      rw [← hsq, Real.sqrt_sq (by positivity)]⟩
  have hc0 : c = 0 := by
    by_contra hc; rcases mul_eq_zero.mp (by linarith [h2] : a * b = 0) with ha | hb
    · exact hrat 6 (by simp) (2 * b / c) (by rw [ha] at h1; field_simp [hc]; norm_num; linarith)
    · exact hrat 3 (by simp) (a / c) (by rw [hb] at h1; field_simp [hc]; norm_num; linarith)
  obtain ⟨ha, hb⟩ := rat_eq_zero_of_add_mul_sqrt (hns 2 (by simp)) (by simpa [hc0] using h)
  exact ⟨ha, hb, hc0⟩

private noncomputable def complexVec {n : ℕ} (z : Fin n → ℂ) : ℂ ⊗[ℚ] (Fin n → ℚ) :=
  ∑ i : Fin n, z i ⊗ₜ[ℚ] Pi.single i (1 : ℚ)

private theorem dotProductBilin_complexVec {n : ℕ} (z w : Fin n → ℂ) :
    _root_.LinearMap.BilinForm.baseChange ℂ (dotProductBilin ℚ ℚ : BilinForm ℚ (Fin n → ℚ))
        (complexVec z) (complexVec w) = ∑ i : Fin n, z i * w i := by
  rw [complexVec, map_sum, _root_.LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexVec, map_sum]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
  · simp [_root_.LinearMap.BilinForm.baseChange_tmul, dotProductBilin, Ne.symm hji]
  · simp [_root_.LinearMap.BilinForm.baseChange_tmul, dotProductBilin]

private theorem dotProductBilin_complexVec_oneTmul {n : ℕ} (z : Fin n → ℂ) (v : Fin n → ℚ) :
    _root_.LinearMap.BilinForm.baseChange ℂ (dotProductBilin ℚ ℚ : BilinForm ℚ (Fin n → ℚ))
        (complexVec z) ((1 : ℂ) ⊗ₜ[ℚ] v) = ∑ i : Fin n, z i * (v i : ℂ) := by
  have hv : (1 : ℂ) ⊗ₜ[ℚ] v = complexVec (fun i ↦ (v i : ℂ)) := by
    conv_lhs => rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : ℚ) from
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, eq_ratCast]
  rw [hv, dotProductBilin_complexVec]

private theorem complexVec_ne_zero {n : ℕ} {z : Fin n → ℂ} (i : Fin n) (hi : z i ≠ 0) :
    complexVec z ≠ 0 := fun h ↦ hi <| by
  have h0 := congrArg (fun x ↦ _root_.LinearMap.BilinForm.baseChange ℂ
    (dotProductBilin ℚ ℚ : BilinForm ℚ (Fin n → ℚ)) x ((1 : ℂ) ⊗ₜ[ℚ] Pi.single i (1 : ℚ))) h
  rw [dotProductBilin_complexVec_oneTmul, map_zero, _root_.LinearMap.zero_apply] at h0
  have hsum : ∑ j : Fin n, z j * (((Pi.single i (1 : ℚ) : Fin n → ℚ) j : ℚ) : ℂ) = z i :=
    (Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, Rat.cast_zero, mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)).trans (by
        rw [Pi.single_eq_same, Rat.cast_one, mul_one])
  exact hsum.symm.trans h0

/-- `[Nontrivial]` dimension-`5` (`ℓ = 0`) witness on `(ℚ⁵, dotProductBilin)`. -/
private theorem eichlerGeneration_fin_five_rat_witness :
    let B : BilinForm ℚ (Fin 5 → ℚ) := dotProductBilin ℚ ℚ
    have hB : B.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
    ∃ u : ℂ ⊗[ℚ] (Fin 5 → ℚ), ∃ hu : B.baseChange ℂ u u = 0, u ≠ 0 ∧
      (((B.baseChange ℂ).orthogonal (ℂ ∙ u)).restrictScalars ℚ).comap
        (TensorProduct.mk ℚ ℂ (Fin 5 → ℚ) 1) = ⊥ ∧
      ∀ g : LieSubalgebra ℚ (skewAdjointLieSubalgebra B),
        eichlerRadical (B.baseChange ℂ) (isSymm_baseChange ℂ hB) ⊥ u hu ≤
          skewAdjointBaseChangeSubalgebra ℂ B g → g = ⊤ := by
  intro B hB
  let z : Fin 5 → ℂ := ![1, (Real.sqrt 2 : ℂ), (Real.sqrt 3 : ℂ), Complex.I,
    Complex.I * (Real.sqrt 5 : ℂ)]
  let u := complexVec z
  have hu : B.baseChange ℂ u u = 0 := by
    rw [dotProductBilin_complexVec, Fin.sum_univ_five]; simp only [z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf
    simp [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt]; norm_num
  have hu0 : u ≠ 0 := complexVec_ne_zero (0 : Fin 5) (by simp [z])
  have hno : (((B.baseChange ℂ).orthogonal (ℂ ∙ u)).restrictScalars ℚ).comap
      (TensorProduct.mk ℚ ℂ (Fin 5 → ℚ) 1) = ⊥ := by
    rw [_root_.Submodule.eq_bot_iff]; intro v hv
    have hsum : ∑ i : Fin 5, z i * (v i : ℂ) = 0 := by
      rw [← dotProductBilin_complexVec_oneTmul]; exact mem_ortho_span_iff.mp hv
    rw [Fin.sum_univ_five] at hsum
    have h012 := rat_linIndep_1_2_3 (a := v 0) (b := v 1) (c := v 2) (by
      have := congrArg Complex.re hsum; simp [z] at this; linarith)
    have h34 := rat_eq_zero_of_add_mul_sqrt (n := 5)
      (by rintro ⟨k, _⟩; rcases Nat.lt_or_ge k 3 with _ | _ <;> nlinarith)
      (show (v 3 : ℝ) + (v 4 : ℝ) * Real.sqrt 5 = 0 by
        have := congrArg Complex.im hsum; simp [z] at this; linarith)
    ext i; fin_cases i
    · exact h012.1
    · exact h012.2.1
    · exact h012.2.2
    · exact h34.1
    · exact h34.2
  exact ⟨u, hu, hu0, hno, fun g hEich ↦ eq_top_of_eichlerRadical_le_complexBaseChange hB
    nondegenerate_dotProductBilin_rat (by simp) hu0 hu hno hEich (Or.inl ⟨rfl, by simp⟩)⟩

/-- `[Nontrivial]` dimension-`6` (`ℓ = 1`) witness on `(ℚ⁶, dotProductBilin)`. -/
private theorem eichlerGeneration_fin_six_rat_witness :
    let B : BilinForm ℚ (Fin 6 → ℚ) := dotProductBilin ℚ ℚ
    have hB : B.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
    ∃ L : Submodule ℂ (ℂ ⊗[ℚ] (Fin 6 → ℚ)), ∃ u : ℂ ⊗[ℚ] (Fin 6 → ℚ),
      ∃ hu : B.baseChange ℂ u u = 0,
      finrank ℂ L = 1 ∧ ((B.baseChange ℂ).restrict L).Nondegenerate ∧
      u ∈ (B.baseChange ℂ).orthogonal L ∧ u ≠ 0 ∧
      (((B.baseChange ℂ).orthogonal (ℂ ∙ u)).restrictScalars ℚ).comap
        (TensorProduct.mk ℚ ℂ (Fin 6 → ℚ) 1) = ⊥ ∧
      ∀ g : LieSubalgebra ℚ (skewAdjointLieSubalgebra B),
        eichlerRadical (B.baseChange ℂ) (isSymm_baseChange ℂ hB) L u hu ≤
          skewAdjointBaseChangeSubalgebra ℂ B g → g = ⊤ := by
  intro B hB
  let z : Fin 6 → ℂ := ![1, (Real.sqrt 2 : ℂ), (Real.sqrt 3 : ℂ),
    Complex.I, Complex.I * (Real.sqrt 2 : ℂ), Complex.I * (Real.sqrt 3 : ℂ)]
  let w : Fin 6 → ℂ := ![(Real.sqrt 2 : ℂ), -1, 0, 0, 0, 0]
  let u := complexVec z; let wv := complexVec w; let L := ℂ ∙ wv
  have hu : B.baseChange ℂ u u = 0 := by
    rw [dotProductBilin_complexVec, Fin.sum_univ_six]; simp only [z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf
    simp [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt]
  have hww : B.baseChange ℂ wv wv = 3 := by
    rw [dotProductBilin_complexVec, Fin.sum_univ_six]; simp only [w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf
    simp [← Complex.ofReal_pow, Real.sq_sqrt]; norm_num
  have hL_dim : finrank ℂ L = 1 := finrank_span_singleton (fun h ↦ by rw [h] at hww; simp at hww)
  have hL_nd : ((B.baseChange ℂ).restrict L).Nondegenerate := by
    rw [(B.baseChange ℂ).restrict_nondegenerate_iff_isCompl_orthogonal
      (isSymm_baseChange ℂ hB).isRefl]
    exact (B.baseChange ℂ).isCompl_span_singleton_orthogonal (by rw [hww]; norm_num)
  have hu_orth : u ∈ (B.baseChange ℂ).orthogonal L := by
    rw [mem_ortho_span_iff, dotProductBilin_complexVec, Fin.sum_univ_six]; simp [w, z]
  have hu0 : u ≠ 0 := complexVec_ne_zero (0 : Fin 6) (by simp [z])
  have hno : (((B.baseChange ℂ).orthogonal (ℂ ∙ u)).restrictScalars ℚ).comap
      (TensorProduct.mk ℚ ℂ (Fin 6 → ℚ) 1) = ⊥ := by
    rw [_root_.Submodule.eq_bot_iff]; intro v hv
    have hsum : ∑ i : Fin 6, z i * (v i : ℂ) = 0 := by
      rw [← dotProductBilin_complexVec_oneTmul]; exact mem_ortho_span_iff.mp hv
    rw [Fin.sum_univ_six] at hsum
    have h012 := rat_linIndep_1_2_3 (a := v 0) (b := v 1) (c := v 2) (by
      have := congrArg Complex.re hsum; simp [z] at this; linarith)
    have h345 := rat_linIndep_1_2_3 (a := v 3) (b := v 4) (c := v 5) (by
      have := congrArg Complex.im hsum; simp [z] at this; linarith)
    ext i; fin_cases i
    · exact h012.1
    · exact h012.2.1
    · exact h012.2.2
    · exact h345.1
    · exact h345.2.1
    · exact h345.2.2
  exact ⟨L, u, hu, hL_dim, hL_nd, hu_orth, hu0, hno, fun g hEich ↦
    eq_top_of_eichlerRadical_le_complexBaseChange hB nondegenerate_dotProductBilin_rat
      hu_orth hu0 hu hno hEich (Or.inr (Or.inl ⟨hL_dim, hL_nd, by simp⟩))⟩

/-- `[Nontrivial]` dimension-`7` (`ℓ = 2`, anisotropic-vector stabilizer) witness on
`(ℚ⁷, dotProductBilin)` for `v = e₆`. -/
private theorem orthogonalStabilizer_fin_seven_rat_witness :
    let B : BilinForm ℚ (Fin 7 → ℚ) := dotProductBilin ℚ ℚ
    have hB : B.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
    let v : Fin 7 → ℚ := Pi.single (6 : Fin 7) 1
    ∃ L : Submodule ℂ (ℂ ⊗[ℚ] (Fin 7 → ℚ)), ∃ u : ℂ ⊗[ℚ] (Fin 7 → ℚ),
      ∃ hu : B.baseChange ℂ u u = 0,
      B v v ≠ 0 ∧ finrank ℂ L = 2 ∧ ((B.baseChange ℂ).restrict L).Nondegenerate ∧
      (1 : ℂ) ⊗ₜ[ℚ] v ∈ L ∧ u ∈ (B.baseChange ℂ).orthogonal L ∧ u ≠ 0 ∧
      (((B.baseChange ℂ).orthogonal (ℂ ∙ u ⊔ ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] v))).restrictScalars
        ℚ).comap (TensorProduct.mk ℚ ℂ (Fin 7 → ℚ) 1) = ⊥ ∧
      ∀ g : LieSubalgebra ℚ (skewAdjointLieSubalgebra B),
        eichlerRadical (B.baseChange ℂ) (isSymm_baseChange ℂ hB) L u hu ≤
          skewAdjointBaseChangeSubalgebra ℂ B g → orthogonalStabilizer B v ≤ g := by
  intro B hB v
  let z : Fin 7 → ℂ := ![1, (Real.sqrt 2 : ℂ), (Real.sqrt 3 : ℂ),
    Complex.I, Complex.I * (Real.sqrt 2 : ℂ), Complex.I * (Real.sqrt 3 : ℂ), 0]
  let w₁ : Fin 7 → ℂ := ![(Real.sqrt 2 : ℂ), -1, 0, 0, 0, 0, 0]
  let u := complexVec z; let v₁ := complexVec w₁
  let v₂ : ℂ ⊗[ℚ] (Fin 7 → ℚ) := (1 : ℂ) ⊗ₜ[ℚ] v; let L := (ℂ ∙ v₁) ⊔ (ℂ ∙ v₂)
  have hvv : B v v ≠ 0 := by simp [B, v, dotProductBilin]
  have hu : B.baseChange ℂ u u = 0 := by
    rw [dotProductBilin_complexVec, Fin.sum_univ_seven]; simp only [z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf
    simp [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt]
  have h11 : B.baseChange ℂ v₁ v₁ ≠ 0 := by
    rw [dotProductBilin_complexVec, Fin.sum_univ_seven]; simp only [w₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf
    simp [← Complex.ofReal_pow, Real.sq_sqrt]; norm_num
  have h22 : B.baseChange ℂ v₂ v₂ ≠ 0 := by simp [v₂, B, v, dotProductBilin]
  have h12 : B.baseChange ℂ v₁ v₂ = 0 := by
    rw [dotProductBilin_complexVec_oneTmul, Fin.sum_univ_seven]; simp [w₁, v]
  have h21 : B.baseChange ℂ v₂ v₁ = 0 := by rw [(isSymm_baseChange ℂ hB).eq, h12]
  have hL_dim : finrank ℂ L = 2 := by
    have hdj : Disjoint (ℂ ∙ v₁) (ℂ ∙ v₂) := (disjoint_span_singleton_of_notMem fun h ↦ by
      obtain ⟨c, hc⟩ := _root_.Submodule.mem_span_singleton.mp h
      have := congrArg (B.baseChange ℂ v₂) hc; simp [h21] at this; exact h22 this.symm).symm
    have hsup := _root_.Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ v₁) (ℂ ∙ v₂)
    rw [hdj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (fun h ↦ h11 (by simp [h])),
      finrank_span_singleton (fun h ↦ h22 (by simp [h]))] at hsup; exact hsup
  have hL_nd : ((B.baseChange ℂ).restrict L).Nondegenerate :=
    nondegenerate_of_symm_left ⟨fun a b ↦ (isSymm_baseChange ℂ hB).eq a.1 b.1⟩ fun ⟨x, hx⟩ h ↦
      Subtype.ext <| by
        obtain ⟨a, ha, b, hb, rfl⟩ := _root_.Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp ha
        obtain ⟨d, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hb
        have h1 := h ⟨v₁, _root_.Submodule.mem_sup_left
          (_root_.Submodule.mem_span_singleton_self v₁)⟩
        have h2 := h ⟨v₂, _root_.Submodule.mem_sup_right
          (_root_.Submodule.mem_span_singleton_self v₂)⟩
        simp [(mul_eq_zero.mp (by simpa [h21] using h1)).resolve_right h11,
          (mul_eq_zero.mp (by simpa [h12] using h2)).resolve_right h22]
  have hvL : v₂ ∈ L := _root_.Submodule.mem_sup_right (_root_.Submodule.mem_span_singleton_self v₂)
  have hu_orth : u ∈ (B.baseChange ℂ).orthogonal L := mem_ortho_sup_iff.mpr
    ⟨mem_ortho_span_iff.mpr (by rw [dotProductBilin_complexVec, Fin.sum_univ_seven]; simp [w₁, z]),
     mem_ortho_span_iff.mpr (by rw [(isSymm_baseChange ℂ hB).eq,
       dotProductBilin_complexVec_oneTmul, Fin.sum_univ_seven]; simp [z, v])⟩
  have hu0 : u ≠ 0 := complexVec_ne_zero (0 : Fin 7) (by simp [z])
  have hno : (((B.baseChange ℂ).orthogonal (ℂ ∙ u ⊔ ℂ ∙ v₂)).restrictScalars ℚ).comap
      (TensorProduct.mk ℚ ℂ (Fin 7 → ℚ) 1) = ⊥ := by
    rw [_root_.Submodule.eq_bot_iff]; intro x hx
    have hx6 : x 6 = 0 := by
      simpa [v₂, B, v, dotProductBilin, single_dotProduct] using
        mem_ortho_span_iff.mp (mem_ortho_sup_iff.mp hx).2
    have hsum : ∑ i : Fin 7, z i * (x i : ℂ) = 0 := by
      rw [← dotProductBilin_complexVec_oneTmul]
      exact mem_ortho_span_iff.mp (mem_ortho_sup_iff.mp hx).1
    rw [Fin.sum_univ_seven] at hsum
    have h012 := rat_linIndep_1_2_3 (a := x 0) (b := x 1) (c := x 2) (by
      have := congrArg Complex.re hsum; simp [z] at this; linarith)
    have h345 := rat_linIndep_1_2_3 (a := x 3) (b := x 4) (c := x 5) (by
      have := congrArg Complex.im hsum; simp [z] at this; linarith)
    ext i; fin_cases i
    · exact h012.1
    · exact h012.2.1
    · exact h012.2.2
    · exact h345.1
    · exact h345.2.1
    · exact h345.2.2
    · exact hx6
  exact ⟨L, u, hu, hvv, hL_dim, hL_nd, hvL, hu_orth, hu0, hno, fun g hEich ↦
    orthogonalStabilizer_le_of_eichlerRadical_le_complexBaseChange hB
      nondegenerate_dotProductBilin_rat (by simp) hvv hL_dim hL_nd hvL hu_orth hu0 hu hno hEich⟩

end ConcreteWitnesses

end PaperLib.LinearMap.BilinForm
