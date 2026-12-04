/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.FieldTheory.Finiteness

/-!
# Additive Quadruples of Subspaces and Disjointness Vanishing

For finite-dimensional subspaces `U₁, U₂, U₃, U₄` of common dimension `d` in a vector space `H`
over a division ring `K`, the additive-quadruple dimension condition
`finrank K ↥(U_{i₁} ⊔ U_{i₂} ⊔ U_{i₃}) = 3 * d` (for all four three-element subsets) together with
`finrank K ↥(U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄) = 3 * d` forces pairwise and triple-sum independence among the four
subspaces and equality of the four triple sums with the total sum. Consequently, any linear
isomorphism `φ₄ : D ≃ₗ[K] U₄` extends uniquely to linear isomorphisms `φᵢ : D ≃ₗ[K] Uᵢ`
(`i = 1, 2, 3`) satisfying `φ₁ + φ₂ = φ₃ + φ₄` inside `H`. Over a finite division ring (or finite
field), the triple- and quadruple-sum dimension assumptions translate directly into cardinality
conditions `Nat.card = (Fintype.card K) ^ (3 * d)`.

In the reverse direction, over any ring `R`, if a finite family of `R`-linear maps into subspaces
`Uᵢ` together with a map `θ : D →ₗ[R] W` sums to `0` in `H` and `W` is disjoint from `⨆ i ∈ s, U i`,
then `θ = 0`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.LinearMap.eq_zero_of_sum_add_eq_zero_of_disjoint_range`,
  `PaperLib.LinearMap.eq_zero_of_add_four_eq_zero_of_disjoint_range`: disjointness vanishing for
  linear maps into an ambient module `H` phrased via `LinearMap.range`.
* `PaperLib.Submodule.linearMap_eq_zero_of_sum_add_eq_zero_of_disjoint`,
  `PaperLib.Submodule.linearMap_eq_zero_of_add_four_eq_zero_of_disjoint`: disjointness vanishing for
  linear maps factored through submodules `Uᵢ, W ≤ H`.
* `PaperLib.Submodule.linearMap_eq_of_add_eq_add_of_disjoint`: uniqueness of decompositions
  `φ₁ + φ₂ = φ₃ + ψ` when `Disjoint U₁ U₂` and `Disjoint (U₁ ⊔ U₂) U₃`.
* `PaperLib.Submodule.existsUnique_linearEquiv_add_eq_add`,
  `PaperLib.Submodule.exists_linearEquiv_add_eq_add`: existence and uniqueness of linear
  equivalences `φᵢ : D ≃ₗ[K] Uᵢ` (`i = 1, 2, 3`) extending a given `φ₄ : D ≃ₗ[K] U₄` with
  `φ₁ + φ₂ = φ₃ + φ₄`.
* `PaperLib.Submodule.natCard_eq_pow_iff_finrank_eq`,
  `PaperLib.Submodule.existsUnique_linearEquiv_add_eq_add_of_card`,
  `PaperLib.Submodule.exists_linearEquiv_add_eq_add_of_card`: cardinality specialization over finite
  division rings and finite fields.
* `PaperLib.Submodule.exists_additiveQuadruple_finThree_rat`,
  `PaperLib.Submodule.exists_add_four_eq_zero_ne_zero_not_disjoint_rat`: non-degenerate
  `[Nontrivial]` positive and sharpness counterexamples in `Fin 3 → ℚ`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §1, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Springer New York,
  NY, Ch. III, §§1–2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), 4th ed., Undergraduate Texts in
  Mathematics, Springer, Ch. 2 & 3, doi:10.1007/978-3-031-41026-0, ISBN 978-3-031-41025-3.

## Tags

submodule, subspace, additive quadruple, disjointness, linear equivalence, finrank
-/

public section

namespace PaperLib

section DisjointVanishing

variable {R H D : Type*} [Ring R] [AddCommGroup H] [Module R H] [AddCommGroup D] [Module R D]

namespace LinearMap

open _root_.LinearMap (mem_range_self range)

/-- If a finite sum of linear maps `f i : D →ₗ[R] H` (`i ∈ s`) plus `g : D →ₗ[R] H` vanishes, and
the range of `g` is disjoint from the supremum of the ranges of `f i` for `i ∈ s`, then
`g = 0`. -/
theorem eq_zero_of_sum_add_eq_zero_of_disjoint_range {ι : Type*} {s : Finset ι}
    {f : ι → (D →ₗ[R] H)} {g : D →ₗ[R] H}
    (hdisj : Disjoint (range g) (⨆ i ∈ s, range (f i)))
    (hsum : (∑ i ∈ s, f i) + g = 0) : g = 0 := by
  ext x
  have hx : (∑ i ∈ s, f i x) + g x = 0 := by
    simpa [_root_.LinearMap.add_apply, _root_.LinearMap.sum_apply] using DFunLike.congr_fun hsum x
  have hgx_eq : g x = -∑ i ∈ s, f i x := eq_neg_of_add_eq_zero_right hx
  have hmem_sup : g x ∈ ⨆ i ∈ s, range (f i) := by
    rw [hgx_eq]
    refine _root_.Submodule.neg_mem _ (_root_.Submodule.sum_mem _ fun i hi ↦ ?_)
    exact _root_.Submodule.mem_iSup_of_mem i
      (_root_.Submodule.mem_iSup_of_mem hi (mem_range_self (f i) x))
  exact (_root_.Submodule.disjoint_def.mp hdisj) (g x) (mem_range_self g x) hmem_sup

/-- Four-plus-one specialization of
`PaperLib.LinearMap.eq_zero_of_sum_add_eq_zero_of_disjoint_range`: if `f₁ + f₂ + g₁ + g₂ + h = 0`
and the range of `h` is disjoint from the sum of the ranges of `f₁, f₂, g₁, g₂`, then `h = 0`. -/
theorem eq_zero_of_add_four_eq_zero_of_disjoint_range {f₁ f₂ g₁ g₂ h : D →ₗ[R] H}
    (hdisj : Disjoint (range h) (range f₁ ⊔ range f₂ ⊔ range g₁ ⊔ range g₂))
    (hsum : f₁ + f₂ + g₁ + g₂ + h = 0) : h = 0 := by
  let f : Fin 4 → (D →ₗ[R] H) := ![f₁, f₂, g₁, g₂]
  have hsup : (⨆ i ∈ (Finset.univ : Finset (Fin 4)), range (f i)) ≤
      range f₁ ⊔ range f₂ ⊔ range g₁ ⊔ range g₂ := by
    refine iSup₂_le fun i _ ↦ ?_
    fin_cases i
    · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
  have hsum' : (∑ i : Fin 4, f i) + h = 0 := by
    simpa [f, Fin.sum_univ_four, add_assoc] using hsum
  exact eq_zero_of_sum_add_eq_zero_of_disjoint_range (hdisj.mono_right hsup) hsum'

end LinearMap

namespace Submodule

open _root_.Submodule (mem_bot mem_sup mem_sup_left mem_sup_right subtype_apply)

private lemma range_subtype_comp_le (A : _root_.Submodule R H) (f : D →ₗ[R] A) :
    _root_.LinearMap.range (A.subtype.comp f) ≤ A := by
  rintro _ ⟨x, rfl⟩
  exact (f x).2

/-- If a finite sum of linear maps `φ i : D →ₗ[R] U i` (`i ∈ s`) plus `θ : D →ₗ[R] W` vanishes
in the ambient module `H`, and `W` is disjoint from `⨆ i ∈ s, U i`, then `θ = 0`. -/
theorem linearMap_eq_zero_of_sum_add_eq_zero_of_disjoint {ι : Type*} {s : Finset ι}
    {U : ι → _root_.Submodule R H} {W : _root_.Submodule R H}
    (hdisj : Disjoint W (⨆ i ∈ s, U i))
    (φ : ∀ i, D →ₗ[R] U i) (θ : D →ₗ[R] W)
    (hsum : (∑ i ∈ s, (U i).subtype.comp (φ i)) + W.subtype.comp θ = 0) : θ = 0 := by
  have hrangeU : (⨆ i ∈ s, _root_.LinearMap.range ((U i).subtype.comp (φ i))) ≤
      ⨆ i ∈ s, U i :=
    iSup₂_le fun i hi ↦ le_iSup₂_of_le i hi (range_subtype_comp_le (U i) (φ i))
  have hcomp : W.subtype.comp θ = 0 :=
    PaperLib.LinearMap.eq_zero_of_sum_add_eq_zero_of_disjoint_range
      (hdisj.mono (range_subtype_comp_le W θ) hrangeU) hsum
  ext x
  exact DFunLike.congr_fun hcomp x

/-- Four-plus-one specialization of
`PaperLib.Submodule.linearMap_eq_zero_of_sum_add_eq_zero_of_disjoint`: if `U₁, U₂, V₁, V₂, W ≤ H`
satisfy `Disjoint W (U₁ ⊔ U₂ ⊔ V₁ ⊔ V₂)` and linear maps `φ₁, φ₂, ψ₁, ψ₂, θ` into these
submodules satisfy `φ₁ + φ₂ + ψ₁ + ψ₂ + θ = 0` in `H`, then `θ = 0`. -/
theorem linearMap_eq_zero_of_add_four_eq_zero_of_disjoint
    {U₁ U₂ V₁ V₂ W : _root_.Submodule R H}
    (hdisj : Disjoint W (U₁ ⊔ U₂ ⊔ V₁ ⊔ V₂))
    (φ₁ : D →ₗ[R] U₁) (φ₂ : D →ₗ[R] U₂) (ψ₁ : D →ₗ[R] V₁) (ψ₂ : D →ₗ[R] V₂)
    (θ : D →ₗ[R] W)
    (hsum : U₁.subtype.comp φ₁ + U₂.subtype.comp φ₂ +
      V₁.subtype.comp ψ₁ + V₂.subtype.comp ψ₂ + W.subtype.comp θ = 0) : θ = 0 := by
  have hsup :
      _root_.LinearMap.range (U₁.subtype.comp φ₁) ⊔ _root_.LinearMap.range (U₂.subtype.comp φ₂) ⊔
        _root_.LinearMap.range (V₁.subtype.comp ψ₁) ⊔
        _root_.LinearMap.range (V₂.subtype.comp ψ₂) ≤ U₁ ⊔ U₂ ⊔ V₁ ⊔ V₂ :=
    sup_le_sup
      (sup_le_sup (sup_le_sup (range_subtype_comp_le U₁ φ₁) (range_subtype_comp_le U₂ φ₂))
        (range_subtype_comp_le V₁ ψ₁))
      (range_subtype_comp_le V₂ ψ₂)
  have hcomp : W.subtype.comp θ = 0 :=
    PaperLib.LinearMap.eq_zero_of_add_four_eq_zero_of_disjoint_range
      (hdisj.mono (range_subtype_comp_le W θ) hsup) hsum
  ext x
  exact DFunLike.congr_fun hcomp x

/-- Uniqueness of decompositions `φ₁ + φ₂ = φ₃ + ψ` in `H` when `U₁, U₂, U₃ ≤ H` satisfy
`Disjoint U₁ U₂` and `Disjoint (U₁ ⊔ U₂) U₃`. -/
theorem linearMap_eq_of_add_eq_add_of_disjoint {U₁ U₂ U₃ : _root_.Submodule R H}
    (h12 : Disjoint U₁ U₂) (h12_3 : Disjoint (U₁ ⊔ U₂) U₃)
    {φ₁ φ₁' : D →ₗ[R] U₁} {φ₂ φ₂' : D →ₗ[R] U₂} {φ₃ φ₃' : D →ₗ[R] U₃} {ψ : D →ₗ[R] H}
    (h : U₁.subtype.comp φ₁ + U₂.subtype.comp φ₂ = U₃.subtype.comp φ₃ + ψ)
    (h' : U₁.subtype.comp φ₁' + U₂.subtype.comp φ₂' = U₃.subtype.comp φ₃' + ψ) :
    φ₁ = φ₁' ∧ φ₂ = φ₂' ∧ φ₃ = φ₃' := by
  have hdiff : ∀ x : D,
      U₁.subtype (φ₁ x - φ₁' x) + U₂.subtype (φ₂ x - φ₂' x) = U₃.subtype (φ₃ x - φ₃' x) := by
    intro x
    have hx := DFunLike.congr_fun h x
    have hx' := DFunLike.congr_fun h' x
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.comp_apply, subtype_apply] at hx hx'
    calc
      U₁.subtype (φ₁ x - φ₁' x) + U₂.subtype (φ₂ x - φ₂' x)
          = ((φ₁ x : H) + (φ₂ x : H)) - ((φ₁' x : H) + (φ₂' x : H)) := by
              simp only [subtype_apply, _root_.Submodule.coe_sub]; abel
      _ = ((φ₃ x : H) + ψ x) - ((φ₃' x : H) + ψ x) := by rw [hx, hx']
      _ = U₃.subtype (φ₃ x - φ₃' x) := by
            simp only [subtype_apply, _root_.Submodule.coe_sub]; abel
  have h3 : φ₃ = φ₃' := by
    ext x
    have hmem : U₃.subtype (φ₃ x - φ₃' x) ∈ (U₁ ⊔ U₂) ⊓ U₃ := by
      refine ⟨?_, (φ₃ x - φ₃' x).2⟩
      rw [← hdiff x]
      exact (U₁ ⊔ U₂).add_mem (mem_sup_left (φ₁ x - φ₁' x).2) (mem_sup_right (φ₂ x - φ₂' x).2)
    rw [h12_3.eq_bot, mem_bot, subtype_apply, _root_.Submodule.coe_sub, sub_eq_zero] at hmem
    exact hmem
  have h12_eq : ∀ x : D, U₁.subtype (φ₁ x - φ₁' x) = -(U₂.subtype (φ₂ x - φ₂' x)) := by
    intro x
    have hx := hdiff x
    rw [h3, sub_self, map_zero] at hx
    exact eq_neg_of_add_eq_zero_left hx
  have h1 : φ₁ = φ₁' := by
    ext x
    have hmem : U₁.subtype (φ₁ x - φ₁' x) ∈ U₁ ⊓ U₂ := by
      refine ⟨(φ₁ x - φ₁' x).2, ?_⟩
      rw [h12_eq x]
      exact U₂.neg_mem (φ₂ x - φ₂' x).2
    rw [h12.eq_bot, mem_bot, subtype_apply, _root_.Submodule.coe_sub, sub_eq_zero] at hmem
    exact hmem
  have h2 : φ₂ = φ₂' := by
    ext x
    have hx := h12_eq x
    rw [h1, sub_self, map_zero, eq_comm, neg_eq_zero, subtype_apply, _root_.Submodule.coe_sub,
      sub_eq_zero] at hx
    exact hx
  exact ⟨h1, h2, h3⟩

end Submodule

end DisjointVanishing

section AdditiveQuadruple

namespace Submodule

open Module
open _root_.Submodule

variable {K H D : Type*} [DivisionRing K] [AddCommGroup H] [Module K H]
  [AddCommGroup D] [Module K D]

private theorem triple_disjoint_of_finrank_eq {U₁ U₂ U₃ : _root_.Submodule K H} {d : ℕ}
    [FiniteDimensional K U₁] [FiniteDimensional K U₂] [FiniteDimensional K U₃]
    (h1 : finrank K U₁ = d) (h2 : finrank K U₂ = d) (h3 : finrank K U₃ = d)
    (h123 : finrank K ↥(U₁ ⊔ U₂ ⊔ U₃) = 3 * d) :
    Disjoint U₁ U₂ ∧ Disjoint (U₁ ⊔ U₂) U₃ := by
  have _hle12 := finrank_add_le_finrank_add_finrank U₁ U₂
  have _hle123 := finrank_add_le_finrank_add_finrank (U₁ ⊔ U₂) U₃
  have _hfin12 : finrank K ↥(U₁ ⊔ U₂) = 2 * d := by omega
  have _hsup12 := finrank_sup_add_finrank_inf_eq U₁ U₂
  have hinf12 : finrank K ↥(U₁ ⊓ U₂) = 0 := by omega
  have _hsup123 := finrank_sup_add_finrank_inf_eq (U₁ ⊔ U₂) U₃
  have hinf123 : finrank K ↥((U₁ ⊔ U₂) ⊓ U₃) = 0 := by omega
  exact ⟨disjoint_iff.mpr (finrank_eq_zero.mp hinf12),
    disjoint_iff.mpr (finrank_eq_zero.mp hinf123)⟩

private noncomputable def tripleAddSubEquiv {U₁ U₂ U₃ : _root_.Submodule K H}
    (h12 : Disjoint U₁ U₂) (h12_3 : Disjoint (U₁ ⊔ U₂) U₃) :
    (U₁ × U₂ × U₃) ≃ₗ[K] ↥(U₁ ⊔ U₂ ⊔ U₃) := by
  let f : (U₁ × U₂ × U₃) →ₗ[K] ↥(U₁ ⊔ U₂ ⊔ U₃) :=
    { toFun := fun ⟨u₁, u₂, u₃⟩ ↦
        ⟨(u₁ : H) + (u₂ : H) - (u₃ : H),
          sub_mem (add_mem (mem_sup_left (mem_sup_left u₁.2))
            (mem_sup_left (mem_sup_right u₂.2))) (mem_sup_right u₃.2)⟩
      map_add' := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ ↦ by
        apply Subtype.ext
        simp only [_root_.Submodule.coe_add]
        abel
      map_smul' := fun c ⟨a₁, a₂, a₃⟩ ↦ by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_sub,
          smul_add] }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨u₁, u₂, u₃⟩ hu
    have hval : (u₁ : H) + (u₂ : H) - (u₃ : H) = 0 := congrArg Subtype.val hu
    have h3eq : (u₃ : H) = (u₁ : H) + (u₂ : H) := (eq_of_sub_eq_zero hval).symm
    have hu3 : (u₃ : H) ∈ (U₁ ⊔ U₂) ⊓ U₃ := by
      refine ⟨?_, u₃.2⟩
      rw [h3eq]
      exact add_mem (mem_sup_left u₁.2) (mem_sup_right u₂.2)
    rw [h12_3.eq_bot, mem_bot] at hu3
    have h12eq : (u₁ : H) = -(u₂ : H) := by
      rw [hu3, sub_zero] at hval
      exact eq_neg_of_add_eq_zero_left hval
    have hu1 : (u₁ : H) ∈ U₁ ⊓ U₂ := by
      refine ⟨u₁.2, ?_⟩
      rw [h12eq]
      exact U₂.neg_mem u₂.2
    rw [h12.eq_bot, mem_bot] at hu1
    have hu2 : (u₂ : H) = 0 := by
      rw [hu1, eq_comm, neg_eq_zero] at h12eq
      exact h12eq
    ext
    · exact hu1
    · exact hu2
    · exact hu3
  · rintro ⟨x, hx⟩
    rcases mem_sup.mp hx with ⟨y, hy, u₃, hu₃, rfl⟩
    rcases mem_sup.mp hy with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    refine ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨-u₃, U₃.neg_mem hu₃⟩), ?_⟩
    apply Subtype.ext
    simp [f, sub_neg_eq_add]

/-- **Additive-quadruple correspondence (uniqueness and existence)**: let `U₁, U₂, U₃, U₄ ≤ H` be
subspaces of finite dimension `d` over a division ring `K` such that every three-term sum
`U_{i₁} ⊔ U_{i₂} ⊔ U_{i₃}` and the four-term sum `U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄` all have dimension `3 * d`.
Then any linear equivalence `φ₄ : D ≃ₗ[K] U₄` determines unique linear equivalences
`φ₁ : D ≃ₗ[K] U₁`, `φ₂ : D ≃ₗ[K] U₂`, `φ₃ : D ≃ₗ[K] U₃` satisfying
`U₁.subtype.comp φ₁.toLinearMap + U₂.subtype.comp φ₂.toLinearMap =`
`U₃.subtype.comp φ₃.toLinearMap + U₄.subtype.comp φ₄.toLinearMap`. -/
theorem existsUnique_linearEquiv_add_eq_add
    {U₁ U₂ U₃ U₄ : _root_.Submodule K H} {d : ℕ}
    [FiniteDimensional K U₁] [FiniteDimensional K U₂]
    [FiniteDimensional K U₃] [FiniteDimensional K U₄]
    (hdim₁ : finrank K U₁ = d) (hdim₂ : finrank K U₂ = d)
    (hdim₃ : finrank K U₃ = d) (hdim₄ : finrank K U₄ = d)
    (h123 : finrank K ↥(U₁ ⊔ U₂ ⊔ U₃) = 3 * d)
    (h124 : finrank K ↥(U₁ ⊔ U₂ ⊔ U₄) = 3 * d)
    (h134 : finrank K ↥(U₁ ⊔ U₃ ⊔ U₄) = 3 * d)
    (h234 : finrank K ↥(U₂ ⊔ U₃ ⊔ U₄) = 3 * d)
    (h1234 : finrank K ↥(U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄) = 3 * d)
    (φ₄ : D ≃ₗ[K] U₄) :
    ∃! p : (D ≃ₗ[K] U₁) × (D ≃ₗ[K] U₂) × (D ≃ₗ[K] U₃),
      U₁.subtype.comp p.1.toLinearMap + U₂.subtype.comp p.2.1.toLinearMap =
        U₃.subtype.comp p.2.2.toLinearMap + U₄.subtype.comp φ₄.toLinearMap := by
  -- Step 1: Extract pairwise/triple disjointness and containment `U₄ ≤ U₁ ⊔ U₂ ⊔ U₃`.
  have ⟨h12, h12_3⟩ := triple_disjoint_of_finrank_eq hdim₁ hdim₂ hdim₃ h123
  have ⟨_, h12_4⟩ := triple_disjoint_of_finrank_eq hdim₁ hdim₂ hdim₄ h124
  have ⟨_, h13_4⟩ := triple_disjoint_of_finrank_eq hdim₁ hdim₃ hdim₄ h134
  have ⟨_, h23_4⟩ := triple_disjoint_of_finrank_eq hdim₂ hdim₃ hdim₄ h234
  have h123_eq : U₁ ⊔ U₂ ⊔ U₃ = U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄ :=
    _root_.Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [h123, h1234])
  have hU₄_le : U₄ ≤ U₁ ⊔ U₂ ⊔ U₃ := by
    rw [h123_eq]
    exact le_sup_right
  -- Step 2: Pull `φ₄` back along `tripleAddSubEquiv` to obtain component maps `f₁, f₂, f₃`.
  let T := tripleAddSubEquiv h12 h12_3
  let incl₄ : U₄ →ₗ[K] ↥(U₁ ⊔ U₂ ⊔ U₃) :=
    { toFun := fun u ↦ ⟨u.1, hU₄_le u.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ψ : D →ₗ[K] (U₁ × U₂ × U₃) := T.symm.toLinearMap ∘ₗ incl₄ ∘ₗ φ₄.toLinearMap
  let f₁ : D →ₗ[K] U₁ := _root_.LinearMap.fst K U₁ (U₂ × U₃) ∘ₗ ψ
  let f₂ : D →ₗ[K] U₂ :=
    _root_.LinearMap.fst K U₂ U₃ ∘ₗ _root_.LinearMap.snd K U₁ (U₂ × U₃) ∘ₗ ψ
  let f₃ : D →ₗ[K] U₃ :=
    _root_.LinearMap.snd K U₂ U₃ ∘ₗ _root_.LinearMap.snd K U₁ (U₂ × U₃) ∘ₗ ψ
  have hf_sum : U₁.subtype.comp f₁ + U₂.subtype.comp f₂ =
      U₃.subtype.comp f₃ + U₄.subtype.comp φ₄.toLinearMap := by
    ext x
    have hTx : T (ψ x) = incl₄ (φ₄ x) := T.apply_symm_apply (incl₄ (φ₄ x))
    have hval := congrArg Subtype.val hTx
    change (f₁ x : H) + (f₂ x : H) - (f₃ x : H) = (φ₄ x : H) at hval
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.comp_apply, subtype_apply,
      LinearEquiv.coe_coe]
    rw [add_comm (↑(f₃ x) : H)]
    exact sub_eq_iff_eq_add.mp hval
  -- Step 3: Prove each `fᵢ` is injective using disjointness against `U₄`.
  have eq_zero_of_mem_sup {S : _root_.Submodule K H} (hdisj : Disjoint S U₄) {x : D}
      (hx : (φ₄ x : H) ∈ S) : x = 0 := by
    have h4 : (φ₄ x : H) ∈ S ⊓ U₄ := ⟨hx, (φ₄ x).2⟩
    rw [hdisj.eq_bot, mem_bot] at h4
    exact φ₄.injective (Subtype.ext (by simpa using h4))
  have inj₁ : Function.Injective f₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hfx := DFunLike.congr_fun hf_sum x
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.comp_apply, subtype_apply, hx,
      ZeroMemClass.coe_zero, zero_add, LinearEquiv.coe_coe] at hfx
    refine eq_zero_of_mem_sup h23_4 ?_
    rw [eq_sub_of_add_eq' hfx.symm]
    exact sub_mem (mem_sup_left (f₂ x).2) (mem_sup_right (f₃ x).2)
  have inj₂ : Function.Injective f₂ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hfx := DFunLike.congr_fun hf_sum x
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.comp_apply, subtype_apply, hx,
      ZeroMemClass.coe_zero, add_zero, LinearEquiv.coe_coe] at hfx
    refine eq_zero_of_mem_sup h13_4 ?_
    rw [eq_sub_of_add_eq' hfx.symm]
    exact sub_mem (mem_sup_left (f₁ x).2) (mem_sup_right (f₃ x).2)
  have inj₃ : Function.Injective f₃ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hfx := DFunLike.congr_fun hf_sum x
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.comp_apply, subtype_apply, hx,
      ZeroMemClass.coe_zero, zero_add, LinearEquiv.coe_coe] at hfx
    refine eq_zero_of_mem_sup h12_4 ?_
    rw [← hfx]
    exact add_mem (mem_sup_left (f₁ x).2) (mem_sup_right (f₂ x).2)
  -- Step 4: Promote `f₁, f₂, f₃` to linear equivalences and conclude uniqueness.
  have : FiniteDimensional K D := LinearEquiv.finiteDimensional φ₄.symm
  have hfinD : finrank K D = d := by rw [φ₄.finrank_eq, hdim₄]
  let φ₁ : D ≃ₗ[K] U₁ := LinearEquiv.ofBijective f₁
    ⟨inj₁, (_root_.LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfinD, hdim₁])).mp inj₁⟩
  let φ₂ : D ≃ₗ[K] U₂ := LinearEquiv.ofBijective f₂
    ⟨inj₂, (_root_.LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfinD, hdim₂])).mp inj₂⟩
  let φ₃ : D ≃ₗ[K] U₃ := LinearEquiv.ofBijective f₃
    ⟨inj₃, (_root_.LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfinD, hdim₃])).mp inj₃⟩
  refine ⟨(φ₁, φ₂, φ₃), hf_sum, ?_⟩
  rintro ⟨ψ₁, ψ₂, ψ₃⟩ hψ
  have ⟨e₁, e₂, e₃⟩ := linearMap_eq_of_add_eq_add_of_disjoint h12 h12_3 hψ hf_sum
  refine Prod.ext (LinearEquiv.toLinearMap_injective e₁)
    (Prod.ext (LinearEquiv.toLinearMap_injective e₂) (LinearEquiv.toLinearMap_injective e₃))

/-- **Additive-quadruple correspondence (existence)**: given subspaces `U₁, U₂, U₃, U₄ ≤ H` of
dimension `d` over a division ring `K` whose triple and quadruple sums all have dimension `3 * d`,
any linear equivalence `φ₄ : D ≃ₗ[K] U₄` admits linear equivalences `φᵢ : D ≃ₗ[K] Uᵢ`
(`i = 1, 2, 3`) such that `φ₁ + φ₂ = φ₃ + φ₄` in `H`. -/
theorem exists_linearEquiv_add_eq_add
    {U₁ U₂ U₃ U₄ : _root_.Submodule K H} {d : ℕ}
    [FiniteDimensional K U₁] [FiniteDimensional K U₂]
    [FiniteDimensional K U₃] [FiniteDimensional K U₄]
    (hdim₁ : finrank K U₁ = d) (hdim₂ : finrank K U₂ = d)
    (hdim₃ : finrank K U₃ = d) (hdim₄ : finrank K U₄ = d)
    (h123 : finrank K ↥(U₁ ⊔ U₂ ⊔ U₃) = 3 * d)
    (h124 : finrank K ↥(U₁ ⊔ U₂ ⊔ U₄) = 3 * d)
    (h134 : finrank K ↥(U₁ ⊔ U₃ ⊔ U₄) = 3 * d)
    (h234 : finrank K ↥(U₂ ⊔ U₃ ⊔ U₄) = 3 * d)
    (h1234 : finrank K ↥(U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄) = 3 * d)
    (φ₄ : D ≃ₗ[K] U₄) :
    ∃ (φ₁ : D ≃ₗ[K] U₁) (φ₂ : D ≃ₗ[K] U₂) (φ₃ : D ≃ₗ[K] U₃),
      U₁.subtype.comp φ₁.toLinearMap + U₂.subtype.comp φ₂.toLinearMap =
        U₃.subtype.comp φ₃.toLinearMap + U₄.subtype.comp φ₄.toLinearMap := by
  obtain ⟨⟨φ₁, φ₂, φ₃⟩, hφ, _⟩ :=
    existsUnique_linearEquiv_add_eq_add hdim₁ hdim₂ hdim₃ hdim₄ h123 h124 h134 h234 h1234 φ₄
  exact ⟨φ₁, φ₂, φ₃, hφ⟩

end Submodule

end AdditiveQuadruple

section FiniteCard

namespace Submodule

open Module

variable {K H : Type*} [DivisionRing K] [Fintype K] [AddCommGroup H] [Module K H]

/-- Over a finite division ring `K`, a finite-dimensional submodule `S ≤ H` has cardinality
`(Fintype.card K) ^ n` if and only if its `K`-dimension equals `n`. -/
@[scoped simp]
theorem natCard_eq_pow_iff_finrank_eq (S : _root_.Submodule K H) [FiniteDimensional K S]
    (n : ℕ) : Nat.card S = Fintype.card K ^ n ↔ finrank K S = n := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
  exact (Nat.pow_right_injective Fintype.one_lt_card).eq_iff

variable [FiniteDimensional K H]

/-- **Finite-field additive-quadruple correspondence (uniqueness and existence)**: cardinality form
for finite-dimensional spaces over a finite division ring (in particular any finite field). -/
theorem existsUnique_linearEquiv_add_eq_add_of_card
    {U₁ U₂ U₃ U₄ : _root_.Submodule K H} {d : ℕ}
    (hdim₁ : finrank K U₁ = d) (hdim₂ : finrank K U₂ = d)
    (hdim₃ : finrank K U₃ = d) (hdim₄ : finrank K U₄ = d)
    (h123 : Nat.card ↥(U₁ ⊔ U₂ ⊔ U₃) = Fintype.card K ^ (3 * d))
    (h124 : Nat.card ↥(U₁ ⊔ U₂ ⊔ U₄) = Fintype.card K ^ (3 * d))
    (h134 : Nat.card ↥(U₁ ⊔ U₃ ⊔ U₄) = Fintype.card K ^ (3 * d))
    (h234 : Nat.card ↥(U₂ ⊔ U₃ ⊔ U₄) = Fintype.card K ^ (3 * d))
    (h1234 : Nat.card ↥(U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄) = Fintype.card K ^ (3 * d))
    (φ₄ : (Fin d → K) ≃ₗ[K] U₄) :
    ∃! p : ((Fin d → K) ≃ₗ[K] U₁) × ((Fin d → K) ≃ₗ[K] U₂) × ((Fin d → K) ≃ₗ[K] U₃),
      U₁.subtype.comp p.1.toLinearMap + U₂.subtype.comp p.2.1.toLinearMap =
        U₃.subtype.comp p.2.2.toLinearMap + U₄.subtype.comp φ₄.toLinearMap :=
  existsUnique_linearEquiv_add_eq_add hdim₁ hdim₂ hdim₃ hdim₄
    ((natCard_eq_pow_iff_finrank_eq _ _).mp h123)
    ((natCard_eq_pow_iff_finrank_eq _ _).mp h124)
    ((natCard_eq_pow_iff_finrank_eq _ _).mp h134)
    ((natCard_eq_pow_iff_finrank_eq _ _).mp h234)
    ((natCard_eq_pow_iff_finrank_eq _ _).mp h1234) φ₄

/-- **Finite-field additive-quadruple correspondence**: given `d`-dimensional subspaces
`U₁, U₂, U₃, U₄ ≤ H` over a finite division ring (or finite field) `K` whose triple and quadruple
sums all have cardinality `(Fintype.card K) ^ (3 * d)`, any linear isomorphism
`φ₄ : (Fin d → K) ≃ₗ[K] U₄` admits linear isomorphisms `φᵢ : (Fin d → K) ≃ₗ[K] Uᵢ` (`i = 1, 2, 3`)
such that `φ₁ + φ₂ = φ₃ + φ₄` in `H`. -/
theorem exists_linearEquiv_add_eq_add_of_card
    {U₁ U₂ U₃ U₄ : _root_.Submodule K H} {d : ℕ}
    (hdim₁ : finrank K U₁ = d) (hdim₂ : finrank K U₂ = d)
    (hdim₃ : finrank K U₃ = d) (hdim₄ : finrank K U₄ = d)
    (h123 : Nat.card ↥(U₁ ⊔ U₂ ⊔ U₃) = Fintype.card K ^ (3 * d))
    (h124 : Nat.card ↥(U₁ ⊔ U₂ ⊔ U₄) = Fintype.card K ^ (3 * d))
    (h134 : Nat.card ↥(U₁ ⊔ U₃ ⊔ U₄) = Fintype.card K ^ (3 * d))
    (h234 : Nat.card ↥(U₂ ⊔ U₃ ⊔ U₄) = Fintype.card K ^ (3 * d))
    (h1234 : Nat.card ↥(U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄) = Fintype.card K ^ (3 * d))
    (φ₄ : (Fin d → K) ≃ₗ[K] U₄) :
    ∃ (φ₁ : (Fin d → K) ≃ₗ[K] U₁) (φ₂ : (Fin d → K) ≃ₗ[K] U₂) (φ₃ : (Fin d → K) ≃ₗ[K] U₃),
      U₁.subtype.comp φ₁.toLinearMap + U₂.subtype.comp φ₂.toLinearMap =
        U₃.subtype.comp φ₃.toLinearMap + U₄.subtype.comp φ₄.toLinearMap := by
  obtain ⟨⟨φ₁, φ₂, φ₃⟩, hφ, _⟩ :=
    existsUnique_linearEquiv_add_eq_add_of_card hdim₁ hdim₂ hdim₃ hdim₄
      h123 h124 h134 h234 h1234 φ₄
  exact ⟨φ₁, φ₂, φ₃, hφ⟩

end Submodule

end FiniteCard

section Witnesses

namespace Submodule

open Module
open _root_.Submodule

private lemma single_one_ne_zero (i : Fin 3) : (Pi.single i (1 : ℚ) : Fin 3 → ℚ) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

private lemma sup_span_eq_top_of_decomp {a b c : Fin 3 → ℚ}
    (h : ∀ v : Fin 3 → ℚ, ∃ r s t : ℚ, v = r • a + s • b + t • c) :
    span ℚ {a} ⊔ span ℚ {b} ⊔ span ℚ {c} = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨r, s, t, rfl⟩ := h v
  exact add_mem (add_mem (mem_sup_left (mem_sup_left (smul_mem _ _ (subset_span rfl))))
    (mem_sup_left (mem_sup_right (smul_mem _ _ (subset_span rfl)))))
    (mem_sup_right (smul_mem _ _ (subset_span rfl)))

/-- Non-vacuity witness on the nontrivial vector space `Fin 3 → ℚ`: the four lines
`U₁ = span {e₀}`, `U₂ = span {e₁}`, `U₃ = span {e₂}`, `U₄ = span {e₀ + e₁ - e₂}` satisfy all
hypotheses of `PaperLib.Submodule.exists_linearEquiv_add_eq_add` for `d = 1` and yield linear
equivalences `φ₁, φ₂, φ₃` matching `φ₄ : ℚ ≃ₗ[ℚ] U₄` with `φ₁ + φ₂ = φ₃ + φ₄`. -/
theorem exists_additiveQuadruple_finThree_rat :
    Nontrivial (Fin 3 → ℚ) ∧
      ∃ (U₁ U₂ U₃ U₄ : _root_.Submodule ℚ (Fin 3 → ℚ)) (φ₄ : ℚ ≃ₗ[ℚ] U₄),
        finrank ℚ U₁ = 1 ∧ finrank ℚ U₂ = 1 ∧ finrank ℚ U₃ = 1 ∧ finrank ℚ U₄ = 1 ∧
        finrank ℚ ↥(U₁ ⊔ U₂ ⊔ U₃) = 3 ∧ finrank ℚ ↥(U₁ ⊔ U₂ ⊔ U₄) = 3 ∧
        finrank ℚ ↥(U₁ ⊔ U₃ ⊔ U₄) = 3 ∧ finrank ℚ ↥(U₂ ⊔ U₃ ⊔ U₄) = 3 ∧
        finrank ℚ ↥(U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄) = 3 ∧
        ∃ (φ₁ : ℚ ≃ₗ[ℚ] U₁) (φ₂ : ℚ ≃ₗ[ℚ] U₂) (φ₃ : ℚ ≃ₗ[ℚ] U₃),
          U₁.subtype.comp φ₁.toLinearMap + U₂.subtype.comp φ₂.toLinearMap =
            U₃.subtype.comp φ₃.toLinearMap + U₄.subtype.comp φ₄.toLinearMap := by
  let e₀ : Fin 3 → ℚ := Pi.single 0 1
  let e₁ : Fin 3 → ℚ := Pi.single 1 1
  let e₂ : Fin 3 → ℚ := Pi.single 2 1
  let e₄ : Fin 3 → ℚ := e₀ + e₁ - e₂
  have he₄ : e₄ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e₄, e₀, e₁, e₂] at this
  let U₁ := span ℚ {e₀}
  let U₂ := span ℚ {e₁}
  let U₃ := span ℚ {e₂}
  let U₄ := span ℚ {e₄}
  have h1 : finrank ℚ U₁ = 1 := finrank_span_singleton (single_one_ne_zero 0)
  have h2 : finrank ℚ U₂ = 1 := finrank_span_singleton (single_one_ne_zero 1)
  have h3 : finrank ℚ U₃ = 1 := finrank_span_singleton (single_one_ne_zero 2)
  have h4 : finrank ℚ U₄ = 1 := finrank_span_singleton he₄
  have h123_top : U₁ ⊔ U₂ ⊔ U₃ = ⊤ := sup_span_eq_top_of_decomp fun v ↦
    ⟨v 0, v 1, v 2, by ext j; fin_cases j <;> simp [e₀, e₁, e₂]⟩
  have h124_top : U₁ ⊔ U₂ ⊔ U₄ = ⊤ := sup_span_eq_top_of_decomp fun v ↦
    ⟨v 0 + v 2, v 1 + v 2, -v 2, by ext j; fin_cases j <;> simp [e₄, e₀, e₁, e₂]⟩
  have h134_top : U₁ ⊔ U₃ ⊔ U₄ = ⊤ := sup_span_eq_top_of_decomp fun v ↦
    ⟨v 0 - v 1, v 2 + v 1, v 1, by ext j; fin_cases j <;> simp [e₄, e₀, e₁, e₂]⟩
  have h234_top : U₂ ⊔ U₃ ⊔ U₄ = ⊤ := sup_span_eq_top_of_decomp fun v ↦
    ⟨v 1 - v 0, v 2 + v 0, v 0, by ext j; fin_cases j <;> simp [e₄, e₀, e₁, e₂]⟩
  have h123 : finrank ℚ ↥(U₁ ⊔ U₂ ⊔ U₃) = 3 := by
    rw [h123_top, finrank_top, Module.finrank_fin_fun]
  have h124 : finrank ℚ ↥(U₁ ⊔ U₂ ⊔ U₄) = 3 := by
    rw [h124_top, finrank_top, Module.finrank_fin_fun]
  have h134 : finrank ℚ ↥(U₁ ⊔ U₃ ⊔ U₄) = 3 := by
    rw [h134_top, finrank_top, Module.finrank_fin_fun]
  have h234 : finrank ℚ ↥(U₂ ⊔ U₃ ⊔ U₄) = 3 := by
    rw [h234_top, finrank_top, Module.finrank_fin_fun]
  have h1234 : finrank ℚ ↥(U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄) = 3 := by
    have htop : U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄ = ⊤ := by rw [h123_top, top_sup_eq]
    rw [htop, finrank_top, Module.finrank_fin_fun]
  let φ₄ : ℚ ≃ₗ[ℚ] U₄ := LinearEquiv.toSpanNonzeroSingleton ℚ (Fin 3 → ℚ) e₄ he₄
  refine ⟨inferInstance, U₁, U₂, U₃, U₄, φ₄, h1, h2, h3, h4, h123, h124, h134, h234, h1234, ?_⟩
  exact exists_linearEquiv_add_eq_add h1 h2 h3 h4 h123 h124 h134 h234 h1234 φ₄

/-- Sharpness counterexample in `Fin 3 → ℚ`: without `Disjoint W (U₁ ⊔ U₂ ⊔ V₁ ⊔ V₂)`, five
one-dimensional subspaces `U₁, U₂, V₁, V₂, W ≤ Fin 3 → ℚ` can admit linear maps with
`φ₁ + φ₂ + ψ₁ + ψ₂ + θ = 0` and `θ ≠ 0`. -/
theorem exists_add_four_eq_zero_ne_zero_not_disjoint_rat :
    Nontrivial (Fin 3 → ℚ) ∧
      ∃ (U₁ U₂ V₁ V₂ W : _root_.Submodule ℚ (Fin 3 → ℚ))
        (φ₁ : ℚ →ₗ[ℚ] U₁) (φ₂ : ℚ →ₗ[ℚ] U₂) (ψ₁ : ℚ →ₗ[ℚ] V₁) (ψ₂ : ℚ →ₗ[ℚ] V₂)
        (θ : ℚ →ₗ[ℚ] W),
        finrank ℚ U₁ = 1 ∧ finrank ℚ U₂ = 1 ∧ finrank ℚ V₁ = 1 ∧ finrank ℚ V₂ = 1 ∧
        finrank ℚ W = 1 ∧
        ¬ Disjoint W (U₁ ⊔ U₂ ⊔ V₁ ⊔ V₂) ∧
        U₁.subtype.comp φ₁ + U₂.subtype.comp φ₂ +
          V₁.subtype.comp ψ₁ + V₂.subtype.comp ψ₂ + W.subtype.comp θ = 0 ∧
        θ ≠ 0 := by
  let e₀ : Fin 3 → ℚ := Pi.single 0 1
  let e₁ : Fin 3 → ℚ := Pi.single 1 1
  let e₂ : Fin 3 → ℚ := Pi.single 2 1
  let v₂ : Fin 3 → ℚ := e₀ + e₁ + e₂
  let w : Fin 3 → ℚ := e₀ + e₁
  have hv₂ : v₂ ≠ 0 := by
    intro h; have := congrFun h 0; simp [v₂, e₀, e₁, e₂] at this
  have hw : w ≠ 0 := by
    intro h; have := congrFun h 0; simp [w, e₀, e₁] at this
  let U₁ := span ℚ {e₀}
  let U₂ := span ℚ {e₁}
  let V₁ := span ℚ {e₂}
  let V₂ := span ℚ {v₂}
  let W := span ℚ {w}
  let mkMap (u : Fin 3 → ℚ) (S : _root_.Submodule ℚ (Fin 3 → ℚ)) (hu : u ∈ S) : ℚ →ₗ[ℚ] S :=
    { toFun := fun c ↦ ⟨c • u, S.smul_mem c hu⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b u)
      map_smul' := fun a b ↦ Subtype.ext (mul_smul a b u) }
  let φ₁ := mkMap (2 • e₀) U₁ (U₁.smul_mem 2 (subset_span rfl))
  let φ₂ := mkMap (2 • e₁) U₂ (U₂.smul_mem 2 (subset_span rfl))
  let ψ₁ := mkMap e₂ V₁ (subset_span rfl)
  let ψ₂ := mkMap (-v₂) V₂ (V₂.neg_mem (subset_span rfl))
  let θ := mkMap (-w) W (W.neg_mem (subset_span rfl))
  refine ⟨inferInstance, U₁, U₂, V₁, V₂, W, φ₁, φ₂, ψ₁, ψ₂, θ,
    finrank_span_singleton (single_one_ne_zero 0),
    finrank_span_singleton (single_one_ne_zero 1),
    finrank_span_singleton (single_one_ne_zero 2),
    finrank_span_singleton hv₂,
    finrank_span_singleton hw, ?_, ?_, ?_⟩
  · intro hdisj
    have hmem : w ∈ W ⊓ (U₁ ⊔ U₂ ⊔ V₁ ⊔ V₂) := by
      refine ⟨subset_span rfl, ?_⟩
      exact mem_sup_left (mem_sup_left (add_mem (mem_sup_left (subset_span rfl))
        (mem_sup_right (subset_span rfl))))
    rw [hdisj.eq_bot, mem_bot] at hmem
    exact hw hmem
  · ext j
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.comp_apply,
      _root_.LinearMap.zero_apply, subtype_apply, φ₁, φ₂, ψ₁, ψ₂, θ, mkMap,
      _root_.LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul]
    fin_cases j <;> simp [v₂, w, e₀, e₁, e₂] <;> ring
  · intro h0
    have h1 := congrArg (fun x : W ↦ (x : Fin 3 → ℚ)) (DFunLike.congr_fun h0 1)
    simp only [θ, mkMap, _root_.LinearMap.coe_mk, AddHom.coe_mk, one_smul,
      _root_.LinearMap.zero_apply, ZeroMemClass.coe_zero, neg_eq_zero] at h1
    exact hw h1

end Submodule

end Witnesses

end PaperLib
