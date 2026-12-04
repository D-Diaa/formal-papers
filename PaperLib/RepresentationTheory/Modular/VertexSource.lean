module

public import PaperLib.RepresentationTheory.Induction.RelativeProjectivity
public import PaperLib.RepresentationTheory.Modular.GreenVertex
public import PaperLib.RepresentationTheory.Modular.GreenSource
public import PaperLib.RepresentationTheory.Induction.Duality
public import TauCeti.RepresentationTheory.Rep.Dual
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.Rat

import TauCeti.RepresentationTheory.Induction.Projection
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.RingTheory.KrullSchmidt.Cancellation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Relative Projectivity, Krull–Schmidt Decomposition, Vertices, and Sources

This module develops the core theory of modular representation theory for finite groups in
`namespace ModularRep`, built on canonical `Rep k G` and `ModuleCat k[G]` carriers under
standard Lean axioms:

1. **Relative `H`-projectivity and Higman's criterion** (`ModularRep.IsRelativelyProjective`,
   `ModularRep.higman_relativeProjectivity_tfae`): five-way equivalence between relative
   `H`-projectivity, direct summand of an induced module, direct summand of `Ind_H^G Res_H^G M`,
   existence of an `H`-endomorphism of trace `1`, and splitting of all `H`-split epimorphisms onto
   `M`; automatic relative projectivity when `[G : H]` is invertible, when `p ∤ [G : H]`, at Sylow
   `p`-subgroups, and in characteristic `0`; closure under tensor products (left and right via the
   projection formula), duality (with full equivalence for reflexive modules), retracts,
   biproducts, monotonicity, induction, conjugation, and the Mackey restriction theorem for
   indecomposable/local-endomorphism summands.
2. **Krull–Schmidt theorem for `k`-finite representations and `k[G]`-modules**
   (`ModularRep.krullSchmidt_rep_existence`,
   `ModularRep.krullSchmidt_rep_existence_of_henselianRing`,
   `ModularRep.krullSchmidt_rep_uniqueness`,
   `ModularRep.krullSchmidt_rep_uniqueness_of_henselianRing`,
   `ModularRep.krullSchmidt_rep_cancellation`,
   `ModularRep.krullSchmidt_rep_cancellation_of_henselianRing`,
   `ModularRep.krullSchmidt_moduleCat_monoidAlgebra_existence`,
   `ModularRep.krullSchmidt_moduleCat_monoidAlgebra_uniqueness`,
   `ModularRep.indecomposable_dual_iff`): existence, uniqueness up to permutation and isomorphism,
   and cancellation over both fields and arbitrary Henselian local rings (via Nakayama's lemma on
   the residue-field fiber, without Noetherian hypotheses), together with transport to
   `ModuleCat k[G]` and invariance of indecomposability under duality.
3. **Green vertices and sources** (`ModularRep.IsVertexOf`, `ModularRep.IsSourceOf`): existence,
   `p`-subgroup property, subconjugacy under relative projectivity, conjugacy uniqueness,
   characterization of projective modules as vertex-`⊥` modules, invariance of vertices under
   duality (`ModularRep.isVertexOf_dual_iff`), vertex bounds for summands of induced modules
   (`ModularRep.IsVertexOf.isSubconjugate_of_retract_ind`,
   `ModularRep.IsVertexOf.isSubconjugate_map_of_retract_ind`), existence and `N_G(P)`-conjugacy
   uniqueness of sources, conjugation of sources, and duality of sources
   (`ModularRep.IsSourceOf.dual`).
4. **Non-vacuity and sharpness witnesses**: concrete characteristic-`2` separation on
   `C₂ = Multiplicative (ZMod 2)` over `ZMod 2` (trivial module vs. left regular module) and
   characteristic-`0` contrast over `ℚ`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra Pointwise TensorProduct

namespace ModularRep

universe u v w w'

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-! ### Section 1: Relative `H`-Projectivity and Higman's Criterion -/

section RelativeProjectivity

/-- A representation `M : Rep k G` is *relatively `H`-projective* if it is a direct summand of
`Ind_H^G Res_H^G M` via a section of the induction–restriction counit. -/
def IsRelativelyProjective (k : Type u) (G : Type v) [CommRing k] [Group G]
    (H : Subgroup G) (M : Rep.{max u v w} k G) : Prop :=
  M.IsRelProjective H

/-- Definitional unfolding of `ModularRep.IsRelativelyProjective`. -/
theorem isRelativelyProjective_def (k : Type u) (G : Type v) [CommRing k] [Group G]
    (H : Subgroup G) (M : Rep.{max u v w} k G) :
    IsRelativelyProjective k G H M = M.IsRelProjective H := by
  exact rfl

/-- Equivalence characterization of `ModularRep.IsRelativelyProjective`. -/
@[simp, grind =]
theorem isRelativelyProjective_iff {k : Type u} {G : Type v} [CommRing k] [Group G]
    {H : Subgroup G} {M : Rep.{max u v w} k G} :
    IsRelativelyProjective k G H M ↔ M.IsRelProjective H := by
  exact Iff.rfl

/-- **Higman's Criterion**: for a finite-index subgroup `H ≤ G` and `M : Rep k G`, the following
five conditions are equivalent:
1. `M` is relatively `H`-projective;
2. `M` is a retract of `Ind_H^G N` for some `N : Rep k H`;
3. `M` is a retract of `Ind_H^G Res_H^G M`;
4. there exists an `H`-endomorphism `φ` of `Res_H^G M` with `Tr_H^G(φ) = 𝟙 M`;
5. every `G`-morphism `p : X ⟶ M` that splits after restriction to `H` splits in `Rep k G`. -/
theorem higman_relativeProjectivity_tfae {k : Type u} {G : Type v} [CommRing k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] (M : Rep.{max u v w} k G) :
    List.TFAE
      [IsRelativelyProjective k G H M,
       ∃ (N : Rep.{max u v w} k H), Nonempty (Retract M (Rep.ind H.subtype N)),
       Nonempty (Retract M (Rep.ind H.subtype (Rep.res H.subtype M))),
       ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, Rep.relTrace H φ = 𝟙 M,
       ∀ ⦃X : Rep.{max u v w} k G⦄ (p : X ⟶ M),
         (∃ sH : Rep.res H.subtype M ⟶ Rep.res H.subtype X,
           sH ≫ (Rep.resFunctor H.subtype).map p = 𝟙 (Rep.res H.subtype M)) →
         ∃ s : M ⟶ X, s ≫ p = 𝟙 M] := by
  tfae_have 1 ↔ 2 := by
    rw [isRelativelyProjective_iff, Rep.isRelProjective_iff_exists_retract_ind]
    constructor
    · rintro ⟨N, i, r, hir⟩; exact ⟨N, ⟨⟨i, r, hir⟩⟩⟩
    · rintro ⟨N, ⟨r⟩⟩; exact ⟨N, r.i, r.r, r.retract⟩
  tfae_have 1 → 3 := by
    intro hM
    obtain ⟨σ, hσ⟩ := Rep.isRelProjective_iff.mp hM
    exact ⟨⟨σ, (Rep.indResAdjunction k H.subtype).counit.app M, hσ⟩⟩
  tfae_have 3 → 2 := fun h ↦ ⟨Rep.res H.subtype M, h⟩
  tfae_have 1 ↔ 4 := by
    rw [isRelativelyProjective_iff, Rep.isRelProjective_iff_exists_relTrace_eq_id]
  tfae_have 1 → 5 := by
    intro hM X p hsH
    exact (Rep.isRelProjective_iff_forall_lifting.mp hM) p (𝟙 M) hsH
  tfae_have 5 → 1 := by
    intro hsplit
    rw [isRelativelyProjective_iff, Rep.isRelProjective_iff]
    refine hsplit ((Rep.indResAdjunction k H.subtype).counit.app M) ?_
    exact ⟨(Rep.indResAdjunction k H.subtype).unit.app (Rep.res H.subtype M),
      (Rep.indResAdjunction k H.subtype).right_triangle_components M⟩
  tfae_finish

/-- Every representation is relatively `⊤`-projective. -/
theorem isRelativelyProjective_top {k : Type u} {G : Type v} [CommRing k] [Group G]
    (M : Rep.{max u v w} k G) : IsRelativelyProjective k G ⊤ M :=
  Rep.isRelProjective_top M

/-- Every induced representation `Ind_H^G N` is relatively `H`-projective. -/
theorem isRelativelyProjective_ind {k : Type u} {G : Type v} [CommRing k] [Group G]
    (H : Subgroup G) (N : Rep.{max u v w} k H) :
    IsRelativelyProjective k G H (Rep.ind H.subtype N) :=
  Rep.isRelProjective_ind H N

/-- If `[G : H]` is a unit in `k`, then every `M : Rep k G` is relatively `H`-projective. -/
theorem isRelativelyProjective_of_isUnit_index {k : Type u} {G : Type v} [CommRing k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] (hH : IsUnit (H.index : k)) (M : Rep.{max u v w} k G) :
    IsRelativelyProjective k G H M :=
  Rep.isRelProjective_of_isUnit_index H hH M

/-- Over a field `k` of characteristic `p`, if `p ∤ [G : H]`, then every `M : Rep k G` is
relatively `H`-projective. -/
theorem isRelativelyProjective_of_not_dvd_index {k : Type u} {G : Type v} [Field k] [Group G]
    (p : ℕ) [CharP k p] (H : Subgroup G) [H.FiniteIndex] (hp : ¬ p ∣ H.index)
    (M : Rep.{max u v w} k G) : IsRelativelyProjective k G H M := by
  have hne : (H.index : k) ≠ 0 := fun h0 ↦ hp ((CharP.cast_eq_zero_iff k p H.index).mp h0)
  exact isRelativelyProjective_of_isUnit_index H (isUnit_iff_ne_zero.mpr hne) M

/-- Over a field `k` of prime characteristic `p`, every representation of a finite group `G` is
relatively `P`-projective for any Sylow `p`-subgroup `P` of `G`. -/
theorem isRelativelyProjective_of_sylow {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] [CharP k p] (P : Sylow p G) (M : Rep.{max u v w} k G) :
    IsRelativelyProjective k G P.toSubgroup M :=
  Rep.isRelProjective_sylow P M

/-- **Maschke relative projectivity in characteristic `0`**: over a field `k` of characteristic
`0`, every representation of a finite group `G` is relatively `H`-projective for every subgroup
`H ≤ G` (including `H = ⊥`). -/
theorem isRelativelyProjective_of_charZero {k : Type u} {G : Type v} [Field k] [CharZero k]
    [Group G] [Finite G] (H : Subgroup G) (M : Rep.{max u v w} k G) :
    IsRelativelyProjective k G H M := by
  have hne : (H.index : k) ≠ 0 := Nat.cast_ne_zero.mpr (Subgroup.index_ne_zero_of_finite)
  exact isRelativelyProjective_of_isUnit_index H (isUnit_iff_ne_zero.mpr hne) M

/-- Relative `H`-projectivity passes to retracts (direct summands). -/
theorem IsRelativelyProjective.of_retract {k : Type u} {G : Type v} [CommRing k] [Group G]
    {H : Subgroup G} {M N : Rep.{max u v w} k G} (hN : IsRelativelyProjective k G H N)
    (r : Retract M N) : IsRelativelyProjective k G H M :=
  Rep.IsRelProjective.of_retract r.i r.r r.retract hN

/-- Relative `H`-projectivity is preserved by isomorphisms. -/
theorem IsRelativelyProjective.of_iso {k : Type u} {G : Type v} [CommRing k] [Group G]
    {H : Subgroup G} {M N : Rep.{max u v w} k G} (hM : IsRelativelyProjective k G H M)
    (e : M ≅ N) : IsRelativelyProjective k G H N :=
  Rep.IsRelProjective.of_iso e hM

/-- Isomorphic representations have the same relative `H`-projectivity. -/
theorem isRelativelyProjective_congr {k : Type u} {G : Type v} [CommRing k] [Group G]
    {H : Subgroup G} {M N : Rep.{max u v w} k G} (e : M ≅ N) :
    IsRelativelyProjective k G H M ↔ IsRelativelyProjective k G H N :=
  Rep.isRelProjective_congr e

/-- Finite binary biproducts of relatively `H`-projective representations are relatively
`H`-projective. -/
theorem IsRelativelyProjective.biprod {k : Type u} {G : Type v} [CommRing k] [Group G]
    {H : Subgroup G} {M N : Rep.{max u v w} k G} (hM : IsRelativelyProjective k G H M)
    (hN : IsRelativelyProjective k G H N) : IsRelativelyProjective k G H (M ⊞ N) :=
  Rep.IsRelProjective.biprod hM hN

/-- Monotonicity of relative projectivity along subgroup inclusions `K ≤ H`. -/
theorem IsRelativelyProjective.mono {k : Type u} {G : Type v} [CommRing k] [Group G]
    {K H : Subgroup G} (hKH : K ≤ H) {M : Rep.{max u v w} k G}
    (hM : IsRelativelyProjective k G K M) : IsRelativelyProjective k G H M :=
  Rep.IsRelProjective.mono hKH hM

/-- Transitivity of relative projectivity under induction from `N ≤ G`. -/
theorem IsRelativelyProjective.ind_map_subtype {k G : Type u} [CommRing k] [Group G]
    {N : Subgroup G} {H_N : Subgroup N} {W : Rep.{u} k N}
    (hW : IsRelativelyProjective k N H_N W) :
    IsRelativelyProjective k G (H_N.map N.subtype) (Rep.ind N.subtype W) :=
  Rep.IsRelProjective.ind_map_subtype hW

/-- Relative projectivity is invariant under subgroup conjugation. -/
theorem isRelativelyProjective_conj_smul_iff {k : Type u} {G : Type v} [CommRing k] [Group G]
    (g : G) (H : Subgroup G) (M : Rep.{max u v w} k G) :
    IsRelativelyProjective k G (MulAut.conj g • H) M ↔ IsRelativelyProjective k G H M :=
  Rep.isRelProjective_conj_smul_iff g H M

/-- Monotonicity of relative projectivity along subconjugacy `H₁ ≤_G H₂`. -/
theorem IsRelativelyProjective.of_isSubconjugate {k : Type u} {G : Type v} [CommRing k] [Group G]
    {H₁ H₂ : Subgroup G} (h : Subgroup.IsSubconjugate H₁ H₂) {M : Rep.{max u v w} k G}
    (hM : IsRelativelyProjective k G H₁ M) : IsRelativelyProjective k G H₂ M :=
  Rep.IsRelProjective.of_isSubconjugate h hM

/-- **Tensor product closure (left)**: if `M` is relatively `H`-projective, then `M ⊗ N` is
relatively `H`-projective for every `N : Rep k G`. -/
theorem IsRelativelyProjective.tensor_left {k G : Type u} [CommRing k] [Group G]
    {H : Subgroup G} {M N : Rep.{u} k G} (hM : IsRelativelyProjective k G H M) :
    IsRelativelyProjective k G H (M ⊗ N) := by
  obtain ⟨σ, hσ⟩ := Rep.isRelProjective_iff.mp hM
  let rM : Retract M (Rep.ind H.subtype (Rep.res H.subtype M)) :=
    ⟨σ, (Rep.indResAdjunction k H.subtype).counit.app M, hσ⟩
  let rTensor : Retract (M ⊗ N) (Rep.ind H.subtype (Rep.res H.subtype M) ⊗ N) :=
    ⟨rM.i ▷ N, rM.r ▷ N, by rw [← comp_whiskerRight, rM.retract, id_whiskerRight]⟩
  let eProj := (TauCeti.indProjection H.subtype (Rep.res H.subtype M) N).symm
  exact (isRelativelyProjective_ind H (Rep.res H.subtype M ⊗ Rep.res H.subtype N)).of_retract
    (rTensor.trans (Retract.ofIso eProj))

/-- **Tensor product closure (right)**: if `M` is relatively `H`-projective, then `N ⊗ M` is
relatively `H`-projective for every `N : Rep k G`. -/
theorem IsRelativelyProjective.tensor_right {k G : Type u} [CommRing k] [Group G]
    {H : Subgroup G} {M N : Rep.{u} k G} (hM : IsRelativelyProjective k G H M) :
    IsRelativelyProjective k G H (N ⊗ M) :=
  (hM.tensor_left (N := N)).of_iso (β_ M N)

/-- **Duality closure**: for a finite-index subgroup `H ≤ G`, if `M` is relatively `H`-projective,
then its contragredient dual `M.dual` is relatively `H`-projective. -/
theorem IsRelativelyProjective.dual {k G : Type u} [CommRing k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] {M : Rep.{u} k G} (hM : IsRelativelyProjective k G H M) :
    IsRelativelyProjective k G H M.dual := by
  obtain ⟨σ, hσ⟩ := Rep.isRelProjective_iff.mp hM
  let ε := (Rep.indResAdjunction k H.subtype).counit.app M
  let rDual : Retract M.dual (Rep.ind H.subtype (Rep.res H.subtype M)).dual :=
    ⟨Rep.dualMap ε, Rep.dualMap σ, by rw [← Rep.dualMap_comp, hσ, Rep.dualMap_id]⟩
  let eDual := Rep.dualIndIsoIndDual H (Rep.res H.subtype M)
  exact (isRelativelyProjective_ind H (Rep.res H.subtype M).dual).of_retract
    (rDual.trans (Retract.ofIso eDual))

/-- **Duality equivalence for reflexive modules**: for a finite-index subgroup `H ≤ G` and a
`k`-reflexive representation `M` (in particular, any finite-dimensional representation over a
field), `M.dual` is relatively `H`-projective if and only if `M` is. -/
theorem isRelativelyProjective_dual_iff {k G : Type u} [CommRing k] [Group G]
    {H : Subgroup G} [H.FiniteIndex] {M : Rep.{u} k G} [Module.IsReflexive k M] :
    IsRelativelyProjective k G H M.dual ↔ IsRelativelyProjective k G H M :=
  ⟨fun h ↦ h.dual.of_iso (Rep.doubleDualIso M).symm, IsRelativelyProjective.dual⟩

/-- **Mackey restriction theorem for relative projectivity**: if `M : Rep k G` is relatively
`K`-projective and `N : Rep k H` is a retract of `Res_H^G M` with local endomorphism ring, then
there exists `g : G` such that `N` is relatively `((H ⊓ MulAut.conj g • K).subgroupOf H)`-
projective. -/
theorem IsRelativelyProjective.exists_isRelativelyProjective_inf_conj_of_retract_res
    {k G : Type u} [CommRing k] [Group G] [Finite G] {K H : Subgroup G}
    {M : Rep.{u} k G} {N : Rep.{u} k H} [IsLocalRing (End N)]
    (hM : IsRelativelyProjective k G K M) (r : Retract N (Rep.res H.subtype M)) :
    ∃ g : G, IsRelativelyProjective k H ((H ⊓ MulAut.conj g • K).subgroupOf H) N := by
  obtain ⟨σ, hσ⟩ := Rep.isRelProjective_iff.mp hM
  let rM : Retract M (Rep.ind K.subtype (Rep.res K.subtype M)) :=
    ⟨σ, (Rep.indResAdjunction k K.subtype).counit.app M, hσ⟩
  let eMack := Rep.mackeyDecomposition (H := K) (K := H) (Rep.res K.subtype M) ≪≫
    Rep.directSumIsoBiproduct (fun D : DoubleCoset.Quotient (H : Set G) (K : Set G) ↦
      Rep.mackeySummand K H D.out (Rep.res K.subtype M))
  let rTotal := (r.trans (rM.map (Rep.resFunctor H.subtype))).trans (Retract.ofIso eMack)
  obtain ⟨D, ⟨rD⟩⟩ := Rep.exists_retract_of_retract_biproduct rTotal
  exact ⟨D.out, (Rep.isRelProjective_mackeySummand K H D.out (Rep.res K.subtype M)).of_retract
    rD.i rD.r rD.retract⟩

end RelativeProjectivity

/-! ### Section 2: Krull–Schmidt Theorem and Duality Invariance -/

section KrullSchmidt

private def residueTensorToQuot {k : Type u} [CommRing k] [IsLocalRing k]
    (M : Type u) [AddCommGroup M] [Module k M] :
    ((k ⧸ IsLocalRing.maximalIdeal k) ⊗[k] M) →ₗ[k]
      (M ⧸ (IsLocalRing.maximalIdeal k • (⊤ : Submodule k M))) :=
  let I := IsLocalRing.maximalIdeal k
  let q := I • (⊤ : Submodule k M)
  let φ : k →ₗ[k] (M →ₗ[k] M ⧸ q) :=
    { toFun := fun r ↦ r • q.mkQ
      map_add' := fun r s ↦ by ext m; simp [add_smul]
      map_smul' := fun r s ↦ by ext m; simp [mul_smul] }
  have hker : I ≤ LinearMap.ker φ := fun r hr ↦ by
    rw [LinearMap.mem_ker]
    ext m
    change r • q.mkQ m = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  TensorProduct.lift (Submodule.liftQ I φ hker)

private lemma residueTensorToQuot_surjective {k : Type u} [CommRing k] [IsLocalRing k]
    (M : Type u) [AddCommGroup M] [Module k M] :
    Function.Surjective (residueTensorToQuot (k := k) M) := by
  intro y
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
  refine ⟨(Ideal.Quotient.mk (IsLocalRing.maximalIdeal k) (1 : k)) ⊗ₜ[k] m, ?_⟩
  rw [residueTensorToQuot, TensorProduct.lift.tmul]
  change (1 : k) • (IsLocalRing.maximalIdeal k • (⊤ : Submodule k M)).mkQ m = _
  simp

private lemma finrank_residueTensor_pos_of_not_isZero {k G : Type u} [CommRing k] [IsLocalRing k]
    [Group G] (M : Rep.{u} k G) [Module.Finite k M] (hM : ¬ IsZero M) :
    0 < Module.finrank (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField k ⊗[k] M) := by
  let I := IsLocalRing.maximalIdeal k
  have hnt : Nontrivial (IsLocalRing.ResidueField k ⊗[k] M) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton ((k ⧸ I) ⊗[k] M) := hsub
    have hqsub : Subsingleton (M ⧸ (I • (⊤ : Submodule k M))) :=
      (residueTensorToQuot_surjective (k := k) (M : Type u)).subsingleton
    have htop : (⊤ : Submodule k M) ≤ I • (⊤ : Submodule k M) := by
      intro x _
      have h0 : Submodule.Quotient.mk (p := I • (⊤ : Submodule k M)) x = 0 :=
        Subsingleton.elim _ _
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    have hle : I ≤ Ring.jacobson k := by
      rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hbot : (⊤ : Submodule k M) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ Module.Finite.fg_top htop hle
    have hMsub : Subsingleton M := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x ∈ (⊥ : Submodule k M) := hbot ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule k M) := hbot ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]
    apply hM
    rw [IsZero.iff_id_eq_zero]
    ext x
    exact Subsingleton.elim _ _
  exact Module.finrank_pos

private def residueTensorProdEquiv {k : Type u} [CommRing k] [IsLocalRing k]
    (A B : Type u) [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] :
    (IsLocalRing.ResidueField k ⊗[k] (A × B)) ≃ₗ[IsLocalRing.ResidueField k]
      ((IsLocalRing.ResidueField k ⊗[k] A) × (IsLocalRing.ResidueField k ⊗[k] B)) := by
  let K := IsLocalRing.ResidueField k
  let toFun : (K ⊗[k] (A × B)) →ₗ[K] ((K ⊗[k] A) × (K ⊗[k] B)) :=
    LinearMap.prod
      (LinearMap.baseChange K (LinearMap.fst k A B))
      (LinearMap.baseChange K (LinearMap.snd k A B))
  let invFun : ((K ⊗[k] A) × (K ⊗[k] B)) →ₗ[K] (K ⊗[k] (A × B)) :=
    LinearMap.coprod
      (LinearMap.baseChange K (LinearMap.inl k A B))
      (LinearMap.baseChange K (LinearMap.inr k A B))
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · ext x <;> simp [toFun, invFun]
  · apply LinearMap.restrictScalars_injective k
    apply TensorProduct.ext'
    rintro c ⟨a, b⟩
    change (c ⊗ₜ[k] (a, (0 : B))) + (c ⊗ₜ[k] ((0 : A), b)) = c ⊗ₜ[k] (a, b)
    rw [← TensorProduct.tmul_add]
    simp

private lemma finrank_residueTensor_biprod {k G : Type u} [CommRing k] [IsLocalRing k] [Group G]
    (M A B : Rep.{u} k G) [Module.Finite k A] [Module.Finite k B] (e : M ≅ A ⊞ B) :
    Module.finrank (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField k ⊗[k] M) =
      Module.finrank (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField k ⊗[k] A) +
      Module.finrank (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField k ⊗[k] B) := by
  let K := IsLocalRing.ResidueField k
  let eLin : M.V ≃ₗ[k] (A.V × B.V) :=
    { toFun := fun m ↦ ((e.hom ≫ biprod.fst).hom m, (e.hom ≫ biprod.snd).hom m)
      invFun := fun p ↦ (biprod.inl ≫ e.inv).hom p.1 + (biprod.inr ≫ e.inv).hom p.2
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp
      left_inv := fun m ↦ by
        have htot : (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv) +
            (e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv) = 𝟙 M := by
          rw [← Preadditive.comp_add, ← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
            ← Preadditive.add_comp, biprod.total, Category.id_comp, Iso.hom_inv_id]
        have hm := congrArg (fun f : M ⟶ M ↦ f.hom m) htot
        change (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv).hom m +
          (e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv).hom m = m at hm
        simpa using hm
      right_inv := fun ⟨a, b⟩ ↦ by
        have h1 : (biprod.fst : A ⊞ B ⟶ A).hom ((biprod.inl : A ⟶ A ⊞ B).hom a) = a :=
          congrArg (fun f : A ⟶ A ↦ f.hom a) (biprod.inl_fst (X := A) (Y := B))
        have h2 : (biprod.fst : A ⊞ B ⟶ A).hom ((biprod.inr : B ⟶ A ⊞ B).hom b) = 0 :=
          congrArg (fun f : B ⟶ A ↦ f.hom b) (biprod.inr_fst (X := A) (Y := B))
        have h3 : (biprod.snd : A ⊞ B ⟶ B).hom ((biprod.inl : A ⟶ A ⊞ B).hom a) = 0 :=
          congrArg (fun f : A ⟶ B ↦ f.hom a) (biprod.inl_snd (X := A) (Y := B))
        have h4 : (biprod.snd : A ⊞ B ⟶ B).hom ((biprod.inr : B ⟶ A ⊞ B).hom b) = b :=
          congrArg (fun f : B ⟶ B ↦ f.hom b) (biprod.inr_snd (X := A) (Y := B))
        ext
        · simp [h1, h2]
        · simp [h3, h4] }
  let eBase : (K ⊗[k] M.V) ≃ₗ[K] (K ⊗[k] (A.V × B.V)) := eLin.baseChange k K M.V (A.V × B.V)
  rw [(eBase.trans (residueTensorProdEquiv A.V B.V)).finrank_eq, Module.finrank_prod]

private def biproductFinAppendIso {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {m n : ℕ} (P : Fin m → C) (Q : Fin n → C) :
    (biproduct P) ⊞ (biproduct Q) ≅ biproduct (Fin.append P Q) := by
  let eSum : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  have hleft (i : Fin m) : Fin.append P Q (Fin.castAdd n i) = P i := Fin.append_left P Q i
  have hright (j : Fin n) : Fin.append P Q (Fin.natAdd m j) = Q j := Fin.append_right P Q j
  refine
    { hom := biprod.desc
        (biproduct.desc fun i ↦ eqToHom (hleft i).symm ≫
          biproduct.ι (Fin.append P Q) (Fin.castAdd n i))
        (biproduct.desc fun j ↦ eqToHom (hright j).symm ≫
          biproduct.ι (Fin.append P Q) (Fin.natAdd m j))
      inv := biproduct.desc fun k ↦
        match h : eSum.symm k with
        | Sum.inl i =>
            eqToHom (by
              have hk : Fin.castAdd n i = k := by
                have := congrArg eSum h
                simpa [eSum, finSumFinEquiv_apply_left] using this.symm
              rw [← hk, hleft]) ≫ biproduct.ι P i ≫ biprod.inl
        | Sum.inr j =>
            eqToHom (by
              have hk : Fin.natAdd m j = k := by
                have := congrArg eSum h
                simpa [eSum, finSumFinEquiv_apply_right] using this.symm
              rw [← hk, hright]) ≫ biproduct.ι Q j ≫ biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biproduct.hom_ext'
          intro i
          simp only [biprod.inl_desc_assoc, biproduct.ι_desc_assoc, Category.assoc,
            biproduct.ι_desc, Category.comp_id]
          have hsymm : eSum.symm (Fin.castAdd n i) = Sum.inl i := by
            simp [eSum]
          split <;> simp_all
        · apply biproduct.hom_ext'
          intro j
          simp only [biprod.inr_desc_assoc, biproduct.ι_desc_assoc, Category.assoc,
            biproduct.ι_desc, Category.comp_id]
          have hsymm : eSum.symm (Fin.natAdd m j) = Sum.inr j := by
            simp [eSum]
          split <;> simp_all
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro k
        simp only [biproduct.ι_desc_assoc, Category.comp_id]
        split
        · rename_i i hi
          have hk : Fin.castAdd n i = k := by
            have := congrArg eSum hi
            simpa [eSum, finSumFinEquiv_apply_left] using this.symm
          subst hk
          simp
        · rename_i j hj
          have hk : Fin.natAdd m j = k := by
            have := congrArg eSum hj
            simpa [eSum, finSumFinEquiv_apply_right] using this.symm
          subst hk
          simp }

private def biprodLeftZeroIso {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {Z R : C} (hZ : IsZero Z) : Z ⊞ R ≅ R where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext'
    · exact hZ.eq_of_src _ _
    · simp
  inv_hom_id := by simp

private lemma isZero_biproduct_finZero {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] (P : Fin 0 → C) : IsZero (biproduct P) := by
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext'
  intro i
  exact i.elim0

private lemma exists_indecomposable_iso_biproduct_of_isLocalRing {k G : Type u} [CommRing k]
    [IsLocalRing k] [Group G] (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (n : ℕ) (P : Fin n → Rep.{u} k G), (∀ i, Indecomposable (P i)) ∧
      (∀ i, Module.Finite k (P i)) ∧ Nonempty (M ≅ biproduct P) := by
  let d : Rep.{u} k G → ℕ := fun X ↦
    Module.finrank (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField k ⊗[k] X)
  suffices h : ∀ N : ℕ, ∀ X : Rep.{u} k G, [Module.Finite k X] → d X ≤ N →
      ∃ (n : ℕ) (P : Fin n → Rep.{u} k G), (∀ i, Indecomposable (P i)) ∧
        (∀ i, Module.Finite k (P i)) ∧ Nonempty (X ≅ biproduct P) by
    exact h (d M) M le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro X _ hdX
    by_cases hzero : IsZero X
    · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ⟨?_⟩⟩
      exact hzero.iso (isZero_biproduct_finZero Fin.elim0)
    · by_cases hind : Indecomposable X
      · refine ⟨1, fun _ ↦ X, fun _ ↦ hind, fun _ ↦ inferInstance, ⟨?_⟩⟩
        exact
          { hom := biproduct.ι (fun _ : Fin 1 ↦ X) 0
            inv := biproduct.π (fun _ : Fin 1 ↦ X) 0
            hom_inv_id := by simp
            inv_hom_id := by
              apply biproduct.hom_ext'
              intro i
              fin_cases i
              simp }
      · have hdecomp : ∃ A B : Rep.{u} k G,
            Nonempty (X ≅ A ⊞ B) ∧ ¬ IsZero A ∧ ¬ IsZero B := by
          by_contra hno
          apply hind
          refine ⟨hzero, fun A B hAB ↦ ?_⟩
          by_contra hnot
          push Not at hnot
          exact hno ⟨A, B, ⟨hAB⟩, hnot.1, hnot.2⟩
        obtain ⟨A, B, ⟨eAB⟩, hAnz, hBnz⟩ := hdecomp
        have hAfin : Module.Finite k A :=
          Rep.module_finite_of_retract ⟨biprod.inl ≫ eAB.inv, eAB.hom ≫ biprod.fst, by simp⟩
        have hBfin : Module.Finite k B :=
          Rep.module_finite_of_retract ⟨biprod.inr ≫ eAB.inv, eAB.hom ≫ biprod.snd, by simp⟩
        have hsum : d X = d A + d B := finrank_residueTensor_biprod X A B eAB
        have hApos : 0 < d A := finrank_residueTensor_pos_of_not_isZero A hAnz
        have hBpos : 0 < d B := finrank_residueTensor_pos_of_not_isZero B hBnz
        obtain ⟨m, P, hPind, hPfin, ⟨eP⟩⟩ := ih (d A) (by omega) A le_rfl
        obtain ⟨n, Q, hQind, hQfin, ⟨eQ⟩⟩ := ih (d B) (by omega) B le_rfl
        refine ⟨m + n, Fin.append P Q, ?_, ?_,
          ⟨eAB ≪≫ biprod.mapIso eP eQ ≪≫ biproductFinAppendIso P Q⟩⟩
        · intro i
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
          · rw [Fin.append_left]; exact hPind a
          · rw [Fin.append_right]; exact hQind b
        · intro i
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
          · rw [Fin.append_left]; exact hPfin a
          · rw [Fin.append_right]; exact hQfin b

private lemma nonempty_iso_right_of_biprod_iso_of_isLocalRing_end {k G : Type u} [CommRing k]
    [Group G] {W R₁ R₂ : Rep.{u} k G} [IsLocalRing (End W)] (e : W ⊞ R₁ ≅ W ⊞ R₂) :
    Nonempty (R₁ ≅ R₂) := by
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)
  have : PreservesBinaryBiproducts E.functor :=
    preservesBinaryBiproducts_of_preservesBiproducts E.functor
  let eMod₁ := E.functor.mapBiprod W R₁ ≪≫ ModuleCat.biprodIsoProd _ _
  let eMod₂ := E.functor.mapBiprod W R₂ ≪≫ ModuleCat.biprodIsoProd _ _
  let linEq : (R₁.ρ.asModule × W.ρ.asModule) ≃ₗ[k[G]] (R₂.ρ.asModule × W.ρ.asModule) :=
    (LinearEquiv.prodComm k[G] R₁.ρ.asModule W.ρ.asModule).trans <|
      (eMod₁.symm ≪≫ E.functor.mapIso e ≪≫ eMod₂).toLinearEquiv.trans <|
        LinearEquiv.prodComm k[G] W.ρ.asModule R₂.ρ.asModule
  have : IsLocalRing (Module.End k[G] W.ρ.asModule) :=
    (Rep.endRingEquivAsModuleEnd W).isLocalRing
  obtain ⟨eR⟩ := TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isLocalRing_end
    (A := k[G]) (P := W.ρ.asModule) ⟨linEq⟩
  exact ⟨E.fullyFaithfulFunctor.preimageIso eR.toModuleIso⟩

private lemma nonempty_iso_right_of_biproduct_biprod_iso {k G : Type u} [CommRing k] [Group G]
    {n : ℕ} (P : Fin n → Rep.{u} k G) (hP : ∀ i, IsLocalRing (End (P i)))
    {R₁ R₂ : Rep.{u} k G} (e : biproduct P ⊞ R₁ ≅ biproduct P ⊞ R₂) :
    Nonempty (R₁ ≅ R₂) := by
  induction n generalizing R₁ R₂ with
  | zero =>
    have hZ : IsZero (biproduct P) := isZero_biproduct_finZero P
    exact ⟨(biprodLeftZeroIso hZ).symm ≪≫ e ≪≫ biprodLeftZeroIso hZ⟩
  | succ n ih =>
    let P₀ : Fin n → Rep.{u} k G := fun i ↦ P i.castSucc
    let P₁ : Fin 1 → Rep.{u} k G := fun _ ↦ P (Fin.last n)
    have hsplit : biproduct P ≅ biproduct P₀ ⊞ P (Fin.last n) := by
      have heq : Fin.append P₀ P₁ = P := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
          conv_lhs => rw [hlast, Fin.append_right]
        · have hcast : j.castSucc = Fin.castAdd 1 j := rfl
          conv_lhs => rw [hcast, Fin.append_left]
      let e1 : biproduct P ≅ biproduct (Fin.append P₀ P₁) := eqToIso (by rw [heq])
      let eLast : biproduct P₁ ≅ P (Fin.last n) :=
        { hom := biproduct.π P₁ 0
          inv := biproduct.ι P₁ 0
          hom_inv_id := by
            apply biproduct.hom_ext'
            intro i; fin_cases i; simp
          inv_hom_id := by
            change biproduct.ι P₁ 0 ≫ biproduct.π P₁ 0 = 𝟙 (P₁ 0)
            simp }
      exact e1 ≪≫ (biproductFinAppendIso P₀ P₁).symm ≪≫ biprod.mapIso (Iso.refl _) eLast
    have : IsLocalRing (End (P (Fin.last n))) := hP (Fin.last n)
    let eAssoc : biproduct P₀ ⊞ (P (Fin.last n) ⊞ R₁) ≅ biproduct P₀ ⊞ (P (Fin.last n) ⊞ R₂) :=
      (biprod.associator _ _ _).symm ≪≫ biprod.mapIso hsplit.symm (Iso.refl R₁) ≪≫ e ≪≫
        biprod.mapIso hsplit (Iso.refl R₂) ≪≫ biprod.associator _ _ _
    obtain ⟨eMid⟩ := ih P₀ (fun i ↦ hP i.castSucc) eAssoc
    exact nonempty_iso_right_of_biprod_iso_of_isLocalRing_end eMid

/-- **Krull–Schmidt existence in `Rep k G` over a field**: every finite-dimensional representation
`M : Rep k G` over a field `k` is isomorphic to a finite biproduct of finite-dimensional
indecomposable representations with local endomorphism rings. -/
theorem krullSchmidt_rep_existence {k G : Type u} [Field k] [Group G]
    (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (n : ℕ) (P : Fin n → Rep.{u} k G), (∀ i, Indecomposable (P i)) ∧
      (∀ i, Module.Finite k (P i)) ∧ (∀ i, IsLocalRing (End (P i))) ∧
      Nonempty (M ≅ biproduct P) :=
  Rep.exists_indecomposable_iso_biproduct_of_field M

/-- **Krull–Schmidt existence in `Rep k G` over a Henselian local ring**: every `k`-finite
representation `M : Rep k G` over a Henselian local ring `k` is isomorphic to a finite biproduct of
`k`-finite indecomposable representations with local endomorphism rings. -/
theorem krullSchmidt_rep_existence_of_henselianRing {k G : Type u} [CommRing k] [IsLocalRing k]
    [HenselianRing k (IsLocalRing.maximalIdeal k)] [Group G]
    (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (n : ℕ) (P : Fin n → Rep.{u} k G), (∀ i, Indecomposable (P i)) ∧
      (∀ i, Module.Finite k (P i)) ∧ (∀ i, IsLocalRing (End (P i))) ∧
      Nonempty (M ≅ biproduct P) := by
  obtain ⟨n, P, hPind, hPfin, hIso⟩ := exists_indecomposable_iso_biproduct_of_isLocalRing M
  refine ⟨n, P, hPind, hPfin, fun i ↦ ?_, hIso⟩
  have := hPfin i
  exact (Rep.indecomposable_iff_isLocalRing_end_of_henselianRing (P i)).mp (hPind i)

/-- **Krull–Schmidt uniqueness in `Rep k G` over a field**: any isomorphism between finite
biproducts of finite-dimensional indecomposable representations induces a bijection of summands
matching isomorphic factors. -/
theorem krullSchmidt_rep_uniqueness {k G : Type u} [Field k] [Group G]
    {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]
    (X : ι → Rep.{u} k G) (Y : κ → Rep.{u} k G)
    [∀ i, Module.Finite k (X i)] [∀ j, Module.Finite k (Y j)]
    (hX : ∀ i, Indecomposable (X i)) (hY : ∀ j, Indecomposable (Y j))
    [HasBiproduct X] [HasBiproduct Y] (e : biproduct X ≅ biproduct Y) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) :=
  TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing X Y
    (fun i ↦ (Rep.indecomposable_iff_isLocalRing_end_of_field (X i)).mp (hX i))
    (fun j ↦ (Rep.indecomposable_iff_isLocalRing_end_of_field (Y j)).mp (hY j)) e

/-- **Krull–Schmidt uniqueness in `Rep k G` over a Henselian local ring**: any isomorphism between
finite biproducts of `k`-finite indecomposable representations induces a bijection of summands
matching isomorphic factors. -/
theorem krullSchmidt_rep_uniqueness_of_henselianRing {k G : Type u} [CommRing k] [IsLocalRing k]
    [HenselianRing k (IsLocalRing.maximalIdeal k)] [Group G]
    {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]
    (X : ι → Rep.{u} k G) (Y : κ → Rep.{u} k G)
    [∀ i, Module.Finite k (X i)] [∀ j, Module.Finite k (Y j)]
    (hX : ∀ i, Indecomposable (X i)) (hY : ∀ j, Indecomposable (Y j))
    [HasBiproduct X] [HasBiproduct Y] (e : biproduct X ≅ biproduct Y) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) :=
  TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing X Y
    (fun i ↦ (Rep.indecomposable_iff_isLocalRing_end_of_henselianRing (X i)).mp (hX i))
    (fun j ↦ (Rep.indecomposable_iff_isLocalRing_end_of_henselianRing (Y j)).mp (hY j)) e

/-- **Krull–Schmidt cancellation in `Rep k G` over a field**: if `W` is finite-dimensional over a
field `k` and `W ⊞ R₁ ≅ W ⊞ R₂`, then `R₁ ≅ R₂`. -/
theorem krullSchmidt_rep_cancellation {k G : Type u} [Field k] [Group G]
    {W R₁ R₂ : Rep.{u} k G} [Module.Finite k W] (e : W ⊞ R₁ ≅ W ⊞ R₂) :
    Nonempty (R₁ ≅ R₂) :=
  Rep.nonempty_iso_right_of_biprod_iso e

/-- **Krull–Schmidt cancellation in `Rep k G` over a Henselian local ring**: if `W` is `k`-finite
over a Henselian local ring `k` and `W ⊞ R₁ ≅ W ⊞ R₂`, then `R₁ ≅ R₂`. -/
theorem krullSchmidt_rep_cancellation_of_henselianRing {k G : Type u} [CommRing k] [IsLocalRing k]
    [HenselianRing k (IsLocalRing.maximalIdeal k)] [Group G]
    {W R₁ R₂ : Rep.{u} k G} [Module.Finite k W] (e : W ⊞ R₁ ≅ W ⊞ R₂) :
    Nonempty (R₁ ≅ R₂) := by
  obtain ⟨n, P, _, _, hPloc, ⟨eW⟩⟩ := krullSchmidt_rep_existence_of_henselianRing W
  exact nonempty_iso_right_of_biproduct_biprod_iso P hPloc
    (biprod.mapIso eW.symm (Iso.refl R₁) ≪≫ e ≪≫ biprod.mapIso eW (Iso.refl R₂))

private def endRingEquivOfEquivalence {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryProducts C] (E : C ≌ D) (X : C) :
    End X ≃+* End (E.functor.obj X) :=
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
  { toFun := fun f ↦ End.of (E.functor.map f.asHom)
    invFun := fun g ↦ End.of (E.fullyFaithfulFunctor.preimage g.asHom)
    left_inv := fun f ↦ by ext; exact E.fullyFaithfulFunctor.preimage_map f.asHom
    right_inv := fun g ↦ by ext; exact E.fullyFaithfulFunctor.map_preimage g.asHom
    map_mul' := fun f g ↦ by ext; exact E.functor.map_comp g.asHom f.asHom
    map_add' := fun f g ↦ by ext; exact E.functor.map_add }

private lemma module_finite_restrictScalars_toModuleMonoidAlgebra {k G : Type u} [CommRing k]
    [Group G] (X : Rep.{u} k G) [Module.Finite k X] :
    Module.Finite k (RestrictScalars k k[G] (Rep.toModuleMonoidAlgebra.obj X)) := by
  let e : (X : Type u) ≃ₗ[k] RestrictScalars k k[G] (Rep.toModuleMonoidAlgebra.obj X) :=
    { toAddEquiv := X.ρ.asModuleEquiv.symm.toAddEquiv.trans
        (RestrictScalars.addEquiv k k[G] _).symm
      map_smul' := fun r x ↦ by
        change (RestrictScalars.addEquiv k k[G] _).symm (X.ρ.asModuleEquiv.symm (r • x)) = _
        rw [Representation.asModuleEquiv_symm_map_smul]
        rfl }
  exact Module.Finite.equiv e

private lemma indecomposable_obj_iff_of_equivalence {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    [IsIdempotentComplete C] [IsIdempotentComplete D] (E : C ≌ D) (X : C) :
    Indecomposable (E.functor.obj X) ↔ Indecomposable X := by
  constructor
  · intro h
    have h1 := E.inverse.indecomposable_obj_of_map_bijective h
      (E.fullyFaithfulInverse.map_bijective (X := E.functor.obj X) (Y := E.functor.obj X))
    exact h1.of_iso (E.unitIso.app X).symm
  · intro h
    exact E.functor.indecomposable_obj_of_map_bijective h
      (E.fullyFaithfulFunctor.map_bijective (X := X) (Y := X))

/-- **Krull–Schmidt existence in `ModuleCat k[G]`**: every `k`-finite object `M : ModuleCat k[G]`
over a field `k` is isomorphic to a finite biproduct of `k`-finite indecomposable `k[G]`-modules
with local endomorphism rings. -/
theorem krullSchmidt_moduleCat_monoidAlgebra_existence {k G : Type u} [Field k] [Group G]
    (M : ModuleCat.{u} k[G]) [Module.Finite k (RestrictScalars k k[G] M)] :
    ∃ (n : ℕ) (P : Fin n → ModuleCat.{u} k[G]),
      (∀ i, Indecomposable (P i)) ∧
      (∀ i, Module.Finite k (RestrictScalars k k[G] (P i))) ∧
      (∀ i, IsLocalRing (End (P i))) ∧
      Nonempty (M ≅ biproduct P) := by
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)
  have : Module.Finite k (E.inverse.obj M) :=
    inferInstanceAs (Module.Finite k (RestrictScalars k k[G] M))
  obtain ⟨n, Q, hQind, hQfin, hQloc, ⟨eQ⟩⟩ := krullSchmidt_rep_existence (E.inverse.obj M)
  have : PreservesBiproductsOfShape (Fin n) E.functor := inferInstance
  refine ⟨n, fun i ↦ E.functor.obj (Q i), fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    ⟨(E.counitIso.app M).symm ≪≫ E.functor.mapIso eQ ≪≫ E.functor.mapBiproduct Q⟩⟩
  · exact (indecomposable_obj_iff_of_equivalence E (Q i)).mpr (hQind i)
  · have := hQfin i
    exact module_finite_restrictScalars_toModuleMonoidAlgebra (Q i)
  · have := hQloc i
    exact (endRingEquivOfEquivalence E (Q i)).isLocalRing

/-- **Krull–Schmidt uniqueness in `ModuleCat k[G]`**: any isomorphism between finite biproducts of
`k`-finite indecomposable `k[G]`-modules over a field `k` induces a bijection matching isomorphic
summands. -/
theorem krullSchmidt_moduleCat_monoidAlgebra_uniqueness {k G : Type u} [Field k] [Group G]
    {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]
    (X : ι → ModuleCat.{u} k[G]) (Y : κ → ModuleCat.{u} k[G])
    [∀ i, Module.Finite k (RestrictScalars k k[G] (X i))]
    [∀ j, Module.Finite k (RestrictScalars k k[G] (Y j))]
    (hX : ∀ i, Indecomposable (X i)) (hY : ∀ j, Indecomposable (Y j))
    [HasBiproduct X] [HasBiproduct Y] (e : biproduct X ≅ biproduct Y) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) := by
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)
  have hlocX : ∀ i, IsLocalRing (End (X i)) := fun i ↦ by
    have : Module.Finite k (E.symm.functor.obj (X i)) :=
      inferInstanceAs (Module.Finite k (RestrictScalars k k[G] (X i)))
    have hind : Indecomposable (E.symm.functor.obj (X i)) :=
      (indecomposable_obj_iff_of_equivalence E.symm (X i)).mpr (hX i)
    have : IsLocalRing (End (E.symm.functor.obj (X i))) :=
      (Rep.indecomposable_iff_isLocalRing_end_of_field _).mp hind
    exact (endRingEquivOfEquivalence E.symm (X i)).symm.isLocalRing
  have hlocY : ∀ j, IsLocalRing (End (Y j)) := fun j ↦ by
    have : Module.Finite k (E.symm.functor.obj (Y j)) :=
      inferInstanceAs (Module.Finite k (RestrictScalars k k[G] (Y j)))
    have hind : Indecomposable (E.symm.functor.obj (Y j)) :=
      (indecomposable_obj_iff_of_equivalence E.symm (Y j)).mpr (hY j)
    have : IsLocalRing (End (E.symm.functor.obj (Y j))) :=
      (Rep.indecomposable_iff_isLocalRing_end_of_field _).mp hind
    exact (endRingEquivOfEquivalence E.symm (Y j)).symm.isLocalRing
  exact TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing X Y hlocX hlocY e

private lemma dualMap_zero {k G : Type u} [CommRing k] [Group G] {V W : Rep.{u} k G} :
    Rep.dualMap (0 : V ⟶ W) = 0 := by
  ext φ x
  change (Rep.dualMap (0 : V ⟶ W)).hom φ x = 0
  rw [Rep.dualMap_hom_apply]
  simp

/-- **Duality preserves indecomposability**: for any `k`-reflexive representation `M : Rep k G`
(in particular, any finite-dimensional representation over a field), `M.dual` is indecomposable if
and only if `M` is indecomposable. -/
theorem indecomposable_dual_iff {k G : Type u} [CommRing k] [Group G]
    (M : Rep.{u} k G) [Module.IsReflexive k M] :
    Indecomposable M.dual ↔ Indecomposable M := by
  have hisZero : IsZero M.dual ↔ IsZero M := by
    constructor
    · intro hz
      have hz2 : IsZero M.dual.dual := by
        rw [IsZero.iff_id_eq_zero] at hz ⊢
        rw [← Rep.dualMap_id, hz, dualMap_zero]
      exact hz2.of_iso (Rep.doubleDualIso M)
    · intro hz
      rw [IsZero.iff_id_eq_zero] at hz ⊢
      rw [← Rep.dualMap_id, hz, dualMap_zero]
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id,
    TauCeti.indecomposable_iff_idempotent_eq_zero_or_id, hisZero]
  refine and_congr Iff.rfl ⟨fun h e he ↦ ?_, fun h f hf ↦ ?_⟩
  · have hde : Rep.dualMap e ≫ Rep.dualMap e = Rep.dualMap e := by
      rw [← Rep.dualMap_comp, he]
    rcases h (Rep.dualMap e) hde with h0 | h1
    · left
      have hnat := Rep.doubleDualIso_naturality e
      rw [h0, dualMap_zero, Limits.comp_zero] at hnat
      exact (cancel_mono (Rep.doubleDualIso M).hom).mp (by rw [hnat, Limits.zero_comp])
    · right
      have hnat := Rep.doubleDualIso_naturality e
      rw [h1, Rep.dualMap_id, Category.comp_id] at hnat
      exact (cancel_mono (Rep.doubleDualIso M).hom).mp (by rw [hnat, Category.id_comp])
  · let e : M ⟶ M := (Rep.doubleDualIso M).hom ≫ Rep.dualMap f ≫ (Rep.doubleDualIso M).inv
    have he : e ≫ e = e := by
      dsimp only [e]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc (Rep.dualMap f), ← Rep.dualMap_comp, hf]
    rcases h e he with h0 | h1
    · left
      have hcomp : (Rep.doubleDualIso M).hom ≫ Rep.dualMap f = 0 := by
        have := congrArg (· ≫ (Rep.doubleDualIso M).hom) h0
        simpa [e, Category.assoc] using this
      ext φ x
      have hx : ((Rep.doubleDualIso M).hom ≫ Rep.dualMap f).hom x φ = 0 := by
        rw [hcomp]; rfl
      change (Rep.dualMap f).hom ((Rep.doubleDualIso M).hom.hom x) φ = 0 at hx
      rw [Rep.dualMap_hom_apply, Rep.doubleDualIso_hom_apply] at hx
      exact hx
    · right
      have hcomp : (Rep.doubleDualIso M).hom ≫ Rep.dualMap f = (Rep.doubleDualIso M).hom := by
        have := congrArg (· ≫ (Rep.doubleDualIso M).hom) h1
        simpa [e, Category.assoc] using this
      ext φ x
      have hx : ((Rep.doubleDualIso M).hom ≫ Rep.dualMap f).hom x φ =
          (Rep.doubleDualIso M).hom.hom x φ := by
        rw [hcomp]
      change (Rep.dualMap f).hom ((Rep.doubleDualIso M).hom.hom x) φ =
          (Rep.doubleDualIso M).hom.hom x φ at hx
      rw [Rep.dualMap_hom_apply, Rep.doubleDualIso_hom_apply, Rep.doubleDualIso_hom_apply] at hx
      exact hx

end KrullSchmidt

/-! ### Section 3: Vertices and Sources -/

section VerticesAndSources

/-- A subgroup `P ≤ G` is a *vertex* of `M : Rep k G` if `M` is indecomposable and `P` is minimal
among subgroups of `G` relative to which `M` is projective. -/
def IsVertexOf (k : Type u) (G : Type v) [CommRing k] [Group G]
    (P : Subgroup G) (M : Rep.{max u v w} k G) : Prop :=
  M.IsGreenVertex P

/-- Definitional unfolding of `ModularRep.IsVertexOf`. -/
theorem isVertexOf_def (k : Type u) (G : Type v) [CommRing k] [Group G]
    (P : Subgroup G) (M : Rep.{max u v w} k G) :
    IsVertexOf k G P M = M.IsGreenVertex P := by
  exact rfl

/-- Equivalence characterization of `ModularRep.IsVertexOf`. -/
@[simp, grind =]
theorem isVertexOf_iff {k : Type u} {G : Type v} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{max u v w} k G} :
    IsVertexOf k G P M ↔ M.IsGreenVertex P := by
  exact Iff.rfl

/-- Any module admitting a vertex is indecomposable. -/
theorem IsVertexOf.indecomposable {k : Type u} {G : Type v} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{max u v w} k G} (hP : IsVertexOf k G P M) :
    Indecomposable M :=
  Rep.IsGreenVertex.indecomposable hP

/-- Any module is relatively `P`-projective for its vertex `P`. -/
theorem IsVertexOf.isRelativelyProjective {k : Type u} {G : Type v} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{max u v w} k G} (hP : IsVertexOf k G P M) :
    IsRelativelyProjective k G P M :=
  Rep.IsGreenVertex.isRelProjective hP

/-- A vertex `P` of `M` is minimal among subgroups relative to which `M` is projective. -/
theorem IsVertexOf.minimal {k : Type u} {G : Type v} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{max u v w} k G} (hP : IsVertexOf k G P M) :
    Minimal (fun H : Subgroup G ↦ IsRelativelyProjective k G H M) P :=
  Rep.IsGreenVertex.minimal hP

/-- Vertices are preserved under isomorphisms of representations. -/
theorem IsVertexOf.of_iso {k : Type u} {G : Type v} [CommRing k] [Group G]
    {P : Subgroup G} {M N : Rep.{max u v w} k G} (hP : IsVertexOf k G P M) (e : M ≅ N) :
    IsVertexOf k G P N :=
  Rep.IsGreenVertex.of_iso e hP

/-- Isomorphic representations have the same vertices. -/
theorem isVertexOf_congr {k : Type u} {G : Type v} [CommRing k] [Group G]
    {P : Subgroup G} {M N : Rep.{max u v w} k G} (e : M ≅ N) :
    IsVertexOf k G P M ↔ IsVertexOf k G P N :=
  Rep.isGreenVertex_congr e

/-- Every `G`-conjugate of a vertex of `M` is a vertex of `M`. -/
theorem IsVertexOf.conj_smul {k : Type u} {G : Type v} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{max u v w} k G} (g : G) (hP : IsVertexOf k G P M) :
    IsVertexOf k G (MulAut.conj g • P) M :=
  Rep.IsGreenVertex.conj_smul g hP

/-- Vertexhood is invariant under subgroup conjugation. -/
theorem isVertexOf_conj_smul_iff {k : Type u} {G : Type v} [CommRing k] [Group G]
    (g : G) (P : Subgroup G) (M : Rep.{max u v w} k G) :
    IsVertexOf k G (MulAut.conj g • P) M ↔ IsVertexOf k G P M :=
  Rep.isGreenVertex_conj_smul_iff g P M

/-- Any subgroup conjugate to a vertex of `M` is a vertex of `M`. -/
theorem IsVertexOf.of_isConjugate {k : Type u} {G : Type v} [CommRing k] [Group G]
    {P Q : Subgroup G} (h : Subgroup.IsConjugate P Q) {M : Rep.{max u v w} k G}
    (hP : IsVertexOf k G P M) : IsVertexOf k G Q M :=
  Rep.IsGreenVertex.of_isConjugate h hP

/-- **Existence of vertices**: every indecomposable representation `M` of a finite group `G`
admits a vertex `P ≤ G`. -/
theorem exists_isVertexOf {k : Type u} {G : Type v} [CommRing k] [Group G] [Finite G]
    {M : Rep.{max u v w} k G} (hM : Indecomposable M) :
    ∃ P : Subgroup G, IsVertexOf k G P M :=
  Rep.exists_isGreenVertex hM

/-- If `M` is indecomposable and relatively `H`-projective, then `M` has a vertex `P ≤ H`. -/
theorem exists_isVertexOf_le {k : Type u} {G : Type v} [CommRing k] [Group G] [Finite G]
    (H : Subgroup G) {M : Rep.{max u v w} k G} (hM : Indecomposable M)
    (hH : IsRelativelyProjective k G H M) :
    ∃ P : Subgroup G, P ≤ H ∧ IsVertexOf k G P M :=
  Rep.exists_isGreenVertex_le H hM hH

/-- **Green's `p`-subgroup theorem (fields)**: over a field of prime characteristic `p`, every
vertex of a representation of a finite group `G` is a `p`-subgroup. -/
theorem IsVertexOf.isPGroup {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] [CharP k p] {P : Subgroup G} {M : Rep.{max u v w} k G}
    (hP : IsVertexOf k G P M) : IsPGroup p P :=
  Rep.IsGreenVertex.isPGroup p hP

/-- **Green's `p`-subgroup theorem (local rings)**: over a local ring whose residue field has
prime characteristic `p`, every vertex of a representation of a finite group `G` is a
`p`-subgroup. -/
theorem IsVertexOf.isPGroup_of_charP_residueField {k : Type u} {G : Type v} [CommRing k]
    [IsLocalRing k] [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField k) p] {P : Subgroup G} {M : Rep.{max u v w} k G}
    (hP : IsVertexOf k G P M) : IsPGroup p P :=
  Rep.IsGreenVertex.isPGroup_of_charP_residueField p hP

/-- **Subconjugacy under relative projectivity (local endomorphism ring)**: if `P` is a vertex of
`M`, `End M` is local, and `M` is relatively `H`-projective, then `P` is `G`-subconjugate to
`H`. -/
theorem IsVertexOf.isSubconjugate_of_isRelativelyProjective {k : Type u} {G : Type v}
    [CommRing k] [Group G] [Finite G] {P H : Subgroup G} {M : Rep.{max u v w} k G}
    [IsLocalRing (End M)] (hP : IsVertexOf k G P M) (hH : IsRelativelyProjective k G H M) :
    Subgroup.IsSubconjugate P H :=
  Rep.IsGreenVertex.isSubconjugate_of_isRelProjective hP hH

/-- **Subconjugacy under relative projectivity (fields)**: over a field `k`, if `P` is a vertex
of a finite-dimensional representation `M` and `M` is relatively `H`-projective, then `P ≤_G H`. -/
theorem IsVertexOf.isSubconjugate_of_isRelativelyProjective_of_field {k : Type u} {G : Type v}
    [Field k] [Group G] [Finite G] {P H : Subgroup G} {M : Rep.{max u v w} k G}
    [Module.Finite k M] (hP : IsVertexOf k G P M) (hH : IsRelativelyProjective k G H M) :
    Subgroup.IsSubconjugate P H :=
  Rep.IsGreenVertex.isSubconjugate_of_isRelProjective_of_field hP hH

/-- **Subconjugacy under relative projectivity (Henselian local rings)**: over a Henselian local
ring `k`, if `P` is a vertex of a `k`-finite representation `M` and `M` is relatively
`H`-projective, then `P ≤_G H`. -/
theorem IsVertexOf.isSubconjugate_of_isRelativelyProjective_of_henselianRing {k : Type u}
    {G : Type v} [CommRing k] [IsLocalRing k] [HenselianRing k (IsLocalRing.maximalIdeal k)]
    [Group G] [Finite G] {P H : Subgroup G} {M : Rep.{max u v w} k G} [Module.Finite k M]
    (hP : IsVertexOf k G P M) (hH : IsRelativelyProjective k G H M) :
    Subgroup.IsSubconjugate P H :=
  Rep.IsGreenVertex.isSubconjugate_of_isRelProjective_of_henselianRing hP hH

/-- **Conjugacy uniqueness of vertices (local endomorphism ring)**: any two vertices of `M` are
`G`-conjugate whenever `End M` is local. -/
theorem IsVertexOf.isConjugate {k : Type u} {G : Type v} [CommRing k] [Group G] [Finite G]
    {P Q : Subgroup G} {M : Rep.{max u v w} k G} [IsLocalRing (End M)]
    (hP : IsVertexOf k G P M) (hQ : IsVertexOf k G Q M) : Subgroup.IsConjugate P Q :=
  Rep.IsGreenVertex.isConjugate hP hQ

/-- **Conjugacy characterization of vertices (local endomorphism ring)**: when `P` is a vertex of
`M` and `End M` is local, `Q` is a vertex of `M` if and only if `P` and `Q` are `G`-conjugate. -/
theorem IsVertexOf.iff_isConjugate {k : Type u} {G : Type v} [CommRing k] [Group G] [Finite G]
    {P Q : Subgroup G} {M : Rep.{max u v w} k G} [IsLocalRing (End M)]
    (hP : IsVertexOf k G P M) : IsVertexOf k G Q M ↔ Subgroup.IsConjugate P Q :=
  Rep.IsGreenVertex.iff_isConjugate hP

/-- **Conjugacy uniqueness of vertices (fields)**: any two vertices of a finite-dimensional
representation over a field are `G`-conjugate. -/
theorem IsVertexOf.isConjugate_of_field {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    {P Q : Subgroup G} {M : Rep.{max u v w} k G} [Module.Finite k M]
    (hP : IsVertexOf k G P M) (hQ : IsVertexOf k G Q M) : Subgroup.IsConjugate P Q :=
  Rep.IsGreenVertex.isConjugate_of_field hP hQ

/-- **Conjugacy characterization of vertices (fields)**: over a field `k`, for finite-dimensional
`M` with vertex `P`, `Q` is a vertex of `M` if and only if `P` and `Q` are `G`-conjugate. -/
theorem IsVertexOf.iff_isConjugate_of_field {k : Type u} {G : Type v} [Field k] [Group G]
    [Finite G] {P Q : Subgroup G} {M : Rep.{max u v w} k G} [Module.Finite k M]
    (hP : IsVertexOf k G P M) : IsVertexOf k G Q M ↔ Subgroup.IsConjugate P Q :=
  Rep.IsGreenVertex.iff_isConjugate_of_field hP

/-- **Conjugacy uniqueness of vertices (Henselian local rings)**: any two vertices of a `k`-finite
representation over a Henselian local ring are `G`-conjugate. -/
theorem IsVertexOf.isConjugate_of_henselianRing {k : Type u} {G : Type v} [CommRing k]
    [IsLocalRing k] [HenselianRing k (IsLocalRing.maximalIdeal k)] [Group G] [Finite G]
    {P Q : Subgroup G} {M : Rep.{max u v w} k G} [Module.Finite k M]
    (hP : IsVertexOf k G P M) (hQ : IsVertexOf k G Q M) : Subgroup.IsConjugate P Q :=
  Rep.IsGreenVertex.isConjugate_of_henselianRing hP hQ

/-- **Conjugacy characterization of vertices (Henselian local rings)**: over a Henselian local
ring `k`, for `k`-finite `M` with vertex `P`, `Q` is a vertex of `M` if and only if `P` and `Q`
are `G`-conjugate. -/
theorem IsVertexOf.iff_isConjugate_of_henselianRing {k : Type u} {G : Type v} [CommRing k]
    [IsLocalRing k] [HenselianRing k (IsLocalRing.maximalIdeal k)] [Group G] [Finite G]
    {P Q : Subgroup G} {M : Rep.{max u v w} k G} [Module.Finite k M]
    (hP : IsVertexOf k G P M) : IsVertexOf k G Q M ↔ Subgroup.IsConjugate P Q :=
  Rep.IsGreenVertex.iff_isConjugate_of_henselianRing hP

/-- Over a field `k`, an indecomposable representation `M` of a finite group `G` has trivial vertex
`⊥` if and only if `M` is projective. -/
theorem isVertexOf_bot_iff_projective {k G : Type u} [Field k] [Group G] [Finite G]
    {M : Rep.{u} k G} (hM : Indecomposable M) :
    IsVertexOf k G ⊥ M ↔ Projective M :=
  Rep.isGreenVertex_bot_iff_projective_of_field hM

/-- **Vertex invariance under duality (reflexive modules)**: for a `k`-reflexive representation
`M` of a finite group `G`, `P` is a vertex of `M.dual` if and only if `P` is a vertex of `M`. -/
theorem isVertexOf_dual_iff_of_isReflexive {k G : Type u} [CommRing k] [Group G] [Finite G]
    {P : Subgroup G} {M : Rep.{u} k G} [Module.IsReflexive k M] :
    IsVertexOf k G P M.dual ↔ IsVertexOf k G P M := by
  rw [isVertexOf_iff, Rep.isGreenVertex_iff, isVertexOf_iff, Rep.isGreenVertex_iff,
    indecomposable_dual_iff]
  have hrel : (fun H : Subgroup G ↦ M.dual.IsRelProjective H) =
      (fun H : Subgroup G ↦ M.IsRelProjective H) := by
    funext H
    exact propext isRelativelyProjective_dual_iff
  rw [hrel]

/-- **Vertex invariance under duality (fields)**: for a finite-dimensional representation `M` of a
finite group `G` over a field `k`, `P` is a vertex of `M.dual` if and only if `P` is a vertex of
`M`. -/
theorem isVertexOf_dual_iff {k G : Type u} [Field k] [Group G] [Finite G]
    {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M] :
    IsVertexOf k G P M.dual ↔ IsVertexOf k G P M :=
  isVertexOf_dual_iff_of_isReflexive

/-- **Vertex of a summand of an induced module**: if `M` is finite-dimensional over a field `k`
with vertex `P` and is a retract of `Ind_H^G N`, then `P` is `G`-subconjugate to `H`. -/
theorem IsVertexOf.isSubconjugate_of_retract_ind {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M] {N : Rep.{u} k H}
    (hP : IsVertexOf k G P M) (r : Retract M (Rep.ind H.subtype N)) :
    Subgroup.IsSubconjugate P H :=
  hP.isSubconjugate_of_isRelativelyProjective_of_field
    ((isRelativelyProjective_ind H N).of_retract r)

/-- **Refined vertex bound for summands of induced modules**: if `M` is finite-dimensional over a
field `k` with vertex `P`, `N : Rep k H` has vertex `Q ≤ H`, and `M` is a retract of `Ind_H^G N`,
then `P` is `G`-subconjugate to `Q.map H.subtype`. -/
theorem IsVertexOf.isSubconjugate_map_of_retract_ind {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {Q : Subgroup H} {M : Rep.{u} k G} [Module.Finite k M] {N : Rep.{u} k H}
    (hP : IsVertexOf k G P M) (hQ : IsVertexOf k H Q N) (r : Retract M (Rep.ind H.subtype N)) :
    Subgroup.IsSubconjugate P (Q.map H.subtype) :=
  hP.isSubconjugate_of_isRelativelyProjective_of_field
    (hQ.isRelativelyProjective.ind_map_subtype.of_retract r)

/-- A representation `V : Rep k P` is a *source* of `M : Rep k G` at vertex `P` if `P` is a
vertex of `M`, `V` is indecomposable, and `M` is a retract of `Ind_P^G V`. -/
def IsSourceOf (k : Type u) (G : Type u) [CommRing k] [Group G]
    (P : Subgroup G) (M : Rep.{u} k G) (V : Rep.{u} k P) : Prop :=
  M.IsGreenSource P V

/-- Definitional unfolding of `ModularRep.IsSourceOf`. -/
theorem isSourceOf_def (k : Type u) (G : Type u) [CommRing k] [Group G]
    (P : Subgroup G) (M : Rep.{u} k G) (V : Rep.{u} k P) :
    IsSourceOf k G P M V = M.IsGreenSource P V := by
  exact rfl

/-- Equivalence characterization of `ModularRep.IsSourceOf`. -/
@[simp, grind =]
theorem isSourceOf_iff {k G : Type u} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P} :
    IsSourceOf k G P M V ↔ M.IsGreenSource P V := by
  exact Iff.rfl

/-- If `V` is a `P`-source of `M`, then `P` is a vertex of `M`. -/
theorem IsSourceOf.isVertexOf {k G : Type u} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P} (h : IsSourceOf k G P M V) :
    IsVertexOf k G P M :=
  Rep.IsGreenSource.isGreenVertex h

/-- Every source `V` is indecomposable. -/
theorem IsSourceOf.indecomposable {k G : Type u} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P} (h : IsSourceOf k G P M V) :
    Indecomposable V :=
  Rep.IsGreenSource.indecomposable_source h

/-- If `V` is a `P`-source of `M`, then `M` is a retract of `Ind_P^G V`. -/
theorem IsSourceOf.nonempty_retract_ind {k G : Type u} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P} (h : IsSourceOf k G P M V) :
    Nonempty (Retract M (Rep.ind P.subtype V)) :=
  Rep.IsGreenSource.nonempty_retract_ind h

/-- If `V` is a `P`-source of a finite-dimensional `M` over a field `k`, then `V` is a retract of
`Res_P^G M`. -/
theorem IsSourceOf.nonempty_retract_res {k G : Type u} [Field k] [Group G] [Finite G]
    {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M] {V : Rep.{u} k P}
    (h : IsSourceOf k G P M V) : Nonempty (Retract V (Rep.res P.subtype M)) :=
  Rep.IsGreenSource.nonempty_retract_res h

/-- Sources are preserved under isomorphisms of `M` and `V`. -/
theorem IsSourceOf.of_iso {k G : Type u} [CommRing k] [Group G]
    {P : Subgroup G} {M M' : Rep.{u} k G} {V V' : Rep.{u} k P}
    (eM : M ≅ M') (eV : V ≅ V') (h : IsSourceOf k G P M V) : IsSourceOf k G P M' V' :=
  Rep.IsGreenSource.of_iso eM eV h

/-- Isomorphic modules and candidate sources satisfy the same source relation. -/
theorem isSourceOf_congr {k G : Type u} [CommRing k] [Group G]
    {P : Subgroup G} {M M' : Rep.{u} k G} {V V' : Rep.{u} k P}
    (eM : M ≅ M') (eV : V ≅ V') : IsSourceOf k G P M V ↔ IsSourceOf k G P M' V' :=
  Rep.isGreenSource_congr eM eV

/-- **Existence of sources**: over a field `k`, every finite-dimensional representation `M` with
vertex `P` admits a finite-dimensional source `V : Rep k P` that is a retract of `Res_P^G M`. -/
theorem exists_isSourceOf {k G : Type u} [Field k] [Group G]
    {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M] (hP : IsVertexOf k G P M) :
    ∃ V : Rep.{u} k P, Module.Finite k V ∧
      Nonempty (Retract V (Rep.res P.subtype M)) ∧ IsSourceOf k G P M V :=
  Rep.exists_isGreenSource hP

/-- **`N_G(P)`-conjugacy uniqueness of sources**: over a field `k`, any two sources `V, W` of a
finite-dimensional representation `M` of a finite group `G` at the same vertex `P` are
`N_G(P)`-conjugate. -/
theorem IsSourceOf.exists_normalizerConj_iso {k G : Type u} [Field k] [Group G] [Finite G]
    {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M] {V W : Rep.{u} k P}
    (hV : IsSourceOf k G P M V) (hW : IsSourceOf k G P M W) :
    ∃ (n : G) (hn : n ∈ Subgroup.normalizer (P : Set G)),
      Nonempty (V ≅ Rep.normalizerConj P hn W) :=
  Rep.IsGreenSource.exists_normalizerConj_iso hV hW

/-- Conjugation by `g : G` sends a `P`-source `V` of `M` to a `(g P g⁻¹)`-source
`TauCeti.conjRep g V` of `M`. -/
theorem IsSourceOf.conj_smul {k G : Type u} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P} (g : G) (h : IsSourceOf k G P M V) :
    IsSourceOf k G (MulAut.conj g • P) M (TauCeti.conjRep g V) :=
  Rep.IsGreenSource.conj_smul g h

/-- Normalizer conjugation preserves sources at the same vertex `P`. -/
theorem IsSourceOf.normalizerConj {k G : Type u} [CommRing k] [Group G]
    {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P}
    {n : G} (hn : n ∈ Subgroup.normalizer (P : Set G)) (h : IsSourceOf k G P M V) :
    IsSourceOf k G P M (Rep.normalizerConj P hn V) :=
  Rep.IsGreenSource.normalizerConj hn h

/-- **Duality of sources**: for a finite-dimensional representation `M` of a finite group `G` over
a field `k`, if `V` is a `P`-source of `M`, then `V.dual` is a `P`-source of `M.dual`. -/
theorem IsSourceOf.dual {k G : Type u} [Field k] [Group G] [Finite G]
    {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M] {V : Rep.{u} k P}
    (h : IsSourceOf k G P M V) : IsSourceOf k G P M.dual V.dual := by
  have : Module.Finite k V := Rep.IsGreenSource.module_finite h
  rw [isSourceOf_iff, Rep.isGreenSource_iff]
  refine ⟨isVertexOf_dual_iff.mpr h.isVertexOf,
    (indecomposable_dual_iff V).mpr h.indecomposable, ?_⟩
  obtain ⟨r⟩ := h.nonempty_retract_ind
  let rDual : Retract M.dual (Rep.ind P.subtype V).dual :=
    ⟨Rep.dualMap r.r, Rep.dualMap r.i, by rw [← Rep.dualMap_comp, r.retract, Rep.dualMap_id]⟩
  exact ⟨rDual.trans (Retract.ofIso (Rep.dualIndIsoIndDual P V))⟩

end VerticesAndSources

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Over `ZMod 2`, the trivial representation of `C₂ = Multiplicative (ZMod 2)` has vertex `⊤`. -/
theorem isVertexOf_top_trivial_zmod_two :
    IsVertexOf (ZMod 2) (Multiplicative (ZMod 2)) ⊤
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) :=
  Rep.isGreenVertex_top_trivial_zmod_two

/-- Over `ZMod 2`, the trivial representation of `C₂` does not have vertex `⊥`. -/
theorem not_isVertexOf_bot_trivial_zmod_two :
    ¬ IsVertexOf (ZMod 2) (Multiplicative (ZMod 2)) ⊥
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) :=
  Rep.not_isGreenVertex_bot_trivial_zmod_two

/-- Over `ZMod 2`, the trivial representation `Rep.trivial (ZMod 2) ⊤ (ZMod 2)` is a `⊤`-source
of the trivial representation of `C₂`. -/
theorem isSourceOf_top_trivial_zmod_two :
    IsSourceOf (ZMod 2) (Multiplicative (ZMod 2)) ⊤
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
      (Rep.trivial (ZMod 2) (⊤ : Subgroup (Multiplicative (ZMod 2))) (ZMod 2)) := by
  let G₂ := Multiplicative (ZMod 2)
  let M₂ := Rep.trivial (ZMod 2) G₂ (ZMod 2)
  have hsrc : IsSourceOf (ZMod 2) G₂ ⊤ M₂ (Rep.res (⊤ : Subgroup G₂).subtype M₂) :=
    Rep.isGreenSource_top_trivial_zmod_two
  let eV : Rep.res (⊤ : Subgroup G₂).subtype M₂ ≅
      Rep.trivial (ZMod 2) (⊤ : Subgroup G₂) (ZMod 2) :=
    Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl (ZMod 2) (ZMod 2)) fun _ ↦ rfl)
  exact hsrc.of_iso (Iso.refl M₂) eV

/-- Over `ZMod 2`, the left regular representation of `C₂` has vertex `⊥`. -/
theorem isVertexOf_bot_leftRegular_zmod_two :
    IsVertexOf (ZMod 2) (Multiplicative (ZMod 2)) ⊥
      (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))) :=
  Rep.isGreenVertex_bot_leftRegular_zmod_two

/-- Over `ZMod 2`, the left regular representation of `C₂` does not have vertex `⊤`. -/
theorem not_isVertexOf_top_leftRegular_zmod_two :
    ¬ IsVertexOf (ZMod 2) (Multiplicative (ZMod 2)) ⊤
      (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))) :=
  Rep.not_isGreenVertex_top_leftRegular_zmod_two

/-- Characteristic-`0` sharpness witness: over `ℚ`, the trivial representation of `C₂` is
relatively `⊥`-projective. -/
theorem isRelativelyProjective_bot_trivial_rat :
    IsRelativelyProjective ℚ (Multiplicative (ZMod 2)) ⊥
      (Rep.trivial ℚ (Multiplicative (ZMod 2)) ℚ) :=
  isRelativelyProjective_of_charZero ⊥ _

/-- Characteristic-`0` sharpness witness: over `ℚ`, the trivial representation of `C₂` has vertex
`⊥` (contrasting with characteristic `2`, where its vertex is `⊤`). -/
theorem isVertexOf_bot_trivial_rat :
    IsVertexOf ℚ (Multiplicative (ZMod 2)) ⊥
      (Rep.trivial ℚ (Multiplicative (ZMod 2)) ℚ) := by
  rw [isVertexOf_iff, Rep.isGreenVertex_iff]
  refine ⟨Rep.indecomposable_trivial, isRelativelyProjective_bot_trivial_rat, ?_⟩
  intro Q _ _
  exact bot_le

/-- Characteristic-`0` sharpness witness: over `ℚ`, the trivial representation of `C₂` does not
have vertex `⊤`. -/
theorem not_isVertexOf_top_trivial_rat :
    ¬ IsVertexOf ℚ (Multiplicative (ZMod 2)) ⊤
      (Rep.trivial ℚ (Multiplicative (ZMod 2)) ℚ) := by
  intro htop
  have hbot : (⊥ : Subgroup (Multiplicative (ZMod 2))) = ⊤ :=
    Rep.IsGreenVertex.eq_of_le_of_isRelProjective htop bot_le
      isRelativelyProjective_bot_trivial_rat
  have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
    hbot.symm ▸ Subgroup.mem_top _
  have h1 : (1 : ZMod 2) = 0 := by
    simp [Subgroup.mem_bot] at hmem
  exact one_ne_zero h1

end Witnesses

end

end ModularRep
