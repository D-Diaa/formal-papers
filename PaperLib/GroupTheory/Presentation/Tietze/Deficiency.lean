module

public import PaperLib.GroupTheory.Presentation.Tietze.Equivalence
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.GroupTheory.Presentation.GroupPresentation

import PaperLib.GroupTheory.Presentation.Tietze.Abelianization
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Presentation Deficiency, Rational Abelianization Rank, and Baumslag's Theorem

The **deficiency** of a finite presentation $\mathcal{P} = \langle \alpha \mid R \rangle$ is the
integer $|\alpha| - |R|$. This module defines presentation deficiency uniformly across
`PresentedGroup`, `Group.Presentation`, and `TauCeti.GroupPresentation` (characterizing exact
equality with transcribed list deficiency via `Nodup` of compiled relators), proves
finite-dimensionality and the upper and lower rational Betti-number bounds
$$
  \mathrm{def}(\mathcal{P}) \le
  \dim_{\mathbb{Q}}\bigl(\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Additive}(G^{\mathrm{ab}})\bigr)
  \le |\alpha|,
$$
and deduces **Baumslag's Positive Deficiency Theorem**: any finite presentation of strictly
positive deficiency presents an infinite group with infinite abelianization. Concrete `[Nontrivial]`
positive-, zero-, and negative-deficiency witnesses (Baumslag--Solitar $\mathrm{BS}(1, 2)$,
$\mathbb{Z}^2$, and the Klein four-group) conclude the module.

## Main declarations

* `PresentedGroup.deficiency`, `PresentedGroup.deficiency_def`, `PresentedGroup.deficiency_empty`,
  `PresentedGroup.deficiency_singleton`, `Group.Presentation.deficiency`,
  `Group.Presentation.deficiency_def`, `TauCeti.GroupPresentation.deficiency`,
  `TauCeti.GroupPresentation.deficiency_def`,
  `TauCeti.GroupPresentation.deficiency_le_presentedGroup_deficiency`,
  `TauCeti.GroupPresentation.deficiency_eq_presentedGroup_deficiency_iff`: presentation deficiency
  and exact `Nodup` equality characterization.
* `PresentedGroup.instModuleFiniteRatAbelianization`,
  `PresentedGroup.finrank_rat_abelianization_le`,
  `PresentedGroup.deficiency_le_finrank_rat_abelianization`,
  `PresentedGroup.infinite_abelianization_of_pos_deficiency`,
  `PresentedGroup.infinite_of_pos_deficiency`,
  `Group.Presentation.finite_rat_abelianization`,
  `Group.Presentation.finrank_rat_abelianization_le`,
  `Group.Presentation.deficiency_le_finrank_rat_abelianization`,
  `Group.Presentation.infinite_abelianization_of_pos_deficiency`,
  `Group.Presentation.infinite_of_pos_deficiency`: finite-dimensionality, upper/lower rational rank
  bounds, and Baumslag's theorem.
* `PresentedGroup.bsOneTwoRelators_pos_deficiency_witness`,
  `PresentedGroup.freeAbelianRankTwo_zero_deficiency_witness`,
  `PresentedGroup.kleinFour_neg_deficiency_witness`,
  `PresentedGroup.not_isFiniteTietzeEquiv_bsOneTwo_kleinFour`: concrete `[Nontrivial]` deficiency
  and Tietze-equivalence witnesses.
-/

public section

open scoped commutatorElement TensorProduct

namespace PresentedGroup

/-- The **deficiency** $|\alpha| - |R| \in \mathbb{Z}$ of a finite presentation `(α, R)`. -/
noncomputable def deficiency {α : Type*} [Finite α] (R : Set (FreeGroup α)) (hR : R.Finite) : ℤ :=
  (@Fintype.card α (Fintype.ofFinite α) : ℤ) - (hR.toFinset.card : ℤ)

/-- Expresses `PresentedGroup.deficiency` in terms of `Nat.card α` and `R.ncard`. -/
theorem deficiency_def {α : Type*} [Finite α] (R : Set (FreeGroup α)) (hR : R.Finite) :
    deficiency R hR = (Nat.card α : ℤ) - (R.ncard : ℤ) := by
  rw [deficiency, @Fintype.card_eq_nat_card α (Fintype.ofFinite α),
    Set.ncard_eq_toFinset_card R hR]

/-- A presentation with no relators has deficiency equal to the cardinality of its generator
alphabet. -/
@[simp]
theorem deficiency_empty {α : Type*} [Finite α] (hR : (∅ : Set (FreeGroup α)).Finite) :
    deficiency (∅ : Set (FreeGroup α)) hR = (Nat.card α : ℤ) := by
  rw [deficiency_def, Set.ncard_empty, Nat.cast_zero, sub_zero]

/-- A single-relator presentation has deficiency `Nat.card α - 1`. -/
@[simp]
theorem deficiency_singleton {α : Type*} [Finite α] (w : FreeGroup α)
    (hR : ({w} : Set (FreeGroup α)).Finite) :
    deficiency ({w} : Set (FreeGroup α)) hR = (Nat.card α : ℤ) - 1 := by
  rw [deficiency_def, Set.ncard_singleton, Nat.cast_one]

end PresentedGroup

namespace Group.Presentation

/-- The **deficiency** $|\iota| - |\mathrm{rel}| \in \mathbb{Z}$ of a finite `Group.Presentation`
`P` of `G`. -/
noncomputable def deficiency {G ι : Type*} [Group G] [Finite ι]
    (P : Presentation G ι) (hrel : P.rel.Finite) : ℤ :=
  (@Fintype.card ι (Fintype.ofFinite ι) : ℤ) - (hrel.toFinset.card : ℤ)

/-- Expresses `Group.Presentation.deficiency` in terms of `Nat.card ι` and `P.rel.ncard`. -/
theorem deficiency_def {G ι : Type*} [Group G] [Finite ι]
    (P : Presentation G ι) (hrel : P.rel.Finite) :
    P.deficiency hrel = (Nat.card ι : ℤ) - (P.rel.ncard : ℤ) := by
  rw [deficiency, @Fintype.card_eq_nat_card ι (Fintype.ofFinite ι),
    Set.ncard_eq_toFinset_card P.rel hrel]

end Group.Presentation

namespace TauCeti.GroupPresentation

/-- The **transcribed deficiency** `generatorCount - transcribed.length` of an auditable finite
`GroupPresentation`. -/
def deficiency (P : GroupPresentation) : ℤ :=
  (P.generatorCount : ℤ) - (P.transcribed.length : ℤ)

/-- Unfolding lemma for `TauCeti.GroupPresentation.deficiency`. -/
theorem deficiency_def (P : GroupPresentation) :
    P.deficiency = (P.generatorCount : ℤ) - (P.transcribed.length : ℤ) := by rw [deficiency]

/-- Because duplicate relator expressions collapse in `P.relatorSet`, the transcribed deficiency of
`P` is bounded above by the set-theoretic deficiency of `PresentedGroup P.relatorSet`. -/
theorem deficiency_le_presentedGroup_deficiency (P : GroupPresentation)
    (hR : P.relatorSet.Finite) :
    P.deficiency ≤ PresentedGroup.deficiency P.relatorSet hR := by
  rw [P.deficiency_def, PresentedGroup.deficiency_def, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle : P.relatorSet.ncard ≤ P.transcribed.length := by
    let S : Set (Relator (Fin P.generatorCount)) := (P.transcribed.toFinset : Set _)
    have heq : P.relatorSet = Relator.toFreeGroup '' S := by ext r; simp [S]
    rw [heq]
    calc
      (Relator.toFreeGroup '' S).ncard
        ≤ S.ncard := Set.ncard_image_le (Finset.finite_toSet P.transcribed.toFinset)
      _ = P.transcribed.toFinset.card := Set.ncard_coe_finset P.transcribed.toFinset
      _ ≤ P.transcribed.length := List.toFinset_card_le P.transcribed
  omega

/-- Equality between the transcribed list deficiency `P.deficiency` and the set-theoretic
deficiency `PresentedGroup.deficiency P.relatorSet hR` holds if and only if the compiled free-group
relators `P.transcribed.map Relator.toFreeGroup` are pairwise distinct (`Nodup`). -/
theorem deficiency_eq_presentedGroup_deficiency_iff (P : GroupPresentation)
    (hR : P.relatorSet.Finite) :
    P.deficiency = PresentedGroup.deficiency P.relatorSet hR ↔
      (P.transcribed.map Relator.toFreeGroup).Nodup := by
  classical
  let L : List (FreeGroup (Fin P.generatorCount)) := P.transcribed.map Relator.toFreeGroup
  have hset : P.relatorSet = (L.toFinset : Set _) := by ext r; simp [L]
  have hncard : P.relatorSet.ncard = L.toFinset.card := by rw [hset, Set.ncard_coe_finset]
  have hlen : P.transcribed.length = L.length := (List.length_map _).symm
  rw [P.deficiency_def, PresentedGroup.deficiency_def P.relatorSet hR,
    Nat.card_eq_fintype_card, Fintype.card_fin, hncard, hlen]
  have harith : ((P.generatorCount : ℤ) - (L.length : ℤ) =
      (P.generatorCount : ℤ) - (L.toFinset.card : ℤ)) ↔ L.toFinset.card = L.length := by omega
  rw [harith]
  refine ⟨fun h ↦ ?_, List.toFinset_card_of_nodup⟩
  rw [List.card_toFinset] at h
  change L.Nodup
  rw [← (List.dedup_sublist L).eq_of_length h]
  exact List.nodup_dedup L

end TauCeti.GroupPresentation

private lemma subsingleton_rat_tensor_of_finite {M : Type*} [AddCommGroup M] [Finite M] :
    Subsingleton (ℚ ⊗[ℤ] M) := by
  have := Fintype.ofFinite M
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul q m =>
    let n := Fintype.card M
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hnm : n • m = 0 := card_nsmul_eq_zero
    calc q ⊗ₜ[ℤ] m
      _ = ((q / (n : ℚ)) * (n : ℚ)) ⊗ₜ[ℤ] m := by rw [div_mul_cancel₀ _ hn_ne]
      _ = (q / (n : ℚ)) • ((n : ℚ) ⊗ₜ[ℤ] m) := by rw [← smul_eq_mul, TensorProduct.smul_tmul']
      _ = (q / (n : ℚ)) • (((n : ℤ) • (1 : ℚ)) ⊗ₜ[ℤ] m) := by simp
      _ = (q / (n : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] ((n : ℤ) • m)) := by rw [TensorProduct.smul_tmul]
      _ = 0 := by rw [natCast_zsmul, hnm, TensorProduct.tmul_zero, smul_zero]
  | add x y ihx ihy => rw [ihx, ihy, add_zero]

private lemma infinite_of_pos_finrank_rat_tensor {M : Type*} [AddCommGroup M]
    (hpos : 0 < Module.finrank ℚ (ℚ ⊗[ℤ] M)) : Infinite M := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := subsingleton_rat_tensor_of_finite (M := M)
  have hzero : Module.finrank ℚ (ℚ ⊗[ℤ] M) = 0 := Module.finrank_zero_of_subsingleton
  omega

namespace PresentedGroup

private lemma finite_and_finrank_rat_quotient_finsupp {α : Type*} [Finite α]
    (S : Set (α →₀ ℤ)) :
    Module.Finite ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) ≤ Nat.card α ∧
      (S.Finite → (Nat.card α : ℤ) - (S.ncard : ℤ) ≤
        (Module.finrank ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) : ℤ)) := by
  classical
  have := Fintype.ofFinite α
  let N : Submodule ℤ (α →₀ ℤ) := AddSubgroup.toIntSubmodule (AddSubgroup.closure S)
  let e₁ : ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S) ≃ₗ[ℚ] ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ N) :=
    LinearEquiv.refl ℚ _
  let e₂ := TensorProduct.AlgebraTensorModule.tensorQuotientEquiv (R := ℤ) ℚ ℤ ℚ N
  let V := ℚ ⊗[ℤ] (α →₀ ℤ)
  let W : Submodule ℚ V :=
    LinearMap.range
      (TensorProduct.AlgebraTensorModule.lTensor (R := ℤ) ℚ ℚ (N.subtype.restrictScalars ℤ))
  have hV_basis : Module.Basis α ℚ V := (Finsupp.basisSingleOne (R := ℤ) (ι := α)).baseChange ℚ
  have hV_fin : Module.Finite ℚ V := Module.Finite.of_basis hV_basis
  have hVW_fin : Module.Finite ℚ (V ⧸ W) := Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  have hQ_fin : Module.Finite ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) :=
    Module.Finite.equiv (e₁.trans e₂).symm
  have hV_dim : Module.finrank ℚ V = Nat.card α := by
    rw [Module.finrank_eq_card_basis hV_basis, Fintype.card_eq_nat_card]
  have hquot_dim : Module.finrank ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) +
      Module.finrank ℚ W = Nat.card α := by
    rw [e₁.finrank_eq, e₂.finrank_eq, ← hV_dim]
    exact W.finrank_quotient_add_finrank
  refine ⟨hQ_fin, by omega, fun hS ↦ ?_⟩
  have hW_le : W ≤ Submodule.span ℚ ((fun s ↦ (1 : ℚ) ⊗ₜ[ℤ] s) '' S) := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul q n =>
      rcases n with ⟨v, hv⟩
      have hv' : v ∈ Submodule.span ℤ S := by rwa [← AddSubgroup.toIntSubmodule_closure]
      change q ⊗ₜ[ℤ] v ∈ _
      have hq : q ⊗ₜ[ℤ] v = q • ((1 : ℚ) ⊗ₜ[ℤ] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hq]
      refine Submodule.smul_mem _ q (Submodule.span_induction ?_ ?_ ?_ ?_ hv')
      · exact fun s hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩
      · simp
      · intro x y _ _ ihx ihy; rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ihx ihy
      · intro k x _ ihx
        rw [← TensorProduct.smul_tmul]
        have hk : (k • (1 : ℚ)) ⊗ₜ[ℤ] x = (k : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x) := by
          rw [TensorProduct.smul_tmul', zsmul_one, smul_eq_mul, mul_one]
        rw [hk]; exact Submodule.smul_mem _ (k : ℚ) ihx
    | add x y ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  have hW_dim : Module.finrank ℚ W ≤ S.ncard :=
    (Submodule.finrank_mono hW_le).trans
      ((finrank_span_le_ncard _ (hS.image _)).trans (Set.ncard_image_le hS))
  omega

/-- For any finite generator alphabet `α`, the rationalized abelianization
`ℚ ⊗[ℤ] Additive (Abelianization (PresentedGroup R))` is finite-dimensional over `ℚ`. -/
instance instModuleFiniteRatAbelianization {α : Type*} [Finite α] (R : Set (FreeGroup α)) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) := by
  classical
  have := Fintype.ofFinite α
  let S : Set (α →₀ ℤ) := (fun r ↦ Additive.ofMul (FreeGroup.exponentSum r)) '' R
  let N : Submodule ℤ (α →₀ ℤ) := AddSubgroup.toIntSubmodule (AddSubgroup.closure S)
  let V := ℚ ⊗[ℤ] (α →₀ ℤ)
  let W : Submodule ℚ V :=
    LinearMap.range
      (TensorProduct.AlgebraTensorModule.lTensor (R := ℤ) ℚ ℚ (N.subtype.restrictScalars ℤ))
  have hV : Module.Finite ℚ V :=
    Module.Finite.of_basis ((Finsupp.basisSingleOne (R := ℤ) (ι := α)).baseChange ℚ)
  have hVW : Module.Finite ℚ (V ⧸ W) := Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  have hQ : Module.Finite ℚ (ℚ ⊗[ℤ] ((α →₀ ℤ) ⧸ AddSubgroup.closure S)) :=
    Module.Finite.equiv
      (TensorProduct.AlgebraTensorModule.tensorQuotientEquiv (R := ℤ) ℚ ℤ ℚ N).symm
  let eZ : Additive (Group.Abelianization (PresentedGroup R)) ≃ₗ[ℤ]
    ((α →₀ ℤ) ⧸ AddSubgroup.closure S) :=
    (abelianizationFinsuppAddEquiv R).toIntLinearEquiv
  exact Module.Finite.equiv (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ).symm

/-- For any finite generator alphabet `α`, the rational Betti number of `PresentedGroup R` is at
most `Nat.card α`. -/
theorem finrank_rat_abelianization_le {α : Type*} [Finite α] (R : Set (FreeGroup α)) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) ≤ Nat.card α := by
  let S : Set (α →₀ ℤ) := (fun r ↦ Additive.ofMul (FreeGroup.exponentSum r)) '' R
  let eZ : Additive (Group.Abelianization (PresentedGroup R)) ≃ₗ[ℤ]
    ((α →₀ ℤ) ⧸ AddSubgroup.closure S) :=
    (abelianizationFinsuppAddEquiv R).toIntLinearEquiv
  let eQ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ
  rw [eQ.finrank_eq]
  exact (finite_and_finrank_rat_quotient_finsupp S).2.1

/-- **Rational Abelianization Rank & Deficiency Inequality**: for any finite presentation `(α, R)`,
the deficiency $|\alpha| - |R|$ is bounded above by the rational Betti number
$\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Additive}(G^{\mathrm{ab}}))$. -/
theorem deficiency_le_finrank_rat_abelianization {α : Type*} [Finite α]
    (R : Set (FreeGroup α)) (hR : R.Finite) :
    deficiency R hR ≤
      (Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) : ℤ) := by
  let S : Set (α →₀ ℤ) := (fun r ↦ Additive.ofMul (FreeGroup.exponentSum r)) '' R
  let eZ : Additive (Group.Abelianization (PresentedGroup R)) ≃ₗ[ℤ]
    ((α →₀ ℤ) ⧸ AddSubgroup.closure S) :=
    (abelianizationFinsuppAddEquiv R).toIntLinearEquiv
  let eQ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ
  rw [deficiency_def, eQ.finrank_eq]
  have hS_card : S.ncard ≤ R.ncard := Set.ncard_image_le hR
  have hge := (finite_and_finrank_rat_quotient_finsupp S).2.2 (hR.image _)
  omega

/-- **Baumslag's Positive Deficiency Theorem (Abelianization)**: every finite presentation `(α, R)`
with strictly positive deficiency ($|R| < |\alpha|$) has infinite abelianization. -/
theorem infinite_abelianization_of_pos_deficiency {α : Type*} [Finite α]
    (R : Set (FreeGroup α)) (hR : R.Finite) (hpos : 0 < deficiency R hR) :
    Infinite (Group.Abelianization (PresentedGroup R)) := by
  have hle := deficiency_le_finrank_rat_abelianization R hR
  have hdim : 0 < Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) := by
    omega
  have := infinite_of_pos_finrank_rat_tensor hdim
  exact Infinite.of_injective Additive.toMul Additive.toMul.injective

/-- **Baumslag's Positive Deficiency Theorem**: every finite presentation `(α, R)` with strictly
positive deficiency presents an infinite group. -/
theorem infinite_of_pos_deficiency {α : Type*} [Finite α]
    (R : Set (FreeGroup α)) (hR : R.Finite) (hpos : 0 < deficiency R hR) :
    Infinite (PresentedGroup R) := by
  have := infinite_abelianization_of_pos_deficiency R hR hpos
  have hsurj : Function.Surjective (Group.Abelianization.of :
      PresentedGroup R → Group.Abelianization (PresentedGroup R)) := QuotientGroup.mk_surjective
  exact Infinite.of_surjective _ hsurj

end PresentedGroup

namespace Group.Presentation

/-- For any group `G` admitting a presentation `P : Group.Presentation G ι` on a finite generator
type `ι`, the rationalized abelianization `ℚ ⊗[ℤ] Additive (Abelianization G)` is
finite-dimensional over `ℚ`. -/
theorem finite_rat_abelianization {G ι : Type*} [Group G] [Finite ι] (P : Presentation G ι) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization G)) := by
  let eAb :
      Additive (Group.Abelianization (PresentedGroup P.rel)) ≃ₗ[ℤ]
        Additive (Group.Abelianization G) :=
    P.presentedGroupEquiv.abelianizationCongr.toAdditive.toIntLinearEquiv
  exact Module.Finite.equiv (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eAb)

/-- For any group `G` admitting a presentation `P : Group.Presentation G ι` on a finite generator
type `ι`, the rational Betti number of `G` is at most `Nat.card ι`. -/
theorem finrank_rat_abelianization_le {G ι : Type*} [Group G] [Finite ι]
    (P : Presentation G ι) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization G)) ≤ Nat.card ι := by
  let eAb :
      Additive (Group.Abelianization (PresentedGroup P.rel)) ≃ₗ[ℤ]
        Additive (Group.Abelianization G) :=
    P.presentedGroupEquiv.abelianizationCongr.toAdditive.toIntLinearEquiv
  let eQ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eAb
  rw [← eQ.finrank_eq]
  exact PresentedGroup.finrank_rat_abelianization_le P.rel

/-- **Rational Abelianization Rank & Deficiency Inequality** for `Group.Presentation G ι`. -/
theorem deficiency_le_finrank_rat_abelianization {G ι : Type*} [Group G] [Finite ι]
    (P : Presentation G ι) (hrel : P.rel.Finite) :
    P.deficiency hrel ≤ (Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization G)) : ℤ) := by
  let eAb :
      Additive (Group.Abelianization (PresentedGroup P.rel)) ≃ₗ[ℤ]
        Additive (Group.Abelianization G) :=
    P.presentedGroupEquiv.abelianizationCongr.toAdditive.toIntLinearEquiv
  let eQ : (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup P.rel))) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (Group.Abelianization G)) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eAb
  rw [P.deficiency_def, ← eQ.finrank_eq, ← PresentedGroup.deficiency_def P.rel hrel]
  exact PresentedGroup.deficiency_le_finrank_rat_abelianization P.rel hrel

/-- **Baumslag's Positive Deficiency Theorem (Abelianization)** for `Group.Presentation G ι`. -/
theorem infinite_abelianization_of_pos_deficiency {G ι : Type*} [Group G] [Finite ι]
    (P : Presentation G ι) (hrel : P.rel.Finite) (hpos : 0 < P.deficiency hrel) :
    Infinite (Group.Abelianization G) := by
  have hpos' : 0 < PresentedGroup.deficiency P.rel hrel := by
    rwa [PresentedGroup.deficiency_def, ← P.deficiency_def]
  have := PresentedGroup.infinite_abelianization_of_pos_deficiency P.rel hrel hpos'
  exact Infinite.of_injective P.presentedGroupEquiv.abelianizationCongr
    P.presentedGroupEquiv.abelianizationCongr.injective

/-- **Baumslag's Positive Deficiency Theorem** for `Group.Presentation G ι`: any group admitting a
finite presentation of positive deficiency is infinite. -/
theorem infinite_of_pos_deficiency {G ι : Type*} [Group G] [Finite ι]
    (P : Presentation G ι) (hrel : P.rel.Finite) (hpos : 0 < P.deficiency hrel) :
    Infinite G := by
  have := P.infinite_abelianization_of_pos_deficiency hrel hpos
  have hsurj : Function.Surjective (Group.Abelianization.of : G → Group.Abelianization G) :=
    QuotientGroup.mk_surjective
  exact Infinite.of_surjective _ hsurj

end Group.Presentation

namespace PresentedGroup

private def commGroupAbelianizationEquiv (G : Type*) [CommGroup G] : Group.Abelianization G ≃* G :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift (MonoidHom.id G)) Group.Abelianization.of
    (Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦ rfl)) (MonoidHom.ext fun _ ↦ rfl)

/-- Concrete `[Nontrivial]` positive-deficiency witness: the Baumslag–Solitar presentation
$\mathrm{BS}(1, 2) = \langle t, a \mid t a t^{-1} a^{-2} \rangle$ on `Fin 2` has deficiency
$2 - 1 = 1 > 0$, abelianization isomorphic to $\mathrm{Multiplicative}\ \mathbb{Z}$ of rational
rank $1$, and hence infinite abelianization and nontrivial presented group. -/
theorem bsOneTwoRelators_pos_deficiency_witness :
    let w : FreeGroup (Fin 2) :=
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 ^ 2)⁻¹
    let R : Set (FreeGroup (Fin 2)) := {w}
    ∃ hR : R.Finite,
      deficiency R hR = 1 ∧
        Nonempty (Group.Abelianization (PresentedGroup R) ≃* Multiplicative ℤ) ∧
        Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) = 1 ∧
        Infinite (Group.Abelianization (PresentedGroup R)) ∧
        Nontrivial (PresentedGroup R) := by
  intro w R
  have hdef : deficiency R (Set.finite_singleton w) = 1 := by
    rw [deficiency_def, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton w]; decide
  have hpos : 0 < deficiency R (Set.finite_singleton w) := by omega
  have := infinite_of_pos_deficiency R (Set.finite_singleton w) hpos
  let f : Fin 2 → Multiplicative ℤ := ![Multiplicative.ofAdd 1, 1]
  have hf : ∀ r ∈ R, FreeGroup.lift f r = 1 := by
    rintro _ ⟨rfl⟩
    simp [w, f]
  let fwd : Group.Abelianization (PresentedGroup R) →* Multiplicative ℤ :=
    Group.Abelianization.lift (toGroup hf)
  let inv : Multiplicative ℤ →* Group.Abelianization (PresentedGroup R) :=
    { toFun := fun x ↦ Group.Abelianization.of (of (0 : Fin 2)) ^ x.toAdd
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, zpow_add] }
  have ha_one : Group.Abelianization.of (of (1 : Fin 2) : PresentedGroup R) = 1 := by
    have hw : Group.Abelianization.of (mk R w) = 1 := by rw [one_of_mem rfl, map_one]
    simp only [w, sq, map_mul, map_inv] at hw
    change Group.Abelianization.of (of 0) * Group.Abelianization.of (of 1) *
        (Group.Abelianization.of (of 0))⁻¹ *
        (Group.Abelianization.of (of 1) * Group.Abelianization.of (of 1))⁻¹ = 1 at hw
    rw [mul_right_comm (Group.Abelianization.of (of 0)) _ (Group.Abelianization.of (of 0))⁻¹,
      mul_inv_cancel, one_mul, mul_inv_rev, mul_inv_cancel_left, inv_eq_one] at hw
    exact hw
  let eAb : Group.Abelianization (PresentedGroup R) ≃* Multiplicative ℤ :=
    MonoidHom.toMulEquiv fwd inv
      (Group.Abelianization.hom_ext _ _ <| ext <| Fin.forall_fin_two.mpr
        ⟨by
          change inv (toGroup hf (of 0)) = Group.Abelianization.of (of 0)
          rw [toGroup.of]; simp [inv, f],
        by
          change inv (toGroup hf (of 1)) = Group.Abelianization.of (of 1)
          rw [toGroup.of, ha_one]; simp [inv, f]⟩)
      (MonoidHom.ext fun x ↦ by
        change fwd (Group.Abelianization.of (of 0) ^ x.toAdd) = x
        rw [map_zpow]
        change (toGroup hf (of 0)) ^ x.toAdd = x
        rw [toGroup.of]
        simp only [f, Matrix.cons_val_zero, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd])
  let eZ : Additive (Group.Abelianization (PresentedGroup R)) ≃ₗ[ℤ] ℤ :=
    (eAb.toAdditive.trans (AddEquiv.additiveMultiplicative ℤ)).toIntLinearEquiv
  let eQ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) =
    1 := by
    rw [eQ.finrank_eq]
    let b : Module.Basis Unit ℚ (ℚ ⊗[ℤ] ℤ) := (Module.Basis.singleton Unit ℤ).baseChange ℚ
    rw [Module.finrank_eq_card_basis b, Fintype.card_unit]
  exact ⟨Set.finite_singleton w, hdef, ⟨eAb⟩, hrank,
    infinite_abelianization_of_pos_deficiency R (Set.finite_singleton w) hpos, inferInstance⟩

/-- Concrete `[Nontrivial]` zero-deficiency witness: the presentation
$\langle a, b \mid [a, b], [b, a] \rangle$ of $\mathbb{Z} \times \mathbb{Z}$ on `Fin 2` with two
distinct commutator relators has deficiency $2 - 2 = 0$, rational abelianization rank $2 > 0$, and
is finite-Tietze equivalent to the single-relator presentation
$\langle a, b \mid [a, b] \rangle$. -/
theorem freeAbelianRankTwo_zero_deficiency_witness :
    let r₁ : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
    let r₂ : FreeGroup (Fin 2) := ⁅FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2)⁆
    let R : Set (FreeGroup (Fin 2)) := {r₁, r₂}
    ∃ hR : R.Finite,
      deficiency R hR = 0 ∧
        Nontrivial (PresentedGroup R) ∧
        Nonempty (PresentedGroup R ≃* Multiplicative (ℤ × ℤ)) ∧
        Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) = 2 ∧
        IsFiniteTietzeEquiv {r₁} R := by
  intro r₁ r₂ R
  have hne : r₁ ≠ r₂ := by decide
  have hdef : deficiency R ((Set.finite_singleton r₂).insert r₁) = 0 := by
    rw [deficiency_def, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_pair hne]; rfl
  let f : Fin 2 → Multiplicative (ℤ × ℤ) :=
    ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]
  have hf : ∀ r ∈ R, FreeGroup.lift f r = 1 := by
    rintro r (rfl | rfl) <;>
      · simp only [r₁, r₂, map_commutatorElement, commutatorElement_eq_one_iff_commute]
        exact Commute.all _ _
  let φ : PresentedGroup R →* Multiplicative (ℤ × ℤ) := toGroup hf
  have hcomm : Commute (of (0 : Fin 2) : PresentedGroup R) (of (1 : Fin 2)) := by
    rw [← commutatorElement_eq_one_iff_commute, of, of, ← map_commutatorElement]
    exact one_of_mem (Or.inl rfl)
  let ψ : Multiplicative (ℤ × ℤ) →* PresentedGroup R :=
    { toFun := fun p ↦ (of 0 ^ p.toAdd.1) * (of 1 ^ p.toAdd.2)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, mul_assoc,
          ← mul_assoc (of 0 ^ q.toAdd.1), (hcomm.zpow_zpow q.toAdd.1 p.toAdd.2).eq,
          mul_assoc, mul_assoc] }
  let e : PresentedGroup R ≃* Multiplicative (ℤ × ℤ) :=
    MonoidHom.toMulEquiv φ ψ
      (ext <| Fin.forall_fin_two.mpr
        ⟨by change ψ (toGroup hf (of 0)) = of 0; rw [toGroup.of]; simp [ψ, f],
         by change ψ (toGroup hf (of 1)) = of 1; rw [toGroup.of]; simp [ψ, f]⟩)
      (MonoidHom.ext fun p ↦ by
        let ab := Multiplicative.toAdd p
        change φ ((of 0 ^ ab.1) * (of 1 ^ ab.2)) = p
        have h0 : φ (of 0) = Multiplicative.ofAdd (1, 0) := toGroup.of hf
        have h1 : φ (of 1) = Multiplicative.ofAdd (0, 1) := toGroup.of hf
        rw [map_mul, map_zpow, map_zpow, h0, h1, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
        have hab : ab.1 • ((1 : ℤ), (0 : ℤ)) + ab.2 • ((0 : ℤ), (1 : ℤ)) = ab := by ext <;> simp
        rw [hab, ofAdd_toAdd])
  let eAb : Group.Abelianization (PresentedGroup R) ≃* Multiplicative (ℤ × ℤ) :=
    e.abelianizationCongr.trans (commGroupAbelianizationEquiv _)
  let eZ : Additive (Group.Abelianization (PresentedGroup R)) ≃ₗ[ℤ] ℤ × ℤ :=
    (eAb.toAdditive.trans (AddEquiv.additiveMultiplicative (ℤ × ℤ))).toIntLinearEquiv
  let eQ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) =
    2 := by
    rw [eQ.finrank_eq]
    let b : Module.Basis (Unit ⊕ Unit) ℚ (ℚ ⊗[ℤ] (ℤ × ℤ)) :=
      ((Module.Basis.singleton Unit ℤ).prod (Module.Basis.singleton Unit ℤ)).baseChange ℚ
    rw [Module.finrank_eq_card_basis b]; decide
  have htietze : IsFiniteTietzeEquiv {r₁} R := by
    have hr₂ : mk {r₁} r₂ = 1 := by
      change mk {r₁} ⁅FreeGroup.of 1, FreeGroup.of 0⁆ = 1
      rw [← commutatorElement_inv, map_inv, one_of_mem rfl, inv_one]
    have hstep := IsFiniteTietzeEquiv.adjoinConsequences (Set.finite_singleton r₂)
      fun s hs ↦ by rwa [Set.mem_singleton_iff.mp hs]
    rwa [Set.singleton_union] at hstep
  have : Nontrivial (Multiplicative (ℤ × ℤ)) := ⟨⟨.ofAdd (0, 0), .ofAdd (1, 0), by decide⟩⟩
  exact ⟨(Set.finite_singleton r₂).insert r₁, hdef, e.toEquiv.nontrivial, ⟨e⟩, hrank, htietze⟩

/-- Concrete `[Nontrivial]` negative-deficiency witness: the Klein four presentation
$\langle a, b \mid a^2, b^2, [a, b] \rangle$ of $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$ on `Fin 2` with $3$ distinct relators has deficiency $2 - 3 = -1 < 0$ and
rational abelianization rank $0$. -/
theorem kleinFour_neg_deficiency_witness :
    let r₁ : FreeGroup (Fin 2) := FreeGroup.of (0 : Fin 2) ^ 2
    let r₂ : FreeGroup (Fin 2) := FreeGroup.of (1 : Fin 2) ^ 2
    let r₃ : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
    let R : Set (FreeGroup (Fin 2)) := {r₁, r₂, r₃}
    ∃ hR : R.Finite,
      deficiency R hR = -1 ∧
        Nontrivial (PresentedGroup R) ∧
        Nonempty (PresentedGroup R ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
        Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) = 0 := by
  intro r₁ r₂ r₃ R
  have h12 : r₁ ≠ r₂ := by decide
  have h13 : r₁ ≠ r₃ := by decide
  have h23 : r₂ ≠ r₃ := by decide
  have hfin : R.Finite := ((Set.finite_singleton r₃).insert r₂).insert r₁
  have hdef : deficiency R hfin = -1 := by
    have hnot1 : r₁ ∉ ({r₂, r₃} : Set (FreeGroup (Fin 2))) := by simp [h12, h13]
    have hncard : R.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem hnot1 ((Set.finite_singleton r₃).insert r₂),
        Set.ncard_pair h23]
    rw [deficiency_def, Nat.card_eq_fintype_card, Fintype.card_fin, hncard]; decide
  let f : Fin 2 → Multiplicative (ZMod 2 × ZMod 2) :=
    ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]
  have hf : ∀ r ∈ R, FreeGroup.lift f r = 1 := by
    rintro r (rfl | rfl | rfl)
    · change FreeGroup.lift f (FreeGroup.of 0 ^ 2) = 1
      rw [map_pow, FreeGroup.lift_apply_of]
      change Multiplicative.ofAdd (((1 : ZMod 2), (0 : ZMod 2)) + (1, 0)) =
        Multiplicative.ofAdd (0, 0); decide
    · change FreeGroup.lift f (FreeGroup.of 1 ^ 2) = 1
      rw [map_pow, FreeGroup.lift_apply_of]
      change Multiplicative.ofAdd (((0 : ZMod 2), (1 : ZMod 2)) + (0, 1)) =
        Multiplicative.ofAdd (0, 0); decide
    · change FreeGroup.lift f ⁅FreeGroup.of 0, FreeGroup.of 1⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact Commute.all _ _
  let φ : PresentedGroup R →* Multiplicative (ZMod 2 × ZMod 2) := toGroup hf
  have hpow_mod (g : PresentedGroup R) (hg : g ^ 2 = 1) (n : ℕ) : g ^ (n % 2) = g ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hg, one_pow, one_mul]
  have h0_sq : (of (0 : Fin 2) : PresentedGroup R) ^ 2 = 1 := by
    rw [of, ← map_pow]; exact one_of_mem (Or.inl rfl)
  have h1_sq : (of (1 : Fin 2) : PresentedGroup R) ^ 2 = 1 := by
    rw [of, ← map_pow]; exact one_of_mem (Or.inr (Or.inl rfl))
  have hcomm : Commute (of (0 : Fin 2) : PresentedGroup R) (of (1 : Fin 2)) := by
    rw [← commutatorElement_eq_one_iff_commute, of, of, ← map_commutatorElement]
    exact one_of_mem (Or.inr (Or.inr rfl))
  let ψ : Multiplicative (ZMod 2 × ZMod 2) →* PresentedGroup R :=
    { toFun := fun p ↦ (of 0 ^ p.toAdd.1.val) * (of 1 ^ p.toAdd.2.val)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add, ZMod.val_add,
          hpow_mod _ h0_sq, hpow_mod _ h1_sq, pow_add, pow_add, mul_assoc,
          ← mul_assoc (of 0 ^ q.toAdd.1.val), (hcomm.pow_pow q.toAdd.1.val p.toAdd.2.val).eq,
          mul_assoc, mul_assoc] }
  let e : PresentedGroup R ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    MonoidHom.toMulEquiv φ ψ
      (ext <| Fin.forall_fin_two.mpr
        ⟨by
          have hval1 : (1 : ZMod 2).val = 1 := rfl
          change ψ (toGroup hf (of 0)) = of 0; rw [toGroup.of]; simp [ψ, f, hval1],
         by
          have hval1 : (1 : ZMod 2).val = 1 := rfl
          change ψ (toGroup hf (of 1)) = of 1; rw [toGroup.of]; simp [ψ, f, hval1]⟩)
      (MonoidHom.ext fun p ↦ by
        let ab := Multiplicative.toAdd p
        change φ ((of 0 ^ ab.1.val) * (of 1 ^ ab.2.val)) = p
        have h0 : φ (of 0) = Multiplicative.ofAdd (1, 0) := toGroup.of hf
        have h1 : φ (of 1) = Multiplicative.ofAdd (0, 1) := toGroup.of hf
        rw [map_mul, map_pow, map_pow, h0, h1, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
        have hab : ab.1.val • ((1 : ZMod 2), (0 : ZMod 2)) +
            ab.2.val • ((0 : ZMod 2), (1 : ZMod 2)) = ab := by ext <;> simp [nsmul_eq_mul]
        rw [hab, ofAdd_toAdd])
  have : Finite (PresentedGroup R) := Finite.of_equiv _ e.symm.toEquiv
  have : Finite (Group.Abelianization (PresentedGroup R)) :=
    Finite.of_surjective _ (QuotientGroup.mk_surjective :
      Function.Surjective (Group.Abelianization.of : PresentedGroup R → _))
  have : Finite (Additive (Group.Abelianization (PresentedGroup R))) :=
    Finite.of_equiv _ Additive.ofMul
  have : Subsingleton (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) :=
    subsingleton_rat_tensor_of_finite
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (PresentedGroup R))) = 0 :=
    Module.finrank_zero_of_subsingleton
  have : Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) :=
    ⟨⟨.ofAdd (0, 0), .ofAdd (1, 0), by decide⟩⟩
  exact ⟨hfin, hdef, e.toEquiv.nontrivial, ⟨e⟩, hrank⟩

/-- Concrete `[Nontrivial]` negative (non-tautology) witness for
`PresentedGroup.IsFiniteTietzeEquiv`: the Baumslag–Solitar presentation
$\mathrm{BS}(1, 2) = \langle t, a \mid t a t^{-1} a^{-2} \rangle$ and the Klein four presentation
$\langle a, b \mid a^2, b^2, [a, b] \rangle$ on `Fin 2` both present nontrivial groups, yet are
not finite-Tietze equivalent since the former is infinite and the latter is finite. -/
theorem not_isFiniteTietzeEquiv_bsOneTwo_kleinFour :
    let w : FreeGroup (Fin 2) :=
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 ^ 2)⁻¹
    let R₁ : Set (FreeGroup (Fin 2)) := {w}
    let r₁ : FreeGroup (Fin 2) := FreeGroup.of (0 : Fin 2) ^ 2
    let r₂ : FreeGroup (Fin 2) := FreeGroup.of (1 : Fin 2) ^ 2
    let r₃ : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
    let R₂ : Set (FreeGroup (Fin 2)) := {r₁, r₂, r₃}
    Nontrivial (PresentedGroup R₁) ∧
      Nontrivial (PresentedGroup R₂) ∧
      ¬ IsFiniteTietzeEquiv R₁ R₂ := by
  intro w R₁ r₁ r₂ r₃ R₂
  obtain ⟨hR₁, hdef₁, -, -, -, hnt₁⟩ := bsOneTwoRelators_pos_deficiency_witness
  obtain ⟨-, -, hnt₂, ⟨e₂⟩, -⟩ := kleinFour_neg_deficiency_witness
  refine ⟨hnt₁, hnt₂, fun ht ↦ ?_⟩
  obtain ⟨e₁₂⟩ := ht.nonempty_mulEquiv
  have hpos₁ : 0 < deficiency R₁ hR₁ := hdef₁.symm ▸ Int.zero_lt_one
  have : Infinite (PresentedGroup R₁) := infinite_of_pos_deficiency R₁ hR₁ hpos₁
  have : Finite (PresentedGroup R₂) := Finite.of_equiv _ e₂.symm.toEquiv
  have : Finite (PresentedGroup R₁) := Finite.of_equiv _ e₁₂.symm.toEquiv
  exact not_finite (PresentedGroup R₁)

end PresentedGroup

end
