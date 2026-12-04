module

public import PaperLib.RingTheory.LocalRing.Semilocal.CyclicallyPresented
public import PaperLib.RingTheory.KrullSchmidt.ExchangeProperty
public import Mathlib.NumberTheory.Zsqrtd.Basic

import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Kaplansky Countable Reduction and the Crawley--Jónsson--Warfield Direct Summand Theorem

This module establishes the direct-summand structure theory for arbitrary (possibly uncountable)
direct sums of cyclically presented modules over commutative local rings, together with the
underlying noncommutative Kaplansky and Crawley--Jónsson--Warfield decomposition theorems and a
sharpness counterexample over `ℤ[√(-5)]`:

1. **Locality of quotient endomorphism rings and 2-exchange**:
   - Over an associative local ring `R`, the endomorphism ring `Module.End R (R ⧸ I)` of the
     quotient by any proper two-sided ideal `I ≠ ⊤` is local
     (`IsLocalRing.isLocalRing_end_quotient`).
   - Consequently, over a commutative local ring `R`, every cyclically presented `R`-module is
     either trivial or has a local endomorphism ring
     (`Module.IsCyclicallyPresented.subsingleton_or_isLocalRing_end`) and unconditionally satisfies
     Crawley--Jónsson's 2-exchange property (`Module.IsCyclicallyPresented.hasTwoExchange`).
2. **Kaplansky's countable reduction theorem**:
   - Over any associative unital ring `R` (with no chain or locality assumptions), if an `R`-module
     `X` is the internal direct sum of countably generated (in particular, finitely generated)
     submodules `B i` (`i : ι`), then any complemented submodule `P` of `X` (`IsCompl P Q`) is the
     internal direct sum of countably generated submodules of `P`
     (`Module.exists_iSupIndep_nat_span_of_isCompl`,
     `Module.exists_iSupIndep_nat_span_of_isCompl_of_fg`), proved via Zorn's lemma on projection-
     closed coordinate subsets.
3. **The Crawley--Jónsson--Warfield direct summand theorem**:
   - Combining finite Azumaya--Warfield summand splitting, countable exchange exhaustion, and
     Kaplansky's countable reduction shows that any complemented submodule `P` of an internal
     direct sum of countably generated or finitely generated `R`-modules `B i` whose nonzero
     members have local endomorphism rings is itself an internal direct sum of submodules each
     linearly isomorphic to some `B i`
     (`Module.exists_iSupIndep_linearEquiv_of_isCompl_of_nat_span`,
     `Module.exists_iSupIndep_linearEquiv_of_isCompl_of_isLocalRing_end`).
   - Over a commutative local ring `R`, direct summands of direct sums of cyclically presented
     `R`-modules coincide with direct sums of cyclically presented `R`-modules
     (`Module.IsDirectSumOfCyclicallyPresented.of_isCompl_of_isLocalRing`,
     `Module.IsSummandOfDirectSumOfCyclicallyPresented.isDirectSumOfCyclicallyPresented`,
     `Module.isSummandOfDirectSumOfCyclicallyPresented_iff_of_isLocalRing`).
4. **Non-local sharpness over `ℤ[√(-5)]`**:
   - Over the non-local commutative integral domain `Zsqrtd (-5)`, the non-principal projective
     ideal `I = Ideal.span {3, ⟨1, 1⟩}` is a direct summand of `Zsqrtd (-5) × Zsqrtd (-5)` (hence
     satisfies `PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented`), yet is indecomposable
     and not cyclically presented, refuting `PaperLib.Module.IsDirectSumOfCyclicallyPresented` when
     locality of `R` is omitted (`Zsqrtd.not_isLocalRing_neg_five`,
     `Zsqrtd.isSummandOfDirectSumOfCyclicallyPresented_span_three_one_one`,
     `Zsqrtd.not_isDirectSumOfCyclicallyPresented_span_three_one_one`,
     `Module.exists_commRing_isDomain_isSummand_and_not_isDirectSumOfCyclicallyPresented`).

## Main declarations

* `IsLocalRing.isLocalRing_end_quotient`,
  `Module.IsCyclicallyPresented.subsingleton_or_isLocalRing_end`,
  `Module.IsCyclicallyPresented.hasTwoExchange`: endomorphism locality of proper two-sided
  quotients of local rings and 2-exchange for cyclically presented modules over commutative local
  rings.
* `Module.exists_iSupIndep_nat_span_of_isCompl`,
  `Module.exists_iSupIndep_nat_span_of_isCompl_of_fg`: **Kaplansky's countable reduction theorem**.
* `Module.exists_iSupIndep_linearEquiv_of_isCompl_of_nat_span`,
  `Module.exists_iSupIndep_linearEquiv_of_isCompl_of_isLocalRing_end`,
  `Module.IsDirectSumOfCyclicallyPresented.of_isCompl_of_isLocalRing`,
  `Module.IsSummandOfDirectSumOfCyclicallyPresented.isDirectSumOfCyclicallyPresented`,
  `Module.isSummandOfDirectSumOfCyclicallyPresented_iff_of_isLocalRing`:
  **Crawley--Jónsson--Warfield direct summand theorem** and its specialization to cyclically
  presented modules over commutative local rings.
* `Zsqrtd.not_isLocalRing_neg_five`,
  `Zsqrtd.isSummandOfDirectSumOfCyclicallyPresented_span_three_one_one`,
  `Zsqrtd.not_isDirectSumOfCyclicallyPresented_span_three_one_one`,
  `Module.exists_commRing_isDomain_isSummand_and_not_isDirectSumOfCyclicallyPresented`: non-local
  sharpness counterexample over `Zsqrtd (-5)`.
-/

public section

open scoped DirectSum

universe u v w

/-! ### 1. Locality of quotient endomorphism rings and 2-exchange -/

namespace IsLocalRing

section QuotientEnd

private lemma isUnit_end_quotient_of_mk_one {R : Type u} [Ring R] {I : Ideal R} [I.IsTwoSided]
    {g : Module.End R (R ⧸ I)} {w : R}
    (hg : g (Ideal.Quotient.mk I 1) = Ideal.Quotient.mk I w) (hw : IsUnit w) : IsUnit g := by
  obtain ⟨u, rfl⟩ := hw
  have happly : ∀ r : R, g (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I (r * ↑u) := fun r ↦ by
    have hr : Ideal.Quotient.mk I r = r • Ideal.Quotient.mk I 1 := by
      change (Submodule.Quotient.mk r : R ⧸ I) = r • (Submodule.Quotient.mk 1 : R ⧸ I)
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    have hsmul : r • Ideal.Quotient.mk I (u : R) = Ideal.Quotient.mk I (r * ↑u) := by
      change r • (Submodule.Quotient.mk (u : R) : R ⧸ I) =
        (Submodule.Quotient.mk (r * ↑u) : R ⧸ I)
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
    rw [hr, map_smul, hg, hsmul]
  refine (Module.End.isUnit_iff g).mpr ⟨?_, fun q ↦ ?_⟩
  · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q hq ↦ ?_)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hru : r * (u : R) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← happly r]; exact LinearMap.mem_ker.mp hq)
    have hr_mem : r ∈ I := by
      simpa [mul_assoc] using Ideal.mul_mem_right (↑u⁻¹ : R) I hru
    exact Submodule.mem_bot R |>.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hr_mem)
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Ideal.Quotient.mk I (s * ↑u⁻¹), ?_⟩
    rw [happly, mul_assoc, Units.inv_mul, mul_one]

/-- Over an associative local ring `R`, the left `R`-linear endomorphism ring
`Module.End R (R ⧸ I)` of the quotient by any proper two-sided ideal `I ≠ ⊤` is a local ring. -/
theorem isLocalRing_end_quotient {R : Type u} [Ring R] [IsLocalRing R] (I : Ideal R)
    [I.IsTwoSided] (hI : I ≠ ⊤) : IsLocalRing (Module.End R (R ⧸ I)) := by
  have : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (f (Ideal.Quotient.mk I 1))
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel u 1) with hu_unit | h1u_unit
  · exact Or.inl (isUnit_end_quotient_of_mk_one hu.symm hu_unit)
  · refine Or.inr (isUnit_end_quotient_of_mk_one (w := 1 - u) ?_ h1u_unit)
    rw [LinearMap.sub_apply, one_apply_eq_self, ← hu, ← map_sub]

end QuotientEnd

end IsLocalRing

namespace Module

section LocalCyclicallyPresented

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative local ring `R`, every cyclically presented `R`-module `M` is either a
subsingleton or has a local endomorphism ring `Module.End R M`. -/
theorem IsCyclicallyPresented.subsingleton_or_isLocalRing_end
    (h : PaperLib.Module.IsCyclicallyPresented R M) :
    Subsingleton M ∨ IsLocalRing (Module.End R M) := by
  obtain ⟨a, ⟨e⟩⟩ := PaperLib.Module.isCyclicallyPresented_iff.mp h
  rcases eq_or_ne (Ideal.span ({a} : Set R)) ⊤ with htop | hne
  · have : Subsingleton (R ⧸ Ideal.span {a}) := Submodule.Quotient.subsingleton_iff.mpr htop
    exact Or.inl e.toEquiv.subsingleton
  · have := IsLocalRing.isLocalRing_end_quotient (Ideal.span ({a} : Set R)) hne
    exact Or.inr e.symm.conjRingEquiv.isLocalRing

/-- Over a commutative local ring `R`, every cyclically presented `R`-module satisfies
Crawley--Jónsson's 2-exchange property (`Module.HasTwoExchange R M`). -/
theorem IsCyclicallyPresented.hasTwoExchange
    (h : PaperLib.Module.IsCyclicallyPresented R M) :
    HasTwoExchange R M := by
  rcases IsCyclicallyPresented.subsingleton_or_isLocalRing_end h with _ | _
  · exact hasTwoExchange_of_subsingleton
  · exact hasTwoExchange_of_isLocalRing_end

end LocalCyclicallyPresented

/-! ### 2. Kaplansky's countable reduction theorem -/

section KaplanskyReduction

private lemma exists_nat_span_of_fg {R : Type u} [Semiring R] {X : Type v} [AddCommMonoid X]
    [Module R X] {B : Submodule R X} (hB : B.FG) :
    ∃ g : ℕ → X, Submodule.span R (Set.range g) = B := by
  classical
  obtain ⟨s, rfl⟩ := hB
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨fun _ ↦ 0, ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty]
    exact Submodule.span_eq_bot.mpr (by rintro _ ⟨_, rfl⟩; rfl)
  · refine ⟨fun n ↦ if hn : n < Fintype.card ↥s
      then ((Fintype.equivFin ↥s).symm ⟨n, hn⟩ : X) else x₀, ?_⟩
    congr 1
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨n, rfl⟩
      dsimp only
      split_ifs with hn
      · exact ((Fintype.equivFin ↥s).symm ⟨n, hn⟩).2
      · exact hx₀
    · let k := Fintype.equivFin ↥s ⟨x, hx⟩
      refine ⟨k.1, ?_⟩
      dsimp only
      split_ifs with h
      · simp [k]
      · exact absurd k.2 h

private lemma exists_finset_mem_biSup {R : Type u} [Semiring R] {X : Type v} [AddCommMonoid X]
    [Module R X] {ι : Type w} {B : ι → Submodule R X} {S : Set ι} {x : X}
    (hx : x ∈ ⨆ i ∈ S, B i) : ∃ F : Finset ι, ↑F ⊆ S ∧ x ∈ ⨆ i ∈ F, B i := by
  classical
  rw [iSup_subtype'] at hx
  induction hx using Submodule.iSup_induction' with
  | mem j y hy =>
    exact ⟨{j.1}, by simp [j.2], by simp [hy]⟩
  | zero =>
    exact ⟨∅, by simp, zero_mem _⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hx₁⟩ := ih₁
    obtain ⟨F₂, hF₂, hx₂⟩ := ih₂
    refine ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂, add_mem ?_ ?_⟩
    · exact IsConcreteLE.le_iff.mp (biSup_mono fun _ hi ↦ Finset.mem_union_left F₂ hi) hx₁
    · exact IsConcreteLE.le_iff.mp (biSup_mono fun _ hi ↦ Finset.mem_union_right F₁ hi) hx₂

private lemma exists_countable_proj_closed_superset {R : Type u} [Ring R] {X : Type v}
    [AddCommGroup X] [Module R X] {ι : Type w} {B : ι → Submodule R X}
    (hBt : ⨆ i, B i = ⊤) (hBc : ∀ i, ∃ g : ℕ → X, Submodule.span R (Set.range g) = B i)
    (π : X →ₗ[R] X) (i₀ : ι) :
    ∃ C : Set ι, i₀ ∈ C ∧ C.Countable ∧ ∀ x ∈ ⨆ i ∈ C, B i, π x ∈ ⨆ i ∈ C, B i := by
  have hall : ∀ x : X, ∃ F : Finset ι, x ∈ ⨆ i ∈ F, B i := fun x ↦ by
    have hx_univ : x ∈ ⨆ i ∈ (Set.univ : Set ι), B i := by
      rw [iSup_univ, hBt]
      exact Submodule.mem_top
    obtain ⟨F, -, hF⟩ := exists_finset_mem_biSup hx_univ
    exact ⟨F, hF⟩
  choose suppX hsuppX using hall
  choose genB hgenB using hBc
  let Cseq : ℕ → Set ι := Nat.rec {i₀}
    fun _ Cn ↦ Cn ∪ ⋃ (i ∈ Cn) (k : ℕ), (suppX (π (genB i k)) : Set ι)
  let C : Set ι := ⋃ n : ℕ, Cseq n
  have hC_count : ∀ n : ℕ, (Cseq n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton i₀
    | succ n ih =>
      exact ih.union (ih.biUnion fun i _ ↦
        Set.countable_iUnion fun k ↦ (suppX (π (genB i k))).countable_toSet)
  refine ⟨C, Set.mem_iUnion.mpr ⟨0, Set.mem_singleton i₀⟩, Set.countable_iUnion hC_count, ?_⟩
  suffices hle : (⨆ i ∈ C, B i) ≤ (⨆ i ∈ C, B i).comap π from fun x hx ↦ hle hx
  refine iSup₂_le fun i hi ↦ ?_
  obtain ⟨n, hin⟩ := Set.mem_iUnion.mp hi
  rw [← hgenB i, Submodule.span_le, Set.range_subset_iff]
  intro k
  change π (genB i k) ∈ ⨆ j ∈ C, B j
  have hsub : (suppX (π (genB i k)) : Set ι) ⊆ C := fun j hj ↦
    Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Set.mem_biUnion hin (Set.mem_iUnion.mpr ⟨k, hj⟩))⟩
  exact IsConcreteLE.le_iff.mp (biSup_mono hsub) (hsuppX (π (genB i k)))

private lemma split_countable_extension_step {R : Type u} [Ring R] {X : Type v}
    [AddCommGroup X] [Module R X] {ι : Type w} {B : ι → Submodule R X}
    (hBi : iSupIndep B) (hBc : ∀ i, ∃ g : ℕ → X, Submodule.span R (Set.range g) = B i)
    {P Q : Submodule R X} (hPQ : IsCompl P Q) {S S' : Set ι} (hSS' : S ⊆ S')
    (hS : ∀ x ∈ ⨆ i ∈ S, B i, P.projection Q hPQ x ∈ ⨆ i ∈ S, B i)
    (hS' : ∀ x ∈ ⨆ i ∈ S', B i, P.projection Q hPQ x ∈ ⨆ i ∈ S', B i)
    (hdiff : (S' \ S).Countable) :
    ∃ D₀ : Submodule R X, D₀ ≤ P ∧
      (∃ g : ℕ → X, Submodule.span R (Set.range g) = D₀) ∧
      Disjoint (P ⊓ ⨆ i ∈ S, B i) D₀ ∧
      (P ⊓ ⨆ i ∈ S, B i) ⊔ D₀ = P ⊓ ⨆ i ∈ S', B i := by
  let bS : Submodule R X := ⨆ i ∈ S, B i
  let bT : Submodule R X := ⨆ i ∈ S' \ S, B i
  let bS' : Submodule R X := ⨆ i ∈ S', B i
  have hdST : Disjoint bS bT := hBi.disjoint_biSup_biSup disjoint_sdiff_self_right
  have hsST : bS ⊔ bT = bS' := by
    change (⨆ i ∈ S, B i) ⊔ (⨆ i ∈ S' \ S, B i) = ⨆ i ∈ S', B i
    rw [← iSup_union, Set.union_sdiff_cancel hSS']
  have hbS_le : bS ≤ bS' := hsST ▸ le_sup_left
  have hbT_le : bT ≤ bS' := hsST ▸ le_sup_right
  let uS : Submodule R ↥bS' := bS.comap bS'.subtype
  let uT : Submodule R ↥bS' := bT.comap bS'.subtype
  have hComplST : IsCompl uS uT := by
    refine ⟨Submodule.disjoint_def.mpr fun y hyS hyT ↦ Subtype.ext
      (Submodule.disjoint_def.mp hdST y.1 hyS hyT),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun y ↦ ?_)⟩
    have hy_sup : y.1 ∈ bS ⊔ bT := by rw [hsST]; exact y.2
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hy_sup
    exact Submodule.mem_sup.mpr ⟨⟨s, hbS_le hs⟩, hs, ⟨t, hbT_le ht⟩, ht, Subtype.ext hst⟩
  let pS : ↥bS' →ₗ[R] X := bS'.subtype ∘ₗ uS.projection uT hComplST
  have hpS_mem : ∀ y : ↥bS', pS y ∈ bS := fun y ↦ (uS.projection_apply_mem hComplST y)
  have hpS_left : ∀ {x : X} (hx : x ∈ bS), pS ⟨x, hbS_le hx⟩ = x :=
    fun {x} hx ↦ congrArg Subtype.val (uS.projection_apply_of_mem_left hComplST hx)
  let πP : X →ₗ[R] X := P.projection Q hPQ
  let P₀ : Submodule R X := P ⊓ bS
  let P' : Submodule R X := P ⊓ bS'
  let α : ↥P' →ₗ[R] X := πP ∘ₗ pS ∘ₗ Submodule.inclusion (inf_le_right : P' ≤ bS')
  have hα_mem : ∀ y : ↥P', α y ∈ P₀ := fun y ↦
    ⟨Submodule.projection_apply_mem hPQ _, hS _ (hpS_mem ⟨y.1, y.2.2⟩)⟩
  have hα_left : ∀ {x : X} (hx : x ∈ P₀), α ⟨x, hx.1, hbS_le hx.2⟩ = x :=
    fun {x} hx ↦ by
      change πP (pS ⟨x, _⟩) = x
      rw [hpS_left hx.2]
      exact Submodule.projection_apply_of_mem_left hPQ hx.1
  let D₀ : Submodule R X := (LinearMap.ker α).map P'.subtype
  have hD₀_le : D₀ ≤ P := (Submodule.map_subtype_le P' _).trans inf_le_left
  have hdP₀D₀ : Disjoint P₀ D₀ := Submodule.disjoint_def.mpr <| by
    rintro _ hx₀ ⟨y, hyker, rfl⟩
    exact (hα_left hx₀).symm.trans (LinearMap.mem_ker.mp hyker)
  have hsP₀D₀ : P₀ ⊔ D₀ = P' := by
    refine le_antisymm (sup_le (inf_le_inf_left P hbS_le)
      (Submodule.map_subtype_le P' _)) fun x hx ↦ ?_
    let y : ↥P' := ⟨x, hx⟩
    have hαy : α y ∈ P₀ := hα_mem y
    let y₀ : ↥P' := ⟨α y, hαy.1, hbS_le hαy.2⟩
    have hker : y - y₀ ∈ LinearMap.ker α := LinearMap.mem_ker.mpr <| by
      rw [map_sub, hα_left hαy, sub_self]
    have hdiff_mem : x - α y ∈ D₀ := ⟨y - y₀, hker, rfl⟩
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hαy hdiff_mem
  have hD₀_cnt : ∃ g : ℕ → X, Submodule.span R (Set.range g) = D₀ := by
    let zMap : ↥bT →ₗ[R] ↥P' :=
      (πP ∘ₗ bT.subtype).codRestrict P' fun t ↦
        ⟨Submodule.projection_apply_mem hPQ t.1, hS' t.1 (hbT_le t.2)⟩
    let β : ↥bT →ₗ[R] X := P'.subtype ∘ₗ zMap - α ∘ₗ zMap
    have hβ_range : LinearMap.range β = D₀ := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨t, rfl⟩
        have hz₀ : α (zMap t) ∈ P₀ := hα_mem (zMap t)
        let w : ↥P' := zMap t - ⟨α (zMap t), hz₀.1, hbS_le hz₀.2⟩
        exact ⟨w, LinearMap.mem_ker.mpr (by simp [w, hα_left hz₀]), rfl⟩
      · rintro _ ⟨y, hyker, rfl⟩
        have hyα : α y = 0 := LinearMap.mem_ker.mp hyker
        have ht_mem : y.1 - pS ⟨y.1, y.2.2⟩ ∈ bT := by
          have hsum := Submodule.projection_add_projection_eq_self hComplST ⟨y.1, y.2.2⟩
          have h2 : (uT.projection uS hComplST.symm ⟨y.1, y.2.2⟩ : X) ∈ bT :=
            uT.projection_apply_mem hComplST.symm ⟨y.1, y.2.2⟩
          have heq : y.1 - pS ⟨y.1, y.2.2⟩ =
              (uT.projection uS hComplST.symm ⟨y.1, y.2.2⟩ : X) :=
            sub_eq_of_eq_add' (congrArg Subtype.val hsum).symm
          exact heq ▸ h2
        have hπt : πP (y.1 - pS ⟨y.1, y.2.2⟩) = y.1 := by
          rw [map_sub, Submodule.projection_apply_of_mem_left hPQ y.2.1,
            show πP (pS ⟨y.1, y.2.2⟩) = α y from rfl, hyα, sub_zero]
        have hz_eq : zMap ⟨y.1 - pS ⟨y.1, y.2.2⟩, ht_mem⟩ = y := Subtype.ext hπt
        exact ⟨⟨y.1 - pS ⟨y.1, y.2.2⟩, ht_mem⟩, by simp [β, hz_eq, hyα]⟩
    rcases (S' \ S).eq_empty_or_nonempty with hempty | hne
    · have hbT0 : bT = ⊥ := by simp [bT, hempty]
      have hD0_bot : D₀ = ⊥ := by
        rw [← hβ_range, eq_bot_iff]
        rintro _ ⟨t, rfl⟩
        have ht0 : t = 0 := Subtype.ext ((Submodule.mem_bot R).mp (hbT0 ▸ t.2))
        simp [ht0]
      exact ⟨fun _ ↦ 0, hD0_bot ▸ Submodule.span_eq_bot.mpr (by rintro _ ⟨_, rfl⟩; rfl)⟩
    · obtain ⟨eT, heT⟩ := hdiff.exists_eq_range hne
      choose genB hgenB using hBc
      have hmem_bT : ∀ n : ℕ, genB (eT n.unpair.1) n.unpair.2 ∈ bT := fun n ↦ by
        have hi : eT n.unpair.1 ∈ S' \ S := heT ▸ Set.mem_range_self _
        refine le_biSup B hi ?_
        rw [← hgenB]
        exact Submodule.subset_span (Set.mem_range_self _)
      let gT : ℕ → ↥bT := fun n ↦ ⟨genB (eT n.unpair.1) n.unpair.2, hmem_bT n⟩
      have hspan_bT : Submodule.span R (Set.range gT) = ⊤ := by
        rw [eq_top_iff]
        intro t _
        have ht_in : t.1 ∈ ⨆ m : ℕ, B (eT m) := by
          have hbT_eq : bT = ⨆ m : ℕ, B (eT m) := by
            change (⨆ i ∈ S' \ S, B i) = ⨆ m : ℕ, B (eT m)
            rw [heT, iSup_range]
          exact hbT_eq ▸ t.2
        suffices hle : (⨆ m : ℕ, B (eT m)) ≤ (Submodule.span R (Set.range gT)).map bT.subtype by
          obtain ⟨u, hu, hut⟩ := Submodule.mem_map.mp (hle ht_in)
          exact (Subtype.ext hut : u = t) ▸ hu
        refine iSup_le fun m ↦ ?_
        rw [← hgenB (eT m), Submodule.span_le, Set.range_subset_iff]
        intro k
        refine ⟨gT (Nat.pair m k), Submodule.subset_span ⟨Nat.pair m k, rfl⟩, ?_⟩
        simp [gT, Nat.unpair_pair]
      refine ⟨fun n ↦ β (gT n), ?_⟩
      rw [← hβ_range, ← Submodule.map_top β, ← hspan_bT, Submodule.map_span, ← Set.range_comp]
      rfl
  exact ⟨D₀, hD₀_le, hD₀_cnt, hdP₀D₀, hsP₀D₀⟩

/-- **Kaplansky's Countable Reduction Theorem**: over any associative unital ring `R`, if an
`R`-module `X` is the internal direct sum of countably generated submodules `B i` (`i : ι`), then
every complemented submodule `P` of `X` (`IsCompl P Q`) decomposes as the internal direct sum of an
independent family of countably generated submodules `D : Γ → Submodule R X` (`Γ : Type v`). -/
theorem exists_iSupIndep_nat_span_of_isCompl {R : Type u} [Ring R] {X : Type v}
    [AddCommGroup X] [Module R X] {ι : Type w} {B : ι → Submodule R X}
    (hBi : iSupIndep B) (hBt : ⨆ i, B i = ⊤)
    (hBc : ∀ i, ∃ g : ℕ → X, Submodule.span R (Set.range g) = B i)
    {P Q : Submodule R X} (hPQ : IsCompl P Q) :
    ∃ (Γ : Type v) (D : Γ → Submodule R X),
      (∀ γ, D γ ≤ P) ∧ iSupIndep D ∧ ⨆ γ, D γ = P ∧
        ∀ γ, ∃ g : ℕ → X, Submodule.span R (Set.range g) = D γ := by
  let πP : X →ₗ[R] X := P.projection Q hPQ
  let 𝒜 : Set (Set ι × Set (Submodule R X)) :=
    { p | (∀ x ∈ ⨆ i ∈ p.1, B i, πP x ∈ ⨆ i ∈ p.1, B i) ∧
          (∀ D ∈ p.2, D ≤ P ∧ ∃ g : ℕ → X, Submodule.span R (Set.range g) = D) ∧
          sSupIndep p.2 ∧
          sSup p.2 = P ⊓ ⨆ i ∈ p.1, B i }
  have hzorn : ∀ c ⊆ 𝒜, IsChain (· ≤ ·) c → ∃ ub ∈ 𝒜, ∀ z ∈ c, z ≤ ub := by
    intro c hcA hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨(∅, ∅), ⟨?_, fun _ h ↦ h.elim, sSupIndep_empty, by simp⟩, fun _ h ↦ h.elim⟩
      simp
    · let Su : Set ι := ⋃ p ∈ c, p.1
      let Du : Set (Submodule R X) := ⋃ p ∈ c, p.2
      refine ⟨(Su, Du), ⟨?_, ?_, ?_, ?_⟩,
        fun p hp ↦ ⟨Set.subset_biUnion_of_mem hp, Set.subset_biUnion_of_mem hp⟩⟩
      · suffices hle : (⨆ i ∈ Su, B i) ≤ (⨆ i ∈ Su, B i).comap πP from fun x hx ↦ hle hx
        refine iSup₂_le fun i hi ↦ ?_
        obtain ⟨p, hpc, hip⟩ := Set.mem_iUnion₂.mp hi
        intro x hx
        have hx' : x ∈ ⨆ j ∈ p.1, B j := le_biSup B hip hx
        exact IsConcreteLE.le_iff.mp (biSup_mono (Set.subset_biUnion_of_mem hpc))
          ((hcA hpc).1 x hx')
      · intro D hD
        obtain ⟨p, hpc, hDp⟩ := Set.mem_iUnion₂.mp hD
        exact (hcA hpc).2.1 D hDp
      · have hdir : Directed (· ⊆ ·) (fun p : ↥c ↦ p.1.2) := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ by
          rcases hchain.total hp₁ hp₂ with hle | hle
          · exact ⟨⟨p₂, hp₂⟩, hle.2, Set.Subset.rfl⟩
          · exact ⟨⟨p₁, hp₁⟩, Set.Subset.rfl, hle.2⟩
        have hDu : Du = ⋃ p : ↥c, p.1.2 := by simp [Du]
        rw [hDu]
        exact sSupIndep_iUnion_of_directed hdir fun p ↦ (hcA p.2).2.2.1
      · refine le_antisymm (sSup_le fun D hD ↦ ?_) (fun x ⟨hxP, hxSu⟩ ↦ ?_)
        · obtain ⟨p, hpc, hDp⟩ := Set.mem_iUnion₂.mp hD
          exact (le_sSup hDp).trans ((hcA hpc).2.2.2.le.trans
            (inf_le_inf_left P (biSup_mono (Set.subset_biUnion_of_mem hpc))))
        · have hexp : ∀ F : Finset ι, (F : Set ι) ⊆ Su → ∃ p ∈ c, (F : Set ι) ⊆ p.1 := by
            classical
            intro F
            induction F using Finset.induction with
            | empty =>
              intro _
              obtain ⟨p₀, hp₀⟩ := hne
              exact ⟨p₀, hp₀, by simp⟩
            | insert i F₀ _ ih =>
              intro hFSu
              have hiSu : i ∈ Su := hFSu (Finset.mem_coe.mpr (Finset.mem_insert_self i F₀))
              obtain ⟨p₁, hp₁, hip₁⟩ := Set.mem_iUnion₂.mp hiSu
              obtain ⟨p₂, hp₂, hF₀p₂⟩ := ih (Set.Subset.trans
                (Finset.coe_subset.mpr (Finset.subset_insert i F₀)) hFSu)
              rcases hchain.total hp₁ hp₂ with hle | hle
              · exact ⟨p₂, hp₂, by
                  rw [Finset.coe_insert]
                  exact Set.insert_subset (hle.1 hip₁) hF₀p₂⟩
              · exact ⟨p₁, hp₁, by
                  rw [Finset.coe_insert]
                  exact Set.insert_subset hip₁ (hF₀p₂.trans hle.1)⟩
          obtain ⟨F, hFSu, hxF⟩ := exists_finset_mem_biSup hxSu
          obtain ⟨p, hpc, hFp⟩ := hexp F hFSu
          have hxp : x ∈ P ⊓ ⨆ i ∈ p.1, B i := ⟨hxP, IsConcreteLE.le_iff.mp (biSup_mono hFp) hxF⟩
          rw [← (hcA hpc).2.2.2] at hxp
          exact IsConcreteLE.le_iff.mp (sSup_le_sSup (Set.subset_biUnion_of_mem hpc)) hxp
  obtain ⟨⟨S, 𝒟⟩, ⟨hS, h𝒟_mem, h𝒟_ind, h𝒟_sup⟩, hmax⟩ := zorn_le₀ 𝒜 hzorn
  have hS_univ : S = Set.univ := by
    by_contra hne
    obtain ⟨i₀, -, hi₀⟩ : ∃ i₀ ∈ (Set.univ : Set ι), i₀ ∉ S :=
      Set.not_subset.mp fun h ↦ hne (Set.eq_univ_of_univ_subset h)
    obtain ⟨C, hi₀C, hC_cnt, hC_closed⟩ := exists_countable_proj_closed_superset hBt hBc πP i₀
    let S' : Set ι := S ∪ C
    have hS'_closed : ∀ x ∈ ⨆ i ∈ S', B i, πP x ∈ ⨆ i ∈ S', B i := by
      rw [show (⨆ i ∈ S', B i) = (⨆ i ∈ S, B i) ⊔ ⨆ i ∈ C, B i from iSup_union]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.add_mem_sup (hS y hy) (hC_closed z hz)
    have hdiff_cnt : (S' \ S).Countable := hC_cnt.mono fun _ h ↦ h.1.resolve_left h.2
    obtain ⟨D₀, hD₀P, hD₀_cnt, hdD₀, hsD₀⟩ :=
      split_countable_extension_step hBi hBc hPQ Set.subset_union_left hS hS'_closed hdiff_cnt
    by_cases hD₀_bot : D₀ = ⊥
    · subst hD₀_bot
      have hmem' : (S', 𝒟) ∈ 𝒜 :=
        ⟨hS'_closed, h𝒟_mem, h𝒟_ind, by rw [h𝒟_sup, ← hsD₀, sup_bot_eq]⟩
      have hle' : (S', 𝒟) ≤ (S, 𝒟) := hmax hmem' ⟨Set.subset_union_left, Set.Subset.rfl⟩
      exact hi₀ (hle'.1 (Set.mem_union_right S hi₀C))
    · have hD₀_notMem : D₀ ∉ 𝒟 := fun hmem ↦ hD₀_bot <|
        hdD₀.symm.eq_bot_of_le (h𝒟_sup ▸ le_sSup hmem)
      have h𝒟'_ind : sSupIndep (insert D₀ 𝒟) := by
        intro A hA
        rcases Set.mem_insert_iff.mp hA with rfl | hA𝒟
        · have hsdiff : insert A 𝒟 \ {A} = 𝒟 := by ext; grind
          rw [hsdiff, h𝒟_sup]
          exact hdD₀.symm
        · have hne_AD : A ≠ D₀ := fun h ↦ hD₀_notMem (h ▸ hA𝒟)
          have hdiff_eq : insert D₀ 𝒟 \ {A} = insert D₀ (𝒟 \ {A}) := by ext; grind
          rw [hdiff_eq, sSup_insert, sup_comm]
          refine (h𝒟_ind hA𝒟).disjoint_sup_right_of_disjoint_sup_left ?_
          refine hdD₀.mono_left (h𝒟_sup ▸ sup_le (le_sSup hA𝒟) ?_)
          exact sSup_le_sSup Set.sdiff_subset
      have hmem' : (S', insert D₀ 𝒟) ∈ 𝒜 :=
        ⟨hS'_closed,
          fun D hD ↦ (Set.mem_insert_iff.mp hD).elim
            (fun h ↦ h ▸ ⟨hD₀P, hD₀_cnt⟩) (h𝒟_mem D),
          h𝒟'_ind,
          by rw [sSup_insert, h𝒟_sup, sup_comm, hsD₀]⟩
      have hle' : (S', insert D₀ 𝒟) ≤ (S, 𝒟) :=
        hmax hmem' ⟨Set.subset_union_left, Set.subset_insert D₀ 𝒟⟩
      exact hi₀ (hle'.1 (Set.mem_union_right S hi₀C))
  have hPsup : sSup 𝒟 = P := by
    rw [h𝒟_sup, hS_univ, iSup_univ, hBt, inf_top_eq]
  exact ⟨↥𝒟, Subtype.val, fun γ ↦ (h𝒟_mem γ.1 γ.2).1, (sSupIndep_iff 𝒟).mp h𝒟_ind,
    (sSup_eq_iSup' 𝒟).symm.trans hPsup, fun γ ↦ (h𝒟_mem γ.1 γ.2).2⟩

/-- Specialization of Kaplansky's countable reduction theorem to families of finitely generated
submodules `(B i).FG`. -/
theorem exists_iSupIndep_nat_span_of_isCompl_of_fg {R : Type u} [Ring R] {X : Type v}
    [AddCommGroup X] [Module R X] {ι : Type w} {B : ι → Submodule R X}
    (hBi : iSupIndep B) (hBt : ⨆ i, B i = ⊤) (hBfg : ∀ i, (B i).FG)
    {P Q : Submodule R X} (hPQ : IsCompl P Q) :
    ∃ (Γ : Type v) (D : Γ → Submodule R X),
      (∀ γ, D γ ≤ P) ∧ iSupIndep D ∧ ⨆ γ, D γ = P ∧
        ∀ γ, ∃ g : ℕ → X, Submodule.span R (Set.range g) = D γ :=
  exists_iSupIndep_nat_span_of_isCompl hBi hBt (fun i ↦ exists_nat_span_of_fg (hBfg i)) hPQ

end KaplanskyReduction

/-! ### 3. The Crawley--Jónsson--Warfield direct summand theorem -/

section WarfieldSummand

private lemma iSupIndep_sigma_of_iSup_eq {α : Type*} {β : α → Type*} {L : Type*}
    [CompleteLattice L] [IsModularLattice L] {D : α → L} {G : ∀ a, β a → L}
    (hDi : iSupIndep D) (hGi : ∀ a, iSupIndep (G a)) (hGs : ∀ a, ⨆ b, G a b = D a) :
    iSupIndep (fun p : Σ a, β a ↦ G p.1 p.2) := by
  intro ⟨a₀, b₀⟩
  let R_in : L := ⨆ (b : β a₀) (_ : b ≠ b₀), G a₀ b
  let R_out : L := ⨆ (a : α) (_ : a ≠ a₀), D a
  have hd_in_out : Disjoint (G a₀ b₀) (R_in ⊔ R_out) := by
    refine Disjoint.disjoint_sup_right_of_disjoint_sup_left (hGi a₀ b₀) ?_
    refine (hDi a₀).mono_left ?_
    rw [← hGs a₀]
    exact sup_le (le_iSup (G a₀) b₀) (iSup₂_le fun b _ ↦ le_iSup (G a₀) b)
  refine hd_in_out.mono_right (iSup₂_le fun ⟨a, b⟩ hne ↦ ?_)
  rcases eq_or_ne a a₀ with rfl | ha
  · have hb : b ≠ b₀ := fun h ↦ hne (congrArg (Sigma.mk a) h)
    exact le_sup_of_le_left (le_iSup₂_of_le b hb le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le a ha (hGs a ▸ le_iSup (G a) b))

private lemma split_summand_of_isUnit_proj {R : Type u} [Ring R] {Y : Type v}
    [AddCommGroup Y] [Module R Y] {B₁ B₂ U V : Submodule R Y}
    (hB : IsCompl B₁ B₂) (hUV : IsCompl U V)
    (hu : IsUnit ((B₁.projectionOnto B₂ hB ∘ₗ U.subtype) ∘ₗ
      (U.projectionOnto V hUV).domRestrict B₁)) :
    let p₁ := B₁.projectionOnto B₂ hB
    let α := U.subtype ∘ₗ (U.projectionOnto V hUV).domRestrict B₁
    let K := LinearMap.range α
    let U₁ := U ⊓ LinearMap.ker p₁
    Disjoint K U₁ ∧ K ⊔ U₁ = U ∧ Nonempty (K ≃ₗ[R] B₁) ∧ IsCompl B₁ (U₁ ⊔ V) := by
  let p₁ := B₁.projectionOnto B₂ hB
  let πU := U.projectionOnto V hUV
  let πV := V.projectionOnto U hUV.symm
  let α := U.subtype ∘ₗ πU.domRestrict B₁
  let u : Module.End R B₁ := p₁ ∘ₗ α
  have hbij : Function.Bijective u := (Module.End.isUnit_iff u).mp hu
  have hinj : Function.Injective α := Function.Injective.of_comp (f := p₁) hbij.1
  let K := LinearMap.range α
  let U₁ := U ⊓ LinearMap.ker p₁
  have hd : Disjoint K U₁ := Submodule.disjoint_def.mpr <| by
    rintro x ⟨b, rfl⟩ ⟨-, hxker⟩
    rw [hbij.1 ((LinearMap.mem_ker.mp hxker).trans u.map_zero.symm), map_zero]
  have hs : K ⊔ U₁ = U := by
    refine le_antisymm (sup_le ((LinearMap.range_comp_le_range _ _).trans (by simp)) inf_le_left)
      fun x hx ↦ ?_
    obtain ⟨b, hb⟩ := hbij.2 (p₁ x)
    have hc : x - α b ∈ U₁ := ⟨U.sub_mem hx (πU b).2, LinearMap.mem_ker.mpr <| by
      rw [map_sub, show p₁ (α b) = u b from rfl, hb, sub_self]⟩
    simpa only [add_sub_cancel] using Submodule.add_mem_sup (LinearMap.mem_range_self α b) hc
  refine ⟨hd, hs, ⟨(LinearEquiv.ofInjective α hinj).symm⟩, Submodule.disjoint_def.mpr ?_,
    codisjoint_iff.mpr ?_⟩
  · rintro x hxB₁ hxuv
    obtain ⟨u₁, hu₁, v, hv, rfl⟩ := Submodule.mem_sup.mp hxuv
    have hπ : πU (u₁ + v) = ⟨u₁, hu₁.1⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_of_mem_left hUV hu₁.1,
        Submodule.projectionOnto_apply_of_mem_right hUV hv, add_zero]
    have hux : u ⟨u₁ + v, hxB₁⟩ = 0 := by
      change p₁ (πU (u₁ + v) : Y) = 0
      rw [hπ]
      exact LinearMap.mem_ker.mp hu₁.2
    exact congrArg Subtype.val (hbij.1 (hux.trans u.map_zero.symm) : (⟨u₁ + v, hxB₁⟩ : B₁) = 0)
  · rw [← top_le_iff, ← hUV.sup_eq_top]
    refine sup_le (hs.symm.le.trans (sup_le ?_ (le_sup_of_le_right le_sup_left)))
      (le_sup_of_le_right le_sup_right)
    rintro _ ⟨b, rfl⟩
    rw [show α b = (b : Y) - (πV b : Y) from
      eq_sub_of_add_eq (Submodule.projection_add_projection_eq_self hUV (b : Y)), sub_eq_add_neg]
    exact Submodule.add_mem_sup b.2 (Submodule.mem_sup_right (V.neg_mem (πV b).2))

private lemma transport_fin_family_of_isCompl {R : Type u} [Ring R] {Y : Type v}
    [AddCommGroup Y] [Module R Y] {n : ℕ} {F : Fin (n + 1) → Submodule R Y}
    (hFi : iSupIndep F) (hFt : ⨆ k, F k = ⊤)
    (hFloc : ∀ k, Subsingleton (F k) ∨ IsLocalRing (Module.End R (F k)))
    {W : Submodule R Y} (hBW : IsCompl (F 0) W) :
    ∃ F' : Fin n → Submodule R ↥W,
      iSupIndep F' ∧ ⨆ k, F' k = ⊤ ∧
        (∀ k, Subsingleton (F' k) ∨ IsLocalRing (Module.End R (F' k))) ∧
        ∀ k, Nonempty (F' k ≃ₗ[R] F k.succ) := by
  let B₂ : Submodule R Y := ⨆ k : Fin n, F k.succ
  have hB₂_eq : (⨆ (j : Fin (n + 1)) (_ : j ≠ 0), F j) = B₂ := by
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup_le fun k ↦
      le_iSup₂_of_le k.succ (Fin.succ_ne_zero k) le_rfl)
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    exact le_iSup (fun k : Fin n ↦ F k.succ) k
  have hB : IsCompl (F 0) B₂ := hB₂_eq ▸ hFi.isCompl_biSup_ne hFt 0
  let eW : ↥B₂ ≃ₗ[R] ↥W :=
    (Submodule.quotientEquivOfIsCompl (F 0) B₂ hB).symm.trans
      (Submodule.quotientEquivOfIsCompl (F 0) W hBW)
  let FB₂ : Fin n → Submodule R ↥B₂ := fun k ↦ (F k.succ).comap B₂.subtype
  have hFB₂_i : iSupIndep FB₂ := fun k ↦ Submodule.disjoint_def.mpr fun x hxk hxrest ↦ by
    have h1 : x.1 ∈ F k.succ := hxk
    have h2 : x.1 ∈ ⨆ (k' : Fin n) (_ : k' ≠ k), F k'.succ := by
      have hmap : (⨆ (k' : Fin n) (_ : k' ≠ k), FB₂ k').map B₂.subtype ≤
          ⨆ (k' : Fin n) (_ : k' ≠ k), F k'.succ := by
        refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun k' hk' ↦ ?_)
        exact Submodule.comap_mono (le_iSup₂_of_le k' hk' le_rfl)
      exact hmap (Submodule.mem_map_of_mem hxrest)
    exact Subtype.ext (Submodule.disjoint_def.mp ((hFi.comp (Fin.succ_injective n)) k) x.1 h1 h2)
  have hFB₂_t : ⨆ k, FB₂ k = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x.1 ∈ ⨆ k : Fin n, F k.succ := x.2
    suffices hle : (⨆ k : Fin n, F k.succ) ≤ (⨆ k : Fin n, FB₂ k).map B₂.subtype by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hle hx)
      exact (Subtype.ext hyx : y = x) ▸ hy
    refine iSup_le fun k y hy ↦ ⟨⟨y, le_iSup (fun k : Fin n ↦ F k.succ) k hy⟩, ?_, rfl⟩
    exact le_iSup FB₂ k hy
  have heFB₂ : ∀ k : Fin n, FB₂ k ≃ₗ[R] F k.succ :=
    fun k ↦ Submodule.comapSubtypeEquivOfLe (le_iSup (fun k : Fin n ↦ F k.succ) k)
  let FW : Fin n → Submodule R ↥W := fun k ↦ (FB₂ k).map eW.toLinearMap
  have heFW : ∀ k : Fin n, FW k ≃ₗ[R] F k.succ := fun k ↦
    (Submodule.equivMapOfInjective eW.toLinearMap eW.injective (FB₂ k)).symm.trans (heFB₂ k)
  refine ⟨FW, LinearMap.iSupIndep_map eW.toLinearMap eW.injective hFB₂_i, ?_,
    fun k ↦ (hFloc k.succ).imp (fun h ↦ by have := h; exact (heFW k).toEquiv.subsingleton)
      (fun h ↦ by have := h; exact (heFW k).symm.conjRingEquiv.isLocalRing),
    fun k ↦ ⟨heFW k⟩⟩
  rw [← Submodule.map_iSup, hFB₂_t, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr eW.surjective

private lemma exists_fin_iSupIndep_linearEquiv_of_isCompl_fin {R : Type u} [Ring R] :
    ∀ (n : ℕ) {Y : Type v} [AddCommGroup Y] [Module R Y]
      {F : Fin n → Submodule R Y}, iSupIndep F → ⨆ k, F k = ⊤ →
      (∀ k, Subsingleton (F k) ∨ IsLocalRing (Module.End R (F k))) →
      ∀ {U V : Submodule R Y}, IsCompl U V →
      ∃ (m : ℕ) (G : Fin m → Submodule R Y) (idx : Fin m → Fin n),
        (∀ j, G j ≤ U) ∧ iSupIndep G ∧ ⨆ j, G j = U ∧
          ∀ j, Nonempty (G j ≃ₗ[R] F (idx j))
  | 0, Y, _, _, F, _, hFt, _, U, _, _ => by
    have hbot : (⊤ : Submodule R Y) = ⊥ := by simpa using hFt.symm
    have hU : U = ⊥ := eq_bot_iff.mpr (le_top.trans hbot.le)
    exact ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, iSupIndep_subsingleton _,
      by simp [hU], fun j ↦ j.elim0⟩
  | n + 1, Y, _, _, F, hFi, hFt, hFloc, U, V, hUV => by
    let B₁ : Submodule R Y := F 0
    let B₂ : Submodule R Y := ⨆ k : Fin n, F k.succ
    have hB₂_eq : (⨆ (j : Fin (n + 1)) (_ : j ≠ 0), F j) = B₂ := by
      refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup_le fun k ↦
        le_iSup₂_of_le k.succ (Fin.succ_ne_zero k) le_rfl)
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
      exact le_iSup (fun k : Fin n ↦ F k.succ) k
    have hB : IsCompl B₁ B₂ := hB₂_eq ▸ hFi.isCompl_biSup_ne hFt 0
    rcases hFloc 0 with hsub₀ | hloc₀
    · have hB₁_bot : B₁ = ⊥ := Submodule.eq_bot_of_subsingleton
      have hB₂_top : B₂ = ⊤ := by simpa [hB₁_bot] using hB.sup_eq_top
      obtain ⟨m, G, idx', hGle, hGi, hGt, hGe⟩ :=
        exists_fin_iSupIndep_linearEquiv_of_isCompl_fin n (hFi.comp (Fin.succ_injective n)) hB₂_top
          (fun k ↦ hFloc k.succ) hUV
      exact ⟨m, G, Fin.succ ∘ idx', hGle, hGi, hGt, hGe⟩
    · let p₁ := B₁.projectionOnto B₂ hB
      let uU : Module.End R B₁ := (p₁ ∘ₗ U.subtype) ∘ₗ (U.projectionOnto V hUV).domRestrict B₁
      let uV : Module.End R B₁ :=
        (p₁ ∘ₗ V.subtype) ∘ₗ (V.projectionOnto U hUV.symm).domRestrict B₁
      have hsum : uU + uV = 1 := by
        ext x
        have hx : p₁ ((U.projection V hUV (x : Y)) + (V.projection U hUV.symm (x : Y))) = x := by
          rw [Submodule.projection_add_projection_eq_self hUV, Submodule.projectionOnto_apply_left]
        rw [map_add] at hx
        exact congrArg Subtype.val hx
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with huU | huV
      · obtain ⟨hdKU₁, hsKU₁, ⟨eK⟩, hBW⟩ := split_summand_of_isUnit_proj hB hUV huU
        set K : Submodule R Y := LinearMap.range (U.subtype ∘ₗ
          (U.projectionOnto V hUV).domRestrict B₁)
        set U₁ : Submodule R Y := U ⊓ LinearMap.ker p₁
        let W : Submodule R Y := U₁ ⊔ V
        obtain ⟨FW, hFWi, hFWt, hFWloc, hFWe⟩ :=
          transport_fin_family_of_isCompl hFi hFt hFloc hBW
        have hComplW : IsCompl (U₁.comap W.subtype) (V.comap W.subtype) := by
          refine ⟨Submodule.disjoint_def.mpr fun w hw₁ hw₂ ↦ Subtype.ext
            (Submodule.disjoint_def.mp (hUV.disjoint.mono_left inf_le_left) w.1 hw₁ hw₂),
            codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun w ↦ ?_)⟩
          obtain ⟨u₁, hu₁, v, hv, hsum_w⟩ := Submodule.mem_sup.mp w.2
          exact Submodule.mem_sup.mpr ⟨⟨u₁, Submodule.mem_sup_left hu₁⟩, hu₁,
            ⟨v, Submodule.mem_sup_right hv⟩, hv, Subtype.ext hsum_w⟩
        obtain ⟨m, GW, idx', hGWle, hGWi, hGWt, hGWe⟩ :=
          exists_fin_iSupIndep_linearEquiv_of_isCompl_fin n hFWi hFWt hFWloc hComplW
        let G₁ : Fin m → Submodule R Y := fun j ↦ (GW j).map W.subtype
        have hG₁i : iSupIndep G₁ := LinearMap.iSupIndep_map W.subtype W.injective_subtype hGWi
        have hG₁s : ⨆ j, G₁ j = U₁ := by
          rw [← Submodule.map_iSup, hGWt]
          exact Submodule.map_comap_eq_self
            ((Submodule.range_subtype W).symm ▸ (le_sup_left : U₁ ≤ W))
        let G : Fin (m + 1) → Submodule R Y := Fin.cons K G₁
        have hG_sup : ⨆ j, G j = U := by
          refine le_antisymm (iSup_le fun j ↦ ?_) ?_
          · refine Fin.cases (hsKU₁ ▸ le_sup_left)
              (fun k ↦ (hG₁s ▸ le_iSup G₁ k).trans (hsKU₁ ▸ le_sup_right)) j
          · rw [← hsKU₁]
            exact sup_le (le_iSup G 0) (hG₁s ▸ iSup_le fun k : Fin m ↦ le_iSup G k.succ)
        have hG_ind : iSupIndep G := by
          refine Fin.cases ?_ (fun j ↦ ?_)
          · refine hdKU₁.mono_right (iSup₂_le fun j' hj' ↦ ?_)
            obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hj'
            exact hG₁s ▸ le_iSup G₁ j
          · have hd_j : Disjoint (G₁ j) ((⨆ (k : Fin m) (_ : k ≠ j), G₁ k) ⊔ K) :=
              Disjoint.disjoint_sup_right_of_disjoint_sup_left (hG₁i j)
                (hdKU₁.symm.mono_left (hG₁s ▸ sup_le (le_iSup G₁ j)
                  (iSup₂_le fun k _ ↦ le_iSup G₁ k)))
            refine hd_j.mono_right (iSup₂_le fun j' hj' ↦ ?_)
            rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨k, rfl⟩
            · exact le_sup_right
            · exact le_sup_of_le_left
                (le_iSup₂_of_le k (fun h ↦ hj' (congrArg Fin.succ h)) le_rfl)
        refine ⟨m + 1, G, Fin.cons 0 (Fin.succ ∘ idx'),
          Fin.cases (hsKU₁ ▸ le_sup_left) (fun j ↦
            (hG₁s ▸ le_iSup G₁ j).trans (hsKU₁ ▸ le_sup_right)),
          hG_ind, hG_sup, Fin.cases ⟨eK⟩ fun j ↦ ?_⟩
        exact ⟨(Submodule.equivMapOfInjective W.subtype W.injective_subtype (GW j)).symm.trans
          ((hGWe j).some.trans (hFWe (idx' j)).some)⟩
      · obtain ⟨_, _, _, hBW'⟩ := split_summand_of_isUnit_proj hB hUV.symm huV
        set V₁ : Submodule R Y := V ⊓ LinearMap.ker p₁
        have hBW : IsCompl B₁ (U ⊔ V₁) := sup_comm V₁ U ▸ hBW'
        let W : Submodule R Y := U ⊔ V₁
        obtain ⟨FW, hFWi, hFWt, hFWloc, hFWe⟩ :=
          transport_fin_family_of_isCompl hFi hFt hFloc hBW
        have hComplW : IsCompl (U.comap W.subtype) (V₁.comap W.subtype) := by
          refine ⟨Submodule.disjoint_def.mpr fun w hw₁ hw₂ ↦ Subtype.ext
            (Submodule.disjoint_def.mp (hUV.disjoint.mono_right inf_le_left) w.1 hw₁ hw₂),
            codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun w ↦ ?_)⟩
          obtain ⟨u, hu, v₁, hv₁, hsum_w⟩ := Submodule.mem_sup.mp w.2
          exact Submodule.mem_sup.mpr ⟨⟨u, Submodule.mem_sup_left hu⟩, hu,
            ⟨v₁, Submodule.mem_sup_right hv₁⟩, hv₁, Subtype.ext hsum_w⟩
        obtain ⟨m, GW, idx', _, hGWi, hGWt, hGWe⟩ :=
          exists_fin_iSupIndep_linearEquiv_of_isCompl_fin n hFWi hFWt hFWloc hComplW
        let G : Fin m → Submodule R Y := fun j ↦ (GW j).map W.subtype
        have hGs : ⨆ j, G j = U := by
          rw [← Submodule.map_iSup, hGWt]
          exact Submodule.map_comap_eq_self
            ((Submodule.range_subtype W).symm ▸ (le_sup_left : U ≤ W))
        exact ⟨m, G, Fin.succ ∘ idx', fun j ↦ hGs ▸ le_iSup G j,
          LinearMap.iSupIndep_map W.subtype W.injective_subtype hGWi, hGs,
          fun j ↦ ⟨(Submodule.equivMapOfInjective W.subtype W.injective_subtype (GW j)).symm.trans
            ((hGWe j).some.trans (hFWe (idx' j)).some)⟩⟩

private lemma hasTwoExchange_biSup_finset {R : Type u} [Ring R] {X : Type v}
    [AddCommGroup X] [Module R X] {ι : Type w} {B : ι → Submodule R X}
    (hBi : iSupIndep B)
    (hBloc : ∀ i, Subsingleton (B i) ∨ IsLocalRing (Module.End R (B i)))
    (F : Finset ι) : HasTwoExchange R ↥(⨆ i ∈ F, B i) := by
  classical
  let bF : Submodule R X := ⨆ i ∈ F, B i
  let eF : Fin (Fintype.card ↥F) ≃ ↥F := (Fintype.equivFin ↥F).symm
  let BF : Fin (Fintype.card ↥F) → Submodule R ↥bF :=
    fun k ↦ (B (eF k).1).comap bF.subtype
  have hle : ∀ k, B (eF k).1 ≤ bF := fun k ↦ le_biSup B (eF k).2
  have hBFi : iSupIndep BF := fun k ↦ Submodule.disjoint_def.mpr fun x hxk hxrest ↦ by
    have hmap : (⨆ (k' : Fin (Fintype.card ↥F)) (_ : k' ≠ k), BF k').map bF.subtype ≤
        ⨆ (j : ι) (_ : j ≠ (eF k).1), B j := by
      refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun k' hk' ↦ ?_)
      have hne_i : (eF k').1 ≠ (eF k).1 := fun h ↦ hk' (eF.injective (Subtype.ext h))
      exact Submodule.comap_mono (le_iSup₂_of_le (eF k').1 hne_i le_rfl)
    exact Subtype.ext (Submodule.disjoint_def.mp (hBi (eF k).1) x.1 hxk
      (hmap (Submodule.mem_map_of_mem hxrest)))
  have hBFt : ⨆ k, BF k = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    suffices hsub : bF ≤ (⨆ k, BF k).map bF.subtype by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hsub x.2)
      exact (Subtype.ext hyx : y = x) ▸ hy
    refine iSup₂_le fun i hi y hy ↦ ⟨⟨y, le_biSup B hi hy⟩, ?_, rfl⟩
    obtain ⟨k, hk⟩ := eF.surjective ⟨i, hi⟩
    have hy' : y ∈ B (eF k).1 := (congrArg Subtype.val hk).symm ▸ hy
    exact le_iSup BF k hy'
  have hint : DirectSum.IsInternal BF :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top BF).mpr ⟨hBFi, hBFt⟩
  have hex : ∀ k, HasTwoExchange R ↥(BF k) := fun k ↦ by
    let ek : BF k ≃ₗ[R] B (eF k).1 := Submodule.comapSubtypeEquivOfLe (hle k)
    rcases hBloc (eF k).1 with _ | _
    · have : Subsingleton (BF k) := ek.toEquiv.subsingleton
      exact hasTwoExchange_of_subsingleton
    · have : IsLocalRing (Module.End R (BF k)) := ek.symm.conjRingEquiv.isLocalRing
      exact hasTwoExchange_of_isLocalRing_end
  exact (HasTwoExchange.fin_directSum hex).of_linearEquiv
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap BF) hint)

private lemma countable_exchange_step {R : Type u} [Ring R] {X : Type v}
    [AddCommGroup X] [Module R X] {ι : Type w} {B : ι → Submodule R X}
    (hBi : iSupIndep B) (hBt : ⨆ i, B i = ⊤)
    (hBloc : ∀ i, Subsingleton (B i) ∨ IsLocalRing (Module.End R (B i)))
    {Rn Kn : Submodule R X} (hRK : IsCompl Rn Kn) {r : X} (hr : r ∈ Rn) :
    ∃ (Dn Rn' : Submodule R X) (m : ℕ) (G : Fin m → Submodule R X) (idx : Fin m → ι),
      Dn ≤ Rn ∧ Rn' ≤ Rn ∧ Disjoint Dn Rn' ∧ Dn ⊔ Rn' = Rn ∧ r ∈ Dn ∧
        IsCompl Rn' (Dn ⊔ Kn) ∧
        (∀ j, G j ≤ Dn) ∧ iSupIndep G ∧ ⨆ j, G j = Dn ∧
          ∀ j, Nonempty (G j ≃ₗ[R] B (idx j)) := by
  classical
  have hr_univ : r ∈ ⨆ i ∈ (Set.univ : Set ι), B i := by
    rw [iSup_univ, hBt]
    exact Submodule.mem_top
  obtain ⟨F, -, hrF⟩ := exists_finset_mem_biSup hr_univ
  let bF : Submodule R X := ⨆ i ∈ F, B i
  let bFc : Submodule R X := ⨆ i ∈ (F : Set ι)ᶜ, B i
  have hBF_compl : IsCompl bF bFc :=
    ⟨hBi.disjoint_biSup_biSup disjoint_compl_right, codisjoint_iff.mpr <| by
      change (⨆ i ∈ (F : Set ι), B i) ⊔ (⨆ i ∈ (F : Set ι)ᶜ, B i) = ⊤
      rw [← iSup_union, Set.union_compl_self, iSup_univ, hBt]⟩
  have : HasTwoExchange R ↥bF := hasTwoExchange_biSup_finset hBi hBloc F
  obtain ⟨Rn', hRn', Kn', hKn', hMc_compl⟩ :=
    HasTwoExchange.exists_le_isCompl hBF_compl hRK ⟨LinearEquiv.refl R ↥bF⟩
  let Mc : Submodule R X := Rn' ⊔ Kn'
  have ⟨q, hq_mem, hq_left, hq_r⟩ :
      ∃ q : ↥Rn →ₗ[R] ↥Mc, (∀ z : ↥Rn, (q z).1 ∈ Rn') ∧
        (∀ {y : X} (hy : y ∈ Rn'), q ⟨y, hRn' hy⟩ = ⟨y, Submodule.mem_sup_left hy⟩) ∧
        q ⟨r, hr⟩ = 0 := by
    have hComplMc : IsCompl (Rn'.comap Mc.subtype) (Kn'.comap Mc.subtype) := by
      refine ⟨Submodule.disjoint_def.mpr fun z hz₁ hz₂ ↦ Subtype.ext
        (Submodule.disjoint_def.mp (hRK.disjoint.mono hRn' hKn') z.1 hz₁ hz₂),
        codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun z ↦ ?_)⟩
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp z.2
      exact Submodule.mem_sup.mpr ⟨⟨u, Submodule.mem_sup_left hu⟩, hu,
        ⟨v, Submodule.mem_sup_right hv⟩, hv, Subtype.ext huv⟩
    let πMc : X →ₗ[R] ↥Mc := Mc.projectionOnto bF hMc_compl.symm
    refine ⟨(Rn'.comap Mc.subtype).projection (Kn'.comap Mc.subtype) hComplMc ∘ₗ
      πMc.domRestrict Rn,
      fun z ↦ (Rn'.comap Mc.subtype).projection_apply_mem hComplMc (πMc z.1),
      fun {y} hy ↦ ?_, ?_⟩
    · change (Rn'.comap Mc.subtype).projection _ hComplMc (πMc y) = _
      rw [Submodule.projectionOnto_apply_of_mem_left hMc_compl.symm (Submodule.mem_sup_left hy)]
      exact (Rn'.comap Mc.subtype).projection_apply_of_mem_left hComplMc hy
    · change (Rn'.comap Mc.subtype).projection _ hComplMc (πMc r) = 0
      rw [Submodule.projectionOnto_apply_of_mem_right hMc_compl.symm hrF, map_zero]
  let Dn : Submodule R X := (LinearMap.ker q).map Rn.subtype
  have hDn_le : Dn ≤ Rn := Submodule.map_subtype_le Rn _
  have hdDnRn' : Disjoint Dn Rn' := Submodule.disjoint_def.mpr <| by
    rintro x ⟨y, hyker, rfl⟩ hxRn'
    have hqy : q y = ⟨y.1, Submodule.mem_sup_left hxRn'⟩ := hq_left hxRn'
    exact congrArg Subtype.val ((LinearMap.mem_ker.mp hyker).symm.trans hqy).symm
  have hsDnRn' : Dn ⊔ Rn' = Rn := by
    refine le_antisymm (sup_le hDn_le hRn') fun x hx ↦ ?_
    have hzRn' : (q ⟨x, hx⟩).1 ∈ Rn' := hq_mem ⟨x, hx⟩
    have hker : (⟨x, hx⟩ : ↥Rn) - ⟨(q ⟨x, hx⟩).1, hRn' hzRn'⟩ ∈ LinearMap.ker q :=
      LinearMap.mem_ker.mpr <| by
        rw [map_sub, hq_left hzRn']
        exact sub_eq_zero.mpr (Subtype.ext rfl)
    have hdiff : x - (q ⟨x, hx⟩).1 ∈ Dn :=
      ⟨⟨x, hx⟩ - ⟨(q ⟨x, hx⟩).1, hRn' hzRn'⟩, hker, Rn.coe_sub _ _⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hdiff hzRn'
  have hrDn : r ∈ Dn := ⟨⟨r, hr⟩, LinearMap.mem_ker.mpr hq_r, rfl⟩
  have hRn'_compl : IsCompl Rn' (Dn ⊔ Kn) :=
    ⟨hdDnRn'.symm.disjoint_sup_right_of_disjoint_sup_left
      (by rw [sup_comm Rn' Dn, hsDnRn']; exact hRK.disjoint),
      codisjoint_iff.mpr <| by rw [← sup_assoc, sup_comm Rn' Dn, hsDnRn', hRK.sup_eq_top]⟩
  let W : Submodule R X := Rn' ⊔ Kn
  have hDnW : IsCompl Dn W :=
    ⟨hdDnRn'.disjoint_sup_right_of_disjoint_sup_left (hsDnRn' ▸ hRK.disjoint),
      codisjoint_iff.mpr <| by rw [← sup_assoc, hsDnRn', hRK.sup_eq_top]⟩
  have hMc_le_W : Mc ≤ W := sup_le_sup_left hKn' Rn'
  let mkMc : X →ₗ[R] X ⧸ Mc := Submodule.mkQ Mc
  let eBF : (X ⧸ Mc) ≃ₗ[R] ↥bF := Submodule.quotientEquivOfIsCompl Mc bF hMc_compl.symm
  have hComplQuot : IsCompl ((Dn.map mkMc).map eBF.toLinearMap)
      ((W.map mkMc).map eBF.toLinearMap) := by
    refine (Submodule.orderIsoMapComap eBF).isCompl ⟨Submodule.disjoint_def.mpr ?_,
      codisjoint_iff.mpr ?_⟩
    · rintro _ ⟨d, hd, rfl⟩ ⟨w, hw, hdw⟩
      have hsub : d - w ∈ Mc := (Submodule.Quotient.eq Mc).mp hdw.symm
      have hdW : d ∈ W := by
        rw [show d = (d - w) + w by abel]
        exact W.add_mem (hMc_le_W hsub) hw
      rw [Submodule.disjoint_def.mp hDnW.disjoint d hd hdW, map_zero]
    · rw [← Submodule.map_sup, hDnW.sup_eq_top, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective Mc)
  have hinjDn : Function.Injective (eBF.toLinearMap ∘ₗ mkMc ∘ₗ Dn.subtype) := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun d hd ↦ ?_)
    have h0 : mkMc d.1 = 0 := (map_eq_zero_iff eBF eBF.injective).mp (LinearMap.mem_ker.mp hd)
    have hdMc : d.1 ∈ Mc := (Submodule.Quotient.mk_eq_zero Mc).mp h0
    exact Submodule.mem_bot R |>.mpr (Subtype.ext
      (Submodule.disjoint_def.mp (hDnW.disjoint.mono_right hMc_le_W) d.1 d.2 hdMc))
  let eDn : ↥Dn ≃ₗ[R] ↥((Dn.map mkMc).map eBF.toLinearMap) :=
    (LinearEquiv.ofInjective (eBF.toLinearMap ∘ₗ mkMc ∘ₗ Dn.subtype) hinjDn).trans
      (LinearEquiv.ofEq _ _ <| by
        rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype])
  let eF : Fin (Fintype.card ↥F) ≃ ↥F := (Fintype.equivFin ↥F).symm
  let BF : Fin (Fintype.card ↥F) → Submodule R ↥bF := fun k ↦ (B (eF k).1).comap bF.subtype
  have hleF : ∀ k, B (eF k).1 ≤ bF := fun k ↦ le_biSup B (eF k).2
  have hBFi : iSupIndep BF := fun k ↦ Submodule.disjoint_def.mpr fun x hxk hxrest ↦ by
    have hmap : (⨆ (k' : Fin (Fintype.card ↥F)) (_ : k' ≠ k), BF k').map bF.subtype ≤
        ⨆ (j : ι) (_ : j ≠ (eF k).1), B j := by
      refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun k' hk' ↦ ?_)
      have hne_i : (eF k').1 ≠ (eF k).1 := fun h ↦ hk' (eF.injective (Subtype.ext h))
      exact Submodule.comap_mono (le_iSup₂_of_le (eF k').1 hne_i le_rfl)
    exact Subtype.ext (Submodule.disjoint_def.mp (hBi (eF k).1) x.1 hxk
      (hmap (Submodule.mem_map_of_mem hxrest)))
  have hBFt : ⨆ k, BF k = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    suffices hsub : bF ≤ (⨆ k, BF k).map bF.subtype by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hsub x.2)
      exact (Subtype.ext hyx : y = x) ▸ hy
    refine iSup₂_le fun i hi y hy ↦ ⟨⟨y, le_biSup B hi hy⟩, ?_, rfl⟩
    obtain ⟨k, hk⟩ := eF.surjective ⟨i, hi⟩
    have hy' : y ∈ B (eF k).1 := (congrArg Subtype.val hk).symm ▸ hy
    exact le_iSup BF k hy'
  have heBF_k : ∀ k, BF k ≃ₗ[R] B (eF k).1 := fun k ↦ Submodule.comapSubtypeEquivOfLe (hleF k)
  have hBFloc : ∀ k, Subsingleton (BF k) ∨ IsLocalRing (Module.End R (BF k)) := fun k ↦
    (hBloc (eF k).1).imp (fun h ↦ by have := h; exact (heBF_k k).toEquiv.subsingleton)
      (fun h ↦ by have := h; exact (heBF_k k).symm.conjRingEquiv.isLocalRing)
  obtain ⟨m, GBF, idx', hGBFle, hGBFi, hGBFt, hGBFe⟩ :=
    exists_fin_iSupIndep_linearEquiv_of_isCompl_fin (Fintype.card ↥F) hBFi hBFt hBFloc hComplQuot
  let U_BF : Submodule R ↥bF := (Dn.map mkMc).map eBF.toLinearMap
  let GDn : Fin m → Submodule R ↥Dn :=
    fun j ↦ ((GBF j).comap U_BF.subtype).map eDn.symm.toLinearMap
  have hGDn_i : iSupIndep GDn := by
    refine LinearMap.iSupIndep_map eDn.symm.toLinearMap eDn.symm.injective ?_
    intro j
    refine Submodule.disjoint_def.mpr fun x hxj hxrest ↦ ?_
    have hmap : (⨆ (j' : Fin m) (_ : j' ≠ j), (GBF j').comap U_BF.subtype).map U_BF.subtype ≤
        ⨆ (j' : Fin m) (_ : j' ≠ j), GBF j' := by
      refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun j' hj' ↦ ?_)
      exact Submodule.comap_mono (le_iSup₂_of_le j' hj' le_rfl)
    exact Subtype.ext (Submodule.disjoint_def.mp (hGBFi j) x.1 hxj
      (hmap (Submodule.mem_map_of_mem hxrest)))
  have hGDn_t : ⨆ j, GDn j = ⊤ := by
    rw [← Submodule.map_iSup]
    have hct : (⨆ j, (GBF j).comap U_BF.subtype) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : x.1 ∈ ⨆ j, GBF j := hGBFt.symm ▸ x.2
      suffices hsub : (⨆ j, GBF j) ≤ (⨆ j, (GBF j).comap U_BF.subtype).map U_BF.subtype by
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hsub hx)
        exact (Subtype.ext hyx : y = x) ▸ hy
      exact iSup_le fun j z hz ↦
        ⟨⟨z, hGBFle j hz⟩, le_iSup (fun j ↦ (GBF j).comap U_BF.subtype) j hz, rfl⟩
    rw [hct, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr eDn.symm.surjective
  let G : Fin m → Submodule R X := fun j ↦ (GDn j).map Dn.subtype
  have hGs : ⨆ j, G j = Dn := by
    rw [← Submodule.map_iSup, hGDn_t, Submodule.map_top, Submodule.range_subtype]
  refine ⟨Dn, Rn', m, G, fun j ↦ (eF (idx' j)).1, hDn_le, hRn', hdDnRn', hsDnRn', hrDn,
    hRn'_compl, fun j ↦ (Submodule.map_subtype_le Dn (GDn j)),
    LinearMap.iSupIndep_map Dn.subtype Dn.injective_subtype hGDn_i, hGs, fun j ↦ ?_⟩
  let e1 : G j ≃ₗ[R] GDn j :=
    (Submodule.equivMapOfInjective Dn.subtype Dn.injective_subtype (GDn j)).symm
  let e2 : GDn j ≃ₗ[R] (GBF j).comap U_BF.subtype :=
    (Submodule.equivMapOfInjective eDn.symm.toLinearMap eDn.symm.injective _).symm
  let e3 : (GBF j).comap U_BF.subtype ≃ₗ[R] GBF j := Submodule.comapSubtypeEquivOfLe (hGBFle j)
  exact ⟨e1.trans (e2.trans (e3.trans ((hGBFe j).some.trans (heBF_k (idx' j)))))⟩

private lemma exists_iSupIndep_linearEquiv_of_countable_summand {R : Type u} [Ring R]
    {X : Type v} [AddCommGroup X] [Module R X] {ι : Type w} {B : ι → Submodule R X}
    (hBi : iSupIndep B) (hBt : ⨆ i, B i = ⊤)
    (hBloc : ∀ i, Subsingleton (B i) ∨ IsLocalRing (Module.End R (B i)))
    {D E : Submodule R X} (hDE : IsCompl D E)
    {d : ℕ → X} (hd : Submodule.span R (Set.range d) = D) :
    ∃ (κ : Type) (G : κ → Submodule R X) (idx : κ → ι),
      (∀ k, G k ≤ D) ∧ iSupIndep G ∧ ⨆ k, G k = D ∧
        ∀ k, Nonempty (G k ≃ₗ[R] B (idx k)) := by
  have hd_mem : ∀ n : ℕ, d n ∈ D := fun n ↦ hd ▸ Submodule.subset_span ⟨n, rfl⟩
  let State := { sr : Submodule R X × Submodule R X //
    sr.1 ≤ D ∧ sr.2 ≤ D ∧ Disjoint sr.1 sr.2 ∧ sr.1 ⊔ sr.2 = D ∧ IsCompl sr.2 (sr.1 ⊔ E) }
  have hnext : ∀ (n : ℕ) (st : State),
      ∃ (Dn : Submodule R X) (st' : State) (m : ℕ) (G : Fin m → Submodule R X) (idx : Fin m → ι),
        Dn ≤ st.1.2 ∧ Disjoint st.1.1 Dn ∧ st'.1.1 = st.1.1 ⊔ Dn ∧ d n ∈ st'.1.1 ∧
          (∀ j, G j ≤ Dn) ∧ iSupIndep G ∧ ⨆ j, G j = Dn ∧
            ∀ j, Nonempty (G j ≃ₗ[R] B (idx j)) := by
    intro n ⟨⟨Sn, Rn⟩, hSnD, hRnD, hdSR, hsSR, hRK⟩
    obtain ⟨sn, hsn, rn, hrn, hsr⟩ := Submodule.mem_sup.mp (hsSR ▸ hd_mem n)
    obtain ⟨Dn, Rn', m, G, idx, hDnRn, hRn'Rn, hdDnRn', hsDnRn', hrnDn, hRn'c,
      hGle, hGi, hGs, hGe⟩ := countable_exchange_step hBi hBt hBloc hRK hrn
    have hdSnDn : Disjoint Sn Dn := hdSR.mono_right hDnRn
    have hdSn1Rn' : Disjoint (Sn ⊔ Dn) Rn' := by
      rw [sup_comm Sn Dn]
      refine (Disjoint.disjoint_sup_right_of_disjoint_sup_left hdDnRn'.symm ?_).symm
      rw [sup_comm Rn' Dn, hsDnRn']
      exact hdSR.symm
    have hsSn1Rn' : (Sn ⊔ Dn) ⊔ Rn' = D := by rw [sup_assoc, hsDnRn', hsSR]
    have hRn'c' : IsCompl Rn' ((Sn ⊔ Dn) ⊔ E) := by
      have heq : (Sn ⊔ Dn) ⊔ E = Dn ⊔ (Sn ⊔ E) := by ac_rfl
      exact heq ▸ hRn'c
    refine ⟨Dn, ⟨(Sn ⊔ Dn, Rn'), sup_le hSnD (hDnRn.trans hRnD), hRn'Rn.trans hRnD,
      hdSn1Rn', hsSn1Rn', hRn'c'⟩, m, G, idx, hDnRn, hdSnDn, rfl, ?_, hGle, hGi, hGs, hGe⟩
    exact hsr ▸ Submodule.add_mem_sup hsn hrnDn
  choose Dn_of st_of m_of G_of idx_of hDn_step using hnext
  let st0 : State := ⟨(⊥, D), bot_le, le_rfl, disjoint_bot_left, bot_sup_eq D,
    (bot_sup_eq E).symm ▸ hDE⟩
  let stSeq : ℕ → State := fun n ↦ Nat.rec st0 (fun k st ↦ st_of k st) n
  let Dseq : ℕ → Submodule R X := fun n ↦ Dn_of n (stSeq n)
  have hS_eq : ∀ n : ℕ, (stSeq n).1.1 = (Finset.range n).sup Dseq ∧
      (Finset.range n).SupIndep Dseq := by
    intro n
    induction n with
    | zero => exact ⟨by simp [stSeq, st0], Finset.supIndep_empty Dseq⟩
    | succ n ih =>
      obtain ⟨_, hdSnDn, hSn1, _, _, _, _, _⟩ := hDn_step n (stSeq n)
      rw [Finset.range_add_one]
      refine ⟨by rw [Finset.sup_insert, sup_comm, ← ih.1]; exact hSn1, ?_⟩
      exact ih.2.insert (ih.1 ▸ hdSnDn.symm)
  have hDseq_i : iSupIndep Dseq := by
    rw [iSupIndep_iff_supIndep]
    intro s
    obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range n :=
      ⟨s.sup id + 1,
        fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
    exact (hS_eq n).2.subset hn
  have hDseq_s : ⨆ n : ℕ, Dseq n = D := by
    refine le_antisymm (iSup_le fun n ↦ ((hDn_step n (stSeq n)).1).trans (stSeq n).2.2.1) ?_
    rw [← hd, Submodule.span_le, Set.range_subset_iff]
    intro n
    have hdn : d n ∈ (stSeq (n + 1)).1.1 := (hDn_step n (stSeq n)).2.2.2.1
    rw [(hS_eq (n + 1)).1, Finset.sup_eq_iSup] at hdn
    exact IsConcreteLE.le_iff.mp (iSup_le fun k ↦ iSup_le fun _ ↦ le_iSup Dseq k) hdn
  let κ : Type := Σ n : ℕ, Fin (m_of n (stSeq n))
  let G : κ → Submodule R X := fun p ↦ G_of p.1 (stSeq p.1) p.2
  let idx : κ → ι := fun p ↦ idx_of p.1 (stSeq p.1) p.2
  have hGi : iSupIndep G := iSupIndep_sigma_of_iSup_eq hDseq_i
    (fun n ↦ (hDn_step n (stSeq n)).2.2.2.2.2.1)
    (fun n ↦ (hDn_step n (stSeq n)).2.2.2.2.2.2.1)
  have hGs : ⨆ p : κ, G p = D := by
    rw [iSup_sigma]
    exact (iSup_congr fun n ↦ (hDn_step n (stSeq n)).2.2.2.2.2.2.1).trans hDseq_s
  exact ⟨κ, G, idx,
    fun p ↦ ((hDn_step p.1 (stSeq p.1)).2.2.2.2.1 p.2).trans
      (((hDn_step p.1 (stSeq p.1)).1).trans (stSeq p.1).2.2.1),
    hGi, hGs, fun p ↦ (hDn_step p.1 (stSeq p.1)).2.2.2.2.2.2.2 p.2⟩

/-- **Crawley--Jónsson--Warfield Direct Summand Theorem (countably generated summands)**: over any
associative unital ring `R`, if `X : Type v` is the internal direct sum of countably generated
submodules `B i` (`i : ι`) each of which is either trivial or has a local endomorphism ring, then
any complemented submodule `P` of `X` (`IsCompl P Q`) is the internal direct sum of submodules
`G : κ → Submodule R X` (`κ : Type v`) each linearly isomorphic to some `B i`. -/
theorem exists_iSupIndep_linearEquiv_of_isCompl_of_nat_span
    {R : Type u} [Ring R] {X : Type v} [AddCommGroup X] [Module R X]
    {ι : Type w} {B : ι → Submodule R X} (hBi : iSupIndep B) (hBt : ⨆ i, B i = ⊤)
    (hBc : ∀ i, ∃ g : ℕ → X, Submodule.span R (Set.range g) = B i)
    (hBloc : ∀ i, Subsingleton (B i) ∨ IsLocalRing (Module.End R (B i)))
    {P Q : Submodule R X} (hPQ : IsCompl P Q) :
    ∃ (κ : Type v) (G : κ → Submodule R X) (idx : κ → ι),
      (∀ k, G k ≤ P) ∧ iSupIndep G ∧ ⨆ k, G k = P ∧
        ∀ k, Nonempty (G k ≃ₗ[R] B (idx k)) := by
  obtain ⟨Γ, D, hDle, hDi, hDs, hDc⟩ :=
    exists_iSupIndep_nat_span_of_isCompl hBi hBt hBc hPQ
  have hD_compl : ∀ γ : Γ, IsCompl (D γ) ((⨆ (γ' : Γ) (_ : γ' ≠ γ), D γ') ⊔ Q) := fun γ ↦
    ⟨(hDi γ).disjoint_sup_right_of_disjoint_sup_left
      (hPQ.disjoint.mono_left (hDs ▸ sup_le (le_iSup D γ) (iSup₂_le fun γ' _ ↦ le_iSup D γ'))),
      codisjoint_iff.mpr <| by rw [← sup_assoc, ← iSup_split_single D γ, hDs, hPQ.sup_eq_top]⟩
  choose d_of hd_of using hDc
  have hgamma : ∀ γ : Γ, ∃ (κg : Type) (Gg : κg → Submodule R X) (idxg : κg → ι),
      (∀ k, Gg k ≤ D γ) ∧ iSupIndep Gg ∧ ⨆ k, Gg k = D γ ∧
        ∀ k, Nonempty (Gg k ≃ₗ[R] B (idxg k)) :=
    fun γ ↦ exists_iSupIndep_linearEquiv_of_countable_summand hBi hBt hBloc (hD_compl γ) (hd_of γ)
  choose κg Gg idxg hGgle hGgi hGgs hGge using hgamma
  let κ : Type v := Σ γ : Γ, κg γ
  let G : κ → Submodule R X := fun p ↦ Gg p.1 p.2
  let idx : κ → ι := fun p ↦ idxg p.1 p.2
  refine ⟨κ, G, idx, fun p ↦ (hGgle p.1 p.2).trans (hDle p.1),
    iSupIndep_sigma_of_iSup_eq hDi hGgi hGgs, ?_, fun p ↦ hGge p.1 p.2⟩
  rw [iSup_sigma]
  exact (iSup_congr fun γ ↦ hGgs γ).trans hDs

/-- **Crawley--Jónsson--Warfield Direct Summand Theorem**: over any associative unital ring `R`, if
`X : Type v` is the internal direct sum of finitely generated submodules `B i` (`i : ι`) each of
which is either trivial or has a local endomorphism ring, then any complemented submodule `P` of
`X` (`IsCompl P Q`) is the internal direct sum of submodules `G : κ → Submodule R X`
(`κ : Type v`) each linearly isomorphic to some `B i`. -/
theorem exists_iSupIndep_linearEquiv_of_isCompl_of_isLocalRing_end
    {R : Type u} [Ring R] {X : Type v} [AddCommGroup X] [Module R X]
    {ι : Type w} {B : ι → Submodule R X} (hBi : iSupIndep B) (hBt : ⨆ i, B i = ⊤)
    (hBfg : ∀ i, (B i).FG)
    (hBloc : ∀ i, Subsingleton (B i) ∨ IsLocalRing (Module.End R (B i)))
    {P Q : Submodule R X} (hPQ : IsCompl P Q) :
    ∃ (κ : Type v) (G : κ → Submodule R X) (idx : κ → ι),
      (∀ k, G k ≤ P) ∧ iSupIndep G ∧ ⨆ k, G k = P ∧
        ∀ k, Nonempty (G k ≃ₗ[R] B (idx k)) :=
  exists_iSupIndep_linearEquiv_of_isCompl_of_nat_span hBi hBt
    (fun i ↦ exists_nat_span_of_fg (hBfg i)) hBloc hPQ

/-- Over a commutative local ring `R`, any complemented submodule `P` (`IsCompl P Q`) of a direct
sum `X` of cyclically presented `R`-modules is itself a direct sum of cyclically presented
`R`-modules. -/
theorem IsDirectSumOfCyclicallyPresented.of_isCompl_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Type v} [AddCommGroup X] [Module R X]
    (hX : PaperLib.Module.IsDirectSumOfCyclicallyPresented R X)
    {P Q : Submodule R X} (hPQ : IsCompl P Q) :
    PaperLib.Module.IsDirectSumOfCyclicallyPresented R P := by
  obtain ⟨ι, B, hBi, hBt, hBcp⟩ := PaperLib.Module.isDirectSumOfCyclicallyPresented_iff.mp hX
  have hBfg : ∀ i, (B i).FG := fun i ↦ by
    simpa [Submodule.map_top, Submodule.range_subtype] using (hBcp i).fg.map (B i).subtype
  have hBloc : ∀ i, Subsingleton (B i) ∨ IsLocalRing (Module.End R (B i)) :=
    fun i ↦ IsCyclicallyPresented.subsingleton_or_isLocalRing_end (hBcp i)
  obtain ⟨κ, G, idx, hGle, hGi, hGt, hGe⟩ :=
    exists_iSupIndep_linearEquiv_of_isCompl_of_isLocalRing_end hBi hBt hBfg hBloc hPQ
  let GP : κ → Submodule R P := fun k ↦ (G k).comap P.subtype
  have hGPi : iSupIndep GP := fun k ↦ Submodule.disjoint_def.mpr fun x hxk hxrest ↦ by
    have hmap : (⨆ (k' : κ) (_ : k' ≠ k), GP k').map P.subtype ≤
        ⨆ (k' : κ) (_ : k' ≠ k), G k' := by
      refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun k' hk' ↦ ?_)
      exact Submodule.comap_mono (le_iSup₂_of_le k' hk' le_rfl)
    exact Subtype.ext (Submodule.disjoint_def.mp (hGi k) x.1 hxk
      (hmap (Submodule.mem_map_of_mem hxrest)))
  have hGPt : ⨆ k, GP k = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x.1 ∈ ⨆ k, G k := hGt.symm ▸ x.2
    suffices hsub : (⨆ k, G k) ≤ (⨆ k, GP k).map P.subtype by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hsub hx)
      exact (Subtype.ext hyx : y = x) ▸ hy
    exact iSup_le fun k z hz ↦ ⟨⟨z, hGle k hz⟩, le_iSup GP k hz, rfl⟩
  refine .of_iSupIndep hGPi hGPt fun k ↦ ?_
  let ek : GP k ≃ₗ[R] G k := Submodule.comapSubtypeEquivOfLe (hGle k)
  exact (hBcp (idx k)).of_linearEquiv ((hGe k).some.symm.trans ek.symm)

/-- **Warfield's Direct Summand Theorem for cyclically presented modules**: over a commutative
local ring `R`, every direct summand of a direct sum of cyclically presented `R`-modules is a
direct sum of cyclically presented `R`-modules. -/
theorem IsSummandOfDirectSumOfCyclicallyPresented.isDirectSumOfCyclicallyPresented
    {R : Type u} [CommRing R] [IsLocalRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (h : PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented R M) :
    PaperLib.Module.IsDirectSumOfCyclicallyPresented R M := by
  obtain ⟨K, _, _, hMK⟩ := PaperLib.Module.isSummandOfDirectSumOfCyclicallyPresented_iff.mp h
  exact (IsDirectSumOfCyclicallyPresented.of_isCompl_of_isLocalRing hMK
    LinearMap.isCompl_range_inl_inr).of_linearEquiv
    (LinearEquiv.ofInjective (LinearMap.inl R M K) LinearMap.inl_injective).symm

/-- Over a commutative local ring `R`,
`PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented R M` and
`PaperLib.Module.IsDirectSumOfCyclicallyPresented R M` are equivalent. -/
theorem isSummandOfDirectSumOfCyclicallyPresented_iff_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {M : Type v} [AddCommGroup M] [Module R M] :
    PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented R M ↔
      PaperLib.Module.IsDirectSumOfCyclicallyPresented R M :=
  ⟨fun h ↦ IsSummandOfDirectSumOfCyclicallyPresented.isDirectSumOfCyclicallyPresented h,
    fun h ↦ h.isSummandOfDirectSumOfCyclicallyPresented⟩

end WarfieldSummand

end Module

/-! ### 4. Non-local sharpness witness over `Zsqrtd (-5)` -/

namespace Zsqrtd

section SharpnessNegFive

private lemma noZeroDivisors_neg_five : NoZeroDivisors (Zsqrtd (-5)) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hn : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
    exact (mul_eq_zero.mp hn).imp
      ((Zsqrtd.norm_eq_zero_iff (by omega : (-5 : ℤ) < 0) a).mp)
      ((Zsqrtd.norm_eq_zero_iff (by omega : (-5 : ℤ) < 0) b).mp)

private lemma isDomain_neg_five : IsDomain (Zsqrtd (-5)) :=
  have := noZeroDivisors_neg_five
  NoZeroDivisors.to_isDomain (Zsqrtd (-5))

/-- The quadratic ring `Zsqrtd (-5)` (`ℤ[√(-5)]`) is not a local ring (`3 + (-2) = 1` with neither
`3` nor `-2` a unit). -/
theorem not_isLocalRing_neg_five : ¬ IsLocalRing (Zsqrtd (-5)) := fun h ↦ by
  have hsum : (3 : Zsqrtd (-5)) + (-2 : Zsqrtd (-5)) = 1 := by ext <;> simp
  rcases h.isUnit_or_isUnit_of_add_one hsum with hu3 | hu2
  · have hn := (Zsqrtd.norm_eq_one_iff' (by omega : (-5 : ℤ) ≤ 0) 3).mpr hu3
    simp [Zsqrtd.norm_def] at hn
  · have hn := (Zsqrtd.norm_eq_one_iff' (by omega : (-5 : ℤ) ≤ 0) (-2)).mpr hu2
    simp [Zsqrtd.norm_def] at hn

/-- Over `Zsqrtd (-5)`, the ideal `Ideal.span {3, ⟨1, 1⟩}` (`(3, 1 + √(-5))`) is a direct summand
of the free rank-2 module `Zsqrtd (-5) × Zsqrtd (-5)` (witnessed by the idempotent endomorphism
`(a, b) ↦ (3 * a + ⟨1, 1⟩ * b, -⟨1, -1⟩ * a - 2 * b)`), and therefore satisfies
`PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented`. -/
theorem isSummandOfDirectSumOfCyclicallyPresented_span_three_one_one :
    PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented (Zsqrtd (-5))
      (Ideal.span {(3 : Zsqrtd (-5)), ⟨1, 1⟩}) := by
  let α : Zsqrtd (-5) := ⟨1, 1⟩
  let β : Zsqrtd (-5) := ⟨1, -1⟩
  let I : Ideal (Zsqrtd (-5)) := Ideal.span {(3 : Zsqrtd (-5)), α}
  have hαβ : α * β = 6 := by
    ext <;> simp [α, β]
  let pMap : (Zsqrtd (-5) × Zsqrtd (-5)) →ₗ[Zsqrtd (-5)] Zsqrtd (-5) × Zsqrtd (-5) :=
    { toFun := fun p ↦ (3 * p.1 + α * p.2, -β * p.1 - 2 * p.2)
      map_add' := fun p₁ p₂ ↦ Prod.ext (by simp; ring) (by simp; ring)
      map_smul' := fun r p ↦ Prod.ext (by simp [smul_eq_mul]; ring)
        (by simp [smul_eq_mul]; ring) }
  have hp_idem : ∀ z : Zsqrtd (-5) × Zsqrtd (-5), pMap (pMap z) = pMap z := fun z ↦
    Prod.ext (by dsimp [pMap]; linear_combination -z.1 * hαβ)
      (by dsimp [pMap]; linear_combination -z.2 * hαβ)
  let proj : (Zsqrtd (-5) × Zsqrtd (-5)) →ₗ[Zsqrtd (-5)] LinearMap.range pMap := pMap.rangeRestrict
  have hcompl : IsCompl (LinearMap.range pMap) (LinearMap.ker proj) :=
    LinearMap.isCompl_of_proj fun ⟨_, z, rfl⟩ ↦ Subtype.ext (hp_idem z)
  have hfst_mem : ∀ z : LinearMap.range pMap, z.1.1 ∈ I := by
    rintro ⟨_, ⟨a, b⟩, rfl⟩
    exact Ideal.mem_span_pair.mpr ⟨a, b, by dsimp [pMap]; ring⟩
  let φ : LinearMap.range pMap →ₗ[Zsqrtd (-5)] I :=
    ((LinearMap.fst (Zsqrtd (-5)) (Zsqrtd (-5)) (Zsqrtd (-5))).comp
      (LinearMap.range pMap).subtype).codRestrict I hfst_mem
  have hφ_bij : Function.Bijective φ := by
    have := noZeroDivisors_neg_five
    refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz ↦ ?_), fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨⟨u, v⟩, hp_uv⟩ := z.2
      have hz1 : z.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
      have hz_eq : pMap z.1 = z.1 := by rw [← hp_uv]; exact hp_idem (u, v)
      have hfst_eq : 3 * z.1.1 + α * z.1.2 = z.1.1 := congrArg Prod.fst hz_eq
      rw [hz1, mul_zero, zero_add] at hfst_eq
      have hα_ne : α ≠ 0 := fun h0 ↦ by simpa [α] using congrArg Zsqrtd.re h0
      have hz2 : z.1.2 = 0 := (mul_eq_zero.mp hfst_eq).resolve_left hα_ne
      exact Submodule.mem_bot (Zsqrtd (-5)) |>.mpr (Subtype.ext (Prod.ext hz1 hz2))
    · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hx
      refine ⟨⟨pMap (a, b), ⟨(a, b), rfl⟩⟩, Subtype.ext ?_⟩
      change 3 * a + α * b = x
      linear_combination hab
  have hfree : PaperLib.Module.IsDirectSumOfCyclicallyPresented (Zsqrtd (-5))
      (Zsqrtd (-5) × Zsqrtd (-5)) :=
    PaperLib.Module.isCyclicallyPresented_self.isDirectSumOfCyclicallyPresented.prod
      PaperLib.Module.isCyclicallyPresented_self.isDirectSumOfCyclicallyPresented
  exact hfree.isSummandOfDirectSumOfCyclicallyPresented_of_isCompl hcompl
    (LinearEquiv.ofBijective φ hφ_bij).symm

private lemma isIndecomposableModule_ideal_of_isDomain {D : Type*} [CommRing D] [IsDomain D]
    {I : Ideal D} (hI : I ≠ ⊥) : TauCeti.IsIndecomposableModule D I := by
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI
  refine TauCeti.isIndecomposableModule_of_forall_isCompl fun P Q hPQ ↦ ?_
  by_contra! hne
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
  obtain ⟨q, hqQ, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.2
  have hp_val : (p : D) ≠ 0 := fun h ↦ hp0 (Subtype.ext h)
  have hq_val : (q : D) ≠ 0 := fun h ↦ hq0 (Subtype.ext h)
  have hmemQ : (p : D) • q ∈ Q := Q.smul_mem (p : D) hqQ
  have heq : (p : D) • q = (q : D) • p := Subtype.ext (mul_comm (p : D) (q : D))
  have hmemP : (p : D) • q ∈ P := heq ▸ P.smul_mem (q : D) hpP
  have hbot : (p : D) • q = 0 :=
    (Submodule.mem_bot D).mp (hPQ.inf_eq_bot ▸ ⟨hmemP, hmemQ⟩)
  exact mul_ne_zero hp_val hq_val (congrArg Subtype.val hbot)

/-- Over `Zsqrtd (-5)`, the projective ideal `Ideal.span {3, ⟨1, 1⟩}` is not a direct sum of
cyclically presented modules: as an ideal of an integral domain it is indecomposable, so any
decomposition into cyclically presented modules would make it principal, impossible by norm and
congruence modulo `3`. -/
theorem not_isDirectSumOfCyclicallyPresented_span_three_one_one :
    ¬ PaperLib.Module.IsDirectSumOfCyclicallyPresented (Zsqrtd (-5))
        (Ideal.span {(3 : Zsqrtd (-5)), ⟨1, 1⟩}) := by
  intro hds
  let I : Ideal (Zsqrtd (-5)) := Ideal.span {(3 : Zsqrtd (-5)), ⟨1, 1⟩}
  have : IsDomain (Zsqrtd (-5)) := isDomain_neg_five
  have hI_ne : I ≠ ⊥ := fun hbot ↦ by
    have h3 : (3 : Zsqrtd (-5)) ∈ I := Ideal.subset_span (by simp)
    have h30 : (3 : Zsqrtd (-5)) = 0 := (Submodule.mem_bot (Zsqrtd (-5))).mp (hbot ▸ h3)
    simpa using congrArg Zsqrtd.re h30
  have hind : TauCeti.IsIndecomposableModule (Zsqrtd (-5)) I :=
    isIndecomposableModule_ideal_of_isDomain hI_ne
  obtain ⟨ι, a, ⟨e⟩⟩ :=
    PaperLib.Module.isDirectSumOfCyclicallyPresented_iff_exists_directSum_quotient.mp hds
  obtain ⟨i, ⟨ei⟩⟩ := hind.exists_nonempty_linearEquiv_of_directSum e
  have hcp : PaperLib.Module.IsCyclicallyPresented (Zsqrtd (-5)) I :=
    PaperLib.Module.isCyclicallyPresented_iff.mpr ⟨a i, ⟨ei⟩⟩
  obtain ⟨g, hg⟩ := hcp.exists_span_singleton_eq_top
  have h3_mem : (⟨3, Ideal.subset_span (by simp)⟩ : I) ∈ Submodule.span (Zsqrtd (-5)) {g} :=
    hg ▸ Submodule.mem_top
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp h3_mem
  have hu_norm : u.norm * g.1.norm = 9 := by
    have hu' : u * g.1 = 3 := by simpa using congrArg Subtype.val hu
    have h := congrArg Zsqrtd.norm hu'
    rw [Zsqrtd.norm_mul] at h
    exact h.trans (by simp [Zsqrtd.norm_def])
  have hα_mem : (⟨⟨1, 1⟩, Ideal.subset_span (by simp)⟩ : I) ∈ Submodule.span (Zsqrtd (-5)) {g} :=
    hg ▸ Submodule.mem_top
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp hα_mem
  have hv_norm : v.norm * g.1.norm = 6 := by
    have hv' : v * g.1 = ⟨1, 1⟩ := by simpa using congrArg Subtype.val hv
    have h := congrArg Zsqrtd.norm hv'
    rw [Zsqrtd.norm_mul] at h
    exact h.trans (by simp [Zsqrtd.norm_def])
  have hdiff_norm : (u.norm - v.norm) * g.1.norm = 3 := by linear_combination hu_norm - hv_norm
  have hgn_def : g.1.norm = g.1.re * g.1.re + 5 * (g.1.im * g.1.im) := by
    simp [Zsqrtd.norm_def]
    ring
  have hgn_pos : 1 ≤ g.1.norm ∧ g.1.norm ≤ 3 := by
    have hnn : 0 ≤ g.1.norm := Zsqrtd.norm_nonneg (by omega : (-5 : ℤ) ≤ 0) g.1
    rcases le_or_gt (u.norm - v.norm) 0 with hle | hgt <;> refine ⟨?_, ?_⟩ <;> nlinarith
  have him0 : g.1.im = 0 := by nlinarith [sq_nonneg g.1.re, sq_nonneg g.1.im]
  have hre1 : g.1.re = 1 ∨ g.1.re = -1 := by
    have hre_sq : g.1.re * g.1.re ≤ 3 ∧ 1 ≤ g.1.re * g.1.re := by
      rw [him0, mul_zero, mul_zero, add_zero] at hgn_def
      omega
    have hle1 : g.1.re ≤ 1 := by
      by_contra! hgt1
      nlinarith
    have hge1 : -1 ≤ g.1.re := by
      by_contra! hlt1
      nlinarith
    have hne0 : g.1.re ≠ 0 := fun h0 ↦ by rw [h0] at hre_sq; omega
    omega
  have h1_mem : (1 : Zsqrtd (-5)) ∈ I := by
    rcases hre1 with hre | hre
    · have hg1 : g.1 = 1 := Zsqrtd.ext hre him0
      exact hg1 ▸ g.2
    · have hg1 : -g.1 = 1 := Zsqrtd.ext (by change -(g.1.re) = 1; omega)
        (by change -(g.1.im) = 0; omega)
      exact hg1 ▸ I.neg_mem g.2
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp h1_mem
  have him_mod3 : 3 * (c.im - c.re) - 6 * d.im = -1 := by
    have hmul := congrArg (fun z : Zsqrtd (-5) ↦ (z * ⟨1, -1⟩).im) hcd
    simp [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.re_mul] at hmul
    omega
  omega

end SharpnessNegFive

end Zsqrtd

namespace Module

/-- Sharpness of the locality hypothesis in Warfield's direct summand theorem: there exist a
non-local commutative integral domain `R` (`Zsqrtd (-5)`) and an `R`-module `M` that is a direct
summand of a direct sum of cyclically presented `R`-modules, yet is not itself a direct sum of
cyclically presented `R`-modules. -/
theorem exists_commRing_isDomain_isSummand_and_not_isDirectSumOfCyclicallyPresented :
    ∃ (R : Type) (_ : CommRing R) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      IsDomain R ∧ ¬ IsLocalRing R ∧
        PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented R M ∧
        ¬ PaperLib.Module.IsDirectSumOfCyclicallyPresented R M := by
  have hno : NoZeroDivisors (Zsqrtd (-5)) :=
    ⟨fun {a b} hab ↦ by
      have hn : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
      exact (mul_eq_zero.mp hn).imp
        ((Zsqrtd.norm_eq_zero_iff (by omega : (-5 : ℤ) < 0) a).mp)
        ((Zsqrtd.norm_eq_zero_iff (by omega : (-5 : ℤ) < 0) b).mp)⟩
  exact ⟨Zsqrtd (-5), _, _, _, _, NoZeroDivisors.to_isDomain (Zsqrtd (-5)),
    Zsqrtd.not_isLocalRing_neg_five,
    Zsqrtd.isSummandOfDirectSumOfCyclicallyPresented_span_three_one_one,
    Zsqrtd.not_isDirectSumOfCyclicallyPresented_span_three_one_one⟩

end Module
