/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.ChamberDeletion

/-!
# The NBC Basis and the Orlik–Terao Dimension Theorem

Linear independence of the no-broken-circuit (NBC) reciprocal products, the NBC deletion–restriction
bijection, the Orlik–Terao dimension theorem
`Module.finrank K (aomotoSpace A) = Fintype.card (Chamber A)` over any linearly ordered field `K`
(without `[Module.Finite K V]` or `[Nontrivial V]`), and concrete non-vacuity and sharpness
witnesses.

## Main declarations

- **NBC basis & dimension**: `linearIndependent_aomotoGen_nbcSets`,
  `finrank_aomotoSpace_eq_card_nbcSets`, `card_nbcSets_eq_card_chamber`,
  `finrank_aomotoSpace_eq_card_chamber`.
- **Witnesses**: `finrank_aomotoSpace_empty`, `finrank_aomotoSpace_singleton`,
  `threeLineArrangement`, `card_threeLineArrangement`,
  `isEssentialCentral_threeLineArrangement`, `rank_threeLineArrangement`,
  `isCircuit_threeLineArrangement`, `card_linearIndependent_subsets_threeLineArrangement`,
  `threeLineArrangement_reciprocal_relation`, `card_chamber_threeLineArrangement`,
  `finrank_aomotoSpace_threeLineArrangement`, `finrank_aomotoSpace_threeLineArrangement_real`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

/-! ### 1. NBC basis and the Orlik–Terao dimension theorem -/

section OrlikTerao
variable {K : Type*}

private lemma mem_of_eq {α : Type*} {s : Finset α} {a b : α} (h : a = b) (hb : b ∈ s) : a ∈ s :=
  h ▸ hb

private lemma exists_eval_ne_zero {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H : ℙ K (Dual K V)) : ∃ w : V, H.rep w ≠ 0 := by
  by_contra h; push Not at h; exact H.rep_ne_zero (LinearMap.ext h)

private lemma poly_sum_sdiff_eval {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq (ℙ K (Dual K V))] {α : Type*} (s : Finset α) (c : α → K)
    (T : α → Finset (ℙ K (Dual K V))) {B : Finset (ℙ K (Dual K V))} (hTB : ∀ a ∈ s, T a ⊆ B)
    (x₀ w : V) (t : K) (ht : x₀ + t • w ∈ centralComplement B) :
    (∑ a ∈ s, Polynomial.C (c a) * ∏ J ∈ B \ T a,
        (Polynomial.C (J.rep x₀) + Polynomial.C (J.rep w) * Polynomial.X)).eval t =
      (∏ J ∈ B, J.rep (x₀ + t • w)) * ∑ a ∈ s, c a * aomotoGen B (T a) ⟨x₀ + t • w, ht⟩ := by
  have hev : ∀ J : ℙ K (Dual K V),
      (Polynomial.C (J.rep x₀) + Polynomial.C (J.rep w) * Polynomial.X).eval t =
        J.rep (x₀ + t • w) := fun J ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      map_add, map_smul, smul_eq_mul]; ring
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_prod]
  simp only [Polynomial.coe_evalRingHom, hev, aomotoGen_apply]
  have h1 : ∏ J ∈ T a, J.rep (x₀ + t • w) * (J.rep (x₀ + t • w))⁻¹ = 1 :=
    Finset.prod_eq_one fun J hJ ↦
      mul_inv_cancel₀ (rep_ne_zero_of_mem_centralComplement (hTB a ha hJ) ht)
  rw [← Finset.prod_sdiff (hTB a ha)]
  calc c a * ∏ x ∈ B \ T a, x.rep (x₀ + t • w)
      = (∏ x ∈ B \ T a, x.rep (x₀ + t • w)) * (c a * 1) := by ring
    _ = (∏ x ∈ B \ T a, x.rep (x₀ + t • w)) *
          (c a * ∏ J ∈ T a, J.rep (x₀ + t • w) * (J.rep (x₀ + t • w))⁻¹) := by rw [h1]
    _ = ((∏ x ∈ B \ T a, x.rep (x₀ + t • w)) * ∏ x ∈ T a, x.rep (x₀ + t • w)) *
          (c a * ∏ x ∈ T a, (x.rep (x₀ + t • w))⁻¹) := by rw [Finset.prod_mul_distrib]; ring

private noncomputable def restrictFiber {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    (K' : ℙ K (Dual K ↥(hyperplane H₀))) : Finset (ℙ K (Dual K V)) :=
  @Finset.filter _ (fun H ↦ ∃ h : H ≠ H₀, restrictPoint h = K') (Classical.decPred _)
    (@Finset.erase _ ord.toDecidableEq A H₀)

private lemma mem_restrictFiber {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    (K' : ℙ K (Dual K ↥(hyperplane H₀))) (H : ℙ K (Dual K V)) :
    H ∈ restrictFiber ord A H₀ K' ↔
      H ∈ @Finset.erase _ ord.toDecidableEq A H₀ ∧ ∃ h : H ≠ H₀, restrictPoint h = K' := by
  simp only [restrictFiber, Finset.mem_filter]

private noncomputable def restrictPreMin {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    (K' : ℙ K (Dual K ↥(hyperplane H₀))) : ℙ K (Dual K V) := by classical
  let _ := ord
  exact if hK : K' ∈ restrictCentral A H₀ then (restrictFiber ord A H₀ K').min' (by
    obtain ⟨H, hHA, hne, rfl⟩ := mem_restrictCentral_iff.mp hK
    exact ⟨H, (mem_restrictFiber ord A H₀ _ H).mpr ⟨Finset.mem_erase.mpr ⟨hne, hHA⟩, hne, rfl⟩⟩)
  else H₀

private lemma restrictPreMin_eq {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    {K' : ℙ K (Dual K ↥(hyperplane H₀))} (hK : K' ∈ restrictCentral A H₀)
    (hne : (restrictFiber ord A H₀ K').Nonempty) :
    let _ := ord
    restrictPreMin ord A H₀ K' = (restrictFiber ord A H₀ K').min' hne := by
  classical
  let _ := ord
  change (if hK' : K' ∈ restrictCentral A H₀ then
    (restrictFiber ord A H₀ K').min' (by
      obtain ⟨H, hHA, hne', rfl⟩ := mem_restrictCentral_iff.mp hK'
      exact ⟨H, (mem_restrictFiber ord A H₀ _ H).mpr ⟨Finset.mem_erase.mpr ⟨hne', hHA⟩, hne', rfl⟩⟩)
    else H₀) = _
  rw [dite_eq_left hK]

private lemma restrictPreMin_mem_fiber {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    {K' : ℙ K (Dual K ↥(hyperplane H₀))} (hK : K' ∈ restrictCentral A H₀) :
    restrictPreMin ord A H₀ K' ∈ restrictFiber ord A H₀ K' := by
  let _ := ord
  have hne : (restrictFiber ord A H₀ K').Nonempty := by
    obtain ⟨H, hHA, hne', rfl⟩ := mem_restrictCentral_iff.mp hK
    exact ⟨H, (mem_restrictFiber ord A H₀ _ H).mpr ⟨Finset.mem_erase.mpr ⟨hne', hHA⟩, hne', rfl⟩⟩
  rw [restrictPreMin_eq ord A H₀ hK hne]
  exact Finset.min'_mem _ _

private lemma restrictPreMin_mem_erase {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    {K' : ℙ K (Dual K ↥(hyperplane H₀))} (hK : K' ∈ restrictCentral A H₀) :
    restrictPreMin ord A H₀ K' ∈ @Finset.erase _ ord.toDecidableEq A H₀ :=
  ((mem_restrictFiber ord A H₀ K' _).mp (restrictPreMin_mem_fiber ord A H₀ hK)).1

private lemma restrictPoint_restrictPreMin {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    {K' : ℙ K (Dual K ↥(hyperplane H₀))} (hK : K' ∈ restrictCentral A H₀) :
    ∃ h : restrictPreMin ord A H₀ K' ≠ H₀, restrictPoint h = K' :=
  ((mem_restrictFiber ord A H₀ K' _).mp (restrictPreMin_mem_fiber ord A H₀ hK)).2

private lemma restrictPoint_restrictPreMin_eq {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    {K' : ℙ K (Dual K ↥(hyperplane H₀))} (hK : K' ∈ restrictCentral A H₀)
    (hne : restrictPreMin ord A H₀ K' ≠ H₀) : restrictPoint hne = K' :=
  (restrictPoint_restrictPreMin ord A H₀ hK).choose_spec

private lemma restrictPoint_of_eq_restrictPreMin {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    {K' : ℙ K (Dual K ↥(hyperplane H₀))} (hK : K' ∈ restrictCentral A H₀)
    {H : ℙ K (Dual K V)} (hEq : H = restrictPreMin ord A H₀ K') (hne : H ≠ H₀) :
    restrictPoint hne = K' := by subst hEq; exact restrictPoint_restrictPreMin_eq ord A H₀ hK hne

private lemma restrictPreMin_le {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    {H : ℙ K (Dual K V)} (hH : H ∈ @Finset.erase _ ord.toDecidableEq A H₀) (hne : H ≠ H₀) :
    ord.le (restrictPreMin ord A H₀ (restrictPoint hne)) H := by
  let _ := ord
  have hK : restrictPoint hne ∈ restrictCentral A H₀ :=
    mem_restrictCentral_iff.mpr ⟨H, (Finset.mem_erase.mp hH).2, hne, rfl⟩
  have hmem : H ∈ restrictFiber ord A H₀ (restrictPoint hne) :=
    (mem_restrictFiber ord A H₀ _ H).mpr ⟨hH, hne, rfl⟩
  rw [restrictPreMin_eq ord A H₀ hK ⟨H, hmem⟩]
  exact Finset.min'_le _ H hmem

private lemma restrictPreMin_injOn {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V)) :
    Set.InjOn (restrictPreMin ord A H₀) (restrictCentral A H₀ : Set _) := fun K₁ h₁ K₂ h₂ heq ↦ by
  obtain ⟨_, hEq1⟩ := restrictPoint_restrictPreMin ord A H₀ h₁
  obtain ⟨_, hEq2⟩ := restrictPoint_restrictPreMin ord A H₀ h₂
  rw [← hEq1, ← hEq2]; apply hyperplane_injective
  rw [hyperplane_restrictPoint, hyperplane_restrictPoint, heq]

@[instance_reducible]
private noncomputable def restrictOrder {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V)) :
    LinearOrder (ℙ K (Dual K ↥(hyperplane H₀))) := by classical
  let _ : LinearOrder (ℙ K (Dual K V)) := ord
  let _ : LinearOrder (ℙ K (Dual K ↥(hyperplane H₀))) := linearOrderOfSTO WellOrderingRel
  let f : ℙ K (Dual K ↥(hyperplane H₀)) →
      Lex (ℙ K (Dual K V) ⊕ ℙ K (Dual K ↥(hyperplane H₀))) := fun K' ↦
    if K' ∈ restrictCentral A H₀ then toLex (Sum.inl (restrictPreMin ord A H₀ K'))
    else toLex (Sum.inr K')
  exact LinearOrder.lift' f fun K₁ K₂ h ↦ by
    dsimp only [f] at h; split_ifs at h with h1 h2 h2
    · exact restrictPreMin_injOn ord A H₀ h1 h2 (Sum.inl.inj (ofLex.injective h))
    · exact absurd (ofLex.injective h) Sum.inl_ne_inr
    · exact absurd (ofLex.injective h) Sum.inr_ne_inl
    · exact Sum.inr.inj (ofLex.injective h)

private lemma restrictOrder_lt_iff {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) (H₀ : ℙ K (Dual K V))
    {K₁ K₂ : ℙ K (Dual K ↥(hyperplane H₀))}
    (h₁ : K₁ ∈ restrictCentral A H₀) (h₂ : K₂ ∈ restrictCentral A H₀) :
    (restrictOrder ord A H₀).lt K₁ K₂ ↔
      ord.lt (restrictPreMin ord A H₀ K₁) (restrictPreMin ord A H₀ K₂) := by classical
  let _ : LinearOrder (ℙ K (Dual K V)) := ord
  let _ : LinearOrder (ℙ K (Dual K ↥(hyperplane H₀))) := linearOrderOfSTO WellOrderingRel
  change (if K₁ ∈ restrictCentral A H₀ then toLex (Sum.inl (restrictPreMin ord A H₀ K₁))
      else toLex (Sum.inr K₁)) < (if K₂ ∈ restrictCentral A H₀ then
      toLex (Sum.inl (restrictPreMin ord A H₀ K₂)) else toLex (Sum.inr K₂)) ↔ _
  rw [ite_eq_left h₁, ite_eq_left h₂]; exact Sum.Lex.inl_lt_inl_iff

private lemma isCircuit_three_of_restrictPoint_eq {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [DecidableEq (ℙ K (Dual K V))] {H₀ H₁ H₂ : ℙ K (Dual K V)}
    (h10 : H₁ ≠ H₀) (h20 : H₂ ≠ H₀) (h12 : H₁ ≠ H₂)
    (heq : restrictPoint h10 = restrictPoint h20) :
    IsCircuit ({H₀, H₁, H₂} : Finset (ℙ K (Dual K V))) := by
  let C : Finset (ℙ K (Dual K V)) := {H₀, H₁, H₂}
  have hnot : ¬ LinearIndependent K (fun H : C ↦ (H : ℙ K (Dual K V)).rep) := by
    obtain ⟨hnz1, hmk1⟩ := restrictPoint_eq_mk h10; obtain ⟨hnz2, hmk2⟩ := restrictPoint_eq_mk h20
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hnz1 hnz2).mp
      (by rw [← hmk1, ← hmk2, heq])
    obtain ⟨w, hw⟩ := exists_eval_ne_zero H₀
    let d : K := (H₁.rep w - (c : K) * H₂.rep w) / H₀.rep w
    have hrel : H₁.rep - (c : K) • H₂.rep - d • H₀.rep = 0 := LinearMap.ext fun v ↦ by
      have hv : v - (H₀.rep v / H₀.rep w) • w ∈ hyperplane H₀ := by
        rw [mem_hyperplane_iff_rep, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
      have h0 := LinearMap.congr_fun hc ⟨_, hv⟩
      simp only [LinearMap.smul_apply, Units.smul_def, smul_eq_mul, LinearMap.comp_apply,
        Submodule.coe_subtype, map_sub, map_smul] at h0
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have hlin : H₁.rep v - (c : K) * H₂.rep v =
          (H₀.rep v / H₀.rep w) * (H₁.rep w - (c : K) * H₂.rep w) := by linear_combination -h0
      rw [hlin]; dsimp only [d]; field_simp [hw]; ring
    intro hli
    let f : ℙ K (Dual K V) → K := fun H ↦ if H = H₁ then 1 else if H = H₂ then -(c : K) else -d
    have hfsum : ∑ H : ↥C, f H.1 • H.1.rep = 0 := by
      rw [Finset.sum_coe_sort C (fun H ↦ f H • H.rep),
        Finset.sum_insert (by simp [h10.symm, h20.symm]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp only [f, h10.symm, h20.symm, ite_eq_left rfl, ite_eq_right h12.symm, ↓reduceIte,
        one_smul, neg_smul]; rw [← hrel]; module
    have hf1 := (Fintype.linearIndependent_iff.mp hli (fun H : C ↦ f H.1) hfsum)
      ⟨H₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩; simp [f] at hf1
  refine isCircuit_iff_erase.mpr ⟨hnot, fun H hH ↦ ?_⟩
  rcases Finset.mem_insert.mp hH with rfl | hH'
  · rw [show C.erase H = {H₁, H₂} by
      ext X; simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_left hn, fun h ↦ ⟨h.elim (· ▸ h10) (· ▸ h20), Or.inr h⟩⟩]
    exact linearIndependent_pair_of_ne h12
  · rcases Finset.mem_insert.mp hH' with rfl | h2
    · rw [show C.erase H = {H₀, H₂} by
        ext X; simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hn, h⟩ ↦ h.elim Or.inl (fun h' ↦ Or.inr (h'.resolve_left hn)),
          fun h ↦ h.elim (fun h' ↦ ⟨h' ▸ h10.symm, Or.inl h'⟩)
            (fun h' ↦ ⟨h' ▸ h12.symm, Or.inr (Or.inr h')⟩)⟩]
      exact linearIndependent_pair_of_ne h20.symm
    · rw [Finset.mem_singleton.mp h2, show C.erase H₂ = {H₀, H₁} by
        ext X; simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hn, h⟩ ↦ h.elim Or.inl (fun h' ↦ Or.inr (h'.resolve_right hn)),
          fun h ↦ h.elim (fun h' ↦ ⟨h' ▸ h20.symm, Or.inl h'⟩)
            (fun h' ↦ ⟨h' ▸ h12, Or.inr (Or.inl h')⟩)⟩]
      exact linearIndependent_pair_of_ne h10.symm

private lemma nbcSets_filter_not_mem_max {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) {A : Finset (ℙ K (Dual K V))} (hA : A.Nonempty) :
    let H₀ := @Finset.max' _ ord A hA
    (nbcSets ord A).filter (fun S ↦ H₀ ∉ S) =
      nbcSets ord (@Finset.erase _ ord.toDecidableEq A H₀) := by classical
  intro H₀; let _ := ord; ext S; simp only [Finset.mem_filter, mem_nbcSets_iff]
  refine ⟨fun ⟨⟨hSA, hnbc⟩, hH₀⟩ ↦ ⟨Finset.subset_erase.mpr ⟨hSA, hH₀⟩,
      fun C hCA' hC ↦ hnbc C (hCA'.trans (Finset.erase_subset _ _)) hC⟩,
    fun ⟨hSA', hnbc'⟩ ↦ ⟨⟨hSA'.trans (Finset.erase_subset _ _), fun C hCA hC hB ↦ ?_⟩,
      fun hm ↦ (Finset.mem_erase.mp (hSA' hm)).1 rfl⟩⟩
  by_cases hH₀C : H₀ ∈ C
  · obtain ⟨H₁, hH₁C, hne⟩ : ∃ H₁ ∈ C, H₁ ≠ H₀ := by
      by_contra hnone; push Not at hnone
      have hcard := Finset.card_le_card (fun X hX ↦ Finset.mem_singleton.mpr (hnone X hX))
      rw [Finset.card_singleton] at hcard; have := hC.two_le_card; omega
    have hlt := lt_of_le_of_lt (Finset.min'_le C H₁ hH₁C)
      (lt_of_le_of_ne (Finset.le_max' A H₁ (hCA hH₁C)) hne)
    exact (Finset.mem_erase.mp (hSA' (hB ((brokenCircuit_def ord hC.nonempty).symm ▸
      Finset.mem_erase.mpr ⟨hlt.ne', hH₀C⟩)))).1 rfl
  · exact hnbc' C (Finset.subset_erase.mpr ⟨hCA, hH₀C⟩) hC hB

private lemma nbc_mem_max_preMin {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) {A S : Finset (ℙ K (Dual K V))} (hA : A.Nonempty)
    (hS : S ∈ nbcSets ord A) (hH₀S : @Finset.max' _ ord A hA ∈ S) :
    ∀ H ∈ (@Finset.erase _ ord.toDecidableEq S (@Finset.max' _ ord A hA)),
      ∃ hne : H ≠ @Finset.max' _ ord A hA,
        restrictPreMin ord A (@Finset.max' _ ord A hA) (restrictPoint hne) = H := by classical
  let _ := ord; let H₀ := A.max' hA; intro H hH
  obtain ⟨hSA, hnbc⟩ := (mem_nbcSets_iff ord).mp hS; obtain ⟨hne, hHS⟩ := Finset.mem_erase.mp hH
  refine ⟨hne, ?_⟩; have hK' := mem_restrictCentral_iff.mpr ⟨H, hSA hHS, hne, rfl⟩
  let Hm := restrictPreMin ord A H₀ (restrictPoint hne)
  refine le_antisymm (restrictPreMin_le ord A H₀ (Finset.mem_erase.mpr ⟨hne, hSA hHS⟩) hne)
    (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨hmne, hmEq⟩ := restrictPoint_restrictPreMin ord A H₀ hK'
  let C : Finset (ℙ K (Dual K V)) := {H₀, Hm, H}
  have hcirc := isCircuit_three_of_restrictPoint_eq hmne hne hlt.ne hmEq
  have hmin_eq : C.min' hcirc.nonempty = Hm := le_antisymm (Finset.min'_le _ _ (by simp [C]))
    (Finset.le_min' C hcirc.nonempty Hm fun X hX ↦ (Finset.mem_insert.mp hX).elim
      (· ▸ Finset.le_max' A Hm (Finset.mem_erase.mp (restrictPreMin_mem_erase ord A H₀ hK')).2)
      fun hX' ↦ (Finset.mem_insert.mp hX').elim (· ▸ le_rfl)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ hlt.le))
  refine hnbc C (fun X hX ↦ (Finset.mem_insert.mp hX).elim (· ▸ Finset.max'_mem A hA)
    fun hX' ↦ (Finset.mem_insert.mp hX').elim
      (· ▸ (Finset.mem_erase.mp (restrictPreMin_mem_erase ord A H₀ hK')).2)
      (fun h ↦ (Finset.mem_singleton.mp h) ▸ hSA hHS)) hcirc fun X hX ↦ ?_
  rw [brokenCircuit_def, hmin_eq] at hX; obtain ⟨hXne, hXC⟩ := Finset.mem_erase.mp hX
  exact (Finset.mem_insert.mp hXC).elim (· ▸ hH₀S) fun hX' ↦ (Finset.mem_insert.mp hX').elim
    (absurd · hXne) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hHS)

private noncomputable def nbcMaxRestrictImage {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) {A S : Finset (ℙ K (Dual K V))} (hA : A.Nonempty)
    (hS : S ∈ nbcSets ord A) (hH₀S : @Finset.max' _ ord A hA ∈ S) :
    Finset (ℙ K (Dual K ↥(hyperplane (@Finset.max' _ ord A hA)))) := by classical
  let _ := ord
  exact (S.erase (A.max' hA)).attach.image fun H ↦
    restrictPoint (nbc_mem_max_preMin ord hA hS hH₀S H.1 H.2).choose

private lemma nbcMaxEquivRestrict_toFun_mem {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) {A S : Finset (ℙ K (Dual K V))} (hA : A.Nonempty)
    (hS : S ∈ nbcSets ord A) (hH₀S : @Finset.max' _ ord A hA ∈ S) :
    nbcMaxRestrictImage ord hA hS hH₀S ∈
      nbcSets (restrictOrder ord A (@Finset.max' _ ord A hA))
        (restrictCentral A (@Finset.max' _ ord A hA)) := by classical
  let _ := ord; let H₀ := A.max' hA; let T := S.erase H₀
  let A'' := restrictCentral A H₀; let ord' := restrictOrder ord A H₀
  let T'' := nbcMaxRestrictImage ord hA hS hH₀S
  have hTsub := Finset.erase_subset_erase H₀ ((mem_nbcSets_iff ord).mp hS).1
  have hT''sub : T'' ⊆ A'' := fun K' hK' ↦ by
    simp only [T'', nbcMaxRestrictImage, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hK'
    obtain ⟨H, hHT, rfl⟩ := hK'; exact mem_restrictCentral_iff.mpr ⟨H,
      (Finset.mem_erase.mp (hTsub hHT)).2, (nbc_mem_max_preMin ord hA hS hH₀S H hHT).choose, rfl⟩
  have hpre_eq : T''.image (restrictPreMin ord A H₀) = T := by
    ext H; simp only [T'', nbcMaxRestrictImage, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    exact ⟨fun ⟨_, ⟨J, hJ, hEq1⟩, hEq2⟩ ↦ by
        rw [← hEq2, ← hEq1, (nbc_mem_max_preMin ord hA hS hH₀S J hJ).choose_spec]; exact hJ,
      fun hH ↦ ⟨_, ⟨H, hH, rfl⟩, (nbc_mem_max_preMin ord hA hS hH₀S H hH).choose_spec⟩⟩
  rw [mem_nbcSets_iff]; refine ⟨hT''sub, fun C'' hC''A'' hC'' hB''sub ↦ ?_⟩
  let Kmin := @Finset.min' _ ord' C'' hC''.nonempty
  have hKmin_mem := Finset.min'_mem C'' hC''.nonempty
  let Hmin := restrictPreMin ord A H₀ Kmin
  let B := (brokenCircuit ord' hC''.nonempty).image (restrictPreMin ord A H₀)
  have hBsubT : B ⊆ T := by rw [← hpre_eq]; exact Finset.image_subset_image hB''sub
  have hHminA' := restrictPreMin_mem_erase ord A H₀ (hC''A'' hKmin_mem)
  have hHmin_lt_B : ∀ J ∈ B, ord.lt Hmin J := fun J hJB ↦ by
    obtain ⟨K', hK'B'', rfl⟩ := Finset.mem_image.mp hJB
    have hK'C'' := (Finset.erase_subset _ _) ((brokenCircuit_def ord' hC''.nonempty) ▸ hK'B'')
    exact (restrictOrder_lt_iff ord A H₀ (hC''A'' hKmin_mem) (hC''A'' hK'C'')).mp
      (lt_of_le_of_ne (@Finset.min'_le _ ord' C'' K' hK'C'')
        (Finset.mem_erase.mp ((brokenCircuit_def ord' hC''.nonempty) ▸ hK'B'')).1.symm)
  have hH₀_not_i : H₀ ∉ insert Hmin B := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨(Finset.mem_erase.mp hHminA').1.symm,
      fun h ↦ (Finset.mem_erase.mp (hTsub (hBsubT h))).1 rfl⟩
  have hdep_ins : ¬ LinearIndependent K (fun H : ↥(insert H₀ (insert Hmin B)) ↦ H.1.rep) := by
    rw [linearIndependent_insert_iff_restrictPoint hH₀_not_i]
    let fromC'' : ↥C'' → ↥(insert Hmin B) := fun K' ↦ ⟨restrictPreMin ord A H₀ K'.1,
      if hKm : K'.1 = Kmin then hKm ▸ Finset.mem_insert_self _ _
      else Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        ((brokenCircuit_def ord' hC''.nonempty).symm ▸ Finset.mem_erase.mpr ⟨hKm, K'.2⟩))⟩
    have hfrom_inj : Function.Injective fromC'' := fun K₁ K₂ heq ↦ Subtype.ext
      (restrictPreMin_injOn ord A H₀ (hC''A'' K₁.2) (hC''A'' K₂.2) (congrArg Subtype.val heq))
    intro hli_res; apply hC''.not_linearIndependent
    have hli' := hli_res.comp fromC'' hfrom_inj
    have hEq : (fun K' : ↥C'' ↦
        (restrictPoint (fun h ↦ hH₀_not_i (mem_of_eq h.symm (fromC'' K').2))).rep) =
        fun K' : ↥C'' ↦ K'.1.rep := by
      ext K' x; congr 2; exact restrictPoint_restrictPreMin_eq ord A H₀ (hC''A'' K'.2) _
    rw [Function.comp_def] at hli'; rw [← hEq]; exact hli'
  obtain ⟨C, hCsub, hC⟩ := exists_circuit_subset_of_not_linearIndependent hdep_ins
  have hHmin_C : Hmin ∈ C := by_contra fun hnot ↦ hC.not_linearIndependent
    ((linearIndependent_of_mem_nbcSets hS).comp (fun X : C ↦ ⟨X.1, by
      rcases Finset.mem_insert.mp (hCsub X.2) with h0 | hX'
      · exact h0 ▸ hH₀S
      · exact (Finset.mem_insert.mp hX').elim (fun h ↦ absurd (h ▸ X.2) hnot)
          (fun h ↦ (Finset.mem_erase.mp (hBsubT h)).2)⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : S ↦ z.1) h)))
  have hmin_C : C.min' hC.nonempty = Hmin :=
    le_antisymm (Finset.min'_le C Hmin hHmin_C) (Finset.le_min' C hC.nonempty Hmin fun X hX ↦ by
      rcases Finset.mem_insert.mp (hCsub hX) with h0 | hX'
      · rw [h0]; exact Finset.le_max' A Hmin (Finset.mem_erase.mp hHminA').2
      · exact (Finset.mem_insert.mp hX').elim (· ▸ le_rfl) (fun h ↦ (hHmin_lt_B X h).le))
  refine ((mem_nbcSets_iff ord).mp hS).2 C (hCsub.trans <| Finset.insert_subset_iff.mpr
    ⟨Finset.max'_mem A hA, Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp hHminA').2,
      (hBsubT.trans hTsub).trans (Finset.erase_subset _ _)⟩⟩) hC fun X hX ↦ ?_
  rw [brokenCircuit_def, hmin_C] at hX; obtain ⟨hXne, hXC⟩ := Finset.mem_erase.mp hX
  exact (Finset.mem_insert.mp (hCsub hXC)).elim (· ▸ hH₀S) fun hX' ↦
    (Finset.mem_insert.mp hX').elim (absurd · hXne) (fun h ↦ (Finset.mem_erase.mp (hBsubT h)).2)

private lemma nbcMaxEquivRestrict_invFun_mem {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) {A : Finset (ℙ K (Dual K V))} (hA : A.Nonempty)
    {T'' : Finset (ℙ K (Dual K ↥(hyperplane (@Finset.max' _ ord A hA))))}
    (hT'' : T'' ∈ nbcSets (restrictOrder ord A (@Finset.max' _ ord A hA))
      (restrictCentral A (@Finset.max' _ ord A hA))) :
    insert (@Finset.max' _ ord A hA)
      (T''.image (restrictPreMin ord A (@Finset.max' _ ord A hA))) ∈ nbcSets ord A := by classical
  let _ := ord
  let H₀ := A.max' hA; let A'' := restrictCentral A H₀; let ord' := restrictOrder ord A H₀
  obtain ⟨hT''sub, hT''nbc⟩ := (mem_nbcSets_iff ord').mp hT''
  let T := T''.image (restrictPreMin ord A H₀)
  have hTsubA' : T ⊆ A.erase H₀ := fun H hH ↦ let ⟨K', hK', hEq⟩ := Finset.mem_image.mp hH
    hEq ▸ restrictPreMin_mem_erase ord A H₀ (hT''sub hK')
  rw [mem_nbcSets_iff]
  refine ⟨Finset.insert_subset_iff.mpr ⟨A.max'_mem hA, hTsubA'.trans (Finset.erase_subset _ _)⟩,
    fun C hCA hC hBsub ↦ ?_⟩
  let Hmin := C.min' hC.nonempty; have hHmin_mem := Finset.min'_mem C hC.nonempty
  have hHmin_ne_H₀ : Hmin ≠ H₀ := fun heq ↦ by
    obtain ⟨H₁, hH₁C, h1ne⟩ : ∃ H₁ ∈ C, H₁ ≠ H₀ := by
      by_contra hnone; push Not at hnone
      have hcard := Finset.card_le_card (fun X hX ↦ Finset.mem_singleton.mpr (hnone X hX))
      rw [Finset.card_singleton] at hcard; have := hC.two_le_card; omega
    exact h1ne (le_antisymm (Finset.le_max' A H₁ (hCA hH₁C)) (heq ▸ Finset.min'_le C H₁ hH₁C))
  have hHmin_A' := Finset.mem_erase.mpr ⟨hHmin_ne_H₀, hCA hHmin_mem⟩
  let Kmin := restrictPoint hHmin_ne_H₀
  have hKmin_A'' : Kmin ∈ A'' := mem_restrictCentral_iff.mpr ⟨Hmin, hCA hHmin_mem, hHmin_ne_H₀, rfl⟩
  let B := (C.erase Hmin).erase H₀
  have hBT : B ⊆ T := fun X hX ↦ (Finset.mem_insert.mp
    (hBsub ((brokenCircuit_def ord hC.nonempty).symm ▸
      (Finset.mem_erase.mp hX).2))).resolve_left (Finset.mem_erase.mp hX).1
  have hpre_B : ∀ {H}, H ∈ B → ∃ K' ∈ T'', H = restrictPreMin ord A H₀ K' := fun {H} hHB ↦
    let ⟨K', hK'T'', hEq⟩ := Finset.mem_image.mp (hBT hHB); ⟨K', hK'T'', hEq.symm⟩
  let B'' := B.attach.image fun H ↦ restrictPoint (Finset.mem_erase.mp (hTsubA' (hBT H.2))).1
  have hB''sub : B'' ⊆ T'' := fun K' hK' ↦ by
    obtain ⟨H, -, rfl⟩ := Finset.mem_image.mp hK'; obtain ⟨K₁, hK1, hEq⟩ := hpre_B H.2
    rw [restrictPoint_of_eq_restrictPreMin ord A H₀ (hT''sub hK1) hEq _]; exact hK1
  have hKmin_not_B'' : Kmin ∉ B'' := fun hmem ↦ by
    obtain ⟨H, -, hHeq⟩ := Finset.mem_image.mp hmem; obtain ⟨K₁, hK1, hEq⟩ := hpre_B H.2
    have hEq' := restrictPoint_of_eq_restrictPreMin ord A H₀ (hT''sub hK1) hEq
      (Finset.mem_erase.mp (hTsubA' (hBT H.2))).1
    have hle : ord.le H.1 Hmin := by
      rw [hEq, hEq'.symm.trans hHeq]; exact restrictPreMin_le ord A H₀ hHmin_A' hHmin_ne_H₀
    have hHC := (Finset.mem_erase.mp H.2).2
    exact absurd (lt_of_le_of_ne (Finset.min'_le C H.1 (Finset.mem_erase.mp hHC).2)
      (Finset.mem_erase.mp hHC).1.symm) (not_lt_of_ge hle)
  have hH₀_not_i : H₀ ∉ insert Hmin B := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hHmin_ne_H₀.symm, fun h ↦ (Finset.mem_erase.mp (hTsubA' (hBT h))).1 rfl⟩
  have hdep_ins : ¬ LinearIndependent K (fun H : ↥(insert H₀ (insert Hmin B)) ↦ H.1.rep) :=
    fun hli ↦ hC.not_linearIndependent (hli.comp (fun H : C ↦ ⟨H.1,
      if hX0 : H.1 = H₀ then hX0 ▸ Finset.mem_insert_self _ _
      else if hXm : H.1 = Hmin then Finset.mem_insert_of_mem (hXm ▸ Finset.mem_insert_self _ _)
      else Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hX0, Finset.mem_erase.mpr ⟨hXm, H.2⟩⟩))⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(insert H₀ (insert Hmin B)) → _) h)))
  rw [linearIndependent_insert_iff_restrictPoint hH₀_not_i] at hdep_ins
  have hdep_C'' : ¬ LinearIndependent K (fun K' : ↥(insert Kmin B'') ↦ K'.1.rep) := by
    let toIns : ↥(insert Hmin B) → ↥(insert Kmin B'') := fun H ↦
      ⟨restrictPoint (fun h ↦ hH₀_not_i (mem_of_eq h.symm H.2)),
        if hHm : H.1 = Hmin then by simp [hHm, Kmin]
        else Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨H.1, (Finset.mem_insert.mp H.2).resolve_left hHm⟩, Finset.mem_attach _ _, rfl⟩)⟩
    have hinj : Function.Injective toIns := fun H₁ H₂ heq ↦ Subtype.ext <| by
      have hre : restrictPoint (fun h ↦ hH₀_not_i (mem_of_eq h.symm H₁.2)) =
          restrictPoint (fun h ↦ hH₀_not_i (mem_of_eq h.symm H₂.2)) := congrArg Subtype.val heq
      have hmk_absurd : ∀ {X Y : ↥(insert Hmin B)}, X.1 = Hmin → Y.1 ≠ Hmin →
          restrictPoint (fun h ↦ hH₀_not_i (mem_of_eq h.symm X.2)) =
            restrictPoint (fun h ↦ hH₀_not_i (mem_of_eq h.symm Y.2)) → False := by
        intro X Y hXm hYm hXY; have hYB := (Finset.mem_insert.mp Y.2).resolve_left hYm
        have hk : restrictPoint (fun h ↦ hH₀_not_i (mem_of_eq h.symm X.2)) = Kmin := by
          apply hyperplane_injective; rw [hyperplane_restrictPoint, hyperplane_restrictPoint, hXm]
        have he : restrictPoint (Finset.mem_erase.mp (hTsubA' (hBT hYB))).1 =
            restrictPoint (fun h ↦ hH₀_not_i (mem_of_eq h.symm Y.2)) := by
          apply hyperplane_injective; rw [hyperplane_restrictPoint]
        have hre' : Kmin = restrictPoint (Finset.mem_erase.mp (hTsubA' (hBT hYB))).1 :=
          hk.symm.trans (hXY.trans he.symm)
        exact hKmin_not_B'' (hre' ▸ Finset.mem_image.mpr ⟨⟨Y.1, hYB⟩, Finset.mem_attach _ _, rfl⟩)
      by_cases h1m : H₁.1 = Hmin <;> by_cases h2m : H₂.1 = Hmin
      · exact h1m.trans h2m.symm
      · exact absurd hre (fun h ↦ hmk_absurd h1m h2m h)
      · exact absurd hre.symm (fun h ↦ hmk_absurd h2m h1m h)
      · obtain ⟨K₁, hK1, hEq1⟩ := hpre_B ((Finset.mem_insert.mp H₁.2).resolve_left h1m)
        obtain ⟨K₂, hK2, hEq2⟩ := hpre_B ((Finset.mem_insert.mp H₂.2).resolve_left h2m)
        have e1 := restrictPoint_of_eq_restrictPreMin ord A H₀ (hT''sub hK1) hEq1
          (fun h ↦ hH₀_not_i (mem_of_eq h.symm H₁.2))
        have e2 := restrictPoint_of_eq_restrictPreMin ord A H₀ (hT''sub hK2) hEq2
          (fun h ↦ hH₀_not_i (mem_of_eq h.symm H₂.2))
        rw [hEq1, hEq2]; exact congrArg (restrictPreMin ord A H₀) (e1.symm.trans (hre.trans e2))
    exact fun hli_C'' ↦ hdep_ins (hli_C''.comp toIns hinj)
  obtain ⟨C'', hC''sub, hC''⟩ := exists_circuit_subset_of_not_linearIndependent hdep_C''
  have hKmin_C'' : Kmin ∈ C'' := by_contra fun hnot ↦ hC''.not_linearIndependent
    ((linearIndependent_of_mem_nbcSets hT'').comp (fun K' : C'' ↦ ⟨K'.1, hB''sub
      ((Finset.mem_insert.mp (hC''sub K'.2)).resolve_left (fun h ↦ hnot (h ▸ K'.2)))⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z : T'' ↦ z.1) h)))
  have hC''A'' := hC''sub.trans (Finset.insert_subset_iff.mpr ⟨hKmin_A'', hB''sub.trans hT''sub⟩)
  have hmin_C'' : @Finset.min' _ ord' C'' hC''.nonempty = Kmin :=
    le_antisymm (@Finset.min'_le _ ord' C'' Kmin hKmin_C'') (@Finset.le_min' _ ord' C''
      hC''.nonempty Kmin fun K' hK' ↦ (Finset.mem_insert.mp (hC''sub hK')).elim (· ▸ le_rfl)
      fun hK'B'' ↦ by
        obtain ⟨H, -, rfl⟩ := Finset.mem_image.mp hK'B''; obtain ⟨K₁, hK1, hEq⟩ := hpre_B H.2
        have e1 := restrictPoint_of_eq_restrictPreMin ord A H₀ (hT''sub hK1) hEq
          (Finset.mem_erase.mp (hTsubA' (hBT H.2))).1
        have hHC := (Finset.mem_erase.mp H.2).2
        have hpre_lt : ord.lt (restrictPreMin ord A H₀ Kmin) (restrictPreMin ord A H₀
            (restrictPoint (Finset.mem_erase.mp (hTsubA' (hBT H.2))).1)) := by
          rw [e1, ← hEq]; exact lt_of_le_of_lt (restrictPreMin_le ord A H₀ hHmin_A' hHmin_ne_H₀)
            (lt_of_le_of_ne (Finset.min'_le C H.1 (Finset.mem_erase.mp hHC).2)
              (Finset.mem_erase.mp hHC).1.symm)
        exact ((restrictOrder_lt_iff ord A H₀ hKmin_A'' (hC''A'' hK')).mpr hpre_lt).le)
  refine hT''nbc C'' hC''A'' hC'' fun K' hK' ↦ ?_
  rw [brokenCircuit_def, hmin_C''] at hK'; obtain ⟨hK'ne, hK'C''⟩ := Finset.mem_erase.mp hK'
  exact hB''sub ((Finset.mem_insert.mp (hC''sub hK'C'')).resolve_left hK'ne)

private noncomputable def nbcMaxEquivRestrict {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) {A : Finset (ℙ K (Dual K V))} (hA : A.Nonempty) :
    let H₀ := @Finset.max' _ ord A hA
    {S : nbcSets ord A // H₀ ∈ S.1} ≃
      nbcSets (restrictOrder ord A H₀) (restrictCentral A H₀) := by classical
  intro H₀; let _ := ord
  refine
    { toFun := fun S ↦ ⟨nbcMaxRestrictImage ord hA S.1.2 S.2,
        nbcMaxEquivRestrict_toFun_mem ord hA S.1.2 S.2⟩
      invFun := fun T'' ↦ ⟨⟨insert H₀ (T''.1.image (restrictPreMin ord A H₀)),
        nbcMaxEquivRestrict_invFun_mem ord hA T''.2⟩, Finset.mem_insert_self _ _⟩
      left_inv := fun ⟨⟨S, hS⟩, hH₀S⟩ ↦ Subtype.ext <| Subtype.ext <| by
        ext H; simp only [nbcMaxRestrictImage, Finset.mem_insert, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨fun h ↦ h.elim (· ▸ hH₀S) (fun ⟨_, ⟨J, hJ, hEq1⟩, hEq2⟩ ↦ by
            rw [← hEq2, ← hEq1, (nbc_mem_max_preMin ord hA hS hH₀S J hJ).choose_spec]
            exact (Finset.mem_erase.mp hJ).2),
          fun hHS ↦ if hH₀ : H = H₀ then Or.inl hH₀ else
            let hHE := Finset.mem_erase.mpr ⟨hH₀, hHS⟩
            Or.inr ⟨restrictPoint (nbc_mem_max_preMin ord hA hS hH₀S H hHE).choose,
              ⟨H, hHE, rfl⟩, (nbc_mem_max_preMin ord hA hS hH₀S H hHE).choose_spec⟩⟩
      right_inv := fun ⟨T'', hT''⟩ ↦ Subtype.ext <| by
        have hT''sub := ((mem_nbcSets_iff (restrictOrder ord A H₀)).mp hT'').1
        ext K'; simp only [nbcMaxRestrictImage, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Finset.mem_erase, Finset.mem_insert]
        refine ⟨?_, fun hK' ↦ ?_⟩
        · rintro ⟨H, ⟨hHne, hHor⟩, rfl⟩; rcases hHor with rfl | ⟨K₁, hK₁T'', rfl⟩
          · exact absurd rfl hHne
          · rw [restrictPoint_restrictPreMin_eq ord A H₀ (hT''sub hK₁T'')]; exact hK₁T''
        · obtain ⟨hk0, _⟩ := restrictPoint_restrictPreMin ord A H₀ (hT''sub hK')
          exact ⟨restrictPreMin ord A H₀ K', ⟨hk0, Or.inr ⟨K', hK', rfl⟩⟩,
            restrictPoint_restrictPreMin_eq ord A H₀ (hT''sub hK') _⟩ }

private lemma card_nbcSets_eq_add_restrictCentral {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (ord : LinearOrder (ℙ K (Dual K V))) {A : Finset (ℙ K (Dual K V))}
    (hA : A.Nonempty) :
    let H₀ := @Finset.max' _ ord A hA
    (nbcSets ord A).card = (nbcSets ord (@Finset.erase _ ord.toDecidableEq A H₀)).card +
      (nbcSets (restrictOrder ord A H₀) (restrictCentral A H₀)).card := by classical
  intro H₀; let _ := ord
  rw [show (nbcSets ord A).card = ((nbcSets ord A).filter (fun S ↦ H₀ ∉ S)).card +
      ((nbcSets ord A).filter (fun S ↦ H₀ ∈ S)).card by
    rw [add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm,
    nbcSets_filter_not_mem_max ord hA]; congr 1
  rw [← Fintype.card_coe ((nbcSets ord A).filter (fun S ↦ H₀ ∈ S)),
    ← Fintype.card_coe (nbcSets (restrictOrder ord A H₀) (restrictCentral A H₀))]
  refine Fintype.card_congr ((Equiv.ofBijective
    (fun S : ↥((nbcSets ord A).filter (fun S ↦ H₀ ∈ S)) ↦
      ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩, (Finset.mem_filter.mp S.2).2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h), fun ⟨⟨S, hS⟩, hH⟩ ↦
      ⟨⟨S, Finset.mem_filter.mpr ⟨hS, hH⟩⟩, rfl⟩⟩).trans (nbcMaxEquivRestrict ord hA))

private lemma nbc_eval_erase_max_eq_zero [Field K] [Infinite K] {V : Type*} [AddCommGroup V]
    [Module K V] (ord : LinearOrder (ℙ K (Dual K V))) {A : Finset (ℙ K (Dual K V))}
    (hAne : A.Nonempty) (c : nbcSets ord A → K)
    (hsum : ∑ S : nbcSets ord A, c S • aomotoGen A S.1 = 0) :
    let H₀ := @Finset.max' _ ord A hAne; let A' := @Finset.erase _ ord.toDecidableEq A H₀
    ∀ y₀ : centralComplement (restrictCentral A H₀),
      ∑ S ∈ Finset.univ.filter (fun S : nbcSets ord A ↦ H₀ ∈ S.1),
        c S * aomotoGen A' (S.1.erase H₀)
          ⟨y₀.1.1, mem_centralComplement_erase_of_restrictCentral y₀.2⟩ = 0 := by classical
  let _ := ord; intro H₀ A' y₀
  let filt₁ := Finset.univ.filter (fun S : nbcSets ord A ↦ H₀ ∉ S.1)
  let filt₂ := Finset.univ.filter (fun S : nbcSets ord A ↦ H₀ ∈ S.1)
  let x₀ := y₀.1.1; have hx₀0 : H₀.rep x₀ = 0 := mem_hyperplane_iff_rep.mp y₀.1.2
  have hx₀A' := mem_centralComplement_erase_of_restrictCentral y₀.2
  obtain ⟨w, hw⟩ := exists_eval_ne_zero H₀
  let L : ℙ K (Dual K V) → Polynomial K :=
    fun J ↦ Polynomial.C (J.rep x₀) + Polynomial.C (J.rep w) * Polynomial.X
  let R : Polynomial K := (Polynomial.C (H₀.rep w) * Polynomial.X) *
    (∑ S ∈ filt₁, Polynomial.C (c S) * ∏ J ∈ A' \ S.1, L J) +
    (∑ S ∈ filt₂, Polynomial.C (c S) * ∏ J ∈ A' \ (S.1.erase H₀), L J)
  let bad : Finset K := A.image fun J ↦ -(J.rep x₀) / J.rep w
  have hroot : ∀ t ∈ (Set.univ \ (bad : Set K)), Polynomial.IsRoot R t := fun t ht ↦ by
    have hcomp := add_smul_mem_centralComplement hx₀A' hw t ht.2
    have hcomp' := centralComplement_mono (Finset.erase_subset H₀ A) hcomp
    have h1 := poly_sum_sdiff_eval filt₁ c (fun S ↦ S.1) (fun S hS ↦
      Finset.subset_erase.mpr ⟨((mem_nbcSets_iff ord).mp S.2).1, (Finset.mem_filter.mp hS).2⟩)
      x₀ w t hcomp'
    simp_rw [show ∀ S : nbcSets ord A, aomotoGen (A.erase H₀) S.1 ⟨x₀ + t • w, hcomp'⟩ =
      aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩ from fun S ↦ by rw [aomotoGen_apply, aomotoGen_apply]]
      at h1
    have h2 := poly_sum_sdiff_eval filt₂ c (fun S ↦ S.1.erase H₀)
      (fun S _ ↦ Finset.erase_subset_erase H₀ ((mem_nbcSets_iff ord).mp S.2).1) x₀ w t hcomp'
    have hsum2 : ∑ S ∈ filt₂, c S * aomotoGen A' (S.1.erase H₀) ⟨x₀ + t • w, hcomp'⟩ =
        H₀.rep (x₀ + t • w) * ∑ S ∈ filt₂, c S * aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hEr : H₀.rep (x₀ + t • w) * aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩ =
          aomotoGen A' (S.1.erase H₀) ⟨x₀ + t • w, hcomp'⟩ := by
        rw [aomotoGen_apply, aomotoGen_apply,
          ← Finset.mul_prod_erase S.1 _ (Finset.mem_filter.mp hS).2, ← mul_assoc,
          mul_inv_cancel₀ (rep_ne_zero_of_mem_centralComplement (Finset.max'_mem A hAne) hcomp),
          one_mul]
      rw [← hEr]; ring
    have hsplit : (∑ S ∈ filt₁, c S * aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩) +
        (∑ S ∈ filt₂, c S * aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩) = 0 := by
      have h0 := congrFun hsum ⟨x₀ + t • w, hcomp⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : nbcSets ord A ↦ H₀ ∉ S.1)] at h0; simpa [filt₁, filt₂] using h0
    have hLt : (Polynomial.C (H₀.rep w) * Polynomial.X).eval t = H₀.rep (x₀ + t • w) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_add, map_smul,
        smul_eq_mul, hx₀0, zero_add]; ring
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, h1, h2, hsum2, hLt]
    calc H₀.rep (x₀ + t • w) * ((∏ J ∈ A', J.rep (x₀ + t • w)) *
            ∑ S ∈ filt₁, c S * aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩) +
          (∏ J ∈ A', J.rep (x₀ + t • w)) * (H₀.rep (x₀ + t • w) *
            ∑ S ∈ filt₂, c S * aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩)
        = (H₀.rep (x₀ + t • w) * ∏ J ∈ A', J.rep (x₀ + t • w)) *
            ((∑ S ∈ filt₁, c S * aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩) +
             (∑ S ∈ filt₂, c S * aomotoGen A S.1 ⟨x₀ + t • w, hcomp⟩)) := by ring
      _ = 0 := by rw [hsplit, mul_zero]
  have h0 := congrArg (Polynomial.eval 0) (Polynomial.eq_zero_of_infinite_isRoot R
    ((Set.infinite_univ.sdiff bad.finite_toSet).mono hroot))
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
    mul_zero, zero_mul, zero_add, poly_sum_sdiff_eval filt₂ c (fun S ↦ S.1.erase H₀)
      (fun S _ ↦ Finset.erase_subset_erase H₀ ((mem_nbcSets_iff ord).mp S.2).1) x₀ w 0
      (by simpa using hx₀A')] at h0
  simp only [zero_smul, add_zero, Polynomial.eval_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun J hJ ↦
    rep_ne_zero_of_mem_centralComplement hJ hx₀A')

private lemma nbc_coeff_max_eq_zero [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (ord : LinearOrder (ℙ K (Dual K V))) {A : Finset (ℙ K (Dual K V))}
    (hAne : A.Nonempty)
    (ih'' : LinearIndependent K (fun T'' : nbcSets (restrictOrder ord A (@Finset.max' _ ord A hAne))
      (restrictCentral A (@Finset.max' _ ord A hAne)) ↦
        aomotoGen (restrictCentral A (@Finset.max' _ ord A hAne)) T''.1))
    (c : nbcSets ord A → K)
    (hy_zero : ∀ y₀ : centralComplement (restrictCentral A (@Finset.max' _ ord A hAne)),
      ∑ S ∈ Finset.univ.filter (fun S : nbcSets ord A ↦ @Finset.max' _ ord A hAne ∈ S.1),
        c S * aomotoGen (@Finset.erase _ ord.toDecidableEq A (@Finset.max' _ ord A hAne))
          (S.1.erase (@Finset.max' _ ord A hAne))
          ⟨y₀.1.1, mem_centralComplement_erase_of_restrictCentral y₀.2⟩ = 0) :
    ∀ S : nbcSets ord A, @Finset.max' _ ord A hAne ∈ S.1 → c S = 0 := by classical
  let _ := ord; let H₀ := A.max' hAne; let A' := A.erase H₀
  let A'' := restrictCentral A H₀; let ord' := restrictOrder ord A H₀
  have hscale_H : ∀ H : A', ∃ u : Kˣ, ∀ y : ↥(hyperplane H₀),
      (u : K) * H.1.rep y.1 = (restrictPoint (Finset.mem_erase.mp H.2).1).rep y := fun H ↦
    let ⟨hnz, hmk⟩ := restrictPoint_eq_mk (Finset.mem_erase.mp H.2).1
    let ⟨u, hu⟩ :=
      Projectivization.exists_smul_eq_mk_rep K (H.1.rep.comp (hyperplane H₀).subtype) hnz
    ⟨u, fun y ↦ by simpa [hmk, Units.smul_def, smul_eq_mul] using LinearMap.congr_fun hu y⟩
  choose u_H hu_H using hscale_H; let eMax := nbcMaxEquivRestrict ord hAne
  let d : nbcSets ord' A'' → K := fun T'' ↦ c (eMax.symm T'').1 *
    ∏ K' ∈ T''.1, if hK' : K' ∈ A'' then
      (u_H ⟨restrictPreMin ord A H₀ K', restrictPreMin_mem_erase ord A H₀ hK'⟩ : K) else 1
  have hdsum : ∑ T'' : nbcSets ord' A'', d T'' • aomotoGen A'' T''.1 = 0 := by
    ext y₀; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    let eFilt : Finset.univ.filter (fun S : nbcSets ord A ↦ H₀ ∈ S.1) ≃
        {S : nbcSets ord A // H₀ ∈ S.1} :=
      Equiv.ofBijective (fun S ↦ ⟨S.1, (Finset.mem_filter.mp S.2).2⟩)
        ⟨fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {S : nbcSets ord A // H₀ ∈ S.1} →
          nbcSets ord A) h),
          fun S ↦ ⟨⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩⟩, rfl⟩⟩
    have hfilt_eq : (∑ S ∈ Finset.univ.filter (fun S : nbcSets ord A ↦ H₀ ∈ S.1),
        c S * aomotoGen A' (S.1.erase H₀)
          ⟨y₀.1.1, mem_centralComplement_erase_of_restrictCentral y₀.2⟩) =
        ∑ S : {S : nbcSets ord A // H₀ ∈ S.1}, c S.1 * aomotoGen A' (S.1.1.erase H₀)
          ⟨y₀.1.1, mem_centralComplement_erase_of_restrictCentral y₀.2⟩ := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter _)]
      exact Fintype.sum_equiv eFilt _ _ fun _ ↦ rfl
    have hbij := (Equiv.sum_comp eMax.symm fun S : {S : nbcSets ord A // H₀ ∈ S.1} ↦
      c S.1 * aomotoGen A' (S.1.1.erase H₀)
        ⟨y₀.1.1, mem_centralComplement_erase_of_restrictCentral y₀.2⟩).symm
    rw [← hfilt_eq, hy_zero y₀] at hbij
    refine (Finset.sum_congr rfl fun T'' _ ↦ ?_).trans hbij.symm
    have hT''sub := ((mem_nbcSets_iff ord').mp T''.2).1
    have hEr : (eMax.symm T'').1.1.erase H₀ = T''.1.image (restrictPreMin ord A H₀) := by
      change (insert H₀ (T''.1.image (restrictPreMin ord A H₀))).erase H₀ = _
      exact Finset.erase_insert fun hm ↦ let ⟨K', hK', hEq⟩ := Finset.mem_image.mp hm
        (Finset.mem_erase.mp (hEq ▸ restrictPreMin_mem_erase ord A H₀ (hT''sub hK'))).1 rfl
    have hprod_eq : aomotoGen A' ((eMax.symm T'').1.1.erase H₀)
        ⟨y₀.1.1, mem_centralComplement_erase_of_restrictCentral y₀.2⟩ =
        (∏ K' ∈ T''.1, if hK' : K' ∈ A'' then (u_H ⟨restrictPreMin ord A H₀ K',
          restrictPreMin_mem_erase ord A H₀ hK'⟩ : K) else 1) * aomotoGen A'' T''.1 y₀ := by
      rw [hEr, aomotoGen_apply, aomotoGen_apply, Finset.prod_image
        (fun K₁ h₁ K₂ h₂ heq ↦ restrictPreMin_injOn ord A H₀ (hT''sub h₁) (hT''sub h₂) heq),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun K' hK' ↦ ?_
      have hKA'' := hT''sub hK'; rw [dite_eq_left hKA'']
      have hu := hu_H ⟨restrictPreMin ord A H₀ K', restrictPreMin_mem_erase ord A H₀ hKA''⟩ y₀.1
      rw [show (restrictPoint (Finset.mem_erase.mp
          (restrictPreMin_mem_erase ord A H₀ hKA'')).1).rep y₀.1 = K'.rep y₀.1 by
        congr 2; exact restrictPoint_restrictPreMin_eq ord A H₀ hKA'' _] at hu
      have hrep : (restrictPreMin ord A H₀ K').rep y₀.1.1 =
          (u_H ⟨restrictPreMin ord A H₀ K', restrictPreMin_mem_erase ord A H₀ hKA''⟩ : K)⁻¹ *
            K'.rep y₀.1 := (eq_inv_mul_iff_mul_eq₀ (Units.ne_zero _)).mpr hu
      change ((restrictPreMin ord A H₀ K').rep y₀.1.1)⁻¹ = _; rw [hrep, mul_inv, inv_inv]
    rw [hprod_eq]; dsimp only [d]; ring
  have hd0 := Fintype.linearIndependent_iff.mp ih'' d hdsum
  intro S hHS; let T'' := eMax ⟨S, hHS⟩
  have hSeq : (eMax.symm T'').1 = S := congrArg Subtype.val (eMax.left_inv ⟨S, hHS⟩)
  have hnz : (∏ K' ∈ T''.1, if hK' : K' ∈ A'' then (u_H ⟨restrictPreMin ord A H₀ K',
      restrictPreMin_mem_erase ord A H₀ hK'⟩ : K) else 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun K' _ ↦ by
      by_cases hK' : K' ∈ A''
      · rw [dite_eq_left hK']; exact Units.ne_zero _
      · rw [dite_eq_right hK']; exact one_ne_zero
  have h0 := hd0 T''; dsimp only [d] at h0; rw [hSeq] at h0
  exact (mul_eq_zero.mp h0).resolve_right hnz

private lemma nbc_eval_not_max_eq_zero [Field K] [Infinite K] {V : Type*} [AddCommGroup V]
    [Module K V] (ord : LinearOrder (ℙ K (Dual K V))) {A : Finset (ℙ K (Dual K V))}
    (hAne : A.Nonempty) (c : nbcSets ord A → K)
    (hsum : ∑ S : nbcSets ord A, c S • aomotoGen A S.1 = 0)
    (hc_max : ∀ S : nbcSets ord A, @Finset.max' _ ord A hAne ∈ S.1 → c S = 0) :
    let H₀ := @Finset.max' _ ord A hAne; let A' := @Finset.erase _ ord.toDecidableEq A H₀
    ∀ x₀ : centralComplement A',
      ∑ S ∈ Finset.univ.filter (fun S : nbcSets ord A ↦ H₀ ∉ S.1),
        c S * aomotoGen A' S.1 x₀ = 0 := by classical
  let _ := ord; intro H₀ A' x₀
  let filt₁ := Finset.univ.filter (fun S : nbcSets ord A ↦ H₀ ∉ S.1)
  obtain ⟨w, hw⟩ := exists_eval_ne_zero H₀
  let R' : Polynomial K := ∑ S ∈ filt₁, Polynomial.C (c S) * ∏ J ∈ A' \ S.1,
    (Polynomial.C (J.rep x₀.1) + Polynomial.C (J.rep w) * Polynomial.X)
  let bad : Finset K := A.image fun J ↦ -(J.rep x₀.1) / J.rep w
  have hroot : ∀ t ∈ (Set.univ \ (bad : Set K)), Polynomial.IsRoot R' t := fun t ht ↦ by
    have hcomp := add_smul_mem_centralComplement x₀.2 hw t ht.2
    rw [Polynomial.IsRoot, poly_sum_sdiff_eval filt₁ c (fun S ↦ S.1) (fun S hS ↦
      Finset.subset_erase.mpr ⟨((mem_nbcSets_iff ord).mp S.2).1, (Finset.mem_filter.mp hS).2⟩)
      x₀.1 w t (centralComplement_mono (Finset.erase_subset H₀ A) hcomp)]
    have h0 := congrFun hsum ⟨x₀.1 + t • w, hcomp⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have h2 : ∑ S ∈ Finset.univ.filter (fun S : nbcSets ord A ↦ ¬ H₀ ∉ S.1),
        c S * aomotoGen A S.1 ⟨x₀.1 + t • w, hcomp⟩ = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        rw [hc_max S (not_not.mp (Finset.mem_filter.mp hS).2), zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : nbcSets ord A ↦ H₀ ∉ S.1),
      h2, add_zero] at h0
    simp_rw [show ∀ S : nbcSets ord A,
      aomotoGen (A.erase H₀) S.1 ⟨x₀.1 + t • w, centralComplement_mono (Finset.erase_subset H₀ A)
        hcomp⟩ = aomotoGen A S.1 ⟨x₀.1 + t • w, hcomp⟩ from
      fun S ↦ by rw [aomotoGen_apply, aomotoGen_apply]]
    change _ * (∑ S ∈ filt₁, c S * aomotoGen A S.1 ⟨x₀.1 + t • w, hcomp⟩) = 0; rw [h0, mul_zero]
  have h0 := congrArg (Polynomial.eval 0) (Polynomial.eq_zero_of_infinite_isRoot R'
    ((Set.infinite_univ.sdiff bad.finite_toSet).mono hroot))
  rw [poly_sum_sdiff_eval filt₁ c (fun S ↦ S.1) (fun S hS ↦ Finset.subset_erase.mpr
    ⟨((mem_nbcSets_iff ord).mp S.2).1, (Finset.mem_filter.mp hS).2⟩) x₀.1 w 0 (by simp)] at h0
  simp only [zero_smul, add_zero, Polynomial.eval_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun J hJ ↦
    rep_ne_zero_of_mem_centralComplement hJ x₀.2)

/-- **NBC linear independence**: over any infinite field `K`, the NBC reciprocal products
`{aomotoGen A S | S ∈ nbcSets ord A}` are linearly independent in `centralComplement A → K`. -/
theorem linearIndependent_aomotoGen_nbcSets [Field K] [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) :
    LinearIndependent K (fun S : nbcSets ord A ↦ aomotoGen A S.1) := by classical
  suffices h : ∀ n : ℕ, ∀ (V : Type _) [AddCommGroup V] [Module K V]
      (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))),
      A.card ≤ n → LinearIndependent K (fun S : nbcSets ord A ↦ aomotoGen A S.1) from
    h A.card V ord A le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ ord A hcard
    by_cases hA : A = ∅
    · subst hA
      have : Unique (nbcSets ord ∅) :=
        { default := ⟨∅, by simp⟩, uniq := fun S ↦ Subtype.ext (by simpa using S.2) }
      rw [linearIndependent_unique_iff]; intro h0; have hv := congrFun h0 ⟨0, by simp⟩
      have hdef : (default : nbcSets ord ∅).1 = ∅ := by simpa using (default : nbcSets ord ∅).2
      simp [hdef] at hv
    · have hAne := Finset.nonempty_iff_ne_empty.mpr hA
      let _ := ord; let H₀ := A.max' hAne; let A' := A.erase H₀
      let A'' := restrictCentral A H₀; let ord' := restrictOrder ord A H₀
      have hA'card := Finset.card_erase_lt_of_mem (Finset.max'_mem A hAne)
      have hA''card : A''.card < A.card := (card_restrictCentral_le_sub_one
        (Finset.max'_mem A hAne)).trans_lt (Nat.sub_lt (Finset.card_pos.mpr hAne) zero_lt_one)
      have ih' := ih A'.card (lt_of_lt_of_le hA'card hcard) V ord A' le_rfl
      have ih'' := ih A''.card (lt_of_lt_of_le hA''card hcard) ↥(hyperplane H₀) ord' A'' le_rfl
      rw [Fintype.linearIndependent_iff]; intro c hsum
      let filt₁ := Finset.univ.filter (fun S : nbcSets ord A ↦ H₀ ∉ S.1)
      have hc_max := nbc_coeff_max_eq_zero ord hAne ih'' c
        (nbc_eval_erase_max_eq_zero ord hAne c hsum)
      have hx'_zero := nbc_eval_not_max_eq_zero ord hAne c hsum hc_max
      let eNot : filt₁ ≃ nbcSets ord A' := Equiv.ofBijective
        (fun S ↦ ⟨S.1.1, (nbcSets_filter_not_mem_max ord hAne).symm ▸
          Finset.mem_filter.mpr ⟨S.1.2, (Finset.mem_filter.mp S.2).2⟩⟩)
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : nbcSets ord A' ↦ z.1) h)),
          fun ⟨S, hS⟩ ↦ by
            obtain ⟨hSA, hHnS⟩ := Finset.mem_filter.mp
              ((nbcSets_filter_not_mem_max ord hAne).symm ▸ hS)
            exact ⟨⟨⟨S, hSA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHnS⟩⟩, rfl⟩⟩
      let d' : nbcSets ord A' → K := fun S' ↦ c (eNot.symm S').1
      have hd'sum : ∑ S' : nbcSets ord A', d' S' • aomotoGen A' S'.1 = 0 := by
        ext x₀; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have heq : (∑ S' : nbcSets ord A', d' S' * aomotoGen A' S'.1 x₀) =
            ∑ S ∈ filt₁, c S * aomotoGen A' S.1 x₀ := by
          rw [← Finset.sum_coe_sort filt₁]
          exact Fintype.sum_equiv eNot.symm _ _ fun S' ↦ by
            have hval : (eNot.symm S').1.1 = S'.1 := congrArg Subtype.val (eNot.apply_symm_apply S')
            dsimp only [d']; congr 2; ext y; simp [hval]
        rw [heq, hx'_zero x₀]
      have hd'0 := Fintype.linearIndependent_iff.mp ih' d' hd'sum
      intro S; if hHS : H₀ ∈ S.1 then exact hc_max S hHS else
        simpa [d'] using hd'0 (eNot ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHS⟩⟩)

/-- **NBC dimension formula**: over any infinite field `K`, `Module.finrank K (aomotoSpace A)`
equals `(nbcSets ord A).card` for every linear ordering `ord`. -/
theorem finrank_aomotoSpace_eq_card_nbcSets [Field K] [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) :
    Module.finrank K (aomotoSpace A) = (nbcSets ord A).card := by
  have hsp := span_aomotoGen_nbcSets_eq_aomotoSpace ord A
  rw [show (aomotoGen A '' (nbcSets ord A : Set (Finset (ℙ K (Dual K V))))) =
      Set.range (fun S : nbcSets ord A ↦ aomotoGen A S.1) by ext f; simp] at hsp
  have hfr := finrank_span_eq_card (linearIndependent_aomotoGen_nbcSets ord A)
  rw [hsp] at hfr; rwa [Fintype.card_coe] at hfr

/-- Over any linearly ordered field `K`, the number of NBC subsets of `A` equals the number of
chambers of `A` (independent of `ord`). -/
theorem card_nbcSets_eq_card_chamber [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))) :
    (nbcSets ord A).card = Fintype.card (Chamber A) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (V : Type _) [AddCommGroup V] [Module K V]
      (ord : LinearOrder (ℙ K (Dual K V))) (A : Finset (ℙ K (Dual K V))),
      A.card ≤ n → (nbcSets ord A).card = Fintype.card (Chamber A) from
    h A.card V ord A le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ ord A hcard; by_cases hA : A = ∅
    · subst hA; rw [nbcSets_empty, Finset.card_singleton, card_chamber_empty]
    · have hAne := Finset.nonempty_iff_ne_empty.mpr hA
      let _ := ord; let H₀ := A.max' hAne; let A' := A.erase H₀
      let A'' := restrictCentral A H₀; let ord' := restrictOrder ord A H₀
      have hA'card := Finset.card_erase_lt_of_mem (Finset.max'_mem A hAne)
      have hA''card : A''.card < A.card := (card_restrictCentral_le_sub_one
        (Finset.max'_mem A hAne)).trans_lt (Nat.sub_lt (Finset.card_pos.mpr hAne) zero_lt_one)
      rw [card_nbcSets_eq_add_restrictCentral ord hAne]
      change (nbcSets ord A').card + (nbcSets ord' A'').card = Fintype.card (Chamber A)
      rw [ih A'.card (lt_of_lt_of_le hA'card hcard) V ord A' le_rfl,
        ih A''.card (lt_of_lt_of_le hA''card hcard) ↥(hyperplane H₀) ord' A'' le_rfl]
      exact (card_chamber_eq_add_restrictCentral (Finset.max'_mem A hAne)).symm

/-- **Orlik–Terao Dimension Theorem**: for every finite central hyperplane arrangement `A` in an
arbitrary vector space `V` over a linearly ordered field `K`, the dimension of the Aomoto space
`aomotoSpace A` equals the number of chambers `Fintype.card (Chamber A)`. -/
theorem finrank_aomotoSpace_eq_card_chamber [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {V : Type*} [AddCommGroup V] [Module K V] (A : Finset (ℙ K (Dual K V))) :
    Module.finrank K (aomotoSpace A) = Fintype.card (Chamber A) := by classical
  let ord : LinearOrder (ℙ K (Dual K V)) := linearOrderOfSTO WellOrderingRel
  rw [finrank_aomotoSpace_eq_card_nbcSets ord A, card_nbcSets_eq_card_chamber ord A]
end OrlikTerao
/-! ### 2. Non-vacuity and sharpness witnesses -/
section Witnesses
variable (K : Type*) [Field K]
/-- Witness: the empty arrangement has `finrank = 1 = Fintype.card (Chamber ∅)`. -/
theorem finrank_aomotoSpace_empty [LinearOrder K] [IsStrictOrderedRing K]
    {V : Type*} [AddCommGroup V] [Module K V] :
    Module.finrank K (aomotoSpace (∅ : Finset (ℙ K (Dual K V)))) = 1 ∧
      Fintype.card (Chamber (∅ : Finset (ℙ K (Dual K V)))) = 1 :=
  ⟨(finrank_aomotoSpace_eq_card_chamber (K := K) ∅).trans card_chamber_empty, card_chamber_empty⟩

/-- Witness: a singleton `{H}` has `finrank = 2 = Fintype.card (Chamber {H})`. -/
theorem finrank_aomotoSpace_singleton [LinearOrder K] [IsStrictOrderedRing K]
    {V : Type*} [AddCommGroup V] [Module K V] (H : ℙ K (Dual K V)) :
    Module.finrank K (aomotoSpace ({H} : Finset (ℙ K (Dual K V)))) = 2 ∧
      Fintype.card (Chamber ({H} : Finset (ℙ K (Dual K V)))) = 2 :=
  ⟨(finrank_aomotoSpace_eq_card_chamber (K := K) {H}).trans (card_chamber_singleton H),
    card_chamber_singleton H⟩

private def threeLineForm : Fin 3 → Dual K (Fin 2 → K)
  | 0 => LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 0
  | 1 => LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 1
  | 2 => LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 0 +
      LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 1

private lemma threeLineForm_ne_zero (i : Fin 3) : threeLineForm K i ≠ 0 := fun h ↦ by
  have h0 := LinearMap.congr_fun h ![1, 0]; have h1 := LinearMap.congr_fun h ![0, 1]
  fin_cases i <;> simp [threeLineForm] at h0 h1

private def threeLinePoint (i : Fin 3) : ℙ K (Dual K (Fin 2 → K)) :=
  Projectivization.mk K (threeLineForm K i) (threeLineForm_ne_zero K i)

private lemma threeLinePoint_injective : Function.Injective (threeLinePoint K) := by
  intro i j heq; obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
  have h0 := LinearMap.congr_fun hc ![1, 0]; have h1 := LinearMap.congr_fun hc ![0, 1]
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [threeLineForm, LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply,
      LinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, mul_one, mul_zero, add_zero, zero_add] at h0 h1 <;>
    first | rfl | exact absurd h0.symm one_ne_zero | exact absurd h1.symm one_ne_zero |
      exact absurd (h0.symm.trans h1) one_ne_zero | exact absurd (h0.symm.trans h1) zero_ne_one

/-- Concrete rank-2 three-line arrangement `{x₀ = 0, x₁ = 0, x₀ + x₁ = 0}` in `Fin 2 → K`. -/
noncomputable def threeLineArrangement : Finset (ℙ K (Dual K (Fin 2 → K))) := by
  classical exact Finset.univ.image (threeLinePoint K)

@[simp] theorem card_threeLineArrangement : (threeLineArrangement K).card = 3 := by classical
  rw [threeLineArrangement, Finset.card_image_of_injective _ (threeLinePoint_injective K),
    Finset.card_univ, Fintype.card_fin]

theorem isEssentialCentral_threeLineArrangement :
    IsEssentialCentral (threeLineArrangement K) := by classical
  rw [isEssentialCentral_def]; ext x
  simp only [mem_center_iff, Submodule.mem_bot, threeLineArrangement, Finset.mem_image,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ ?_, fun hx _ ↦ hx ▸ Submodule.zero_mem _⟩
  have h0 := h 0; have h1 := h 1
  simp only [threeLinePoint, hyperplane_mk, LinearMap.mem_ker, threeLineForm] at h0 h1
  ext i; fin_cases i <;> [simpa using h0; simpa using h1]

@[simp] theorem rank_threeLineArrangement : rank (threeLineArrangement K) = 2 := by
  simpa [Module.finrank_fin_fun] using
    (isEssentialCentral_iff_rank_eq _).mp (isEssentialCentral_threeLineArrangement K)

private lemma erase_threeLinePoint [DecidableEq (ℙ K (Dual K (Fin 2 → K)))]
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (threeLineArrangement K).erase (threeLinePoint K i) =
      {threeLinePoint K j, threeLinePoint K k} := by
  ext X; simp only [threeLineArrangement, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hne, m, hm⟩ ↦ ?_, fun hX ↦ hX.elim
    (fun h ↦ ⟨h ▸ (threeLinePoint_injective K).ne hij.symm, j, h.symm⟩)
    (fun h ↦ ⟨h ▸ (threeLinePoint_injective K).ne hik.symm, k, h.symm⟩)⟩
  have hm_eq : m = j ∨ m = k := by
    have hmi : m.1 ≠ i.1 := fun h ↦ hne (hm ▸ congrArg (threeLinePoint K) (Fin.ext h))
    have hij' := Fin.val_ne_of_ne hij; have hik' := Fin.val_ne_of_ne hik
    have hjk' := Fin.val_ne_of_ne hjk
    exact (by omega : m.1 = j.1 ∨ m.1 = k.1).elim (fun h ↦ Or.inl (Fin.ext h))
      (fun h ↦ Or.inr (Fin.ext h))
  exact hm_eq.elim (fun h ↦ Or.inl (hm ▸ congrArg (threeLinePoint K) h))
    (fun h ↦ Or.inr (hm ▸ congrArg (threeLinePoint K) h))

/-- Witness: `{x₀ = 0, x₁ = 0, x₀ + x₁ = 0}` is a 3-element circuit in `Fin 2 → K`. -/
theorem isCircuit_threeLineArrangement : IsCircuit (threeLineArrangement K) := by classical
  have hnot : ¬ LinearIndependent K (fun H : threeLineArrangement K ↦ H.1.rep) := by
    have hunit : ∀ i : Fin 3, ∃ u : Kˣ, u • threeLineForm K i = (threeLinePoint K i).rep :=
      fun i ↦ Projectivization.exists_smul_eq_mk_rep K (threeLineForm K i)
        (threeLineForm_ne_zero K i)
    choose u hu using hunit
    have hg_dep : ¬ LinearIndependent K (fun i : Fin 3 ↦ (threeLinePoint K i).rep) := fun hli ↦ by
      rw [show (fun i : Fin 3 ↦ (threeLinePoint K i).rep) = fun i ↦ u i • threeLineForm K i from
        funext fun i ↦ (hu i).symm] at hli
      have hf_li := (LinearIndependent.units_smul_iff (threeLineForm K) u).mp hli
      have h0 : ∑ i : Fin 3, (![1, 1, -1] : Fin 3 → K) i • threeLineForm K i = 0 := by
        apply LinearMap.ext; intro x; simp [Fin.sum_univ_three]; dsimp [threeLineForm]; ring
      simpa using (Fintype.linearIndependent_iff.mp hf_li _ h0) 0
    exact fun hli ↦ hg_dep (hli.comp (fun i : Fin 3 ↦ ⟨threeLinePoint K i, by
      simp [threeLineArrangement]⟩)
      (fun _ _ h ↦ threeLinePoint_injective K (congrArg Subtype.val h)))
  refine isCircuit_iff_erase.mpr ⟨hnot, fun H hH ↦ ?_⟩
  simp only [threeLineArrangement, Finset.mem_image, Finset.mem_univ, true_and] at hH
  obtain ⟨i, rfl⟩ := hH
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    first
    | (rw [erase_threeLinePoint K 0 1 2 (by decide) (by decide) (by decide)]
       exact linearIndependent_pair_of_ne ((threeLinePoint_injective K).ne (by decide)))
    | (rw [erase_threeLinePoint K 1 0 2 (by decide) (by decide) (by decide)]
       exact linearIndependent_pair_of_ne ((threeLinePoint_injective K).ne (by decide)))
    | (rw [erase_threeLinePoint K 2 0 1 (by decide) (by decide) (by decide)]
       exact linearIndependent_pair_of_ne ((threeLinePoint_injective K).ne (by decide)))

/-- Witness: `threeLineArrangement K` has `7` linearly independent subsets (every proper subset),
strictly exceeding `Module.finrank K (aomotoSpace (threeLineArrangement K)) = 6`. -/
theorem card_linearIndependent_subsets_threeLineArrangement
    [DecidablePred fun S : Finset (ℙ K (Dual K (Fin 2 → K))) ↦
      LinearIndependent K (fun H : S ↦ H.1.rep)] :
    ((threeLineArrangement K).powerset.filter fun S : Finset (ℙ K (Dual K (Fin 2 → K))) ↦
      LinearIndependent K (fun H : S ↦ H.1.rep)).card = 7 := by classical
  have hfilt : ((threeLineArrangement K).powerset.filter fun S : Finset (ℙ K (Dual K (Fin 2 → K))) ↦
      LinearIndependent K (fun H : S ↦ H.1.rep)) =
      (threeLineArrangement K).powerset.erase (threeLineArrangement K) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase]
    exact ⟨fun ⟨hSA, hli⟩ ↦ ⟨fun hEq ↦
        (isCircuit_threeLineArrangement K).not_linearIndependent (hEq ▸ hli), hSA⟩,
      fun ⟨hne, hSA⟩ ↦ ⟨hSA, (isCircuit_threeLineArrangement K).linearIndependent_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hSA, hne⟩)⟩⟩
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_powerset.mpr Finset.Subset.rfl),
    Finset.card_powerset, card_threeLineArrangement]; norm_num

/-- Witness: explicit reciprocal identity `(x₀ x₁)⁻¹ = (x₀(x₀ + x₁))⁻¹ + (x₁(x₀ + x₁))⁻¹` on
the complement of `threeLineArrangement K`. -/
theorem threeLineArrangement_reciprocal_relation (x : centralComplement (threeLineArrangement K)) :
    (x.1 0 * x.1 1)⁻¹ = (x.1 0 * (x.1 0 + x.1 1))⁻¹ + (x.1 1 * (x.1 0 + x.1 1))⁻¹ := by classical
  have hmem : ∀ i : Fin 3, threeLinePoint K i ∈ threeLineArrangement K := fun i ↦ by
    simp [threeLineArrangement]
  have hx0 : x.1 0 ≠ 0 := by
    simpa [threeLinePoint, hyperplane_mk, threeLineForm] using x.2 _ (hmem 0)
  have hx1 : x.1 1 ≠ 0 := by
    simpa [threeLinePoint, hyperplane_mk, threeLineForm] using x.2 _ (hmem 1)
  have hx2 : x.1 0 + x.1 1 ≠ 0 := by
    simpa [threeLinePoint, hyperplane_mk, threeLineForm] using x.2 _ (hmem 2)
  field_simp; ring

/-- Witness: over any linearly ordered field `K`, `threeLineArrangement K` has `6` chambers. -/
theorem card_chamber_threeLineArrangement [LinearOrder K] [IsStrictOrderedRing K] :
    Fintype.card (Chamber (threeLineArrangement K)) = 6 := by classical
  have hmem2 : threeLinePoint K 2 ∈ threeLineArrangement K := by simp [threeLineArrangement]
  have hne02 : threeLinePoint K 0 ≠ threeLinePoint K 2 :=
    (threeLinePoint_injective K).ne (by decide)
  have hne01 : threeLinePoint K 0 ≠ threeLinePoint K 1 :=
    (threeLinePoint_injective K).ne (by decide)
  have hres2 : restrictCentral (threeLineArrangement K) (threeLinePoint K 2) =
      {restrictPoint hne02} := by
    ext K'; simp only [mem_restrictCentral_iff, Finset.mem_singleton, threeLineArrangement,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun h ↦ ⟨threeLinePoint K 0, ⟨0, rfl⟩, hne02, h.symm⟩⟩
    rintro ⟨H, ⟨j, rfl⟩, hne, rfl⟩; fin_cases j
    · rfl
    · apply hyperplane_injective; rw [hyperplane_restrictPoint, hyperplane_restrictPoint]
      ext ⟨v, hv⟩; rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype]
      simp only [threeLinePoint, hyperplane_mk, LinearMap.mem_ker, threeLineForm,
        LinearMap.add_apply, LinearMap.proj_apply] at hv ⊢
      constructor <;> intro h0 <;> linear_combination -h0 + hv
    · exact absurd rfl hne
  have hmem1 : threeLinePoint K 1 ∈ ({threeLinePoint K 0, threeLinePoint K 1} : Finset _) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have her1 : ({threeLinePoint K 0, threeLinePoint K 1} : Finset _).erase (threeLinePoint K 1) =
      {threeLinePoint K 0} := by
    ext X; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_right hn, fun h ↦ ⟨h ▸ hne01, Or.inl h⟩⟩
  have hres1 : restrictCentral {threeLinePoint K 0, threeLinePoint K 1} (threeLinePoint K 1) =
      {restrictPoint hne01} := by
    ext K'; simp only [mem_restrictCentral_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨H, hH, hne, hEq⟩ ↦ ?_, fun h ↦ ⟨threeLinePoint K 0, Or.inl rfl, hne01, h.symm⟩⟩
    rw [← hEq]; exact hH.elim (· ▸ rfl) (fun h ↦ absurd h hne)
  rw [card_chamber_eq_add_restrictCentral hmem2,
    erase_threeLinePoint K 2 0 1 (by decide) (by decide) (by decide), hres2,
    card_chamber_eq_add_restrictCentral hmem1, her1, hres1, card_chamber_singleton,
    card_chamber_singleton, card_chamber_singleton]

/-- Witness: over any linearly ordered field `K`,
`Module.finrank K (aomotoSpace (threeLineArrangement K)) = 6`. -/
theorem finrank_aomotoSpace_threeLineArrangement [LinearOrder K] [IsStrictOrderedRing K] :
    Module.finrank K (aomotoSpace (threeLineArrangement K)) = 6 :=
  (finrank_aomotoSpace_eq_card_chamber (threeLineArrangement K)).trans
    (card_chamber_threeLineArrangement K)

/-- Concrete real witness: for the rank-2 three-line arrangement `{x₀ = 0, x₁ = 0, x₀ + x₁ = 0}`
in `Fin 2 → ℝ`, `Module.finrank ℝ (aomotoSpace (threeLineArrangement ℝ)) = 6` and
`Fintype.card (Chamber (threeLineArrangement ℝ)) = 6`. -/
theorem finrank_aomotoSpace_threeLineArrangement_real :
    Module.finrank ℝ (aomotoSpace (threeLineArrangement ℝ)) = 6 ∧
      Fintype.card (Chamber (threeLineArrangement ℝ)) = 6 :=
  ⟨finrank_aomotoSpace_threeLineArrangement ℝ, card_chamber_threeLineArrangement ℝ⟩
end Witnesses
end HyperplaneArrangement
