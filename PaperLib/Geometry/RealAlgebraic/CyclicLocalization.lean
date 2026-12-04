/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RealAlgebraic.CyclicOrbitQuotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.HomotopyEquiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Ultrafilter
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

/-!
# Equivariant Euler-Characteristic Localization for Prime-Order Cyclic Actions

Every compact semialgebraic subset `S ⊆ (ι → ℝ)` invariant under a linear action of a finite
group `G` of prime order `p` satisfies the equivariant Euler-characteristic congruence

```text
(p : ℤ) ∣ TauCeti.eulerChar S - TauCeti.eulerChar F
```

where `F := fixedLocus ρ S` is the fixed-point locus. Passing to arbitrarily large primes `p` yields
the (under standard Lean axioms) localization equality `TauCeti.eulerChar S = TauCeti.eulerChar F`.

## Main declarations

- `TauCeti.dvd_eulerChar_sub_fixedLocus_of_prime`: equivariant Euler-characteristic congruence
  `(p : ℤ) ∣ eulerChar S - eulerChar F` via triangulated open stars and Mayer–Vietoris.
- `TauCeti.eulerChar_eq_fixedLocus_of_infinite_primes` and
  `TauCeti.eulerChar_eq_fixedLocus_of_linearAut_primes`: prime-limit localization equalities.
- Positive `[Nontrivial]` witness `TauCeti.unitSphere2_eulerChar_eq_two` (`χ(S²) = 2`) and
  single-prime sharpness witness `TauCeti.twoPointReflection_localization_sharpness`.
-/

@[expose] public section

noncomputable section

open Set Topology MvPolynomial AbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti

/-! ## 1. Equivariant Euler-Characteristic Congruence Modulo `p` -/

section CongruenceModPrime

private theorem eulerChar_congr_inst {X : Type*} [TopologicalSpace X]
    (h₁ h₂ : FiniteCWType X) :
    @eulerChar X _ h₁ = @eulerChar X _ h₂ := by
  have e₁ := @eulerChar_eq_finsum_finrank_singularHomology X _ h₁ (ULift ℚ)
  have e₂ := @eulerChar_eq_finsum_finrank_singularHomology X _ h₂ (ULift ℚ)
  exact e₁.trans e₂.symm

private theorem eulerChar_congr_set {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : A = B) (hA : FiniteCWType A) (hB : FiniteCWType B) :
    @eulerChar A _ hA = @eulerChar B _ hB := by
  subst h; exact eulerChar_congr_inst hA hB

private lemma exists_pos_of_sum_pos {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hsum : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a := by
  by_contra h
  push Not at h
  have hle : ∑ a ∈ s, f a ≤ 0 := Finset.sum_nonpos fun a ha ↦ le_antisymm (h a ha) (hf a ha) |>.le
  linarith

private lemma finiteCWType_openStar_inter_compl {ι : Type} [Finite ι]
    (K : AbstractSimplicialComplex ι) (s : Set ι) :
    FiniteCWType ↥(K.openStarRealizationSet s ∩ K.openStarRealizationSet sᶜ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let c : Realization K → ℝ := fun z ↦ ∑ v ∈ Finset.univ with v ∈ s, z.1 v
  have hc_cont : Continuous c := continuous_finsetSum _ fun v _ ↦
    (continuous_apply v).comp (continuous_realization_coe K)
  have hc_compl (z : Realization K) :
      (∑ v ∈ Finset.univ with v ∉ s, z.1 v) = 1 - c z := by
    have hsplit : (∑ v : ι, z.1 v) = c z + ∑ v ∈ Finset.univ with v ∉ s, z.1 v := by
      simpa only [c] using (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s) z.1).symm
    have hsum1 : (∑ v : ι, z.1 v) = 1 := by
      rw [← Realization.sum_eq_one K z]
      exact (Finsupp.sum_fintype z.1 (fun _ r ↦ r) (fun _ ↦ rfl)).symm
    linarith
  have hc_nonneg (z : Realization K) : 0 ≤ c z :=
    Finset.sum_nonneg fun v _ ↦ Realization.nonneg K z v
  have hmem_iff (z : Realization K) :
      z ∈ K.openStarRealizationSet s ∩ K.openStarRealizationSet sᶜ ↔ 0 < c z ∧ c z < 1 := by
    simp only [mem_inter_iff, mem_openStarRealizationSet, mem_compl_iff]
    constructor
    · rintro ⟨⟨v₁, hv₁, hpos₁⟩, ⟨v₂, hv₂, hpos₂⟩⟩
      refine ⟨?_, ?_⟩
      · exact Finset.sum_pos' (fun w _ ↦ Realization.nonneg K z w)
          ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩, hpos₁⟩
      · have hpos_c : 0 < ∑ v ∈ Finset.univ with v ∉ s, z.1 v :=
          Finset.sum_pos' (fun w _ ↦ Realization.nonneg K z w)
            ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩, hpos₂⟩
        linarith [hc_compl z]
    · rintro ⟨hpos, hlt⟩
      obtain ⟨v₁, hv₁, hpos₁⟩ := exists_pos_of_sum_pos _
        (fun w _ ↦ Realization.nonneg K z w) hpos
      have hpos_c : 0 < ∑ v ∈ Finset.univ with v ∉ s, z.1 v := by linarith [hc_compl z]
      obtain ⟨v₂, hv₂, hpos₂⟩ := exists_pos_of_sum_pos _
        (fun w _ ↦ Realization.nonneg K z w) hpos_c
      exact ⟨⟨v₁, (Finset.mem_filter.mp hv₁).2, hpos₁⟩,
        ⟨v₂, (Finset.mem_filter.mp hv₂).2, hpos₂⟩⟩
  let A : Set (Realization K) := K.openStarRealizationSet s ∩ K.openStarRealizationSet sᶜ
  let M : Set (Realization K) := {z | c z = 1 / 2}
  have hM_comp : IsCompact M :=
    (isClosed_eq hc_cont continuous_const).isCompact
  have hReal_range_sa :
      IsSemialgebraic (range (fun z : Realization K ↦ (z.1 : ι → ℝ))) := by
    have heq : range (fun z : Realization K ↦ (z.1 : ι → ℝ)) =
        (⋂ v : ι, {w : ι → ℝ | 0 ≤ eval w (X v : MvPolynomial ι ℝ)}) ∩
          {w : ι → ℝ | eval w (∑ v : ι, (X v : MvPolynomial ι ℝ)) =
            eval w (1 : MvPolynomial ι ℝ)} ∩
          ⋃ σ : Face K, ⋂ v : ι,
            if v ∉ σ.1 then {w : ι → ℝ | eval w (X v : MvPolynomial ι ℝ) = 0} else univ := by
      ext w
      simp only [mem_range, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq, eval_X,
        map_sum, map_one]
      have hcond (σ : Face K) (v : ι) :
          w ∈ (if v ∉ σ.1 then {w : ι → ℝ | w v = 0} else univ) ↔
            (v ∉ σ.1 → w v = 0) := by
        split_ifs with hv
        · exact ⟨fun _ h ↦ absurd hv h, fun _ ↦ mem_univ _⟩
        · exact ⟨fun h _ ↦ h, fun h ↦ h hv⟩
      simp_rw [hcond]
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨⟨fun v ↦ Realization.nonneg K z v, ?_⟩,
          ⟨⟨z.1.support, support_mem K z⟩, fun v hv ↦ Finsupp.notMem_support_iff.mp hv⟩⟩
        rw [← Realization.sum_eq_one K z]
        exact (Finsupp.sum_fintype z.1 (fun _ r ↦ r) (fun _ ↦ rfl)).symm
      · rintro ⟨⟨hnonneg, hsum⟩, ⟨σ, hσ⟩⟩
        let f : ι →₀ ℝ := Finsupp.onFinset Finset.univ w fun v _ ↦ Finset.mem_univ v
        have hf_val (v : ι) : f v = w v := Finsupp.onFinset_apply
        have hsupp_sub : f.support ⊆ σ.1 := fun v hv ↦ by
          by_contra hvσ
          exact (Finsupp.mem_support_iff.mp hv) ((hf_val v).symm ▸ hσ v hvσ)
        have hsupp_ne : f.support.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have h0 : ∑ v : ι, w v = 0 := Finset.sum_eq_zero fun v _ ↦ by
            rw [← hf_val v, ← Finsupp.notMem_support_iff, hne]
            exact Finset.notMem_empty v
          linarith
        have hsupp_mem : f.support ∈ K :=
          K.isRelLowerSet_faces.mem_of_le σ.2 hsupp_sub hsupp_ne
        have hf_sum : f.sum (fun _ r ↦ r) = 1 := by
          rw [Finsupp.sum_fintype f (fun _ r ↦ r) (fun _ ↦ rfl)]
          simpa only [hf_val] using hsum
        refine ⟨⟨f, mem_standardGeometricComplex_space_iff.mpr
          ⟨fun v ↦ by rw [hf_val]; exact hnonneg v, hf_sum, hsupp_mem⟩⟩, funext hf_val⟩
    rw [heq]
    refine ((IsSemialgebraic.iInter fun v : ι ↦
        isSemialgebraic_eval_nonneg (X v : MvPolynomial ι ℝ)).inter
      (isSemialgebraic_eval_eq (∑ v : ι, (X v : MvPolynomial ι ℝ)) 1)).inter
      (IsSemialgebraic.iUnion fun σ : Face K ↦ IsSemialgebraic.iInter fun v : ι ↦ ?_)
    split_ifs
    · exact isSemialgebraic_univ
    · exact isSemialgebraic_eval_eq_zero (X v : MvPolynomial ι ℝ)
  have hM_coord_sa : IsSemialgebraic ((fun z : Realization K ↦ (z.1 : ι → ℝ)) '' M) := by
    have heq : (fun z : Realization K ↦ (z.1 : ι → ℝ)) '' M =
        range (fun z : Realization K ↦ (z.1 : ι → ℝ)) ∩
          {w : ι → ℝ | ∑ v ∈ Finset.univ with v ∈ s, w v = 1 / 2} := by
      ext w
      simp only [mem_image, mem_inter_iff, mem_range, mem_ofPred_eq, M, c]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, rfl⟩, hz⟩
      · rintro ⟨⟨z, rfl⟩, hz⟩; exact ⟨z, hz, rfl⟩
    rw [heq]
    refine hReal_range_sa.inter ?_
    convert isSemialgebraic_eval_eq (∑ v ∈ Finset.univ with v ∈ s, (X v : MvPolynomial ι ℝ))
      (C (1 / 2)) using 1
    ext w; simp
  have hM_coord_comp : IsCompact ((fun z : Realization K ↦ (z.1 : ι → ℝ)) '' M) :=
    hM_comp.image (continuous_realization_coe K)
  have hM_coord_cw : FiniteCWType ((fun z : Realization K ↦ (z.1 : ι → ℝ)) '' M) :=
    finiteCWType_of_isCompact_isSemialgebraic hM_coord_comp hM_coord_sa
  have heM : M ≃ₜ (fun z : Realization K ↦ (z.1 : ι → ℝ)) '' M :=
    (K.isClosedEmbedding_realization_coe_restrict hM_comp).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by ext w; simp [Set.mem_range]))
  have hM_cw : FiniteCWType M :=
    @Homeomorph.finiteCWType _ _ _ _ hM_coord_cw heM
  -- Deformation retract `A` onto `M`
  let rFun : A → ι →₀ ℝ := fun z ↦
    Finsupp.onFinset Finset.univ
      (fun v ↦ if v ∈ s then (1 / (2 * c z.1)) * z.1.1 v
        else (1 / (2 * (1 - c z.1))) * z.1.1 v)
      fun v _ ↦ Finset.mem_univ v
  have hr_apply (z : A) (v : ι) :
      rFun z v = if v ∈ s then (1 / (2 * c z.1)) * z.1.1 v
        else (1 / (2 * (1 - c z.1))) * z.1.1 v := Finsupp.onFinset_apply
  have hr_bounds (z : A) : 0 < c z.1 ∧ c z.1 < 1 := (hmem_iff z.1).mp z.2
  have hr_supp (z : A) : (rFun z).support = z.1.1.support := by
    ext v; simp only [Finsupp.mem_support_iff, hr_apply]
    have h0 := (hr_bounds z).1
    have h1 := (hr_bounds z).2
    split_ifs <;> simp [mul_eq_zero, ne_of_gt h0, ne_of_gt (sub_pos.mpr h1)]
  have hr_nonneg (z : A) (v : ι) : 0 ≤ rFun z v := by
    rw [hr_apply]
    have h0 := (hr_bounds z).1
    have h1 := (hr_bounds z).2
    split_ifs <;> positivity [Realization.nonneg K z.1 v]
  have hr_sum (z : A) : (rFun z).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp_rw [hr_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
    have hsum1 : (∑ v ∈ Finset.univ with v ∈ s,
        if v ∈ s then 1 / (2 * c z.1) * z.1.1 v else 1 / (2 * (1 - c z.1)) * z.1.1 v) =
        (1 / (2 * c z.1)) * c z.1 := by
      calc (∑ v ∈ Finset.univ with v ∈ s,
            if v ∈ s then 1 / (2 * c z.1) * z.1.1 v else 1 / (2 * (1 - c z.1)) * z.1.1 v)
          = ∑ v ∈ Finset.univ with v ∈ s, (1 / (2 * c z.1)) * z.1.1 v :=
            Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
        _ = (1 / (2 * c z.1)) * c z.1 := by rw [← Finset.mul_sum]
    have hsum2 : (∑ v ∈ Finset.univ with v ∉ s,
        if v ∈ s then 1 / (2 * c z.1) * z.1.1 v else 1 / (2 * (1 - c z.1)) * z.1.1 v) =
        (1 / (2 * (1 - c z.1))) * (1 - c z.1) := by
      calc (∑ v ∈ Finset.univ with v ∉ s,
            if v ∈ s then 1 / (2 * c z.1) * z.1.1 v else 1 / (2 * (1 - c z.1)) * z.1.1 v)
          = ∑ v ∈ Finset.univ with v ∉ s, (1 / (2 * (1 - c z.1))) * z.1.1 v :=
            Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
        _ = (1 / (2 * (1 - c z.1))) * (1 - c z.1) := by rw [← Finset.mul_sum, ← hc_compl z.1]
    have h0 := ne_of_gt (hr_bounds z).1
    have h1 := ne_of_gt (sub_pos.mpr (hr_bounds z).2)
    rw [hsum1, hsum2]; field_simp [h0, h1]; ring
  let rPoint (z : A) : Realization K :=
    ⟨rFun z, mem_standardGeometricComplex_space_iff.mpr
      ⟨hr_nonneg z, hr_sum z, (hr_supp z).symm ▸ support_mem K z.1⟩⟩
  have hr_c (z : A) : c (rPoint z) = 1 / 2 := by
    simp only [c, rPoint, hr_apply]
    have hsum1 : (∑ v ∈ Finset.univ with v ∈ s,
        if v ∈ s then 1 / (2 * c z.1) * z.1.1 v else 1 / (2 * (1 - c z.1)) * z.1.1 v) =
        (1 / (2 * c z.1)) * c z.1 := by
      calc (∑ v ∈ Finset.univ with v ∈ s,
            if v ∈ s then 1 / (2 * c z.1) * z.1.1 v else 1 / (2 * (1 - c z.1)) * z.1.1 v)
          = ∑ v ∈ Finset.univ with v ∈ s, (1 / (2 * c z.1)) * z.1.1 v :=
            Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
        _ = (1 / (2 * c z.1)) * c z.1 := by rw [← Finset.mul_sum]
    have h0 := ne_of_gt (hr_bounds z).1
    rw [hsum1]; field_simp [h0]
  have hr_cont : Continuous (fun z : A ↦ rPoint z) := by
    refine (K.isClosedEmbedding_realization_coe
      (Set.toFinite K.faces)).isEmbedding.continuous_iff.mpr ?_
    refine continuous_pi fun v ↦ ?_
    change Continuous (fun z : A ↦ rFun z v)
    simp_rw [hr_apply]
    by_cases hv : v ∈ s
    · simp only [hv, ↓reduceIte]
      refine Continuous.mul ?_ ((continuous_apply v).comp
        ((continuous_realization_coe K).comp continuous_subtype_val))
      refine continuous_const.div (continuous_const.mul (hc_cont.comp continuous_subtype_val)) ?_
      intro z; exact mul_ne_zero two_ne_zero (ne_of_gt (hr_bounds z).1)
    · simp only [hv, ↓reduceIte]
      refine Continuous.mul ?_ ((continuous_apply v).comp
        ((continuous_realization_coe K).comp continuous_subtype_val))
      refine continuous_const.div (continuous_const.mul
        (continuous_const.sub (hc_cont.comp continuous_subtype_val))) ?_
      intro z; exact mul_ne_zero two_ne_zero (ne_of_gt (sub_pos.mpr (hr_bounds z).2))
  let rMap : C(A, M) := ⟨fun z ↦ ⟨rPoint z, hr_c z⟩, hr_cont.subtype_mk _⟩
  let inclMap : C(M, A) := ⟨fun z ↦ ⟨z.1, (hmem_iff z.1).mpr (by rw [z.2]; norm_num)⟩,
    continuous_subtype_val.subtype_mk _⟩
  let hFun (t : unitInterval) (z : A) : ι →₀ ℝ :=
    (1 - (t : ℝ)) • z.1.1 + (t : ℝ) • rFun z
  have hFun_supp (t : unitInterval) (z : A) : (hFun t z).support ⊆ z.1.1.support := by
    refine Finsupp.support_add.trans (Finset.union_subset Finsupp.support_smul ?_)
    exact Finsupp.support_smul.trans (hr_supp z).le
  have hFun_nonneg (t : unitInterval) (z : A) (v : ι) : 0 ≤ hFun t z v := by
    simp only [hFun, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (Realization.nonneg K z.1 v))
      (mul_nonneg t.2.1 (hr_nonneg z v))
  have hFun_sum (t : unitInterval) (z : A) : (hFun t z).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ (fun _ r ↦ r) (fun _ ↦ rfl)]
    simp only [hFun, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finsupp.sum_fintype z.1.1 (fun _ r ↦ r) (fun _ ↦ rfl),
      ← Finsupp.sum_fintype (rFun z) (fun _ r ↦ r) (fun _ ↦ rfl),
      Realization.sum_eq_one, hr_sum]
    ring
  have hFun_supp_ne (t : unitInterval) (z : A) : (hFun t z).support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 := hFun_sum t z
    rw [Finsupp.sum, hne, Finset.sum_empty] at h0
    norm_num at h0
  let hPoint (t : unitInterval) (z : A) : Realization K :=
    ⟨hFun t z, TauCeti.mem_standardGeometricComplex_space_iff.mpr
      ⟨hFun_nonneg t z, hFun_sum t z,
        K.isRelLowerSet_faces.mem_of_le (support_mem K z.1) (hFun_supp t z)
          (hFun_supp_ne t z)⟩⟩
  have hPoint_c (t : unitInterval) (z : A) :
      c (hPoint t z) = (1 - (t : ℝ)) * c z.1 + (t : ℝ) * (1 / 2) := by
    have h1 : c (hPoint t z) = (1 - (t : ℝ)) * c z.1 + (t : ℝ) * c (rPoint z) := by
      simp only [c, hPoint, hFun, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, rPoint]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1, hr_c z]
  have hPoint_mem (t : unitInterval) (z : A) : hPoint t z ∈ A := by
    rw [hmem_iff, hPoint_c]
    have h0 := (hr_bounds z).1
    have h1 := (hr_bounds z).2
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · rw [← ht0]; constructor <;> linarith
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · rw [ht1]; constructor <;> linarith
      · constructor <;> nlinarith
  have hPoint_cont : Continuous (fun p : unitInterval × A ↦ hPoint p.1 p.2) := by
    refine (K.isClosedEmbedding_realization_coe
      (Set.toFinite K.faces)).isEmbedding.continuous_iff.mpr ?_
    refine continuous_pi fun v ↦ ?_
    change Continuous fun p : unitInterval × A ↦
      (1 - (p.1 : ℝ)) * p.2.1.1 v + (p.1 : ℝ) * rFun p.2 v
    have hzv : Continuous fun p : unitInterval × A ↦ p.2.1.1 v :=
      (continuous_apply v).comp ((continuous_realization_coe K).comp
        (continuous_subtype_val.comp continuous_snd))
    have hrv : Continuous fun p : unitInterval × A ↦ rFun p.2 v :=
      (continuous_apply v).comp ((continuous_realization_coe K).comp (hr_cont.comp continuous_snd))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hzv).add
      ((continuous_subtype_val.comp continuous_fst).mul hrv)
  let H : ContinuousMap.Homotopy (inclMap.comp rMap) (ContinuousMap.id A) :=
    { toFun := fun p ↦ ⟨hPoint (unitInterval.symm p.1) p.2, hPoint_mem _ _⟩
      continuous_toFun :=
        (hPoint_cont.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _ |>.prodMap
          continuous_id)).subtype_mk _
      map_zero_left := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext
        change (1 - ((unitInterval.symm 0 : unitInterval) : ℝ)) • z.1.1 +
          ((unitInterval.symm 0 : unitInterval) : ℝ) • rFun z = rFun z
        simp
      map_one_left := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext
        change (1 - ((unitInterval.symm 1 : unitInterval) : ℝ)) • z.1.1 +
          ((unitInterval.symm 1 : unitInterval) : ℝ) • rFun z = z.1.1
        simp }
  let eAM : ContinuousMap.HomotopyEquiv A M :=
    { toFun := rMap
      invFun := inclMap
      left_inv := ⟨H⟩
      right_inv := ⟨{
        toFun := fun p ↦ p.2
        continuous_toFun := continuous_snd
        map_zero_left := fun z ↦ by
          apply Subtype.ext; apply Subtype.ext; ext v
          change z.1.1 v = rFun (inclMap z) v
          rw [hr_apply]
          have hc : c (inclMap z).1 = 1 / 2 := z.2
          rw [hc]
          change z.1.1 v = if v ∈ s then 1 / (2 * (1 / 2)) * z.1.1 v else
            1 / (2 * (1 - 1 / 2)) * z.1.1 v
          split_ifs <;> norm_num
        map_one_left := fun _ ↦ rfl }⟩ }
  exact @ContinuousMap.HomotopyEquiv.finiteCWType _ _ _ _ hM_cw eAM

/-- **Equivariant Euler-characteristic congruence modulo `p`**: for a finite group `G` of prime
order `p` acting linearly on `ι → ℝ` and preserving a compact semialgebraic subset `S`,
`(p : ℤ) ∣ eulerChar S - eulerChar (fixedLocus ρ S)`. -/
theorem dvd_eulerChar_sub_fixedLocus_of_prime {ι G : Type} [Finite ι] [Group G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hp : Fintype.card G = p)
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {S : Set (ι → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hSinv : ∀ g : G, ∀ x ∈ S, ρ g x ∈ S) :
    let F := fixedLocus ρ S
    let _ : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
    let _ : FiniteCWType F := finiteCWType_of_isCompact_isSemialgebraic
      (hScomp.of_isClosed_subset (isClosed_fixedLocus ρ hScomp.isClosed) fun _ hx ↦ hx.1)
      (isSemialgebraic_fixedLocus ρ hSsa)
    (p : ℤ) ∣ eulerChar S - eulerChar F := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro F hS_cw0 hF_cw0
  let π := polyOrbitMap ρ
  have hπ_cont : Continuous π := continuous_orbitMap ρ
  let B : Set (BoundedMonomial (Option ι) (Fintype.card G) → ℝ) := π '' S
  let B_F : Set (BoundedMonomial (Option ι) (Fintype.card G) → ℝ) := π '' F
  have hF_sub : F ⊆ S := fun _ hx ↦ hx.1
  have hBF_sub : B_F ⊆ B := image_mono hF_sub
  have hF_closed : IsClosed F := isClosed_fixedLocus ρ hScomp.isClosed
  have hF_comp : IsCompact F := hScomp.of_isClosed_subset hF_closed hF_sub
  have hF_sa : IsSemialgebraic F := isSemialgebraic_fixedLocus ρ hSsa
  have hS_cw : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
  have hF_cw : FiniteCWType F := finiteCWType_of_isCompact_isSemialgebraic hF_comp hF_sa
  have hB_comp : IsCompact B := hScomp.image hπ_cont
  have hB_sa : IsSemialgebraic B := (isSemialgebraicMap_orbitMap ρ).isSemialgebraic_image hSsa
  have hBF_comp : IsCompact B_F := hF_comp.image hπ_cont
  have hBF_closed : IsClosed B_F := hBF_comp.isClosed
  have hBF_sa : IsSemialgebraic B_F := (isSemialgebraicMap_orbitMap ρ).isSemialgebraic_image hF_sa
  let σ := BoundedMonomial (Option ι) (Fintype.card G)
  let n : ℕ := Fintype.card σ
  let eIdx : σ ≃ Fin n := Fintype.equivFin σ
  let eHomeo : (Fin n → ℝ) ≃ₜ (σ → ℝ) := (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) eIdx).symm
  let B₀ : Set (Fin n → ℝ) := eHomeo ⁻¹' B
  let BF₀ : Set (Fin n → ℝ) := eHomeo ⁻¹' B_F
  have hB₀_comp : IsCompact B₀ := eHomeo.isCompact_preimage.mpr hB_comp
  have hB₀_sa : IsSemialgebraic B₀ := by
    have h : B₀ = (fun x : Fin n → ℝ ↦ x ∘ eIdx) ⁻¹' B := rfl
    rw [h]; exact hB_sa.preimage_comp eIdx
  have hBF₀_sub : BF₀ ⊆ B₀ := preimage_mono hBF_sub
  have hBF₀_closed : IsClosed BF₀ := hBF_closed.preimage eHomeo.continuous
  have hBF₀_sa : IsSemialgebraic BF₀ := by
    have h : BF₀ = (fun x : Fin n → ℝ ↦ x ∘ eIdx) ⁻¹' B_F := rfl
    rw [h]; exact hBF_sa.preimage_comp eIdx
  obtain ⟨m, K, Φ₀, P₀, hP₀_le, hP₀_iff⟩ :=
    AlgebraicGeometry.exists_triangulation_compact_semialgebraic
      hB₀_comp hB₀_sa (k := 1) (T := fun _ ↦ BF₀) (fun _ ↦ hBF₀_sub)
      (fun _ ↦ hBF₀_closed) (fun _ ↦ hBF₀_sa)
  let eB : B₀ ≃ₜ B :=
    { toFun := fun x ↦ ⟨eHomeo x.1, x.2⟩
      invFun := fun y ↦ ⟨eHomeo.symm y.1, by
        change eHomeo (eHomeo.symm y.1) ∈ B
        rw [eHomeo.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (eHomeo.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eHomeo.apply_symm_apply y.1)
      continuous_toFun := (eHomeo.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eHomeo.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun y ↦ by
          change eHomeo (eHomeo.symm y.1) ∈ B
          rw [eHomeo.apply_symm_apply]; exact y.2) }
  let K' := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex
  let s : Set (Face K) := {τ | τ.1 ∈ P₀ 0}
  let Φ : Realization K' ≃ₜ B :=
    (K.barycentricSubdivisionRealizationHomeomorph).trans (Φ₀.trans eB)
  have hΦ_BF (z : Realization K') :
      (Φ z).1 ∈ B_F ↔ (z.1.support : Set (Face K)) ⊆ s := by
    have h1 : (Φ z).1 ∈ B_F ↔
        (Φ₀ (K.barycentricSubdivisionRealizationMap z)).1 ∈ BF₀ := by
      have h0 : (Φ z).1 = eHomeo (Φ₀ (K.barycentricSubdivisionRealizationHomeomorph z)).1 := rfl
      rw [h0, K.barycentricSubdivisionRealizationHomeomorph_apply]
      rfl
    rw [h1, hP₀_iff 0]
    exact (K.support_barycentricSubdivisionRealizationMap_mem_iff (P₀ 0) z)
  let U_K' : Set (Realization K') := K'.openStarRealizationSet s
  let V_K' : Set (Realization K') := K'.openStarRealizationSet sᶜ
  have hU_K'_open : IsOpen U_K' := K'.isOpen_openStarRealizationSet s
  have hV_K'_open : IsOpen V_K' := K'.isOpen_openStarRealizationSet sᶜ
  have hV_K'_eq : V_K' = {z | (Φ z).1 ∉ B_F} := by
    ext z
    change z ∈ K'.openStarRealizationSet sᶜ ↔ (Φ z).1 ∉ B_F
    rw [K'.openStarRealizationSet_compl s]
    exact (hΦ_BF z).not.symm
  have hUV_K'_univ : U_K' ∪ V_K' = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    by_cases hz : (z.1.support : Set (Face K)) ⊆ s
    · exact Or.inl (K'.setOf_support_subset_subset_openStarRealizationSet s hz)
    · refine Or.inr ?_
      change z ∈ K'.openStarRealizationSet sᶜ
      rw [K'.openStarRealizationSet_compl s]
      exact hz
  let U_B : Set B := Φ '' U_K'
  let V_B : Set B := Φ '' V_K'
  have hU_B_open : IsOpen U_B := Φ.isOpen_image.mpr hU_K'_open
  have hV_B_open : IsOpen V_B := Φ.isOpen_image.mpr hV_K'_open
  have hV_B_eq : V_B = {b : B | b.1 ∉ B_F} := by
    ext b; simp only [V_B, mem_image, hV_K'_eq, mem_ofPred_eq]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
      fun hb ↦ ⟨Φ.symm b, by simpa using hb, Φ.apply_symm_apply b⟩⟩
  have hUV_B_univ : U_B ∪ V_B = Set.univ := by
    rw [← image_union, hUV_K'_univ, image_univ]
    exact Φ.surjective.range_eq
  have hBF_in_UB : ∀ b : B, b.1 ∈ B_F → b ∈ U_B := fun b hb ↦ by
    refine ⟨Φ.symm b, ?_, Φ.apply_symm_apply b⟩
    refine K'.setOf_support_subset_subset_openStarRealizationSet s ?_
    change (((Φ.symm b : Realization K').1.support) : Set (Face K)) ⊆ s
    rw [← hΦ_BF, Φ.apply_symm_apply]; exact hb
  have _ : Finite (Face K) := Subtype.finite
  have _ : Finite (Face K') := Subtype.finite
  have _ : Finite (Face (K'.restrict sᶜ)) := Subtype.finite
  have _ : FiniteCWType V_K' := (K'.openStarHomotopyEquiv sᶜ).finiteCWType
  have _ : FiniteCWType ↥(U_K' ∩ V_K') := finiteCWType_openStar_inter_compl K' s
  have _ : FiniteCWType V_B := (Φ.sets (Φ.preimage_image V_K').symm : V_K' ≃ₜ V_B).symm.finiteCWType
  have _ : FiniteCWType ↥(U_B ∩ V_B) := by
    have himg : Φ '' (U_K' ∩ V_K') = U_B ∩ V_B := Set.image_inter Φ.injective
    exact (Φ.sets ((Φ.preimage_image (U_K' ∩ V_K')).symm.trans
      (congrArg (Φ ⁻¹' ·) himg))).symm.finiteCWType
  -- Pull back `U_B`, `V_B` to `S`
  let q_S : S → B := fun x ↦ ⟨π x.1, x.1, x.2, rfl⟩
  have hq_S_cont : Continuous q_S := (hπ_cont.comp continuous_subtype_val).subtype_mk _
  have hF_pre_BF : ∀ x : S, x.1 ∈ F ↔ (q_S x).1 ∈ B_F := fun x ↦ by
    constructor
    · intro hx; exact ⟨x.1, hx, rfl⟩
    · rintro ⟨y, hyF, hyx⟩
      obtain ⟨g, hgy⟩ := (orbitMap_eq_iff ρ y x.1).mp hyx
      have heq : y = x.1 := by rw [← hgy, hyF.2 g]
      exact heq ▸ hyF
  let U_S : Set S := q_S ⁻¹' U_B
  let V_S : Set S := q_S ⁻¹' V_B
  have hU_S_open : IsOpen U_S := hU_B_open.preimage hq_S_cont
  have hV_S_open : IsOpen V_S := hV_B_open.preimage hq_S_cont
  have hUV_S_univ : U_S ∪ V_S = Set.univ := by
    rw [← preimage_union, hUV_B_univ, preimage_univ]
  have hF_in_US : ∀ x : S, x.1 ∈ F → x ∈ U_S := fun x hx ↦
    hBF_in_UB (q_S x) ((hF_pre_BF x).mp hx)
  -- Covering map `q_free : ↥(S \ F) → ↥(B \ B_F)`
  let q_free : ↥(S \ F) → ↥(π '' S \ π '' F) := fun x ↦ ⟨π x.1, ⟨x.1, x.2.1, rfl⟩, by
    rintro ⟨y, hyF, hyx⟩
    obtain ⟨g, hgy⟩ := (orbitMap_eq_iff ρ y x.1).mp hyx
    have hxy : y = x.1 := by rw [← hgy, hyF.2 g]
    exact x.2.2 (hxy ▸ hyF)⟩
  obtain ⟨hq_cov, hq_card⟩ := isCoveringMap_orbitMap_free hp ρ hScomp hSinv
  have hV_S_eq : V_S = {x : S | x.1 ∉ F} := by
    ext x; simp only [V_S, mem_preimage, hV_B_eq, mem_ofPred_eq, hF_pre_BF]
  have hx_mem : ∀ x : S, x ∈ V_S ↔ x.1 ∉ F := fun x ↦ by rw [hV_S_eq]; rfl
  let eVS : V_S ≃ₜ ↥(S \ F) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, (hx_mem x.1).mp x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, (hx_mem ⟨x.1, x.2.1⟩).mpr x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk
        (fun x : ↥(S \ F) ↦ x.2.1)).subtype_mk _ }
  have hb_mem : ∀ b : B, b ∈ V_B ↔ b.1 ∉ B_F := fun b ↦ by rw [hV_B_eq]; rfl
  let eVB : V_B ≃ₜ ↥(π '' S \ π '' F) :=
    { toFun := fun b ↦ ⟨b.1.1, b.1.2, (hb_mem b.1).mp b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, (hb_mem ⟨b.1, b.2.1⟩).mpr b.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk
        (fun b : ↥(π '' S \ π '' F) ↦ b.2.1)).subtype_mk _ }
  have _ : FiniteCWType ↥(π '' S \ π '' F) := eVB.symm.finiteCWType
  have hfin_free : ∀ b : ↥(π '' S \ π '' F), Finite ↥(q_free ⁻¹' {b}) := fun b ↦
    (Nat.card_pos_iff.mp ((hq_card b).symm ▸ Nat.Prime.pos Fact.out)).2
  have hfree_cw : FiniteCWType ↥(S \ F) := hq_cov.finiteCWType hfin_free
  have hmul_VS : eulerChar ↥(S \ F) = (p : ℤ) * eulerChar ↥(π '' S \ π '' F) :=
    eulerChar_eq_mul_of_isCoveringMap hq_cov hfin_free hq_card
  have hVS_cw : FiniteCWType V_S := eVS.finiteCWType
  have hdvd_VS : (p : ℤ) ∣ eulerChar V_S := by
    rw [eVS.eulerChar_eq, eulerChar_congr_inst inferInstance hfree_cw, hmul_VS]
    exact dvd_mul_right _ _
  -- Covering map on `U_S ∩ V_S → U_B ∩ V_B`
  let W_B : Set ↥(π '' S \ π '' F) := {b | (⟨b.1, b.2.1⟩ : B) ∈ U_B ∩ V_B}
  let q_UV_base : ↥(q_free ⁻¹' W_B) → W_B := W_B.restrictPreimage q_free
  have hcov_UV_base : IsCoveringMap q_UV_base :=
    (hq_cov.isCoveringMapOn.mono (subset_univ W_B)).isCoveringMap_restrictPreimage
  have hcard_UV_base : ∀ b : W_B, Nat.card (q_UV_base ⁻¹' {b}) = p := fun b ↦ by
    let e : q_UV_base ⁻¹' {b} ≃ q_free ⁻¹' {b.1} :=
      { toFun := fun x ↦ ⟨x.1.1, Subtype.ext (congrArg Subtype.val (congrArg Subtype.val x.2))⟩
        invFun := fun x ↦ ⟨⟨x.1, by rw [mem_preimage, x.2]; exact b.2⟩, Subtype.ext x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr e).trans (hq_card b.1)
  have hfin_UV_base : ∀ b : W_B, Finite ↥(q_UV_base ⁻¹' {b}) := fun b ↦
    (Nat.card_pos_iff.mp ((hcard_UV_base b).symm ▸ Nat.Prime.pos Fact.out)).2
  let eWB : W_B ≃ₜ ↥(U_B ∩ V_B) :=
    { toFun := fun b ↦ ⟨⟨b.1.1, b.1.2.1⟩, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1.1, b.1.2, (hb_mem b.1).mp b.2.2⟩, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have _ : FiniteCWType W_B := eWB.finiteCWType
  have hUVbase_cw : FiniteCWType ↥(q_free ⁻¹' W_B) := hcov_UV_base.finiteCWType hfin_UV_base
  have hmul_UV : eulerChar ↥(q_free ⁻¹' W_B) = (p : ℤ) * eulerChar W_B :=
    eulerChar_eq_mul_of_isCoveringMap hcov_UV_base hfin_UV_base hcard_UV_base
  let eUVS : ↥(U_S ∩ V_S) ≃ₜ ↥(q_free ⁻¹' W_B) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.1.2, by simpa [V_S, hV_B_eq, hF_pre_BF] using x.2.2⟩,
        ⟨x.2.1, x.2.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.1.2.1⟩, ⟨x.2.1, x.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hUVS_cw : FiniteCWType ↥(U_S ∩ V_S) := eUVS.finiteCWType
  have hdvd_UV : (p : ℤ) ∣ eulerChar ↥(U_S ∩ V_S) := by
    rw [eUVS.eulerChar_eq, eulerChar_congr_inst inferInstance hUVbase_cw, hmul_UV]
    exact dvd_mul_right _ _
  -- Homotopy equivalence `U_S ≃ₕ F` via lifted open-star deformation
  let H_K' := K'.openStarDeformation s
  have hH_K'_supp (t : unitInterval) (z : U_K') :
      ((H_K' (t, z) : Realization K') : Face K →₀ ℝ).support ⊆ z.1.1.support := by
    intro v hv
    rw [Finsupp.mem_support_iff, openStarDeformation_apply_coe, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hv
    by_contra hnv
    have h0 : z.1.1 v = 0 := Finsupp.notMem_support_iff.mp hnv
    have hr0 : ((K'.openStarRetraction s z : Realization K') : Face K →₀ ℝ) v = 0 := by
      rw [openStarRetraction_apply_coe, Finsupp.smul_apply, smul_eq_mul, Finsupp.filter_apply]
      split_ifs <;> simp [h0]
    rw [h0, hr0, mul_zero, mul_zero, add_zero] at hv
    exact hv rfl
  have hH_K'_lt_one (t : unitInterval) (ht : (t : ℝ) < 1) (z : U_K') :
      (z.1.1.support : Set (Face K)) ⊆ s ↔
        (((H_K' (t, z) : Realization K') : Face K →₀ ℝ).support : Set (Face K)) ⊆ s := by
    refine ⟨fun hz ↦ (Finset.coe_subset.mpr (hH_K'_supp t z)).trans hz, fun hH v hv ↦ ?_⟩
    by_contra hvs
    have hpos : 0 < z.1.1 v := Realization.pos_of_mem_support K' z.1 hv
    have hr0 : ((K'.openStarRetraction s z : Realization K') : Face K →₀ ℝ) v = 0 := by
      rw [openStarRetraction_apply_coe, Finsupp.smul_apply, smul_eq_mul, Finsupp.filter_apply]
      simp [hvs]
    have hposH : 0 < ((H_K' (t, z) : Realization K') : Face K →₀ ℝ) v := by
      rw [openStarDeformation_apply_coe, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hr0, mul_zero, add_zero]
      exact mul_pos (sub_pos.mpr ht) hpos
    exact hvs (hH (Finsupp.mem_support_iff.mpr hposH.ne'))
  let eUK : U_K' ≃ₜ U_B := Φ.sets (Φ.preimage_image U_K').symm
  let H_B : C(unitInterval × U_B, U_B) :=
    ⟨fun p ↦ eUK (H_K' (p.1, eUK.symm p.2)), by fun_prop⟩
  have hHB_zero (b : U_B) : H_B (0, b) = b := by
    simp only [H_B, ContinuousMap.coe_mk]
    rw [H_K'.apply_zero]
    exact eUK.apply_symm_apply b
  have hHB_fix (t : unitInterval) (b : U_B) (hb : b.1.1 ∈ B_F) : H_B (t, b) = b := by
    simp only [H_B, ContinuousMap.coe_mk]
    have hz : ((eUK.symm b : Realization K').1.support : Set (Face K)) ⊆ s := by
      rw [← hΦ_BF]
      exact show (Φ (eUK.symm b).1).1 ∈ B_F from
        (congrArg (fun u : U_B ↦ u.1.1) (eUK.apply_symm_apply b)).symm ▸ hb
    have heq := H_K'.eq_fst t (x := eUK.symm b) hz
    rw [ContinuousMap.id_apply] at heq
    rw [heq, eUK.apply_symm_apply]
  have hHB_one (b : U_B) : (H_B (1, b)).1.1 ∈ B_F := by
    change (Φ (H_K' (1, eUK.symm b) : Realization K')).1 ∈ B_F
    rw [hΦ_BF]
    have h1 := H_K'.apply_one (eUK.symm b)
    change ((H_K' (1, eUK.symm b) : Realization K').1.support : Set (Face K)) ⊆ s
    rw [h1]
    exact (K'.openStarRetraction s (eUK.symm b)).2
  have hHB_free (t : unitInterval) (ht : (t : ℝ) < 1) (b : U_B) (hb : b.1.1 ∉ B_F) :
      (H_B (t, b)).1.1 ∉ B_F := by
    change (Φ (H_K' (t, eUK.symm b) : Realization K')).1 ∉ B_F
    rw [hΦ_BF, ← hH_K'_lt_one t ht (eUK.symm b), ← hΦ_BF]
    simpa [eUK] using hb
  -- Homeomorphism `F ≃ₜ B_F`
  let q_F : F → B_F := fun x ↦ ⟨π x.1, x.1, x.2, rfl⟩
  have hq_F_bij : Function.Bijective q_F := by
    refine ⟨fun x y h ↦ Subtype.ext ?_, fun b ↦ ?_⟩
    · obtain ⟨g, hgy⟩ := (orbitMap_eq_iff ρ x.1 y.1).mp (congrArg Subtype.val h)
      rw [← hgy, x.2.2 g]
    · obtain ⟨x, hx, hxb⟩ := b.2; exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have _ : CompactSpace F := isCompact_iff_compactSpace.mp hF_comp
  let eF_BF : F ≃ₜ B_F :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q_F hq_F_bij)
      ((hπ_cont.comp continuous_subtype_val).subtype_mk _))
  let σ_F : B_F → F := eF_BF.symm
  have hσ_F_proj (b : B_F) : π (σ_F b).1 = b.1 :=
    congrArg Subtype.val (eF_BF.apply_symm_apply b)
  have hσ_F_self (x : F) : σ_F ⟨π x.1, x.1, x.2, rfl⟩ = x :=
    eF_BF.symm_apply_apply x
  -- Lift `H_B` on `{t < 1} × (U_S \ F)` via covering homotopy lifting
  let DomOpen : Type := { p : unitInterval × U_S // (p.1 : ℝ) < 1 ∧ p.2.1.1 ∉ F }
  let γ_open : C(unitInterval × DomOpen, ↥(π '' S \ π '' F)) :=
    ⟨fun q ↦
      ⟨(H_B (⟨q.1.1 * q.2.1.1.1, mul_nonneg q.1.2.1 q.2.1.1.2.1,
          by nlinarith [q.1.2.1, q.1.2.2, q.2.1.1.2.1, q.2.1.1.2.2]⟩,
        ⟨q_S q.2.1.2.1, q.2.1.2.2⟩)).1.1,
      (H_B _).1.2,
      hHB_free _ (by
        have hu1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
        have ht1 : (q.2.1.1 : ℝ) < 1 := q.2.2.1
        nlinarith [q.1.2.1, q.2.1.1.2.1]) _
        (fun hmem ↦ q.2.2.2 ((hF_pre_BF q.2.1.2.1).mpr hmem))⟩, by
      refine Continuous.subtype_mk (continuous_subtype_val.comp (continuous_subtype_val.comp ?_)) _
      have hprod : Continuous fun x : unitInterval × DomOpen ↦
          (⟨(x.1 : ℝ) * (x.2.1.1 : ℝ), mul_nonneg x.1.2.1 x.2.1.1.2.1,
            by nlinarith [x.1.2.1, x.1.2.2, x.2.1.1.2.1, x.2.1.1.2.2]⟩ : unitInterval) :=
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_fst.comp
            (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      exact (H_B.continuous.comp (hprod.prodMk
        ((hq_S_cont.comp (continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)))⟩
  let f_open : C(DomOpen, ↥(S \ F)) :=
    ⟨fun p ↦ ⟨p.1.2.1.1, p.1.2.1.2, p.2.2⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  have hf_open_0 (p : DomOpen) : γ_open (0, p) = q_free (f_open p) := by
    apply Subtype.ext
    change (H_B (⟨(0 : ℝ) * (p.1.1 : ℝ), mul_nonneg le_rfl p.1.1.2.1,
      by nlinarith [p.1.1.2.1, p.1.1.2.2]⟩, ⟨q_S p.1.2.1, p.1.2.2⟩)).1.1 = π p.1.2.1.1
    rw [show (⟨(0 : ℝ) * (p.1.1 : ℝ), mul_nonneg le_rfl p.1.1.2.1,
      by nlinarith [p.1.1.2.1, p.1.1.2.2]⟩ : unitInterval) = 0 from Subtype.ext (zero_mul _),
      hHB_zero]
  let L_open : C(unitInterval × DomOpen, ↥(S \ F)) := hq_cov.liftHomotopy γ_open f_open hf_open_0
  -- Global lifted homotopy `liftH : unitInterval × U_S → U_S`
  let liftH_val : unitInterval × U_S → ι → ℝ := fun ⟨t, x⟩ ↦
    if hxF : x.1.1 ∈ F then x.1.1
    else if ht : (t : ℝ) < 1 then (L_open (1, ⟨(t, x), ht, hxF⟩)).1
    else (σ_F ⟨(H_B (t, ⟨q_S x.1, x.2⟩)).1.1, by
      have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [ht1]; exact hHB_one _⟩).1
  have h_liftH_memS (p : unitInterval × U_S) : liftH_val p ∈ S := by
    rcases p with ⟨t, x⟩; dsimp only [liftH_val]
    split_ifs with hxF ht
    · exact x.1.2
    · exact (L_open (1, ⟨(t, x), ht, hxF⟩)).2.1
    · exact (σ_F _).2.1
  have h_liftH_proj (p : unitInterval × U_S) :
      π (liftH_val p) = (H_B (p.1, ⟨q_S p.2.1, p.2.2⟩)).1.1 := by
    rcases p with ⟨t, x⟩; dsimp only [liftH_val]
    split_ifs with hxF ht
    · have hfix := hHB_fix t ⟨q_S x.1, x.2⟩ ((hF_pre_BF x.1).mp hxF)
      exact congrArg (fun b : U_B ↦ b.1.1) hfix.symm
    · have hL := congrFun (hq_cov.liftHomotopy_lifts γ_open f_open hf_open_0)
        (1, ⟨(t, x), ht, hxF⟩)
      have hLval := congrArg Subtype.val hL
      change π (L_open (1, ⟨(t, x), ht, hxF⟩)).1 =
          (H_B (⟨(1 : ℝ) * (t : ℝ), mul_nonneg zero_le_one t.2.1,
            (one_mul (t : ℝ)).le.trans t.2.2⟩, ⟨q_S x.1, x.2⟩)).1.1 at hLval
      have ht1 : (⟨(1 : ℝ) * (t : ℝ), mul_nonneg zero_le_one t.2.1,
          (one_mul (t : ℝ)).le.trans t.2.2⟩ : unitInterval) = t := by ext; simp
      rwa [ht1] at hLval
    · exact hσ_F_proj _
  have h_liftH_memUS (p : unitInterval × U_S) :
      ⟨liftH_val p, h_liftH_memS p⟩ ∈ U_S := by
    change q_S ⟨liftH_val p, h_liftH_memS p⟩ ∈ U_B
    have heq : q_S ⟨liftH_val p, h_liftH_memS p⟩ = (H_B (p.1, ⟨q_S p.2.1, p.2.2⟩)).1 :=
      Subtype.ext (h_liftH_proj p)
    rw [heq]; exact (H_B (p.1, ⟨q_S p.2.1, p.2.2⟩)).2
  have h_liftH_cont : Continuous liftH_val := by
    rw [continuous_iff_continuousAt]; intro ⟨t₀, x₀⟩
    by_cases h_free_lt : (t₀ : ℝ) < 1 ∧ x₀.1.1 ∉ F
    · let W_open : Set (unitInterval × U_S) := {p | (p.1 : ℝ) < 1 ∧ p.2.1.1 ∉ F}
      have hW_open : IsOpen W_open :=
        (isOpen_Iio.preimage continuous_subtype_val |>.preimage continuous_fst).inter
          ((hF_closed.isOpen_compl.preimage
            (continuous_subtype_val.comp continuous_subtype_val)).preimage continuous_snd)
      have hW_cont : ContinuousOn liftH_val W_open := by
        let gW : W_open → ι → ℝ := fun p ↦ (L_open (1, ⟨p.1, p.2⟩)).1
        have hgW_cont : Continuous gW :=
          continuous_subtype_val.comp (L_open.continuous.comp
            (continuous_const.prodMk (Continuous.subtype_mk continuous_subtype_val _)))
        rw [continuousOn_iff_continuous_domRestrict]
        refine hgW_cont.congr fun ⟨⟨t, x⟩, ht, hx⟩ ↦ ?_
        change gW ⟨(t, x), ht, hx⟩ = liftH_val (t, x)
        dsimp only [liftH_val, gW]
        split_ifs with hxF
        · exact absurd hxF hx
        · rfl
      exact (hW_cont.continuousAt (hW_open.mem_nhds h_free_lt))
    · have hy₀F : liftH_val (t₀, x₀) ∈ F := by
        dsimp only [liftH_val]
        split_ifs with hxF ht
        · exact hxF
        · exact absurd ⟨ht, hxF⟩ h_free_lt
        · exact (σ_F _).2
      rw [continuousAt_iff_ultrafilter]; intro 𝒰 h𝒰
      let 𝒰' : Ultrafilter (ι → ℝ) := Ultrafilter.map liftH_val 𝒰
      have h𝒰'S : S ∈ (𝒰' : Filter (ι → ℝ)) :=
        Filter.mem_map.mpr (Filter.Eventually.of_forall h_liftH_memS)
      obtain ⟨y, hyS, hy𝒰'⟩ := hScomp.ultrafilter_le_nhds' 𝒰' h𝒰'S
      have hπy : Filter.map π (𝒰' : Filter (ι → ℝ)) ≤ 𝓝 (π y) :=
        Filter.map_mono hy𝒰' |>.trans (hπ_cont.continuousAt.tendsto)
      have hπy₀ : Filter.map π (𝒰' : Filter (ι → ℝ)) ≤ 𝓝 (π (liftH_val (t₀, x₀))) := by
        have heq_map : Filter.map π (𝒰' : Filter (ι → ℝ)) = Filter.map (fun p : unitInterval × U_S ↦
            (H_B (p.1, ⟨q_S p.2.1, p.2.2⟩)).1.1) 𝒰 := by
          change Filter.map π (Filter.map liftH_val (𝒰 : Filter _)) = _
          rw [Filter.map_map]; exact Filter.map_congr (Filter.Eventually.of_forall h_liftH_proj)
        rw [heq_map, h_liftH_proj (t₀, x₀)]
        have hcontHB : Continuous fun p : unitInterval × U_S ↦
            (H_B (p.1, ⟨q_S p.2.1, p.2.2⟩)).1.1 :=
          continuous_subtype_val.comp (continuous_subtype_val.comp (H_B.continuous.comp
            (continuous_fst.prodMk ((hq_S_cont.comp (continuous_subtype_val.comp
              continuous_snd)).subtype_mk _))))
        exact Filter.map_mono h𝒰 |>.trans hcontHB.continuousAt.tendsto
      have hπeq : π y = π (liftH_val (t₀, x₀)) := tendsto_nhds_unique hπy hπy₀
      obtain ⟨g, hgy⟩ := (orbitMap_eq_iff ρ (liftH_val (t₀, x₀)) y).mp hπeq.symm
      have hy_eq : y = liftH_val (t₀, x₀) := by rw [← hgy, hy₀F.2 g]
      exact hy_eq ▸ hy𝒰'
  let rUS : C(U_S, F) :=
    ⟨fun x ↦ σ_F ⟨(H_B (1, ⟨q_S x.1, x.2⟩)).1.1, hHB_one _⟩,
      eF_BF.symm.continuous.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp
        (H_B.continuous.comp (continuous_const.prodMk ((hq_S_cont.comp
          continuous_subtype_val).subtype_mk _))))).subtype_mk _)⟩
  let inclUS : C(F, U_S) :=
    ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, hF_in_US ⟨x.1, x.2.1⟩ x.2⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let H_US : ContinuousMap.Homotopy (ContinuousMap.id U_S) (inclUS.comp rUS) :=
    { toFun := fun p ↦ ⟨⟨liftH_val p, h_liftH_memS p⟩, h_liftH_memUS p⟩
      continuous_toFun := (h_liftH_cont.subtype_mk _).subtype_mk _
      map_zero_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only [liftH_val]
        split_ifs with hxF ht
        · rfl
        · have hpath : (L_open (1, ⟨(0, x), ht, hxF⟩)) = f_open ⟨(0, x), ht, hxF⟩ := by
            have hconst : γ_open.comp ((ContinuousMap.id _).prodMk (.const _ ⟨(0, x), ht, hxF⟩)) =
                ContinuousMap.const _ (q_free (f_open ⟨(0, x), ht, hxF⟩)) := by
              apply ContinuousMap.ext; intro u; apply Subtype.ext
              have h0 : (⟨(u : ℝ) * ((0 : unitInterval) : ℝ),
                  mul_nonneg u.2.1 (0 : unitInterval).2.1,
                  by nlinarith [u.2.1, u.2.2]⟩ : unitInterval) = 0 := Subtype.ext (mul_zero _)
              have hpt : (H_B (⟨(u : ℝ) * ((0 : unitInterval) : ℝ),
                  mul_nonneg u.2.1 (0 : unitInterval).2.1,
                  by nlinarith [u.2.1, u.2.2]⟩, ⟨q_S x.1, x.2⟩)).1.1 =
                  (H_B (0, ⟨q_S x.1, x.2⟩)).1.1 :=
                congrArg (fun t : unitInterval ↦ (H_B (t, ⟨q_S x.1, x.2⟩)).1.1) h0
              exact hpt.trans (congrArg (fun b : U_B ↦ b.1.1) (hHB_zero _))
            have hconst_eq : ContinuousMap.const unitInterval (f_open ⟨(0, x), ht, hxF⟩) =
                hq_cov.liftPath (γ_open.comp ((ContinuousMap.id _).prodMk
                  (.const _ ⟨(0, x), ht, hxF⟩))) (f_open ⟨(0, x), ht, hxF⟩)
                  (by rw [ContinuousMap.comp_apply]; exact hf_open_0 _) :=
              (hq_cov.eq_liftPath_iff' _).mpr ⟨congrArg DFunLike.coe hconst.symm, rfl⟩
            change hq_cov.liftPath _ _ _ 1 = _
            exact congrFun (congrArg DFunLike.coe hconst_eq.symm) 1
          change (L_open (1, ⟨(0, x), ht, hxF⟩)).1 = x.1.1
          rw [hpath]; rfl
        · exact absurd (zero_lt_one : ((0 : unitInterval) : ℝ) < 1) ht
      map_one_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only [liftH_val]
        split_ifs with hxF ht
        · have hfix := hHB_fix 1 ⟨q_S x.1, x.2⟩ ((hF_pre_BF x.1).mp hxF)
          have hb_eq : (⟨(H_B (1, ⟨q_S x.1, x.2⟩)).1.1, hHB_one _⟩ : B_F) =
              ⟨π x.1.1, x.1.1, hxF, rfl⟩ := Subtype.ext (congrArg (fun b : U_B ↦ b.1.1) hfix)
          change x.1.1 = (σ_F _).1
          rw [hb_eq, hσ_F_self ⟨x.1.1, hxF⟩]
        · exact absurd ht (lt_irrefl _)
        · rfl }
  let eUS_F : ContinuousMap.HomotopyEquiv U_S F :=
    { toFun := rUS
      invFun := inclUS
      left_inv := ⟨H_US.symm⟩
      right_inv := ⟨{
        toFun := fun p ↦ p.2
        continuous_toFun := continuous_snd
        map_zero_left := fun x ↦ by
          apply Subtype.ext
          have hfix := hHB_fix 1 ⟨q_S (inclUS x).1, (inclUS x).2⟩
            ((hF_pre_BF (inclUS x).1).mp x.2)
          have hb_eq : (⟨(H_B (1, ⟨q_S (inclUS x).1, (inclUS x).2⟩)).1.1, hHB_one _⟩ : B_F) =
              ⟨π x.1, x.1, x.2, rfl⟩ := Subtype.ext (congrArg (fun b : U_B ↦ b.1.1) hfix)
          change x.1 = (σ_F _).1
          rw [hb_eq, hσ_F_self x]
        map_one_left := fun _ ↦ rfl }⟩ }
  have hUS_cw : FiniteCWType U_S := eUS_F.finiteCWType
  have heq_US : eulerChar U_S = eulerChar F := eUS_F.eulerChar_eq
  -- Mayer–Vietoris additivity on `S = U_S ∪ V_S`
  have hMV := eulerChar_add_eulerChar_inter_of_union_eq_univ hU_S_open hV_S_open hUV_S_univ
  rw [heq_US] at hMV
  have hdiff : eulerChar S - eulerChar F = eulerChar V_S - eulerChar ↥(U_S ∩ V_S) := by linarith
  rw [eulerChar_congr_inst hS_cw0 hS_cw, eulerChar_congr_inst hF_cw0 hF_cw,
    eulerChar_congr_inst hS_cw inferInstance, eulerChar_congr_inst hF_cw inferInstance, hdiff]
  exact dvd_sub hdvd_VS hdvd_UV

end CongruenceModPrime

/-! ## 2. Prime-Limit Localization, Positive Witness, and Sharpness -/

section PrimeLimitAndWitnesses

/-- **Prime-limit Euler-characteristic localization**: if a compact semialgebraic set `S` admits
prime-order linear group actions fixing the same compact semialgebraic subset `F` for arbitrarily
large primes `p`, then `eulerChar S = eulerChar F`. -/
theorem eulerChar_eq_fixedLocus_of_infinite_primes {ι : Type} [Finite ι]
    {S F : Set (ι → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hFcomp : IsCompact F) (hFsa : IsSemialgebraic F)
    (hactions : ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime)
      (G : Type) (_ : Group G) (_ : Fintype G)
      (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))),
        N ≤ p ∧ Fintype.card G = p ∧ (∀ g : G, ∀ x ∈ S, ρ g x ∈ S) ∧ fixedLocus ρ S = F) :
    let _ : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
    let _ : FiniteCWType F := finiteCWType_of_isCompact_isSemialgebraic hFcomp hFsa
    eulerChar S = eulerChar F := by
  have hS_cw : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
  have hF_cw : FiniteCWType F := finiteCWType_of_isCompact_isSemialgebraic hFcomp hFsa
  let _ : FiniteCWType S := hS_cw
  let _ : FiniteCWType F := hF_cw
  by_contra hne
  let d : ℤ := eulerChar S - eulerChar F
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨p, hp_fact, G, _, _, ρ, hp_ge, hcard, hinv, hfix⟩ := hactions (d.natAbs + 1)
  have hdvd := dvd_eulerChar_sub_fixedLocus_of_prime hcard ρ hScomp hSsa hinv
  dsimp only at hdvd
  have hfix_cw : FiniteCWType (fixedLocus ρ S) := finiteCWType_of_isCompact_isSemialgebraic
    (hScomp.of_isClosed_subset (isClosed_fixedLocus ρ hScomp.isClosed) fun _ hx ↦ hx.1)
    (isSemialgebraic_fixedLocus ρ hSsa)
  have hec_fix : @eulerChar (fixedLocus ρ S) _ hfix_cw = @eulerChar F _ hF_cw :=
    eulerChar_congr_set hfix hfix_cw hF_cw
  have hdvd' : (p : ℤ) ∣ d := by
    have heq_d : eulerChar S - eulerChar (fixedLocus ρ S) = d := by
      dsimp only [d]
      rw [eulerChar_congr_inst _ hS_cw, hec_fix]
    rw [← heq_d]
    exact hdvd
  have hp_le : p ≤ d.natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd' hd_ne
  omega

/-- Specialization of `eulerChar_eq_fixedLocus_of_infinite_primes` to `ZMod p` linear actions
defined for all sufficiently large primes `p ≥ N`. -/
theorem eulerChar_eq_fixedLocus_of_linearAut_primes {ι : Type} [Finite ι]
    {S F : Set (ι → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hFcomp : IsCompact F) (hFsa : IsSemialgebraic F)
    (N : ℕ)
    (hactions : ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∃ ρ : Multiplicative (ZMod p) →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
        (∀ g, ∀ x ∈ S, ρ g x ∈ S) ∧ fixedLocus ρ S = F) :
    let _ : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
    let _ : FiniteCWType F := finiteCWType_of_isCompact_isSemialgebraic hFcomp hFsa
    eulerChar S = eulerChar F := by
  refine eulerChar_eq_fixedLocus_of_infinite_primes hScomp hSsa hFcomp hFsa fun M ↦ ?_
  obtain ⟨p, hpM, hp_prime⟩ := Nat.exists_infinite_primes (max M N)
  have _ : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨ρ, hinv, hfix⟩ := hactions p (le_trans (le_max_right M N) hpM)
  exact ⟨p, ⟨hp_prime⟩, Multiplicative (ZMod p), inferInstance, inferInstance, ρ,
    le_trans (le_max_left M N) hpM, by simp, hinv, hfix⟩

private def sphere2Rotation (θ : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private lemma sphere2Rotation_add (θ₁ θ₂ : ℝ) :
    sphere2Rotation (θ₁ + θ₂) = (sphere2Rotation θ₁).comp (sphere2Rotation θ₂) := by
  ext x i
  fin_cases i <;> simp [sphere2Rotation, Real.cos_add, Real.sin_add] <;> ring

private lemma sphere2Rotation_zero : sphere2Rotation 0 = LinearMap.id := by
  ext x i; fin_cases i <;> simp [sphere2Rotation]

private lemma sphere2Rotation_mul_two_pi (k : ℤ) :
    sphere2Rotation ((k : ℝ) * (2 * Real.pi)) = LinearMap.id := by
  ext x i
  have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    simpa [mul_comm] using Real.cos_int_mul_two_pi k
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_int_mul_two_pi 0 k
  fin_cases i <;> simp [sphere2Rotation, hcos, hsin]

/-- Positive `[Nontrivial]` witness: the unit `2`-sphere `S² ⊆ Fin 3 → ℝ` has `eulerChar S² = 2`
computed unconditionally via axial rotation localization. -/
theorem unitSphere2_eulerChar_eq_two :
    let S : Set (Fin 3 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1}
    have hScomp : IsCompact S := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact isClosed_eq (by fun_prop) continuous_const
      · refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun x hx ↦ ?_
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
        have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hx
        fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hSsa : IsSemialgebraic S := by
      have h : S = {x : Fin 3 → ℝ | eval x (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) = eval x 1} := by
        ext x; simp [S]
      rw [h]; exact isSemialgebraic_eval_eq (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) 1
    let _ : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
    eulerChar S = 2 := by
  intro S hScomp hSsa
  have hS_cw : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
  let F : Set (Fin 3 → ℝ) := { ![0, 0, 1], ![0, 0, -1] }
  have hFcomp : IsCompact F := (Set.Finite.insert _ (Set.finite_singleton _)).isCompact
  have hFsa : IsSemialgebraic F := by
    have heq : F = {x : Fin 3 → ℝ | eval x (X 0) = 0} ∩
        {x : Fin 3 → ℝ | eval x (X 1) = 0} ∩
        ({x : Fin 3 → ℝ | eval x (X 2 - 1) = 0} ∪ {x : Fin 3 → ℝ | eval x (X 2 + 1) = 0}) := by
      ext x; simp only [F, mem_insert_iff, mem_singleton_iff, mem_inter_iff, mem_union,
        mem_ofPred_eq, map_sub, map_add, eval_X, map_one, sub_eq_zero]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro ⟨⟨h0, h1⟩, h2 | h2⟩
        · left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; ext i; fin_cases i <;> simp [h0, h1]; linarith
    rw [heq]
    exact ((isSemialgebraic_eval_eq_zero _).inter (isSemialgebraic_eval_eq_zero _)).inter
      ((isSemialgebraic_eval_eq_zero _).union (isSemialgebraic_eval_eq_zero _))
  have hF_cw : FiniteCWType F := finiteCWType_of_isCompact_isSemialgebraic hFcomp hFsa
  have heq_SF : eulerChar S = eulerChar F := by
    refine eulerChar_eq_fixedLocus_of_linearAut_primes hScomp hSsa hFcomp hFsa 3
      fun p hp_prime hp3 ↦ ?_
    let ρ : Multiplicative (ZMod p) →* ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :=
      { toFun := fun g ↦ sphere2Rotation (((g.toAdd.val : ℝ) / p) * (2 * Real.pi))
        map_one' := by simp [sphere2Rotation_zero]; rfl
        map_mul' := fun g₁ g₂ ↦ by
          dsimp only [toAdd_mul]
          let a := g₁.toAdd.val
          let b := g₂.toAdd.val
          let q := (a + b) / p
          have hmod : ((g₁.toAdd + g₂.toAdd).val : ℝ) = (a : ℝ) + (b : ℝ) - (p : ℝ) * (q : ℝ) := by
            have hd : p * q + (a + b) % p = a + b := Nat.div_add_mod (a + b) p
            have hval : (g₁.toAdd + g₂.toAdd).val = (a + b) % p :=
              ZMod.val_add g₁.toAdd g₂.toAdd
            have hcast : (p : ℝ) * (q : ℝ) + (((a + b) % p : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by
              exact_mod_cast hd
            rw [hval]; linarith
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have htheta : (((g₁.toAdd + g₂.toAdd).val : ℝ) / p) * (2 * Real.pi) =
              (((a : ℝ) / p) * (2 * Real.pi) + ((b : ℝ) / p) * (2 * Real.pi)) +
                (((-(q : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [hmod]; push_cast; field_simp [hp0]; ring
          rw [htheta, sphere2Rotation_add, sphere2Rotation_mul_two_pi, LinearMap.comp_id]
          exact sphere2Rotation_add _ _ }
    refine ⟨ρ, fun g x hx ↦ ?_, ?_⟩
    · change (sphere2Rotation _ x) 0 ^ 2 + (sphere2Rotation _ x) 1 ^ 2 +
        (sphere2Rotation _ x) 2 ^ 2 = 1
      have h0 : (sphere2Rotation (((g.toAdd.val : ℝ) / p) * (2 * Real.pi)) x) 0 =
          Real.cos (((g.toAdd.val : ℝ) / p) * (2 * Real.pi)) * x 0 -
            Real.sin (((g.toAdd.val : ℝ) / p) * (2 * Real.pi)) * x 1 := rfl
      have h1 : (sphere2Rotation (((g.toAdd.val : ℝ) / p) * (2 * Real.pi)) x) 1 =
          Real.sin (((g.toAdd.val : ℝ) / p) * (2 * Real.pi)) * x 0 +
            Real.cos (((g.toAdd.val : ℝ) / p) * (2 * Real.pi)) * x 1 := rfl
      have h2 : (sphere2Rotation (((g.toAdd.val : ℝ) / p) * (2 * Real.pi)) x) 2 = x 2 := rfl
      rw [h0, h1, h2]
      have hcs := Real.cos_sq_add_sin_sq (((g.toAdd.val : ℝ) / p) * (2 * Real.pi))
      have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hx
      linear_combination hx' + (x 0 ^ 2 + x 1 ^ 2) * hcs
    · ext x; simp only [mem_fixedLocus, F, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hxS, hxfix⟩
        have h1 := hxfix (Multiplicative.ofAdd (1 : ZMod p))
        have hval1 : (Multiplicative.ofAdd (1 : ZMod p)).toAdd.val = 1 := by
          simp only [toAdd_ofAdd]; exact ZMod.val_one p
        have hpos_θ : 0 < (1 : ℝ) / p * (2 * Real.pi) := by positivity
        have hlt_pi : (1 : ℝ) / p * (2 * Real.pi) < Real.pi := by
          have hp_gt : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p)
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
        have hcos_lt : Real.cos ((1 : ℝ) / p * (2 * Real.pi)) < 1 := by
          refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos1 ↦ ?_
          rw [Real.cos_eq_one_iff] at hcos1
          obtain ⟨k, hk⟩ := hcos1
          have hk0 : (k : ℝ) * (2 * Real.pi) < Real.pi := hk ▸ hlt_pi
          have hkpos : 0 < (k : ℝ) * (2 * Real.pi) := hk ▸ hpos_θ
          have hk_gt0 : (0 : ℤ) < k := by
            by_contra hle; push Not at hle
            have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
            nlinarith [Real.pi_pos]
          have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt0
          nlinarith [Real.pi_pos]
        have h0eq := congrFun h1 0
        have h1eq := congrFun h1 1
        change (sphere2Rotation (((Multiplicative.ofAdd (1 : ZMod p)).toAdd.val : ℝ) / p *
          (2 * Real.pi)) x) 0 = x 0 at h0eq
        change (sphere2Rotation (((Multiplicative.ofAdd (1 : ZMod p)).toAdd.val : ℝ) / p *
          (2 * Real.pi)) x) 1 = x 1 at h1eq
        rw [hval1] at h0eq h1eq
        dsimp only [sphere2Rotation, LinearMap.coe_mk, AddHom.coe_mk] at h0eq h1eq
        simp only [Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h0eq h1eq
        have hsq : (1 - Real.cos ((1 : ℝ) / p * (2 * Real.pi))) * (x 0 ^ 2 + x 1 ^ 2) = 0 := by
          have hs := Real.cos_sq_add_sin_sq ((1 : ℝ) / p * (2 * Real.pi))
          nlinarith [h0eq, h1eq, hs]
        have hx01 : x 0 ^ 2 + x 1 ^ 2 = 0 :=
          (mul_eq_zero.mp hsq).resolve_left (sub_ne_zero.mpr hcos_lt.ne')
        have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx2 : x 2 ^ 2 = 1 := by have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hxS; linarith
        rcases sq_eq_one_iff.mp hx2 with hx2p | hx2n
        · left; ext i; fin_cases i <;> simp [hx0, hx1, hx2p]
        · right; ext i; fin_cases i <;> simp [hx0, hx1, hx2n]
      · rintro (rfl | rfl)
        · refine ⟨by change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1; norm_num, fun g ↦ ?_⟩
          ext i; fin_cases i <;> simp [ρ, sphere2Rotation]
        · refine ⟨by change (0 : ℝ) ^ 2 + 0 ^ 2 + (-1 : ℝ) ^ 2 = 1; norm_num, fun g ↦ ?_⟩
          ext i; fin_cases i <;> simp [ρ, sphere2Rotation]
  let _ : DiscreteTopology F := Finite.instDiscreteTopology
  have hF_two : Nat.card F = 2 := by
    have hne : (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) ≠ ![0, 0, -1] := fun h ↦ by
      have := congrFun h 2; norm_num at this
    let e : F ≃ Bool :=
      { toFun := fun x ↦ if x.1 = ![0, 0, 1] then true else false
        invFun := fun b ↦ if b then ⟨![0, 0, 1], Or.inl rfl⟩ else ⟨![0, 0, -1], Or.inr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hne.symm]
        right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  intro instS
  rw [eulerChar_congr_inst instS hS_cw, heq_SF, eulerChar_congr_inst _ hF_cw,
    eulerChar_of_discreteTopology, hF_two]
  norm_num

/-- Single-prime sharpness counterexample: for `p = 2` acting by sign reflection on
`S = {-1, 1} ⊆ Fin 1 → ℝ`, the congruence `(2 : ℤ) ∣ eulerChar S - eulerChar F` holds (`2 ∣ 2 - 0`),
while `eulerChar S ≠ eulerChar F`, showing that arbitrarily large primes are necessary for
exact localization equality. -/
theorem twoPointReflection_localization_sharpness :
    let S : Set (Fin 1 → ℝ) := { fun _ ↦ 1, fun _ ↦ -1 }
    let ρ : Multiplicative (ZMod 2) →* ((Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) :=
      { toFun := fun g ↦ if g = 1 then LinearMap.id else -LinearMap.id
        map_one' := by simp; rfl
        map_mul' := fun a b ↦ by
          have hcases : ∀ g : Multiplicative (ZMod 2),
              g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := fun g ↦ by
            by_cases hg : g = 1
            · exact Or.inl hg
            · right; exact by revert g hg; decide
          rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
          · simp; rfl
          · simp; rfl
          · simp; rfl
          · have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
              by decide
            have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
            rw [hmul]; simp [hne1]; rfl }
    let F := fixedLocus ρ S
    have hScomp : IsCompact S := (Set.Finite.insert _ (Set.finite_singleton _)).isCompact
    have hSsa : IsSemialgebraic S := by
      have heq : S = {x : Fin 1 → ℝ | eval x (X 0 ^ 2 - 1) = 0} := by
        ext x; simp only [S, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, map_sub, map_pow,
          eval_X, map_one, sub_eq_zero]
        constructor
        · rintro (rfl | rfl) <;> simp
        · intro h
          rcases sq_eq_one_iff.mp h with h1 | h1
          · left; ext i; simp [Fin.eq_zero i, h1]
          · right; ext i; simp [Fin.eq_zero i, h1]
      rw [heq]; exact isSemialgebraic_eval_eq_zero _
    let _ : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
    let _ : FiniteCWType F := finiteCWType_of_isCompact_isSemialgebraic
      (hScomp.of_isClosed_subset (isClosed_fixedLocus ρ hScomp.isClosed) fun _ hx ↦ hx.1)
      (isSemialgebraic_fixedLocus ρ hSsa)
    (2 : ℤ) ∣ eulerChar S - eulerChar F ∧ eulerChar S = 2 ∧ eulerChar F = 0 := by
  intro S ρ F hScomp hSsa
  have hF_empty : F = ∅ := by
    ext x; simp only [F, mem_fixedLocus, mem_empty_iff_false, iff_false]
    rintro ⟨hxS, hxfix⟩
    have h1 := hxfix (Multiplicative.ofAdd (1 : ZMod 2))
    have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then LinearMap.id else -LinearMap.id) x = x
      at h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at h1
    rcases hxS with rfl | rfl
    · have := congrFun h1 0; norm_num at this
    · have := congrFun h1 0; norm_num at this
  have hF_empty_inst : IsEmpty F := ⟨fun ⟨x, hx⟩ ↦ by rw [hF_empty] at hx; exact hx⟩
  let _ : IsEmpty F := hF_empty_inst
  let _ : Finite F := Finite.of_subsingleton
  let _ : DiscreteTopology S := Finite.instDiscreteTopology
  let _ : DiscreteTopology F := Finite.instDiscreteTopology
  have hS_two : Nat.card S = 2 := by
    have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ (fun _ ↦ -1) := fun h ↦ by
      have := congrFun h 0; norm_num at this
    let e : S ≃ Bool :=
      { toFun := fun x ↦ if x.1 = (fun _ ↦ 1) then true else false
        invFun := fun b ↦ if b then ⟨fun _ ↦ 1, Or.inl rfl⟩ else ⟨fun _ ↦ -1, Or.inr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hne.symm]
        right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hF_zero : Nat.card F = 0 := Nat.card_of_isEmpty
  have hS_ec : eulerChar S = 2 := by
    rw [eulerChar_congr_inst _ (FiniteCWType.of_discreteTopology S),
      eulerChar_of_discreteTopology, hS_two]; norm_num
  have hF_ec : eulerChar F = 0 := by
    rw [eulerChar_congr_inst _ (FiniteCWType.of_discreteTopology F),
      eulerChar_of_discreteTopology, hF_zero]; norm_num
  exact ⟨by rw [hS_ec, hF_ec]; norm_num, hS_ec, hF_ec⟩

end PrimeLimitAndWitnesses

end TauCeti
