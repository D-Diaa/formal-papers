module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier
public import PaperLib.AlgebraicTopology.Cohomology.SimplexBoundaryDegree
public import PaperLib.Topology.Dimension.CoveringDimension

import PaperLib.AlgebraicTopology.Cohomology.HopfExtension
import PaperLib.AlgebraicTopology.Cohomology.PolyhedralNerve

/-!
# Alexandroff Cohomological Characterization of Covering Dimension

This module proves the simplex-sweeping sphere-extension characterization of covering dimension for
compact Hausdorff spaces and combines it with the Hopf extension theorem
(`PaperLib.exists_extension_stdSphere_of_subsingleton_relASCohomology`) to deduce Alexandroff's
theorem: if a compact Hausdorff space `Z` satisfies `HasCoveringDimLE Z (n + 1)` and
`¬ HasCoveringDimLE Z n`, then there exists a closed subset `A ⊆ Z` with
`Nontrivial (RelASCohomology Z A (n + 1))`.

## Main declarations

- `PaperLib.hasCoveringDimLE_of_sphere_extension`: sphere-extension criterion for covering
  dimension on compact Hausdorff spaces.
- `PaperLib.exists_isClosed_nontrivial_relASCohomology_of_coveringDim_eq_succ`: Alexandroff's
  cohomological dimension theorem for integral Alexander–Spanier cohomology.

## References

- Alexandroff (1932), *Dimensionstheorie*, *Math. Ann.* 106, 161–238.
- Nagata (1983), *Modern Dimension Theory*, Heldermann Verlag.
-/

public section

open Set Topology AlgebraicTopology

universe u

namespace PaperLib

/-- **Simplex-sweeping sphere-extension criterion for covering dimension**: if `Z` is a compact
Hausdorff space with `HasCoveringDimLE Z (n + 1)` such that every continuous map from a closed
subset `A ⊆ Z` into `StdSphere n` extends continuously to `Z`, then `HasCoveringDimLE Z n`. -/
theorem hasCoveringDimLE_of_sphere_extension
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {n : ℕ}
    (hdim : HasCoveringDimLE Z (n + 1))
    (hext : ∀ (A : Set Z), IsClosed A → ∀ f : C(A, StdSphere n),
      ∃ F : C(Z, StdSphere n), ∀ a : A, F a.1 = f a) :
    HasCoveringDimLE Z n := by
  classical
  intro k U hUo hUcov
  obtain ⟨V, hVo, hVsub, hVcov, hVord⟩ := hdim k U hUo hUcov
  obtain ⟨κ, hκ⟩ := exists_partition_of_unity V hVo hVcov
  have hκ_card : ∀ z : Z, (barySupp (κ z)).card ≤ n + 2 := fun z ↦ by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard
      (fun i hi ↦ hκ z i ((mem_barySupp (κ z) i).mp hi)) (Set.toFinite _)).trans (hVord z)
  have hκ_supp : ∀ z : Z, ∀ i ∈ barySupp (κ z), z ∈ V i := fun z i hi ↦
    hκ z i ((mem_barySupp (κ z) i).mp hi)
  have hsweep : ∀ (T : Finset (Finset (Fin k))),
      (∀ s ∈ T, s.card = n + 2) →
      ∀ φ : C(Z, Bary k),
        (∀ z : Z, (barySupp (φ z)).card ≤ n + 1 ∨ barySupp (φ z) ∈ T) →
        (∀ z : Z, ∀ i ∈ barySupp (φ z), z ∈ V i) →
        ∃ Φ : C(Z, Bary k),
          (∀ z : Z, (barySupp (Φ z)).card ≤ n + 1) ∧
          (∀ z : Z, ∀ i ∈ barySupp (Φ z), z ∈ V i) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ φ hφT hφV
      exact ⟨φ, fun z ↦ (hφT z).elim id fun h ↦ absurd h (Finset.notMem_empty _), hφV⟩
    | @insert σ T hσT ihT =>
      intro hTcard φ hφT hφV
      have hσ : σ.card = n + 2 := hTcard σ (Finset.mem_insert_self σ T)
      have hTcard' : ∀ s ∈ T, s.card = n + 2 := fun s hs ↦
        hTcard s (Finset.mem_insert_of_mem hs)
      let Aσ : Set Z := {z : Z | φ z ∈ ClosedSimplex σ}
      have hAσ : IsClosed Aσ := (isClosed_closedSimplex σ).preimage φ.continuous
      let Bσ : Set Z :=
        {z : Z | φ z ∈ ClosedSimplex σ ∧
          ∃ j : Fin (n + 2), (φ z).1 (σ.orderEmbOfFin hσ j) = 0}
      have hBσ_eq : Bσ = Aσ ∩ ⋃ j : Fin (n + 2), {z : Z | (φ z).1 (σ.orderEmbOfFin hσ j) = 0} := by
        ext z
        simp only [Bσ, Aσ, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      have hBσ : IsClosed Bσ := by
        rw [hBσ_eq]
        refine hAσ.inter (isClosed_iUnion_of_finite fun j ↦ ?_)
        exact isClosed_singleton.preimage
          (((continuous_apply (σ.orderEmbOfFin hσ j)).comp continuous_subtype_val).comp
            φ.continuous)
      have hBσ_pb_bdry : ∀ z : Bσ,
          ∃ j : Fin (n + 2), (pullBackSimplex hσ ⟨φ z.1, z.2.1⟩).1 j = 0 := fun z ↦ by
        rcases z.2.2 with ⟨j, hj⟩
        have happ := congrArg (fun p : Bary k ↦ p.1 (σ.orderEmbOfFin hσ j))
          (affineSimplex_pullBackSimplex hσ ⟨φ z.1, z.2.1⟩)
        rw [affineSimplex_apply_of_injective (σ.orderEmbOfFin hσ).injective] at happ
        exact ⟨j, happ.trans hj⟩
      let fσ : C(Bσ, StdSphere n) :=
        ⟨fun z ↦ stdSimplexBdryHomeomorphStdSphere n
            ⟨pullBackSimplex hσ ⟨φ z.1, z.2.1⟩, hBσ_pb_bdry z⟩,
          (stdSimplexBdryHomeomorphStdSphere n).continuous.comp
            (((pullBackSimplex hσ).continuous.comp
              ((φ.continuous.comp continuous_subtype_val).subtype_mk fun z ↦ z.2.1)).subtype_mk
                hBσ_pb_bdry)⟩
      obtain ⟨Fσ, hFσ⟩ := hext Bσ hBσ fσ
      let ψσ : C(Z, Bary k) :=
        ⟨fun z ↦ affineSimplex (σ.orderEmbOfFin hσ)
            ((stdSimplexBdryHomeomorphStdSphere n).symm (Fσ z)).1,
          (affineSimplex (σ.orderEmbOfFin hσ)).continuous.comp
            (continuous_subtype_val.comp
              ((stdSimplexBdryHomeomorphStdSphere n).symm.continuous.comp Fσ.continuous))⟩
      have hψσ_card : ∀ z : Z, (barySupp (ψσ z)).card ≤ n + 1 := fun z ↦ by
        let t : StdSimplexBdry (n + 1) := (stdSimplexBdryHomeomorphStdSphere n).symm (Fσ z)
        have hsub := barySupp_affineSimplex_orderEmbOfFin_subset hσ t.1
        have hne : barySupp (affineSimplex (σ.orderEmbOfFin hσ) t.1) ≠ σ := by
          obtain ⟨j, hj⟩ := t.2
          intro hEq
          have hmem : σ.orderEmbOfFin hσ j ∈
              barySupp (affineSimplex (σ.orderEmbOfFin hσ) t.1) := by
            rw [hEq]; exact Finset.orderEmbOfFin_mem σ hσ j
          rw [mem_barySupp,
            affineSimplex_apply_of_injective (σ.orderEmbOfFin hσ).injective] at hmem
          exact hmem hj
        have hlt : (barySupp (affineSimplex (σ.orderEmbOfFin hσ) t.1)).card < σ.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        change (barySupp (affineSimplex (σ.orderEmbOfFin hσ) t.1)).card ≤ n + 1
        omega
      have hψσ_eq_Bσ : ∀ z : Z, z ∈ Bσ → ψσ z = φ z := fun z hz ↦ by
        change affineSimplex (σ.orderEmbOfFin hσ)
          ((stdSimplexBdryHomeomorphStdSphere n).symm (Fσ z)).1 = φ z
        rw [hFσ ⟨z, hz⟩]
        change affineSimplex (σ.orderEmbOfFin hσ)
          ((stdSimplexBdryHomeomorphStdSphere n).symm
            (stdSimplexBdryHomeomorphStdSphere n
              ⟨pullBackSimplex hσ ⟨φ z, hz.1⟩, hBσ_pb_bdry ⟨z, hz⟩⟩)).1 = φ z
        rw [(stdSimplexBdryHomeomorphStdSphere n).symm_apply_apply]
        exact affineSimplex_pullBackSimplex hσ ⟨φ z, hz.1⟩
      have hψσ_V : ∀ z : Z, z ∈ Aσ → ∀ i ∈ barySupp (ψσ z), z ∈ V i := fun z hzA i hi ↦ by
        by_cases hzB : z ∈ Bσ
        · rw [hψσ_eq_Bσ z hzB] at hi
          exact hφV z i hi
        · have hiσ : i ∈ σ :=
            barySupp_affineSimplex_orderEmbOfFin_subset hσ _ hi
          have hrange : i ∈ Set.range (σ.orderEmbOfFin hσ) := by
            rw [Finset.range_orderEmbOfFin σ hσ]; exact hiσ
          obtain ⟨j, rfl⟩ := hrange
          have hne0 : (φ z).1 (σ.orderEmbOfFin hσ j) ≠ 0 := fun h0 ↦ hzB ⟨hzA, j, h0⟩
          exact hφV z _ ((mem_barySupp (φ z) _).mpr hne0)
      let Krest : Finset (Fin k) → Prop := fun s ↦ s.card ≤ n + 1 ∨ s ∈ T
      have hKrest_down : ∀ a b, a ⊆ b → Krest b → Krest a := fun a b hab hb ↦ by
        rcases hb with hle | hbT
        · exact Or.inl ((Finset.card_le_card hab).trans hle)
        · by_cases heq : a = b
          · exact Or.inr (heq ▸ hbT)
          · have hlt : a.card < b.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab, heq⟩)
            have hbc := hTcard' b hbT
            exact Or.inl (by omega)
      let Cσ : Set Z := φ ⁻¹' PolySet k Krest
      have hCσ : IsClosed Cσ := (isClosed_polySet hKrest_down).preimage φ.continuous
      have hUnion : Aσ ∪ Cσ = univ := by
        refine eq_univ_of_forall fun z ↦ ?_
        rcases hφT z with hle | hins
        · exact Or.inr (Or.inl hle)
        · rcases Finset.mem_insert.mp hins with hEq | hzT
          · exact Or.inl (mem_closedSimplex_iff.mpr (hEq ▸ Finset.Subset.rfl))
          · exact Or.inr (Or.inr hzT)
      have hInter_sub : ∀ z : Z, z ∈ Aσ → z ∈ Cσ → z ∈ Bσ := fun z hzA hzC ↦ by
        refine ⟨hzA, ?_⟩
        by_contra hnone
        push Not at hnone
        have hEq : barySupp (φ z) = σ := by
          apply Finset.Subset.antisymm (mem_closedSimplex_iff.mp hzA)
          intro i hi
          have hrange : i ∈ Set.range (σ.orderEmbOfFin hσ) := by
            rw [Finset.range_orderEmbOfFin σ hσ]; exact hi
          obtain ⟨j, rfl⟩ := hrange
          exact (mem_barySupp (φ z) _).mpr (hnone j)
        rcases hzC with hle | hzT
        · rw [hEq, hσ] at hle; omega
        · exact hσT (hEq ▸ hzT)
      let φraw : Z → Bary k := fun z ↦ if z ∈ Aσ then ψσ z else φ z
      have hφraw_Cσ : ∀ z ∈ Cσ, φraw z = φ z := fun z hzC ↦ by
        by_cases hzA : z ∈ Aσ
        · simp only [φraw, hzA, ↓reduceIte]
          exact hψσ_eq_Bσ z (hInter_sub z hzA hzC)
        · simp only [φraw, hzA, ↓reduceIte]
      have hφraw_cont : Continuous φraw := by
        rw [← continuousOn_univ, ← hUnion]
        refine ContinuousOn.union_of_isClosed ?_ ?_ hAσ hCσ
        · exact ψσ.continuous.continuousOn.congr fun z hz ↦ by simp [φraw, hz]
        · exact φ.continuous.continuousOn.congr fun z hz ↦ hφraw_Cσ z hz
      let φ' : C(Z, Bary k) := ⟨φraw, hφraw_cont⟩
      refine ihT hTcard' φ' (fun z ↦ ?_) (fun z i hi ↦ ?_)
      · by_cases hzA : z ∈ Aσ
        · change (barySupp (φraw z)).card ≤ n + 1 ∨ barySupp (φraw z) ∈ T
          simp only [φraw, hzA, ↓reduceIte]
          exact Or.inl (hψσ_card z)
        · have hzC : z ∈ Cσ := (mem_union _ _ _).mp (hUnion ▸ mem_univ z) |>.resolve_left hzA
          change (barySupp (φraw z)).card ≤ n + 1 ∨ barySupp (φraw z) ∈ T
          simp only [φraw, hzA, ↓reduceIte]
          exact hzC
      · by_cases hzA : z ∈ Aσ
        · change i ∈ barySupp (φraw z) at hi
          simp only [φraw, hzA, ↓reduceIte] at hi
          exact hψσ_V z hzA i hi
        · change i ∈ barySupp (φraw z) at hi
          simp only [φraw, hzA, ↓reduceIte] at hi
          exact hφV z i hi
  let S : Finset (Finset (Fin k)) := Finset.univ.filter fun s ↦ s.card = n + 2
  have hScard : ∀ s ∈ S, s.card = n + 2 := fun s hs ↦ (Finset.mem_filter.mp hs).2
  have hκS : ∀ z : Z, (barySupp (κ z)).card ≤ n + 1 ∨ barySupp (κ z) ∈ S := fun z ↦ by
    have hle := hκ_card z
    by_cases h1 : (barySupp (κ z)).card ≤ n + 1
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  obtain ⟨Φ, hΦcard, hΦV⟩ := hsweep S hScard κ hκS hκ_supp
  let W : Fin k → Set Z := fun i ↦ {z : Z | 0 < (Φ z).1 i}
  refine ⟨W, fun i ↦ isOpen_lt continuous_const
      (((continuous_apply i).comp continuous_subtype_val).comp Φ.continuous),
    fun i z hz ↦ hVsub i (hΦV z i ((mem_barySupp (Φ z) i).mpr (ne_of_gt hz))),
    eq_univ_of_forall fun z ↦ ?_, fun z ↦ ?_⟩
  · by_contra hnone
    simp only [mem_iUnion, W, mem_ofPred_eq, not_exists, not_lt] at hnone
    have h0 : ∑ i : Fin k, (Φ z).1 i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) ((Φ z).2.1 i)
    linarith [(Φ z).2.2]
  · have hEq : {i : Fin k | z ∈ W i} = (barySupp (Φ z) : Set (Fin k)) := by
      ext i
      simp only [W, mem_ofPred_eq, Finset.mem_coe, mem_barySupp]
      exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne ((Φ z).2.1 i) hne.symm⟩
    rw [hEq, Set.ncard_coe_finset]
    exact hΦcard z

/-- **Alexandroff Cohomological Dimension Theorem**: if `Z` is a compact Hausdorff space with
`HasCoveringDimLE Z (n + 1)` and `¬ HasCoveringDimLE Z n`, then there exists a closed subset
`A ⊆ Z` such that the relative integral Alexander–Spanier cohomology group
`RelASCohomology Z A (n + 1)` is nontrivial. -/
theorem exists_isClosed_nontrivial_relASCohomology_of_coveringDim_eq_succ
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {n : ℕ}
    (hdim : HasCoveringDimLE Z (n + 1)) (hnot : ¬ HasCoveringDimLE Z n) :
    ∃ A : Set Z, IsClosed A ∧ Nontrivial (RelASCohomology Z A (n + 1)) := by
  by_contra hall
  push Not at hall
  apply hnot
  refine hasCoveringDimLE_of_sphere_extension hdim fun A hA f ↦ ?_
  exact exists_extension_stdSphere_of_subsingleton_relASCohomology hA hdim (hall A hA) f

end PaperLib
