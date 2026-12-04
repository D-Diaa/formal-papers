/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.UnitaryPeterssonSchur

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Group
import Mathlib.Topology.Instances.Matrix

/-!
# Locally Finite Coset Measure Proportionality and Unimodular Quotient Unfolding

Let $G_0$ be a locally compact, second-countable, Hausdorff topological group and $\Lambda \le G_0$
a discrete subgroup. This section proves proportionality of any two open-positive, compactly finite,
right-$G_0$-invariant Borel measures on $\Lambda \backslash G_0$ and constructs the canonical
unimodular quotient measure with exact lattice and subgroup-tower unfolding.

## Main declarations

- `measurable_leftCosetEval_of_discrete`
- `rightInvariantCosetMeasure_eq_smul_of_locallyFinite`
- `exists_unimodularDiscreteQuotientMeasure`
-/

public noncomputable section

open AutomorphicForm

namespace PaperLib

open Filter Function IsDedekindDomain Matrix _root_.NumberField Set Topology
open MeasureTheory hiding RightCosetQuotient
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal _root_.NumberField
open scoped _root_.NumberField.AdeleRing
open scoped Pointwise

open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-! ### 1. Borel Measurability and Proportionality of Locally Finite Coset Measures -/

section LocallyFiniteProportionality

private lemma countable_of_discrete_sc_lfc {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [DiscreteTopology X] : Countable X := by
  have _ : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hs_univ : s = Set.univ := by
    rw [← hs_dense.closure_eq]
    exact (isClosed_discrete s).closure_eq.symm
  have _ : Countable (Set.univ : Set X) := hs_univ ▸ hs_cnt.to_subtype
  exact (Equiv.Set.univ X).symm.countable_iff.mpr inferInstance

/-- For any second-countable Hausdorff topological group $G_0$, discrete subgroup $\Lambda \le G_0$,
and $\Lambda$-left-invariant Borel-measurable map $f : G_0 \to \beta$, `leftCosetEval Λ f` is Borel
measurable on $\Lambda \backslash G_0$. -/
theorem measurable_leftCosetEval_of_discrete {G₀ β : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [SecondCountableTopology G₀] [Zero β] [MeasurableSpace β]
    (Λ : Subgroup G₀) [DiscreteTopology Λ]
    {f : G₀ → β} (hinv : IsLeftSubgroupInvariant Λ f)
    (hf : @Measurable G₀ β (borel G₀) _ f) :
    @Measurable (RightCosetQuotient Λ) β (borel (RightCosetQuotient Λ)) _ (leftCosetEval Λ f) := by
  let _ : MeasurableSpace G₀ := borel G₀
  have _ : BorelSpace G₀ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
  have _ : BorelSpace (RightCosetQuotient Λ) := ⟨rfl⟩
  let πΛ : G₀ → RightCosetQuotient Λ := Quotient.mk (QuotientGroup.rightRel Λ)
  have hπ_cont : Continuous πΛ := continuous_quot_mk
  have hπ_open : IsOpenMap πΛ := AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Λ
  have hone_open : IsOpen ({(1 : Λ)} : Set Λ) := isOpen_discrete _
  obtain ⟨W₀, hW₀_open, hW₀_pre⟩ := isOpen_induced_iff.mp hone_open
  have h1W₀ : (1 : G₀) ∈ W₀ := by
    have hm : (1 : Λ) ∈ Subtype.val ⁻¹' W₀ := hW₀_pre ▸ Set.mem_singleton (1 : Λ)
    exact hm
  have hW₀_inter : ∀ g ∈ W₀, g ∈ Λ → g = 1 := fun g hgW hgΛ ↦ by
    have hm : (⟨g, hgΛ⟩ : Λ) ∈ ({(1 : Λ)} : Set Λ) := hW₀_pre ▸ hgW
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hm)
  have hnhds : (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₀ ∈ 𝓝 ((1 : G₀), (1 : G₀)) :=
    (hW₀_open.preimage (continuous_fst.mul continuous_snd.inv)).mem_nhds (by simpa using h1W₀)
  rw [nhds_prod_eq] at hnhds
  obtain ⟨Va, hVa, Vb, hVb, hVab⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp (Filter.inter_mem hVa hVb)
  let U_at : G₀ → Set G₀ := fun x ↦ (· * x) '' V
  have hU_open : ∀ x : G₀, IsOpen (U_at x) := fun x ↦ (Homeomorph.mulRight x).isOpenMap V hV_open
  have hπ_inj : ∀ x : G₀, Set.InjOn πΛ (U_at x) := by
    rintro x _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
    dsimp only at heq ⊢
    have hrel : (b * x) * (a * x)⁻¹ ∈ Λ := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
    have hs : (b * x) * (a * x)⁻¹ = b * a⁻¹ := by group
    rw [hs] at hrel
    have hba_W : (b, a) ∈ (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₀ :=
      hVab ⟨(hV_sub hb).1, (hV_sub ha).2⟩
    rw [mul_inv_eq_one.mp (hW₀_inter (b * a⁻¹) hba_W hrel)]
  obtain ⟨Sc, hSc_cnt, hSc_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U_at hU_open
  have hSc_univ : (⋃ x ∈ Sc, U_at x) = Set.univ := by
    rw [hSc_cov]
    exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, 1, h1V, one_mul x⟩
  have hSc_ne : Sc.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hSc_univ
    have hm : (1 : G₀) ∈ (⋃ x ∈ (∅ : Set G₀), U_at x) := hSc_univ ▸ Set.mem_univ 1
    simp at hm
  obtain ⟨xs, rfl⟩ := hSc_cnt.exists_eq_range hSc_ne
  let U : ℕ → Set G₀ := fun m ↦ U_at (xs m)
  have hU_m_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦ hU_open (xs m)
  have hU_cover : (⋃ m : ℕ, U m) = Set.univ := by
    ext g
    refine ⟨fun _ ↦ Set.mem_univ g, fun hg ↦ ?_⟩
    obtain ⟨_, ⟨m, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp (hSc_univ ▸ hg)
    exact Set.mem_iUnion.mpr ⟨m, hx⟩
  let VQ : ℕ → Set (RightCosetQuotient Λ) := fun m ↦ πΛ '' U m
  have hVQ_open : ∀ m : ℕ, IsOpen (VQ m) := fun m ↦ hπ_open (U m) (hU_m_open m)
  intro B hB
  have hpre : leftCosetEval Λ f ⁻¹' B = ⋃ m : ℕ, πΛ '' (U m ∩ f ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff]
    constructor
    · intro hzB
      obtain ⟨g, rfl⟩ := Quotient.exists_rep z
      obtain ⟨m, hgm⟩ := Set.mem_iUnion.mp (hU_cover ▸ Set.mem_univ g)
      rw [leftCosetEval_mk hinv] at hzB
      exact ⟨m, g, ⟨hgm, hzB⟩, rfl⟩
    · rintro ⟨m, g, ⟨_, hgB⟩, rfl⟩
      rwa [leftCosetEval_mk hinv]
  rw [hpre]
  refine MeasurableSet.iUnion fun m ↦ ?_
  let locEq : U m ≃ VQ m :=
    Equiv.ofBijective (fun u ↦ ⟨πΛ u.1, u.1, u.2, rfl⟩)
      ⟨fun u₁ u₂ h ↦ Subtype.ext (hπ_inj (xs m) u₁.2 u₂.2 (congrArg Subtype.val h)),
       fun ⟨_, g, hgU, rfl⟩ ↦ ⟨⟨g, hgU⟩, rfl⟩⟩
  let e_m : U m ≃ₜ VQ m :=
    { toEquiv := locEq
      continuous_toFun := (hπ_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine continuous_def.mpr fun W hW ↦ ?_
        have hW_open : IsOpen (πΛ '' ((Subtype.val : U m → G₀) '' W)) :=
          hπ_open _ ((hU_m_open m).isOpenMap_subtype_val W hW)
        have hpre_W : locEq.symm ⁻¹' W =
            (Subtype.val : VQ m → RightCosetQuotient Λ) ⁻¹'
              (πΛ '' ((Subtype.val : U m → G₀) '' W)) := by
          ext v
          simp only [Set.mem_preimage, Set.mem_image]
          refine ⟨fun hv ↦ ⟨(locEq.symm v).1, ⟨locEq.symm v, hv, rfl⟩,
            congrArg Subtype.val (locEq.apply_symm_apply v)⟩, ?_⟩
          rintro ⟨g, ⟨u, huW, rfl⟩, hπu⟩
          have heq_u : locEq.symm v = u := by
            apply locEq.injective
            rw [locEq.apply_symm_apply]
            exact Subtype.ext hπu.symm
          rwa [heq_u]
        change IsOpen (locEq.symm ⁻¹' W)
        rw [hpre_W]
        exact hW_open.preimage continuous_subtype_val }
  have himg_eq : πΛ '' (U m ∩ f ⁻¹' B) =
      (Subtype.val : VQ m → RightCosetQuotient Λ) ''
        (e_m '' ((Subtype.val : U m → G₀) ⁻¹' (f ⁻¹' B))) := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, ⟨hgU, hgB⟩, rfl⟩
      exact ⟨e_m ⟨g, hgU⟩, ⟨⟨g, hgU⟩, hgB, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨g, hgU⟩, hgB, rfl⟩, rfl⟩
      exact ⟨g, ⟨hgU, hgB⟩, rfl⟩
  rw [himg_eq]
  exact (MeasurableEmbedding.subtype_coe (hVQ_open m).measurableSet).measurableSet_image.mpr
    (e_m.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      ((hf hB).preimage continuous_subtype_val.measurable))

/-- **Proportionality of Compactly Finite Right-Invariant Borel Coset Measures**: for any locally
compact, second-countable, Hausdorff group $G_0$, discrete subgroup $\Lambda \le G_0$, and two
open-positive, compactly finite, right-$G_0$-invariant Borel measures $\mu_1, \mu_2$ on
$\Lambda \backslash G_0$, there exists $c > 0$ such that $\mu_1 = \mathrm{ENNReal.ofReal}\,c \bullet
\mu_2$. -/
theorem rightInvariantCosetMeasure_eq_smul_of_locallyFinite {G₀ : Type*} [Group G₀]
    [TopologicalSpace G₀] [IsTopologicalGroup G₀] [LocallyCompactSpace G₀]
    [SecondCountableTopology G₀] (Λ : Subgroup G₀) [DiscreteTopology Λ]
    (μ₁ μ₂ : @Measure (RightCosetQuotient Λ) (borel (RightCosetQuotient Λ)))
    (hpos₁ : @Measure.IsOpenPosMeasure _ _ (borel (RightCosetQuotient Λ)) μ₁)
    (hloc₁ : ∀ K : Set (RightCosetQuotient Λ), IsCompact K →
      (let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
       μ₁ K < ⊤))
    (hinv₁ : @IsRightInvariantCosetMeasure G₀ _ Λ (borel (RightCosetQuotient Λ)) μ₁)
    (hpos₂ : @Measure.IsOpenPosMeasure _ _ (borel (RightCosetQuotient Λ)) μ₂)
    (hloc₂ : ∀ K : Set (RightCosetQuotient Λ), IsCompact K →
      (let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
       μ₂ K < ⊤))
    (hinv₂ : @IsRightInvariantCosetMeasure G₀ _ Λ (borel (RightCosetQuotient Λ)) μ₂) :
    let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
    ∃ c : ℝ, 0 < c ∧ μ₁ = ENNReal.ofReal c • μ₂ := by
  let _ : MeasurableSpace G₀ := borel G₀
  have _ : BorelSpace G₀ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
  have _ : BorelSpace (RightCosetQuotient Λ) := ⟨rfl⟩
  have _ : Countable Λ := countable_of_discrete_sc_lfc
  let πΛ : G₀ → RightCosetQuotient Λ := Quotient.mk (QuotientGroup.rightRel Λ)
  have hπ_cont : Continuous πΛ := continuous_quot_mk
  have hπ_open : IsOpenMap πΛ := AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Λ
  have hone_open : IsOpen ({(1 : Λ)} : Set Λ) := isOpen_discrete _
  obtain ⟨W₀, hW₀_open, hW₀_pre⟩ := isOpen_induced_iff.mp hone_open
  have h1W₀ : (1 : G₀) ∈ W₀ := by
    have hmem : (1 : Λ) ∈ Subtype.val ⁻¹' W₀ := hW₀_pre ▸ Set.mem_singleton (1 : Λ)
    exact hmem
  have hW₀_inter : ∀ g ∈ W₀, g ∈ Λ → g = 1 := fun g hgW hgΛ ↦ by
    have hm : (⟨g, hgΛ⟩ : Λ) ∈ ({(1 : Λ)} : Set Λ) := hW₀_pre ▸ hgW
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hm)
  have hnhds : (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₀ ∈ 𝓝 ((1 : G₀), (1 : G₀)) :=
    (hW₀_open.preimage (continuous_fst.mul continuous_snd.inv)).mem_nhds (by simpa using h1W₀)
  rw [nhds_prod_eq] at hnhds
  obtain ⟨V₁, hV₁_nhds, V₂, hV₂_nhds, hV_sub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨K_nb, hK_nb_comp, hK_nb_nhds⟩ := exists_compact_mem_nhds (1 : G₀)
  obtain ⟨V, hV_sub_all, hV_open, h1V⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hV₁_nhds hV₂_nhds) hK_nb_nhds)
  have hVV : ∀ a ∈ V, ∀ b ∈ V, a * b⁻¹ ∈ W₀ := fun a ha b hb ↦ by
    have hmem : (a, b) ∈ (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₀ :=
      hV_sub ⟨(hV_sub_all ha).1.1, (hV_sub_all hb).1.2⟩
    exact hmem
  let U_at : G₀ → Set G₀ := fun x ↦ (· * x) '' V
  have hU_open : ∀ x : G₀, IsOpen (U_at x) := fun x ↦ (Homeomorph.mulRight x).isOpenMap V hV_open
  have hx_mem : ∀ x : G₀, x ∈ U_at x := fun x ↦ ⟨1, h1V, one_mul x⟩
  have hπ_inj_U : ∀ x : G₀, Set.InjOn πΛ (U_at x) := by
    rintro x _ ⟨a, haV, rfl⟩ _ ⟨b, hbV, rfl⟩ heq
    have hrel : (b * x) * (a * x)⁻¹ ∈ Λ := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
    have hsimp : (b * x) * (a * x)⁻¹ = b * a⁻¹ := by group
    rw [hsimp] at hrel
    rw [mul_inv_eq_one.mp (hW₀_inter (b * a⁻¹) (hVV b hbV a haV) hrel)]
  obtain ⟨S_cov, hS_cnt, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U_at hU_open
  have hS_univ : (⋃ x ∈ S_cov, U_at x) = Set.univ := by
    rw [hS_cov]
    exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hx_mem x⟩
  have hS_nonempty : S_cov.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hS_univ
    have hmem1 : (1 : G₀) ∈ (⋃ x ∈ (∅ : Set G₀), U_at x) := hS_univ ▸ Set.mem_univ 1
    simp at hmem1
  obtain ⟨x_seq, rfl⟩ := hS_cnt.exists_eq_range hS_nonempty
  let U : ℕ → Set G₀ := fun m ↦ U_at (x_seq m)
  have hU_m_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦ hU_open (x_seq m)
  have hU_m_cover : (⋃ m : ℕ, U m) = Set.univ := by
    ext g
    refine ⟨fun _ ↦ Set.mem_univ g, fun hg ↦ ?_⟩
    obtain ⟨_, ⟨m, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp (hS_univ ▸ hg)
    exact Set.mem_iUnion.mpr ⟨m, hx⟩
  let VQ : ℕ → Set (RightCosetQuotient Λ) := fun m ↦ πΛ '' U m
  have hVQ_open : ∀ m : ℕ, IsOpen (VQ m) := fun m ↦ hπ_open (U m) (hU_m_open m)
  have hVQ_lt : ∀ (μ : Measure (RightCosetQuotient Λ)),
      (∀ K : Set (RightCosetQuotient Λ), IsCompact K → μ K < ⊤) →
      ∀ m : ℕ, μ (VQ m) < ⊤ := fun μ hloc m ↦ by
    let K_m : Set (RightCosetQuotient Λ) := πΛ '' ((· * x_seq m) '' K_nb)
    have hKm_comp : IsCompact K_m :=
      (hK_nb_comp.image (continuous_id.mul continuous_const)).image hπ_cont
    have hsub : VQ m ⊆ K_m :=
      Set.image_mono (Set.image_mono fun v hv ↦ (hV_sub_all hv).2)
    exact (measure_mono hsub).trans_lt (hloc K_m hKm_comp)
  have hVQ_cover : ∀ z : RightCosetQuotient Λ, ∃ m : ℕ, z ∈ VQ m := fun z ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    obtain ⟨m, hgm⟩ := Set.mem_iUnion.mp (hU_m_cover ▸ Set.mem_univ g)
    exact ⟨m, g, hgm, rfl⟩
  let locEquiv : ∀ m : ℕ, U m ≃ VQ m := fun m ↦
    Equiv.ofBijective (fun u ↦ ⟨πΛ u.1, u.1, u.2, rfl⟩)
      ⟨fun u₁ u₂ h ↦ Subtype.ext (hπ_inj_U (x_seq m) u₁.2 u₂.2 (congrArg Subtype.val h)),
       fun ⟨_, g, hgU, rfl⟩ ↦ ⟨⟨g, hgU⟩, rfl⟩⟩
  have hloc_symm_cont : ∀ m : ℕ, Continuous (fun v : VQ m ↦ ((locEquiv m).symm v).1) := by
    intro m
    refine continuous_def.mpr fun W hW ↦ ?_
    let W_U : Set (U m) := (Subtype.val : U m → G₀) ⁻¹' W
    have hQ_open : IsOpen (πΛ '' ((Subtype.val : U m → G₀) '' W_U)) :=
      hπ_open _ ((hU_m_open m).isOpenMap_subtype_val W_U (hW.preimage continuous_subtype_val))
    have hpre_eq : (fun v : VQ m ↦ ((locEquiv m).symm v).1) ⁻¹' W =
        (Subtype.val : VQ m → RightCosetQuotient Λ) ⁻¹'
          (πΛ '' ((Subtype.val : U m → G₀) '' W_U)) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hv
        exact ⟨((locEquiv m).symm v).1, ⟨(locEquiv m).symm v, hv, rfl⟩,
          congrArg Subtype.val ((locEquiv m).apply_symm_apply v)⟩
      · rintro ⟨g, ⟨u, huW, rfl⟩, hπu⟩
        have heq_u : (locEquiv m).symm v = u := by
          apply (locEquiv m).injective
          rw [(locEquiv m).apply_symm_apply]
          exact Subtype.ext hπu.symm
        rwa [heq_u]
    rw [hpre_eq]
    exact hQ_open.preimage continuous_subtype_val
  classical
  let idxOf : RightCosetQuotient Λ → ℕ := fun z ↦ Nat.find (hVQ_cover z)
  let A_part : ℕ → Set (RightCosetQuotient Λ) := fun m ↦ VQ m \ ⋃ k ∈ Finset.range m, VQ k
  have hA_meas : ∀ m : ℕ, MeasurableSet (A_part m) := fun m ↦
    (hVQ_open m).measurableSet.diff
      (Finset.measurableSet_biUnion _ fun k _ ↦ (hVQ_open k).measurableSet)
  have hidx_iff : ∀ (z : RightCosetQuotient Λ) (m : ℕ), idxOf z = m ↔ z ∈ A_part m := by
    intro z m
    dsimp only [idxOf, A_part]
    rw [Nat.find_eq_iff (hVQ_cover z)]
    simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists]
  have hA_disj : Pairwise (Disjoint on A_part) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne (((hidx_iff z m₁).mpr hz₁).symm.trans ((hidx_iff z m₂).mpr hz₂))
  have hA_iUnion : (⋃ m : ℕ, A_part m) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ⟨idxOf z, (hidx_iff z _).mp rfl⟩
  let σ : RightCosetQuotient Λ → G₀ := fun z ↦
    ((locEquiv (idxOf z)).symm ⟨z, Nat.find_spec (hVQ_cover z)⟩).1
  have hπ_σ : ∀ z : RightCosetQuotient Λ, πΛ (σ z) = z := fun z ↦
    congrArg Subtype.val ((locEquiv (idxOf z)).apply_symm_apply _)
  have hσ_meas : Measurable σ := by
    intro B hB
    have hpre : σ ⁻¹' B = ⋃ m : ℕ, A_part m ∩
        (Subtype.val : VQ m → RightCosetQuotient Λ) ''
          ((fun v : VQ m ↦ ((locEquiv m).symm v).1) ⁻¹' B) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
      refine ⟨fun hzB ↦ ⟨idxOf z, (hidx_iff z _).mp rfl, ⟨z, Nat.find_spec (hVQ_cover z)⟩,
        hzB, rfl⟩, ?_⟩
      rintro ⟨m, hzA, ⟨z', _⟩, hz'B, rfl⟩
      have hm : idxOf z' = m := (hidx_iff z' m).mpr hzA
      subst hm
      exact hz'B
    rw [hpre]
    refine MeasurableSet.iUnion fun m ↦ (hA_meas m).inter ?_
    exact (MeasurableEmbedding.subtype_coe (hVQ_open m).measurableSet).measurableSet_image.mpr
      ((hloc_symm_cont m).measurable hB)
  let liftM : Measure (RightCosetQuotient Λ) → Measure G₀ := fun μ ↦
    Measure.sum fun γ : Λ ↦ Measure.map (fun z ↦ (γ : G₀) * σ z) μ
  have hlift_apply : ∀ (μ : Measure (RightCosetQuotient Λ)) {B : Set G₀}, MeasurableSet B →
      liftM μ B = ∫⁻ z, (∑' γ : Λ, B.indicator 1 ((γ : G₀) * σ z)) ∂μ := by
    intro μ B hB
    have hmap_γ : ∀ γ : Λ, Measurable (fun z : RightCosetQuotient Λ ↦ (γ : G₀) * σ z) :=
      fun γ ↦ (continuous_const.mul continuous_id).measurable.comp hσ_meas
    rw [Measure.sum_apply _ hB]
    have h1 : ∀ γ : Λ, Measure.map (fun z ↦ (γ : G₀) * σ z) μ B =
        ∫⁻ z, B.indicator 1 ((γ : G₀) * σ z) ∂μ := fun γ ↦ by
      rw [Measure.map_apply (hmap_γ γ) hB, ← lintegral_indicator_one ((hmap_γ γ) hB)]
      rfl
    simp_rw [h1]
    exact (lintegral_tsum fun γ ↦
      (Measurable.indicator measurable_const hB).comp (hmap_γ γ) |>.aemeasurable).symm
  have hfiber_coset : ∀ (B : Set G₀) {g₁ g₂ : G₀}, πΛ g₁ = πΛ g₂ →
      (∑' γ : Λ, B.indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * g₁)) =
        ∑' γ : Λ, B.indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * g₂) := by
    intro B g₁ g₂ heq
    have hrel : g₂ * g₁⁻¹ ∈ Λ :=
      QuotientGroup.rightRel_apply.mp (@Quotient.exact _ (QuotientGroup.rightRel Λ) _ _ heq)
    let lam₀ : Λ := ⟨g₂ * g₁⁻¹, hrel⟩
    rw [← (Equiv.mulRight lam₀).tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    have hmul : (((Equiv.mulRight lam₀ γ : Λ) : G₀) * g₁) = (γ : G₀) * g₂ := by
      change ((γ : G₀) * (g₂ * g₁⁻¹)) * g₁ = (γ : G₀) * g₂
      group
    rw [hmul]
  have hlift_local : ∀ (μ : Measure (RightCosetQuotient Λ)) (m : ℕ)
      {A : Set (RightCosetQuotient Λ)}, MeasurableSet A → A ⊆ VQ m →
      liftM μ (πΛ ⁻¹' A ∩ U m) = μ A := by
    intro μ m A hA hAV
    rw [hlift_apply μ ((hπ_cont.measurable hA).inter (hU_m_open m).measurableSet)]
    have hpoint : ∀ z : RightCosetQuotient Λ,
        (∑' γ : Λ, (πΛ ⁻¹' A ∩ U m).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z)) =
          A.indicator 1 z := by
      intro z
      have hπ_γ : ∀ γ : Λ, πΛ ((γ : G₀) * σ z) = z := fun γ ↦ by
        refine (show πΛ ((γ : G₀) * σ z) = πΛ (σ z) from ?_).trans (hπ_σ z)
        refine Quotient.sound ?_
        change QuotientGroup.rightRel Λ ((γ : G₀) * σ z) (σ z)
        rw [QuotientGroup.rightRel_apply]
        have hc : (σ z) * ((γ : G₀) * σ z)⁻¹ = (γ : G₀)⁻¹ := by group
        rw [hc]
        exact Subgroup.inv_mem _ γ.2
      by_cases hzA : z ∈ A
      · obtain ⟨u, huU, hπu⟩ := hAV hzA
        have hrel : u * (σ z)⁻¹ ∈ Λ :=
          QuotientGroup.rightRel_apply.mp (Quotient.exact ((hπ_σ z).trans hπu.symm))
        let γ₀ : Λ := ⟨u * (σ z)⁻¹, hrel⟩
        have hγ₀_eq : (γ₀ : G₀) * σ z = u := inv_mul_cancel_right _ _
        have hu_mem : u ∈ πΛ ⁻¹' A ∩ U m := ⟨by simpa [hπu] using hzA, huU⟩
        have hsingle : HasSum
            (fun γ : Λ ↦ (πΛ ⁻¹' A ∩ U m).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z))
            ((πΛ ⁻¹' A ∩ U m).indicator (1 : G₀ → ℝ≥0∞) ((γ₀ : G₀) * σ z)) := by
          refine hasSum_single γ₀ fun γ hγγ₀ ↦ Set.indicator_of_notMem (fun hmem ↦ hγγ₀ ?_) _
          have heq_gu : (γ : G₀) * σ z = u :=
            hπ_inj_U (x_seq m) hmem.2 huU ((hπ_γ γ).trans hπu.symm)
          apply Subtype.ext
          calc (γ : G₀) = ((γ : G₀) * σ z) * (σ z)⁻¹ := by group
            _ = u * (σ z)⁻¹ := by rw [heq_gu]
        rw [hsingle.tsum_eq, hγ₀_eq, Set.indicator_of_mem hu_mem,
          Set.indicator_of_mem hzA, Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem hzA]
        have hzero_fun :
            (fun γ : Λ ↦ (πΛ ⁻¹' A ∩ U m).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z)) =
              fun _ ↦ 0 := by
          funext γ
          refine Set.indicator_of_notMem (fun hmem ↦ hzA ?_) _
          have hpreA : πΛ ((γ : G₀) * σ z) ∈ A := hmem.1
          rwa [hπ_γ γ] at hpreA
        rw [hzero_fun, tsum_zero]
    simp_rw [hpoint]
    exact lintegral_indicator_one hA
  have hrm_cont : ∀ g₀ : G₀, Continuous (rightMulCoset Λ g₀) := fun g₀ ↦ by
    refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
    have hcomp : rightMulCoset Λ g₀ ∘ πΛ = fun x ↦ πΛ (x * g₀) :=
      funext fun x ↦ rightMulCoset_mk Λ g₀ x
    exact hW.preimage (hcomp.symm ▸ hπ_cont.comp (continuous_id.mul continuous_const))
  have hlift_right_inv : ∀ (μ : Measure (RightCosetQuotient Λ)),
      IsRightInvariantCosetMeasure Λ μ →
      ∀ g₀ : G₀, Measure.map (· * g₀) (liftM μ) = liftM μ := by
    intro μ hinv g₀
    ext B hB
    have hmeas_mul : Measurable (· * g₀) := (Homeomorph.mulRight g₀).continuous.measurable
    rw [Measure.map_apply hmeas_mul hB, hlift_apply μ (hmeas_mul hB), hlift_apply μ hB]
    let FB : RightCosetQuotient Λ → ℝ≥0∞ := fun w ↦ ∑' γ : Λ, B.indicator 1 ((γ : G₀) * σ w)
    have hFB_meas : Measurable FB :=
      Measurable.tsum fun γ ↦ (Measurable.indicator measurable_const hB).comp
        ((continuous_const.mul continuous_id).measurable.comp hσ_meas)
    have hshift : ∀ z : RightCosetQuotient Λ,
        (∑' γ : Λ, ((· * g₀) ⁻¹' B).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z)) =
          FB (rightMulCoset Λ g₀ z) := by
      intro z
      have h1 : (∑' γ : Λ, ((· * g₀) ⁻¹' B).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z)) =
          ∑' γ : Λ, B.indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * (σ z * g₀)) := by
        refine tsum_congr fun γ ↦ ?_
        change B.indicator (1 : G₀ → ℝ≥0∞) (((γ : G₀) * σ z) * g₀) = _
        rw [mul_assoc]
      rw [h1]
      refine hfiber_coset B ?_
      have hπ1 : πΛ (σ z * g₀) = rightMulCoset Λ g₀ z :=
        (rightMulCoset_mk Λ g₀ (σ z)).symm.trans (congrArg (rightMulCoset Λ g₀) (hπ_σ z))
      exact hπ1.trans (hπ_σ _).symm
    simp_rw [hshift]
    rw [← lintegral_map hFB_meas (hrm_cont g₀).measurable, hinv g₀]
  have hlift_haar : ∀ (μ : Measure (RightCosetQuotient Λ)),
      Measure.IsOpenPosMeasure μ →
      (∀ K : Set (RightCosetQuotient Λ), IsCompact K → μ K < ⊤) →
      IsRightInvariantCosetMeasure Λ μ →
      Measure.IsHaarMeasure (liftM μ).inv := by
    intro μ hpos hloc hinv
    have _ : Measure.IsMulLeftInvariant (liftM μ).inv := by
      refine ⟨fun x ↦ ?_⟩
      change Measure.map (x * ·) (Measure.map Inv.inv (liftM μ)) = Measure.map Inv.inv (liftM μ)
      have hml : Measurable (x * ·) := (continuous_const.mul continuous_id).measurable
      have hmr : Measurable (· * x⁻¹) := (continuous_id.mul continuous_const).measurable
      rw [Measure.map_map hml continuous_inv.measurable]
      have hfun : ((x * ·) ∘ (Inv.inv : G₀ → G₀)) = Inv.inv ∘ (· * x⁻¹) := by
        ext g
        change x * g⁻¹ = (g * x⁻¹)⁻¹
        group
      rw [hfun, ← Measure.map_map continuous_inv.measurable hmr, hlift_right_inv μ hinv x⁻¹]
    have _ : IsFiniteMeasureOnCompacts (liftM μ).inv := by
      refine ⟨fun K hK ↦ ?_⟩
      change Measure.map Inv.inv (liftM μ) K < ⊤
      obtain ⟨F_fin, hF_sub⟩ := hK.inv.elim_finite_subcover U hU_m_open (by
        rw [hU_m_cover]
        exact Set.subset_univ _)
      have hval_le : Measure.map Inv.inv (liftM μ) K ≤ ∑ m ∈ F_fin, liftM μ (U m) := by
        calc Measure.map Inv.inv (liftM μ) K
            ≤ Measure.map Inv.inv (liftM μ) ((Inv.inv : G₀ → G₀) ⁻¹' (⋃ m ∈ F_fin, U m)) :=
              measure_mono fun g hg ↦ hF_sub (Set.inv_mem_inv.mpr hg)
          _ = liftM μ (⋃ m ∈ F_fin, U m) := by
              rw [Measure.map_apply continuous_inv.measurable
                ((Finset.measurableSet_biUnion _ fun m _ ↦ (hU_m_open m).measurableSet).preimage
                  continuous_inv.measurable)]
              congr 1
              ext g
              simp
          _ ≤ ∑ m ∈ F_fin, liftM μ (U m) := measure_biUnion_finset_le F_fin U
      refine hval_le.trans_lt (ENNReal.sum_lt_top.mpr fun m _ ↦ ?_)
      have hUm_eq : U m = πΛ ⁻¹' VQ m ∩ U m := by
        ext g
        simp only [VQ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        exact ⟨fun hg ↦ ⟨⟨g, hg, rfl⟩, hg⟩, fun ⟨_, hg⟩ ↦ hg⟩
      rw [hUm_eq, hlift_local μ m (hVQ_open m).measurableSet Subset.rfl]
      exact hVQ_lt μ hloc m
    have _ : Measure.IsOpenPosMeasure (liftM μ).inv := by
      refine ⟨fun O hO ⟨g₀, hg₀⟩ ↦ ?_⟩
      obtain ⟨m, hgm⟩ := Set.mem_iUnion.mp (hU_m_cover ▸ Set.mem_univ g₀⁻¹)
      let O₁ : Set G₀ := O⁻¹ ∩ U m
      have hO₁_open : IsOpen O₁ := hO.inv.inter (hU_m_open m)
      have hO₁_eq : πΛ ⁻¹' (πΛ '' O₁) ∩ U m = O₁ := by
        ext g
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        refine ⟨?_, fun hg ↦ ⟨⟨g, hg, rfl⟩, hg.2⟩⟩
        rintro ⟨⟨y, hyO₁, hπ_eq⟩, hgU⟩
        rwa [← hπ_inj_U (x_seq m) hyO₁.2 hgU hπ_eq]
      change Measure.map Inv.inv (liftM μ) O ≠ 0
      rw [Measure.map_apply continuous_inv.measurable hO.measurableSet]
      have hpos_Q : 0 < μ (πΛ '' O₁) :=
        pos_iff_ne_zero.mpr (@Measure.IsOpenPosMeasure.open_pos _ _ _ μ hpos (πΛ '' O₁)
          (hπ_open O₁ hO₁_open) (Set.Nonempty.image πΛ ⟨g₀⁻¹, Set.inv_mem_inv.mpr hg₀, hgm⟩))
      have hle_O : μ (πΛ '' O₁) ≤ liftM μ O⁻¹ := by
        rw [← hlift_local μ m (hπ_open O₁ hO₁_open).measurableSet
          (Set.image_mono Set.inter_subset_right), hO₁_eq]
        exact measure_mono Set.inter_subset_left
      exact (hpos_Q.trans_le hle_O).ne'
    exact {}
  have _ : Measure.IsHaarMeasure (liftM μ₁).inv := hlift_haar μ₁ hpos₁ hloc₁ hinv₁
  have _ : Measure.IsHaarMeasure (liftM μ₂).inv := hlift_haar μ₂ hpos₂ hloc₂ hinv₂
  let c₀ : ℝ≥0 := Measure.haarScalarFactor (liftM μ₁).inv (liftM μ₂).inv
  have hc₀_pos : 0 < c₀ := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hinv_eq : (liftM μ₁).inv = c₀ • (liftM μ₂).inv :=
    Measure.isMulLeftInvariant_eq_smul (liftM μ₁).inv (liftM μ₂).inv
  have hlift_eq : liftM μ₁ = (c₀ : ℝ≥0∞) • liftM μ₂ := by
    have hmap := congrArg (Measure.map (Inv.inv : G₀ → G₀)) hinv_eq
    change Measure.map Inv.inv (Measure.map Inv.inv (liftM μ₁)) =
      Measure.map Inv.inv ((c₀ : ℝ≥0∞) • (liftM μ₂).inv) at hmap
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable,
      Measure.map_smul (c₀ : ℝ≥0∞) continuous_inv.measurable.aemeasurable] at hmap
    change Measure.map (Inv.inv ∘ Inv.inv) (liftM μ₁) =
      (c₀ : ℝ≥0∞) • Measure.map Inv.inv (Measure.map Inv.inv (liftM μ₂)) at hmap
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hmap
    have hid : (Inv.inv ∘ Inv.inv : G₀ → G₀) = id := funext inv_inv
    simpa only [hid, Measure.map_id] using hmap
  refine ⟨(c₀ : ℝ), hc₀_pos, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  ext E hE
  have hE_union : E = ⋃ m : ℕ, E ∩ A_part m := by rw [← Set.inter_iUnion, hA_iUnion, Set.inter_univ]
  have hEA_disj : Pairwise (Disjoint on fun m : ℕ ↦ E ∩ A_part m) := fun m₁ m₂ hne ↦
    (hA_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hEA_meas : ∀ m : ℕ, MeasurableSet (E ∩ A_part m) := fun m ↦ hE.inter (hA_meas m)
  have hEA_sub : ∀ m : ℕ, E ∩ A_part m ⊆ VQ m := fun m ↦
    Set.inter_subset_right.trans Set.sdiff_subset
  calc μ₁ E
      = μ₁ (⋃ m : ℕ, E ∩ A_part m) := congrArg μ₁ hE_union
    _ = ∑' m : ℕ, μ₁ (E ∩ A_part m) := measure_iUnion hEA_disj hEA_meas
    _ = ∑' m : ℕ, liftM μ₁ (πΛ ⁻¹' (E ∩ A_part m) ∩ U m) :=
        tsum_congr fun m ↦ (hlift_local μ₁ m (hEA_meas m) (hEA_sub m)).symm
    _ = ∑' m : ℕ, (c₀ : ℝ≥0∞) * liftM μ₂ (πΛ ⁻¹' (E ∩ A_part m) ∩ U m) :=
        tsum_congr fun m ↦ by
          rw [hlift_eq]
          rfl
    _ = (c₀ : ℝ≥0∞) * ∑' m : ℕ, μ₂ (E ∩ A_part m) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun m ↦ hlift_local μ₂ m (hEA_meas m) (hEA_sub m)
    _ = ((c₀ : ℝ≥0∞) • μ₂) E := by
        rw [← measure_iUnion hEA_disj hEA_meas, ← hE_union]
        rfl

end LocallyFiniteProportionality

/-! ### 2. Canonical Unimodular Discrete Quotient Measure and Subgroup Tower Unfolding -/

section UnimodularQuotientUnfolding

/-- **Canonical Unimodular Discrete Quotient Measure and Tower Unfolding**: for any locally compact,
second-countable, Hausdorff group $G_0$ with bi-invariant Haar measure $\mu_0$ and any discrete
subgroup $\Lambda \le G_0$, there exists an open-positive, compactly finite, right-$G_0$-invariant
Borel measure $\mu_\Lambda$ on $\Lambda \backslash G_0$ satisfying exact lattice unfolding of
$\mu_0$ and exact tower unfolding across every subgroup $\Lambda' \le \Lambda$. -/
theorem exists_unimodularDiscreteQuotientMeasure {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [SecondCountableTopology G₀] [T2Space G₀]
    (Λ : Subgroup G₀) [DiscreteTopology Λ]
    (μ₀ : @Measure G₀ (borel G₀))
    (hhaar : @Measure.IsHaarMeasure G₀ _ _ (borel G₀) μ₀)
    (hright : @Measure.IsMulRightInvariant G₀ (borel G₀) _ μ₀) :
    let _ : MeasurableSpace G₀ := borel G₀
    let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
    ∃ μΛ : Measure (RightCosetQuotient Λ),
      Measure.IsOpenPosMeasure μΛ ∧
      (∀ K : Set (RightCosetQuotient Λ), IsCompact K → μΛ K < ⊤) ∧
      IsRightInvariantCosetMeasure Λ μΛ ∧
      (∀ f : G₀ → ℝ≥0∞, Measurable f →
        (∫⁻ g, f g ∂μ₀) =
          ∫⁻ z, leftCosetEval Λ (fun g ↦ ∑' γ : Λ, f ((γ : G₀) * g)) z ∂μΛ) ∧
      (∀ (Λ' : Subgroup G₀), Λ' ≤ Λ →
        let _ : MeasurableSpace (RightCosetQuotient Λ') := borel (RightCosetQuotient Λ')
        ∃ μΛ' : Measure (RightCosetQuotient Λ'),
          Measure.IsOpenPosMeasure μΛ' ∧
          (∀ K : Set (RightCosetQuotient Λ'), IsCompact K → μΛ' K < ⊤) ∧
          IsRightInvariantCosetMeasure Λ' μΛ' ∧
          ∀ H : G₀ → ℝ≥0∞, Measurable H → IsLeftSubgroupInvariant Λ' H →
            (∫⁻ z, leftCosetEval Λ
              (fun g ↦ ∑' c : RightCosetQuotient (Λ'.subgroupOf Λ),
                leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ H ((γ : G₀) * g)) c) z ∂μΛ) =
              ∫⁻ w, leftCosetEval Λ' H w ∂μΛ') := by
  let _ : MeasurableSpace G₀ := borel G₀
  have _ : BorelSpace G₀ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
  have _ : BorelSpace (RightCosetQuotient Λ) := ⟨rfl⟩
  have _ : Countable Λ := countable_of_discrete_sc_lfc
  have hmul_img_m : ∀ (Γ : Subgroup G₀) (γ : Γ) {S : Set G₀}, MeasurableSet S →
      MeasurableSet ((γ.1 * ·) '' S) := fun Γ γ {S} hS ↦ by
    have heq_img : (γ.1 * ·) '' S = ((γ.1)⁻¹ * ·) ⁻¹' S := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨fun ⟨d, hd, hdx⟩ ↦ ?_, fun hx ↦ ⟨(γ.1)⁻¹ * x, hx, mul_inv_cancel_left _ x⟩⟩
      have hd_eq : (γ.1)⁻¹ * x = d := by
        rw [← hdx]
        exact inv_mul_cancel_left γ.1 d
      rwa [hd_eq]
    rw [heq_img]
    exact hS.preimage (continuous_const.mul continuous_id').measurable
  -- Helper constructing fundamental-domain quotient measure for any discrete Γ ≤ G₀
  have hbuild : ∀ (Γ : Subgroup G₀) [DiscreteTopology Γ],
      let _ : MeasurableSpace (RightCosetQuotient Γ) := borel (RightCosetQuotient Γ)
      ∃ (D : Set G₀), MeasurableSet D ∧
        Pairwise (Disjoint on fun γ : Γ ↦ ((γ : G₀) * ·) '' D) ∧
        (⋃ γ : Γ, ((γ : G₀) * ·) '' D) = Set.univ ∧
        let μΓ : Measure (RightCosetQuotient Γ) :=
          Measure.map (Quotient.mk (QuotientGroup.rightRel Γ)) (μ₀.restrict D)
        Measure.IsOpenPosMeasure μΓ ∧
        (∀ K : Set (RightCosetQuotient Γ), IsCompact K → μΓ K < ⊤) ∧
        IsRightInvariantCosetMeasure Γ μΓ ∧
        (∀ f : G₀ → ℝ≥0∞, Measurable f →
          (∫⁻ g, f g ∂μ₀) =
            ∫⁻ z, leftCosetEval Γ (fun g ↦ ∑' γ : Γ, f ((γ : G₀) * g)) z ∂μΓ) := by
    intro Γ _
    let _ : MeasurableSpace (RightCosetQuotient Γ) := borel (RightCosetQuotient Γ)
    have _ : BorelSpace (RightCosetQuotient Γ) := ⟨rfl⟩
    have _ : Countable Γ := countable_of_discrete_sc_lfc
    let πΓ : G₀ → RightCosetQuotient Γ := Quotient.mk (QuotientGroup.rightRel Γ)
    have hπ_cont : Continuous πΓ := continuous_quot_mk
    have hπ_open : IsOpenMap πΓ := AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Γ
    have hone_open_Γ : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
    obtain ⟨W₁, hW₁_open, hW₁_pre⟩ := isOpen_induced_iff.mp hone_open_Γ
    have h1W₁ : (1 : G₀) ∈ W₁ := by
      have hm : (1 : Γ) ∈ Subtype.val ⁻¹' W₁ := hW₁_pre ▸ Set.mem_singleton (1 : Γ)
      exact hm
    have hW₁_inter : ∀ g ∈ W₁, g ∈ Γ → g = 1 := fun g hgW hgΓ ↦ by
      have hm : (⟨g, hgΓ⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) := hW₁_pre ▸ hgW
      exact congrArg Subtype.val (Set.mem_singleton_iff.mp hm)
    have hnhds₁ : (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₁ ∈ 𝓝 ((1 : G₀), (1 : G₀)) :=
      (hW₁_open.preimage (continuous_fst.mul continuous_snd.inv)).mem_nhds (by simpa using h1W₁)
    rw [nhds_prod_eq] at hnhds₁
    obtain ⟨Va, hVa, Vb, hVb, hVab⟩ := Filter.mem_prod_iff.mp hnhds₁
    obtain ⟨V₁, hV₁_sub, hV₁_open, h1V₁⟩ := mem_nhds_iff.mp (Filter.inter_mem hVa hVb)
    let U_at : G₀ → Set G₀ := fun x ↦ (· * x) '' V₁
    have hU_open : ∀ x : G₀, IsOpen (U_at x) :=
      fun x ↦ (Homeomorph.mulRight x).isOpenMap V₁ hV₁_open
    have hπ_inj : ∀ x : G₀, Set.InjOn πΓ (U_at x) := by
      rintro x _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
      dsimp only at heq ⊢
      have hrel : (b * x) * (a * x)⁻¹ ∈ Γ := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
      have hs : (b * x) * (a * x)⁻¹ = b * a⁻¹ := by group
      rw [hs] at hrel
      have hba_W : (b, a) ∈ (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₁ :=
        hVab ⟨(hV₁_sub hb).1, (hV₁_sub ha).2⟩
      rw [mul_inv_eq_one.mp (hW₁_inter (b * a⁻¹) hba_W hrel)]
    obtain ⟨Sc, hSc_cnt, hSc_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U_at hU_open
    have hSc_univ : (⋃ x ∈ Sc, U_at x) = Set.univ := by
      rw [hSc_cov]
      exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, 1, h1V₁, one_mul x⟩
    have hSc_ne : Sc.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hSc_univ
      have hm : (1 : G₀) ∈ (⋃ x ∈ (∅ : Set G₀), U_at x) := hSc_univ ▸ Set.mem_univ 1
      simp at hm
    obtain ⟨xs, rfl⟩ := hSc_cnt.exists_eq_range hSc_ne
    let U : ℕ → Set G₀ := fun m ↦ U_at (xs m)
    have hU_m_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦ hU_open (xs m)
    have hU_cover : (⋃ m : ℕ, U m) = Set.univ := by
      ext g
      refine ⟨fun _ ↦ Set.mem_univ g, fun hg ↦ ?_⟩
      obtain ⟨_, ⟨m, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp (hSc_univ ▸ hg)
      exact Set.mem_iUnion.mpr ⟨m, hx⟩
    let VQ : ℕ → Set (RightCosetQuotient Γ) := fun m ↦ πΓ '' U m
    have hVQ_open : ∀ m : ℕ, IsOpen (VQ m) := fun m ↦ hπ_open (U m) (hU_m_open m)
    have hVQ_cover : ∀ z : RightCosetQuotient Γ, ∃ m : ℕ, z ∈ VQ m := fun z ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep z
      obtain ⟨m, hgm⟩ := Set.mem_iUnion.mp (hU_cover ▸ Set.mem_univ g)
      exact ⟨m, g, hgm, rfl⟩
    classical
    let idx : RightCosetQuotient Γ → ℕ := fun z ↦ Nat.find (hVQ_cover z)
    let Ap : ℕ → Set (RightCosetQuotient Γ) := fun m ↦ VQ m \ ⋃ k ∈ Finset.range m, VQ k
    have hAp_meas : ∀ m : ℕ, MeasurableSet (Ap m) := fun m ↦
      (hVQ_open m).measurableSet.diff
        (Finset.measurableSet_biUnion _ fun k _ ↦ (hVQ_open k).measurableSet)
    have hidx_iff : ∀ (z : RightCosetQuotient Γ) (m : ℕ), idx z = m ↔ z ∈ Ap m := by
      intro z m
      dsimp only [idx, Ap]
      rw [Nat.find_eq_iff (hVQ_cover z)]
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists]
    let D : Set G₀ := ⋃ m : ℕ, πΓ ⁻¹' Ap m ∩ U m
    have hD_meas : MeasurableSet D :=
      MeasurableSet.iUnion fun m ↦
        (hπ_cont.measurable (hAp_meas m)).inter (hU_m_open m).measurableSet
    have hD_inj : Set.InjOn πΓ D := by
      intro x hx y hy hxy
      obtain ⟨mx, hmx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨my, hmy⟩ := Set.mem_iUnion.mp hy
      have hm_eq : mx = my :=
        ((hidx_iff (πΓ x) mx).mpr hmx.1).symm.trans (hxy ▸ (hidx_iff (πΓ y) my).mpr hmy.1)
      subst hm_eq
      exact hπ_inj (xs mx) hmx.2 hmy.2 hxy
    have hD_surj : πΓ '' D = Set.univ := by
      refine Set.eq_univ_of_forall fun z ↦ ?_
      have hzA : z ∈ Ap (idx z) := (hidx_iff z _).mp rfl
      obtain ⟨g, hgU, rfl⟩ := hzA.1
      exact ⟨g, Set.mem_iUnion.mpr ⟨idx (πΓ g), hzA, hgU⟩, rfl⟩
    have hD_disj : Pairwise (Disjoint on fun γ : Γ ↦ ((γ : G₀) * ·) '' D) := by
      intro γ₁ γ₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      change (γ₂ : G₀) * x₂ = (γ₁ : G₀) * x₁ at heq
      have hπ_eq : πΓ x₁ = πΓ x₂ := by
        refine Quotient.sound ?_
        change QuotientGroup.rightRel Γ x₁ x₂
        rw [QuotientGroup.rightRel_apply]
        have hrel : x₂ * x₁⁻¹ = (γ₂ : G₀)⁻¹ * (γ₁ : G₀) := by
          calc x₂ * x₁⁻¹ = (γ₂ : G₀)⁻¹ * ((γ₂ : G₀) * x₂) * x₁⁻¹ := by group
            _ = (γ₂ : G₀)⁻¹ * ((γ₁ : G₀) * x₁) * x₁⁻¹ := by rw [heq]
            _ = (γ₂ : G₀)⁻¹ * (γ₁ : G₀) := by group
        rw [hrel]
        exact Γ.mul_mem (Γ.inv_mem γ₂.2) γ₁.2
      have hx_eq : x₁ = x₂ := hD_inj hx₁ hx₂ hπ_eq
      subst hx_eq
      exact hne (Subtype.ext (mul_right_cancel heq.symm))
    have hD_univ : (⋃ γ : Γ, ((γ : G₀) * ·) '' D) = Set.univ := by
      refine Set.eq_univ_of_forall fun g ↦ ?_
      obtain ⟨d, hdD, hπd⟩ := (hD_surj ▸ Set.mem_univ (πΓ g) : πΓ g ∈ πΓ '' D)
      have hrel : g * d⁻¹ ∈ Γ := QuotientGroup.rightRel_apply.mp (Quotient.exact hπd)
      exact Set.mem_iUnion.mpr ⟨⟨g * d⁻¹, hrel⟩, d, hdD, inv_mul_cancel_right g d⟩
    have hγD_meas : ∀ γ : Γ, MeasurableSet (((γ : G₀) * ·) '' D) := fun γ ↦ hmul_img_m Γ γ hD_meas
    let μΓ : Measure (RightCosetQuotient Γ) := Measure.map πΓ (μ₀.restrict D)
    have hμΓ_apply : ∀ {E : Set (RightCosetQuotient Γ)}, MeasurableSet E →
        μΓ E = μ₀ (πΓ ⁻¹' E ∩ D) := fun {E} hE ↦ by
      change Measure.map πΓ (μ₀.restrict D) E = _
      rw [Measure.map_apply hπ_cont.measurable hE, Measure.restrict_apply (hπ_cont.measurable hE)]
    have hunfold : ∀ f : G₀ → ℝ≥0∞, Measurable f →
        (∫⁻ g, f g ∂μ₀) =
          ∫⁻ z, leftCosetEval Γ (fun g ↦ ∑' γ : Γ, f ((γ : G₀) * g)) z ∂μΓ := by
      intro f hf
      let Fsum : G₀ → ℝ≥0∞ := fun g ↦ ∑' γ : Γ, f ((γ : G₀) * g)
      have hFsum_inv : IsLeftSubgroupInvariant Γ Fsum := fun γ₀ hγ₀ g ↦ by
        dsimp only [Fsum]
        rw [← (Equiv.mulRight (⟨γ₀, hγ₀⟩ : Γ)⁻¹).tsum_eq]
        refine tsum_congr fun γ ↦ ?_
        change f (((γ * (⟨γ₀, hγ₀⟩ : Γ)⁻¹ : Γ) : G₀) * (γ₀ * g)) = f ((γ : G₀) * g)
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        congr 1
        change (γ : G₀) * γ₀⁻¹ * (γ₀ * g) = (γ : G₀) * g
        group
      have hlce_meas : Measurable (leftCosetEval Γ Fsum) :=
        measurable_leftCosetEval_of_discrete Γ hFsum_inv
          (Measurable.tsum fun γ ↦ hf.comp (continuous_const.mul continuous_id').measurable)
      rw [← Measure.restrict_univ (μ := μ₀), ← hD_univ, lintegral_iUnion hγD_meas hD_disj]
      have hterm : ∀ γ : Γ, (∫⁻ g in ((γ : G₀) * ·) '' D, f g ∂μ₀) =
          ∫⁻ d in D, f ((γ : G₀) * d) ∂μ₀ := fun γ ↦ by
        have hm_l : Measurable ((γ : G₀) * · : G₀ → G₀) :=
          (continuous_const.mul continuous_id').measurable
        conv_lhs =>
          rw [← lintegral_indicator (hγD_meas γ), ← map_mul_left_eq_self μ₀ (γ : G₀),
            lintegral_map (hf.indicator (hγD_meas γ)) hm_l]
        conv_rhs => rw [← lintegral_indicator hD_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxD : x ∈ D
        · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hxD), Set.indicator_of_mem hxD]
        · have hnot : (γ : G₀) * x ∉ ((γ : G₀) * ·) '' D := fun ⟨y, hyD, hyx⟩ ↦
            hxD (mul_left_cancel hyx ▸ hyD)
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hxD]
      simp_rw [hterm]
      have hts := lintegral_tsum (μ := μ₀.restrict D) (f := fun (γ : Γ) x ↦ f ((γ : G₀) * x))
        fun γ ↦ (hf.comp (show Measurable ((γ : G₀) * · : G₀ → G₀) from
          (continuous_const.mul continuous_id').measurable)).aemeasurable
      rw [← hts]
      dsimp only [μΓ]
      rw [lintegral_map hlce_meas hπ_cont.measurable,
        show (fun x ↦ leftCosetEval Γ Fsum (πΓ x)) = Fsum from funext (leftCosetEval_mk hFsum_inv)]
    have hposΓ : Measure.IsOpenPosMeasure μΓ := by
      refine ⟨fun O hO ⟨z₀, hz₀⟩ ↦ ?_⟩
      obtain ⟨g₀, rfl⟩ := Quotient.exists_rep z₀
      have hpre_open : IsOpen (πΓ ⁻¹' O) := hO.preimage hπ_cont
      have hpos₀ : 0 < μ₀ (πΓ ⁻¹' O) := hpre_open.measure_pos μ₀ ⟨g₀, hz₀⟩
      have hsum_O : μ₀ (πΓ ⁻¹' O) = ∑' _ : Γ, μΓ O := by
        have h1 := hunfold ((πΓ ⁻¹' O).indicator 1)
          (Measurable.indicator measurable_const hpre_open.measurableSet)
        rw [lintegral_indicator_one hpre_open.measurableSet] at h1
        have hpt : ∀ z : RightCosetQuotient Γ, leftCosetEval Γ
            (fun g ↦ ∑' γ : Γ, (πΓ ⁻¹' O).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * g)) z =
            O.indicator (fun _ ↦ ∑' _ : Γ, (1 : ℝ≥0∞)) z := by
          intro z
          obtain ⟨g, rfl⟩ := Quotient.exists_rep z
          have hinv_O : IsLeftSubgroupInvariant Γ
              (fun g ↦ ∑' γ : Γ, (πΓ ⁻¹' O).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * g)) := by
            intro γ₀ hγ₀ g'
            dsimp only
            rw [← (Equiv.mulRight (⟨γ₀, hγ₀⟩ : Γ)⁻¹).tsum_eq]
            refine tsum_congr fun γ ↦ ?_
            congr 1
            change ((γ * (⟨γ₀, hγ₀⟩ : Γ)⁻¹ : Γ) : G₀) * (γ₀ * g') = (γ : G₀) * g'
            rw [Subgroup.coe_mul, Subgroup.coe_inv]
            change (γ : G₀) * γ₀⁻¹ * (γ₀ * g') = (γ : G₀) * g'
            group
          rw [leftCosetEval_mk hinv_O]
          have hπ_γ : ∀ γ : Γ, πΓ ((γ : G₀) * g) = πΓ g := fun γ ↦ by
            refine Quotient.sound ?_
            change QuotientGroup.rightRel Γ ((γ : G₀) * g) g
            rw [QuotientGroup.rightRel_apply]
            have hc : g * ((γ : G₀) * g)⁻¹ = (γ : G₀)⁻¹ := by group
            rw [hc]
            exact Γ.inv_mem γ.2
          by_cases hgO : πΓ g ∈ O
          · rw [Set.indicator_of_mem hgO]
            exact tsum_congr fun γ ↦ Set.indicator_of_mem (by simpa [hπ_γ γ] using hgO) _
          · rw [Set.indicator_of_notMem hgO]
            have h0 : (fun γ : Γ ↦ (πΓ ⁻¹' O).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * g)) =
                fun _ ↦ 0 :=
              funext fun γ ↦ Set.indicator_of_notMem (by simpa [hπ_γ γ] using hgO) _
            rw [h0, tsum_zero]
        simp_rw [hpt] at h1
        rw [lintegral_indicator hO.measurableSet, setLIntegral_const,
          ← ENNReal.tsum_mul_right] at h1
        simp only [one_mul] at h1
        exact h1
      intro h0
      rw [h0, tsum_zero] at hsum_O
      exact hpos₀.ne' hsum_O
    have hopen_le : ∀ (O : Set (RightCosetQuotient Γ)) (W : Set G₀),
        IsOpen O → MeasurableSet W → O ⊆ πΓ '' W → μΓ O ≤ μ₀ W := by
      intro O W hO_open hW_m hOW
      rw [hμΓ_apply hO_open.measurableSet]
      have hpre_W : πΓ ⁻¹' (πΓ '' W) ∩ D = ⋃ γ : Γ, (((γ : G₀) * ·) '' W) ∩ D := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
        refine ⟨fun ⟨⟨w, hwW, hrel⟩, hxD⟩ ↦ ?_,
          fun ⟨γ, ⟨w, hwW, hwx⟩, hxD⟩ ↦ ⟨⟨w, hwW, ?_⟩, hxD⟩⟩
        · have hq : Quotient.mk (QuotientGroup.rightRel Γ) w =
              Quotient.mk (QuotientGroup.rightRel Γ) x := hrel
          exact ⟨⟨x * w⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact hq)⟩,
            ⟨w, hwW, inv_mul_cancel_right x w⟩, hxD⟩
        · subst hwx
          exact Quotient.sound (QuotientGroup.rightRel_apply.mpr
            ((mul_inv_cancel_right (γ : G₀) w).symm ▸ γ.2))
      have hterm_eq : ∀ γ : Γ, μ₀ ((((γ : G₀) * ·) '' W) ∩ D) =
          μ₀ (W ∩ ((((γ⁻¹ : Γ) : G₀) * ·) '' D)) := fun γ ↦ by
        have hm_inv : Measurable (((γ : G₀)⁻¹ * · : G₀ → G₀)) :=
          (continuous_const.mul continuous_id').measurable
        conv_rhs => rw [← map_mul_left_eq_self μ₀ (γ : G₀)⁻¹]
        rw [Measure.map_apply hm_inv (hW_m.inter (hγD_meas γ⁻¹))]
        congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Subgroup.coe_inv]
        refine ⟨fun ⟨⟨w, hwW, hwx⟩, hxD⟩ ↦ ?_,
          fun ⟨hxW, d, hdD, hd_eq⟩ ↦
            ⟨⟨(γ : G₀)⁻¹ * x, hxW, mul_inv_cancel_left _ x⟩, ?_⟩⟩
        · subst hwx
          exact ⟨(inv_mul_cancel_left (γ : G₀) w).symm ▸ hwW, _, hxD, rfl⟩
        · have heq_x : x = d := by
            calc x = (γ : G₀) * ((γ : G₀)⁻¹ * x) := (mul_inv_cancel_left _ x).symm
              _ = (γ : G₀) * ((γ : G₀)⁻¹ * d) := by rw [← hd_eq]
              _ = d := mul_inv_cancel_left _ d
          exact heq_x ▸ hdD
      calc μ₀ (πΓ ⁻¹' O ∩ D)
          ≤ μ₀ (πΓ ⁻¹' (πΓ '' W) ∩ D) :=
            measure_mono (Set.inter_subset_inter_left D (Set.preimage_mono hOW))
        _ = μ₀ (⋃ γ : Γ, (((γ : G₀) * ·) '' W) ∩ D) := by rw [hpre_W]
        _ ≤ ∑' γ : Γ, μ₀ ((((γ : G₀) * ·) '' W) ∩ D) := measure_iUnion_le _
        _ = ∑' γ : Γ, μ₀ (W ∩ ((((γ⁻¹ : Γ) : G₀) * ·) '' D)) := tsum_congr hterm_eq
        _ = ∑' γ : Γ, μ₀ (W ∩ (((γ : G₀) * ·) '' D)) :=
            (Equiv.inv Γ).tsum_eq (fun γ : Γ ↦ μ₀ (W ∩ (((γ : G₀) * ·) '' D)))
        _ = μ₀ (⋃ γ : Γ, W ∩ (((γ : G₀) * ·) '' D)) :=
            (measure_iUnion (fun a b hne ↦ (hD_disj hne).mono
              Set.inter_subset_right Set.inter_subset_right)
              (fun γ ↦ hW_m.inter (hγD_meas γ))).symm
        _ = μ₀ W := by rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
    have hlocΓ : ∀ K : Set (RightCosetQuotient Γ), IsCompact K → μΓ K < ⊤ := fun K hK ↦ by
      have hc_at : ∀ z ∈ K, ∃ W : Set G₀, IsCompact W ∧ πΓ '' W ∈ 𝓝 z := fun z _ ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep z
        obtain ⟨W, hW_c, hW_n⟩ := exists_compact_mem_nhds g
        exact ⟨W, hW_c, hπ_open.image_mem_nhds hW_n⟩
      choose Wz hWz_c hWz_n using hc_at
      choose Oz hOz_sub hOz_open hzOz using fun z (hz : z ∈ K) ↦ mem_nhds_iff.mp (hWz_n z hz)
      obtain ⟨F_fin, hF_cov⟩ := hK.elim_finite_subcover (fun p : K ↦ Oz p.1 p.2)
        (fun p ↦ hOz_open p.1 p.2) (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzOz z hz⟩)
      calc μΓ K
          ≤ μΓ (⋃ p ∈ F_fin, Oz p.1 p.2) := measure_mono hF_cov
        _ ≤ ∑ p ∈ F_fin, μΓ (Oz p.1 p.2) := measure_biUnion_finset_le F_fin _
        _ < ⊤ := ENNReal.sum_lt_top.mpr fun p _ ↦
            (hopen_le _ _ (hOz_open p.1 p.2) (hWz_c p.1 p.2).isClosed.measurableSet
              (hOz_sub p.1 p.2)).trans_lt (hWz_c p.1 p.2).measure_lt_top
    have hinvΓ : IsRightInvariantCosetMeasure Γ μΓ := fun g₀ ↦ by
      have hrm_cont : Continuous (rightMulCoset Γ g₀) := by
        refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
        have hc : rightMulCoset Γ g₀ ∘ πΓ = fun x ↦ πΓ (x * g₀) :=
          funext fun x ↦ rightMulCoset_mk Γ g₀ x
        exact hW.preimage (hc.symm ▸ hπ_cont.comp (continuous_id'.mul continuous_const))
      ext E hE
      rw [Measure.map_apply hrm_cont.measurable hE, hμΓ_apply (hrm_cont.measurable hE),
        hμΓ_apply hE]
      let S : Set G₀ := πΓ ⁻¹' E
      have hS_m : MeasurableSet S := hπ_cont.measurable hE
      have hS_inv : ∀ γ : Γ, ∀ x : G₀, (γ : G₀) * x ∈ S ↔ x ∈ S := fun γ x ↦ by
        dsimp only [S]
        simp only [Set.mem_preimage]
        have hπ_eq : πΓ ((γ : G₀) * x) = πΓ x := by
          refine Quotient.sound ?_
          change QuotientGroup.rightRel Γ ((γ : G₀) * x) x
          rw [QuotientGroup.rightRel_apply]
          have hc : x * ((γ : G₀) * x)⁻¹ = (γ : G₀)⁻¹ := by group
          rw [hc]
          exact Γ.inv_mem γ.2
        rw [hπ_eq]
      have hpre_g₀ : πΓ ⁻¹' (rightMulCoset Γ g₀ ⁻¹' E) = (· * g₀) ⁻¹' S := by
        ext x
        simp only [Set.mem_preimage, S]
        rw [rightMulCoset_mk]
      rw [hpre_g₀]
      have hr_g₀ : μ₀ ((· * g₀) ⁻¹' S ∩ D) = μ₀ (S ∩ (· * g₀⁻¹) ⁻¹' D) := by
        have hm_r : Measurable (· * g₀ : G₀ → G₀) :=
          (continuous_id'.mul continuous_const).measurable
        have hm_rinv : Measurable (· * g₀⁻¹ : G₀ → G₀) :=
          (continuous_id'.mul continuous_const).measurable
        conv_rhs => rw [← map_mul_right_eq_self μ₀ g₀]
        rw [Measure.map_apply hm_r (hS_m.inter (hD_meas.preimage hm_rinv))]
        congr 1
        ext x
        simp [mul_inv_cancel_right]
      rw [hr_g₀]
      have hpart_r : Pairwise (Disjoint on fun γ : Γ ↦
          (· * g₀⁻¹) ⁻¹' (((γ : G₀) * ·) '' D)) := fun a b hne ↦ (hD_disj hne).preimage _
      have huniv_r : (⋃ γ : Γ, (· * g₀⁻¹) ⁻¹' (((γ : G₀) * ·) '' D)) = Set.univ := by
        rw [← Set.preimage_iUnion, hD_univ, Set.preimage_univ]
      have hmeas_r : ∀ γ : Γ, MeasurableSet ((· * g₀⁻¹) ⁻¹' (((γ : G₀) * ·) '' D)) :=
        fun γ ↦ (hγD_meas γ).preimage
          (show Measurable (· * g₀⁻¹ : G₀ → G₀) from
            (continuous_id'.mul continuous_const).measurable)
      have hstep_γ : ∀ γ : Γ,
          μ₀ (S ∩ (· * g₀⁻¹) ⁻¹' D ∩ ((γ : G₀) * ·) '' D) =
            μ₀ (S ∩ D ∩ (· * g₀⁻¹) ⁻¹' ((((γ⁻¹ : Γ) : G₀) * ·) '' D)) := fun γ ↦ by
        have hm_l : Measurable ((γ : G₀) * · : G₀ → G₀) :=
          (continuous_const.mul continuous_id').measurable
        have hm_rinv : Measurable (· * g₀⁻¹ : G₀ → G₀) :=
          (continuous_id'.mul continuous_const).measurable
        conv_lhs => rw [← map_mul_left_eq_self μ₀ (γ : G₀)]
        rw [Measure.map_apply hm_l ((hS_m.inter (hD_meas.preimage hm_rinv)).inter (hγD_meas γ))]
        congr 1
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, Subgroup.coe_inv]
        constructor
        · rintro ⟨⟨hxS, hxg⟩, d, hdD, hdx⟩
          have hxd : x = d := mul_left_cancel hdx.symm
          subst hxd
          exact ⟨⟨(hS_inv γ x).mp hxS, hdD⟩, (γ : G₀) * x * g₀⁻¹, hxg, by group⟩
        · rintro ⟨⟨hxS, hxD⟩, d, hdD, hdx⟩
          refine ⟨⟨(hS_inv γ x).mpr hxS, ?_⟩, x, hxD, rfl⟩
          have heq_d : (γ : G₀) * x * g₀⁻¹ = d := by
            calc (γ : G₀) * x * g₀⁻¹ = (γ : G₀) * (x * g₀⁻¹) := by group
              _ = (γ : G₀) * ((γ : G₀)⁻¹ * d) := by rw [← hdx]
              _ = d := mul_inv_cancel_left _ d
          rwa [heq_d]
      calc μ₀ (S ∩ (· * g₀⁻¹) ⁻¹' D)
          = μ₀ (⋃ γ : Γ, (S ∩ (· * g₀⁻¹) ⁻¹' D) ∩ ((γ : G₀) * ·) '' D) := by
              rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
        _ = ∑' γ : Γ, μ₀ (S ∩ (· * g₀⁻¹) ⁻¹' D ∩ ((γ : G₀) * ·) '' D) :=
            measure_iUnion (fun a b hne ↦ (hD_disj hne).mono
              Set.inter_subset_right Set.inter_subset_right)
              (fun γ ↦ (hS_m.inter (hD_meas.preimage
                (continuous_id'.mul continuous_const).measurable)).inter (hγD_meas γ))
        _ = ∑' γ : Γ, μ₀ (S ∩ D ∩ (· * g₀⁻¹) ⁻¹' ((((γ⁻¹ : Γ) : G₀) * ·) '' D)) :=
            tsum_congr hstep_γ
        _ = ∑' γ : Γ, μ₀ (S ∩ D ∩ (· * g₀⁻¹) ⁻¹' (((γ : G₀) * ·) '' D)) :=
            (Equiv.inv Γ).tsum_eq
              (fun γ : Γ ↦ μ₀ (S ∩ D ∩ (· * g₀⁻¹) ⁻¹' (((γ : G₀) * ·) '' D)))
        _ = μ₀ (⋃ γ : Γ, (S ∩ D) ∩ (· * g₀⁻¹) ⁻¹' (((γ : G₀) * ·) '' D)) :=
            (measure_iUnion (fun a b hne ↦ (hpart_r hne).mono
              Set.inter_subset_right Set.inter_subset_right)
              (fun γ ↦ (hS_m.inter hD_meas).inter (hmeas_r γ))).symm
        _ = μ₀ (S ∩ D) := by rw [← Set.inter_iUnion, huniv_r, Set.inter_univ]
    exact ⟨D, hD_meas, hD_disj, hD_univ, hposΓ, hlocΓ, hinvΓ, hunfold⟩
  obtain ⟨DΛ, hDΛ_m, hDΛ_disj, hDΛ_univ, hposΛ, hlocΛ, hinvΛ, hunfoldΛ⟩ := hbuild Λ
  let πΛ : G₀ → RightCosetQuotient Λ := Quotient.mk (QuotientGroup.rightRel Λ)
  have hπΛ_cont : Continuous πΛ := continuous_quot_mk
  have hπΛ_m : Measurable πΛ := hπΛ_cont.measurable
  let μΛ : Measure (RightCosetQuotient Λ) := Measure.map πΛ (μ₀.restrict DΛ)
  have hγDΛ_m : ∀ γ : Λ, MeasurableSet (((γ : G₀) * ·) '' DΛ) := fun γ ↦ hmul_img_m Λ γ hDΛ_m
  refine ⟨μΛ, hposΛ, hlocΛ, hinvΛ, hunfoldΛ, fun Λ' hsub ↦ ?_⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ') := borel (RightCosetQuotient Λ')
  have _ : BorelSpace (RightCosetQuotient Λ') := ⟨rfl⟩
  have _ : DiscreteTopology Λ' := by
    let inc : Λ' → Λ := fun x ↦ ⟨x.1, hsub x.2⟩
    have hc_inc : Continuous inc := continuous_subtype_val.subtype_mk _
    exact DiscreteTopology.of_continuous_injective hc_inc fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : Λ → G₀) h)
  have _ : Countable Λ' := countable_of_discrete_sc_lfc
  obtain ⟨D', hD'_m, hD'_disj, hD'_univ, hpos', hloc', hinv', _⟩ := hbuild Λ'
  let π' : G₀ → RightCosetQuotient Λ' := Quotient.mk (QuotientGroup.rightRel Λ')
  have hπ'_cont : Continuous π' := continuous_quot_mk
  have hπ'_m : Measurable π' := hπ'_cont.measurable
  let μΛ' : Measure (RightCosetQuotient Λ') := Measure.map π' (μ₀.restrict D')
  have hγD'_m : ∀ γ' : Λ', MeasurableSet (((γ' : G₀) * ·) '' D') := fun γ' ↦ hmul_img_m Λ' γ' hD'_m
  refine ⟨μΛ', hpos', hloc', hinv', fun H hH hH_inv ↦ ?_⟩
  let C_sub := RightCosetQuotient (Λ'.subgroupOf Λ)
  have _ : Countable C_sub := Function.Surjective.countable Quotient.mk_surjective
  choose rep hrep using fun c : C_sub ↦ Quotient.exists_rep c
  let D_tilde : Set G₀ := ⋃ c : C_sub, (((rep c : Λ) : G₀) * ·) '' DΛ
  have hDt_m : MeasurableSet D_tilde := MeasurableSet.iUnion fun c ↦ hγDΛ_m (rep c)
  have hDt_disj_c : Pairwise (Disjoint on fun c : C_sub ↦ (((rep c : Λ) : G₀) * ·) '' DΛ) := by
    intro c₁ c₂ hne
    refine (hDΛ_disj fun hrep_eq ↦ hne ?_)
    rw [← hrep c₁, ← hrep c₂, hrep_eq]
  have hDt_part_disj : Pairwise (Disjoint on fun γ' : Λ' ↦ ((γ' : G₀) * ·) '' D_tilde) := by
    intro γ₁' γ₂' hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    obtain ⟨c₁, x₁, hx₁, rfl⟩ := Set.mem_iUnion.mp hy₁
    obtain ⟨c₂, x₂, hx₂, rfl⟩ := Set.mem_iUnion.mp hy₂
    change (γ₂' : G₀) * ((rep c₂ : G₀) * x₂) = (γ₁' : G₀) * ((rep c₁ : G₀) * x₁) at heq
    let lam₁ : Λ := ⟨(γ₁' : G₀), hsub γ₁'.2⟩ * rep c₁
    let lam₂ : Λ := ⟨(γ₂' : G₀), hsub γ₂'.2⟩ * rep c₂
    have hm₁ : (lam₁ : G₀) * x₁ ∈ ((lam₁ : G₀) * ·) '' DΛ := ⟨x₁, hx₁, rfl⟩
    have hm₂ : (lam₁ : G₀) * x₁ ∈ ((lam₂ : G₀) * ·) '' DΛ := by
      refine ⟨x₂, hx₂, ?_⟩
      calc (lam₂ : G₀) * x₂ = (γ₂' : G₀) * ((rep c₂ : G₀) * x₂) := mul_assoc _ _ _
        _ = (γ₁' : G₀) * ((rep c₁ : G₀) * x₁) := heq
        _ = (lam₁ : G₀) * x₁ := (mul_assoc _ _ _).symm
    have hlam_eq : lam₁ = lam₂ := by
      by_contra hlam_ne
      exact Set.disjoint_left.mp (hDΛ_disj hlam_ne) hm₁ hm₂
    have hc_eq : c₁ = c₂ := by
      rw [← hrep c₁, ← hrep c₂]
      refine Quotient.sound ?_
      change QuotientGroup.rightRel (Λ'.subgroupOf Λ) (rep c₁) (rep c₂)
      rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      have hrel : ((rep c₂ : Λ) : G₀) * ((rep c₁ : Λ) : G₀)⁻¹ =
          (γ₂' : G₀)⁻¹ * (γ₁' : G₀) := by
        have hv := congrArg (Subtype.val : Λ → G₀) hlam_eq
        change (γ₁' : G₀) * (rep c₁ : G₀) = (γ₂' : G₀) * (rep c₂ : G₀) at hv
        calc (rep c₂ : G₀) * (rep c₁ : G₀)⁻¹
            = (γ₂' : G₀)⁻¹ * ((γ₂' : G₀) * (rep c₂ : G₀)) * (rep c₁ : G₀)⁻¹ := by group
          _ = (γ₂' : G₀)⁻¹ * ((γ₁' : G₀) * (rep c₁ : G₀)) * (rep c₁ : G₀)⁻¹ := by rw [← hv]
          _ = (γ₂' : G₀)⁻¹ * (γ₁' : G₀) := by group
      rw [hrel]
      exact Λ'.mul_mem (Λ'.inv_mem γ₂'.2) γ₁'.2
    subst hc_eq
    have hγ_eq : (γ₁' : G₀) = (γ₂' : G₀) :=
      mul_right_cancel (congrArg (Subtype.val : Λ → G₀) hlam_eq)
    exact hne (Subtype.ext hγ_eq)
  have hDt_part_univ : (⋃ γ' : Λ', ((γ' : G₀) * ·) '' D_tilde) = Set.univ := by
    refine Set.eq_univ_of_forall fun g ↦ ?_
    obtain ⟨γ, x, hxD, rfl⟩ := Set.mem_iUnion.mp (hDΛ_univ ▸ Set.mem_univ g)
    let c : C_sub := Quotient.mk _ γ
    have hrel : γ * (rep c)⁻¹ ∈ Λ'.subgroupOf Λ :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (hrep c))
    let γ' : Λ' := ⟨(γ : G₀) * (rep c : G₀)⁻¹, hrel⟩
    refine Set.mem_iUnion.mpr ⟨γ', (rep c : G₀) * x,
      Set.mem_iUnion.mpr ⟨c, x, hxD, rfl⟩, ?_⟩
    change ((γ : G₀) * (rep c : G₀)⁻¹) * ((rep c : G₀) * x) = (γ : G₀) * x
    group
  have hγDt_m : ∀ γ' : Λ', MeasurableSet (((γ' : G₀) * ·) '' D_tilde) :=
    fun γ' ↦ hmul_img_m Λ' γ' hDt_m
  -- Independence of quotient measure from measurable fundamental domain: map π' (μ₀|_D_tilde) = μΛ'
  have hmap_eq : Measure.map π' (μ₀.restrict D_tilde) = μΛ' := by
    ext E hE
    rw [Measure.map_apply hπ'_m hE, Measure.restrict_apply (hπ'_m hE),
      Measure.map_apply hπ'_m hE, Measure.restrict_apply (hπ'_m hE)]
    let S : Set G₀ := π' ⁻¹' E
    have hS_m : MeasurableSet S := hπ'_m hE
    have hS_inv : ∀ γ' : Λ', ∀ x : G₀, (γ' : G₀) * x ∈ S ↔ x ∈ S := fun γ' x ↦ by
      dsimp only [S]
      simp only [Set.mem_preimage]
      have hπ_eq : π' ((γ' : G₀) * x) = π' x := by
        refine Quotient.sound ?_
        change QuotientGroup.rightRel Λ' ((γ' : G₀) * x) x
        rw [QuotientGroup.rightRel_apply]
        have hc : x * ((γ' : G₀) * x)⁻¹ = (γ' : G₀)⁻¹ := by group
        rw [hc]
        exact Λ'.inv_mem γ'.2
      rw [hπ_eq]
    have hstep : ∀ γ' : Λ',
        μ₀ (S ∩ D_tilde ∩ ((γ' : G₀) * ·) '' D') =
          μ₀ (S ∩ D' ∩ ((((γ'⁻¹ : Λ') : G₀) * ·) '' D_tilde)) := fun γ' ↦ by
      have hm_l : Measurable ((γ' : G₀) * · : G₀ → G₀) :=
        (continuous_const.mul continuous_id').measurable
      conv_lhs => rw [← map_mul_left_eq_self μ₀ (γ' : G₀)]
      rw [Measure.map_apply hm_l ((hS_m.inter hDt_m).inter (hγD'_m γ'))]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, Subgroup.coe_inv]
      refine ⟨fun ⟨⟨hxS, hxDt⟩, d, hdD', hdx⟩ ↦ ?_,
        fun ⟨⟨hxS, hxD'⟩, d, hdDt, hdx⟩ ↦ ⟨⟨(hS_inv γ' x).mpr hxS, ?_⟩, x, hxD', rfl⟩⟩
      · have hxd : x = d := mul_left_cancel hdx.symm
        subst hxd
        exact ⟨⟨(hS_inv γ' x).mp hxS, hdD'⟩, (γ' : G₀) * x, hxDt, inv_mul_cancel_left _ x⟩
      · have heq_d : (γ' : G₀) * x = d := by
          calc (γ' : G₀) * x = (γ' : G₀) * ((γ' : G₀)⁻¹ * d) := by rw [← hdx]
            _ = d := mul_inv_cancel_left _ d
        exact heq_d ▸ hdDt
    calc μ₀ (S ∩ D_tilde)
        = μ₀ (⋃ γ' : Λ', (S ∩ D_tilde) ∩ ((γ' : G₀) * ·) '' D') := by
            rw [← Set.inter_iUnion, hD'_univ, Set.inter_univ]
      _ = ∑' γ' : Λ', μ₀ (S ∩ D_tilde ∩ ((γ' : G₀) * ·) '' D') :=
          measure_iUnion (fun a b hne ↦ (hD'_disj hne).mono
            Set.inter_subset_right Set.inter_subset_right)
            (fun γ' ↦ (hS_m.inter hDt_m).inter (hγD'_m γ'))
      _ = ∑' γ' : Λ', μ₀ (S ∩ D' ∩ ((((γ'⁻¹ : Λ') : G₀) * ·) '' D_tilde)) := tsum_congr hstep
      _ = ∑' γ' : Λ', μ₀ (S ∩ D' ∩ (((γ' : G₀) * ·) '' D_tilde)) :=
          (Equiv.inv Λ').tsum_eq (fun γ' : Λ' ↦ μ₀ (S ∩ D' ∩ (((γ' : G₀) * ·) '' D_tilde)))
      _ = μ₀ (⋃ γ' : Λ', (S ∩ D') ∩ (((γ' : G₀) * ·) '' D_tilde)) :=
          (measure_iUnion (fun a b hne ↦ (hDt_part_disj hne).mono
            Set.inter_subset_right Set.inter_subset_right)
            (fun γ' ↦ (hS_m.inter hD'_m).inter (hγDt_m γ'))).symm
      _ = μ₀ (S ∩ D') := by rw [← Set.inter_iUnion, hDt_part_univ, Set.inter_univ]
  -- Evaluate both sides of the tower identity on D_tilde
  let F_tower : G₀ → ℝ≥0∞ := fun g ↦ ∑' c : C_sub,
    leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ H ((γ : G₀) * g)) c
  have hinner_inv : ∀ g : G₀,
      IsLeftSubgroupInvariant (Λ'.subgroupOf Λ) (fun γ : Λ ↦ H ((γ : G₀) * g)) :=
    fun g γ₀ hγ₀ γ ↦ by
      change H (((γ₀ : G₀) * (γ : G₀)) * g) = H ((γ : G₀) * g)
      rw [mul_assoc]
      exact hH_inv γ₀.1 hγ₀ _
  have hFt_eq : ∀ g : G₀, F_tower g = ∑' c : C_sub, H (((rep c : Λ) : G₀) * g) := fun g ↦ by
    refine tsum_congr fun c ↦ ?_
    conv_lhs => rw [← hrep c, leftCosetEval_mk (hinner_inv g)]
  have hFt_inv : IsLeftSubgroupInvariant Λ F_tower := fun γ₀ hγ₀ g ↦ by
    let g₀Λ : Λ := ⟨γ₀, hγ₀⟩
    let rMul : C_sub ≃ C_sub :=
      { toFun := rightMulCoset (Λ'.subgroupOf Λ) g₀Λ⁻¹
        invFun := rightMulCoset (Λ'.subgroupOf Λ) g₀Λ
        left_inv := fun c ↦ by
          obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
          rw [rightMulCoset_mk, rightMulCoset_mk, inv_mul_cancel_right]
        right_inv := fun c ↦ by
          obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
          rw [rightMulCoset_mk, rightMulCoset_mk, mul_inv_cancel_right] }
    dsimp only [F_tower]
    rw [← rMul.tsum_eq]
    refine tsum_congr fun c ↦ ?_
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
    dsimp only [rMul, Equiv.coe_fn_mk]
    rw [rightMulCoset_mk, leftCosetEval_mk (hinner_inv (γ₀ * g)), leftCosetEval_mk (hinner_inv g)]
    congr 1
    change ((γ * g₀Λ⁻¹ : Λ) : G₀) * (γ₀ * g) = (γ : G₀) * g
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    change (γ : G₀) * γ₀⁻¹ * (γ₀ * g) = (γ : G₀) * g
    group
  have hlce_Ft_m : Measurable (leftCosetEval Λ F_tower) :=
    measurable_leftCosetEval_of_discrete Λ hFt_inv (by
      rw [funext hFt_eq]
      exact Measurable.tsum fun c ↦ hH.comp (continuous_const.mul continuous_id').measurable)
  have hlce_H_m : Measurable (leftCosetEval Λ' H) :=
    measurable_leftCosetEval_of_discrete Λ' hH_inv hH
  dsimp only [μΛ]
  rw [lintegral_map hlce_Ft_m hπΛ_m,
    show (fun x ↦ leftCosetEval Λ F_tower (πΛ x)) = F_tower from
      funext (leftCosetEval_mk hFt_inv),
    funext hFt_eq]
  conv_lhs =>
    rw [lintegral_tsum (f := fun c x ↦ H (((rep c : Λ) : G₀) * x)) fun c ↦
      (hH.comp (show Measurable (((rep c : Λ) : G₀) * · : G₀ → G₀) from
        (continuous_const.mul continuous_id').measurable)).aemeasurable]
  have hterm_c : ∀ c : C_sub,
      (∫⁻ x in DΛ, H (((rep c : Λ) : G₀) * x) ∂μ₀) =
        ∫⁻ y in (((rep c : Λ) : G₀) * ·) '' DΛ, H y ∂μ₀ := fun c ↦ by
    have hm_c : Measurable (((rep c : Λ) : G₀) * · : G₀ → G₀) :=
      (continuous_const.mul continuous_id').measurable
    symm
    conv_lhs =>
      rw [← lintegral_indicator (hγDΛ_m (rep c)), ← map_mul_left_eq_self μ₀ ((rep c : Λ) : G₀),
        lintegral_map (hH.indicator (hγDΛ_m (rep c))) hm_c]
    conv_rhs => rw [← lintegral_indicator hDΛ_m]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ DΛ
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hx), Set.indicator_of_mem hx]
    · have hnot : ((rep c : Λ) : G₀) * x ∉ (((rep c : Λ) : G₀) * ·) '' DΛ :=
        fun ⟨y, hy, hyx⟩ ↦ hx (mul_left_cancel hyx ▸ hy)
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
  simp_rw [hterm_c]
  rw [← lintegral_iUnion (fun c ↦ hγDΛ_m (rep c)) hDt_disj_c, ← hmap_eq,
    lintegral_map hlce_H_m hπ'_m]
  exact lintegral_congr fun y ↦ (leftCosetEval_mk hH_inv y).symm

end UnimodularQuotientUnfolding

end AutomorphicForm.RankinSelberg.CuspidalStandardL

end PaperLib
