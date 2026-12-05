module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveDegree
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.HorizMultRank

import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import PaperLib.AlgebraicGeometry.Variety.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Scheme-Level Tools for Horizontal Multiplicity on Projective Curve Models

Proves:
1. `exists_separated_basepointFree_pair_avoiding`: existence of a basepoint-free pair `(s₀, s₁)`
   on a twist `M = (A^{⊗ m} ⊗ ℰ)^{⊗ p}` avoiding both all maximal special-fiber points `Ms(𝒳)`
   and an arbitrary finite set `Z` of closed points of `𝒳`.
2. `isFinite_pairToProjectiveLine_model`: finiteness of `[s₀ : s₁] : 𝒳 ⟶ ℙ¹_{K°}` whenever
   `M` is ample and `(s₀, s₁)` is basepoint-free.
3. `exists_finite_closed_intersection_specialFiber`: pairwise intersections of distinct
   irreducible components of the special fiber lie in a finite set of closed points of `𝒳`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open AlgebraicGeometry.CurveDegree AlgebraicGeometry.CurveHorizontalMult
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification
open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.CurveHorizontalMultScheme

section BasepointFreeAvoiding

/-- On a projective integral proper flat model `𝒳` of a `1`-dimensional proper `K`-variety `X`,
given an ample invertible sheaf `A`, any invertible sheaf `ℰ` on `𝒳`, and any finite set `Z` of
closed points of `𝒳`, there exist `m ≥ 1`, `p ≥ 1`, and global sections `(s₀, s₁)` of
`M := (A^{⊗ m} ⊗ ℰ)^{⊗ p}` such that `M` is ample, `s₀` is nonvanishing at all maximal
special-fiber points and at all points of `Z`, and `D(s₀) ⊔ D(s₁) = ⊤`. -/
theorem exists_separated_basepointFree_pair_avoiding {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (A ℰ : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple)
    (Z : Finset 𝒳) (hZ : ∀ z ∈ Z, IsClosed ({z} : Set 𝒳)) :
    ∃ (m p : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ p),
      let M := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A ℰ m) p
      (LineBundleClass.mk M).IsAmple ∧
      ∃ s₀ s₁ : Γ(M.obj, ⊤),
        (∀ ξ : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
            IsLocalRing.closedPoint (NormedField.valuationSubring K) →
          Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
            IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ →
          ξ ∈ M.obj.nonvanishingLocus s₀) ∧
        (∀ z ∈ Z, z ∈ M.obj.nonvanishingLocus s₀) ∧
        M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤ := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let p𝒳 := 𝒳 ↘ Spec (.of R)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  obtain ⟨NG, _, hgen⟩ := hA.exists_forall_ge_isGloballyGenerated ℰ
  let m : ℕ := NG + 1
  have hm_ge : 1 ≤ m := by omega
  let E₀ := InvertibleSheaf.tensorPowLeft A ℰ NG
  let E₁ := InvertibleSheaf.tensorPowLeft A ℰ m
  have hE₀_gen : E₀.IsGloballyGenerated :=
    (hgen NG le_rfl E₀ (InvertibleSheaf.mk_tensorPowLeft A ℰ NG)).1
  have hE₁_ample : (LineBundleClass.mk E₁).IsAmple := by
    have hmk : LineBundleClass.mk E₁ = LineBundleClass.mk A * LineBundleClass.mk E₀ := by
      rw [InvertibleSheaf.mk_tensorPowLeft, InvertibleSheaf.mk_tensorPowLeft, ← mul_assoc,
        ← pow_succ']
    rw [hmk]
    exact hA.mul_of_isGloballyGenerated hE₀_gen
  let Ms : Set 𝒳 := {ξ : 𝒳 | p𝒳 ξ = IsLocalRing.closedPoint R ∧
    Maximal (fun z : 𝒳 ↦ p𝒳 z = IsLocalRing.closedPoint R) ξ}
  have hMs_fin : Ms.Finite := finite_maximal_specialFiber K 𝒳
  let W₀ : Finset 𝒳 := hMs_fin.toFinset
  have hanti_W₀ : ∀ ξ ∈ W₀, ∀ ξ' ∈ W₀, ξ' ≠ ξ → ξ ∉ closure ({ξ'} : Set 𝒳) := by
    intro ξ hξ ξ' hξ' hne hcl
    have hξ_mem : ξ ∈ Ms := hMs_fin.mem_toFinset.mp hξ
    have hξ'_mem : ξ' ∈ Ms := hMs_fin.mem_toFinset.mp hξ'
    have hsp : ξ' ⤳ ξ := specializes_iff_mem_closure.mpr hcl
    have hle : ξ ≤ ξ' := Scheme.le_iff_specializes.mp hsp
    have hle' : ξ' ≤ ξ := hξ_mem.2.2 hξ'_mem.1 hle
    exact hne (hsp.antisymm (Scheme.le_iff_specializes.mp hle')).eq
  let Scov : Finset 𝒳 := W₀.filter fun ξ ↦ ∃ z ∈ Z, z ∈ closure ({ξ} : Set 𝒳)
  let W : Finset 𝒳 := Z ∪ (W₀ \ Scov)
  have hanti_W : ∀ a ∈ W, ∀ b ∈ W, b ≠ a → a ∉ closure ({b} : Set 𝒳) := by
    intro a ha b hb hba hcl
    rcases Finset.mem_union.mp hb with hbZ | hbM
    · have hcb : closure ({b} : Set 𝒳) = {b} := (hZ b hbZ).closure_eq
      rw [hcb, Set.mem_singleton_iff] at hcl
      exact hba hcl.symm
    · have hbW₀ : b ∈ W₀ := (Finset.mem_sdiff.mp hbM).1
      have hbS : b ∉ Scov := (Finset.mem_sdiff.mp hbM).2
      rcases Finset.mem_union.mp ha with haZ | haM
      · exact hbS (Finset.mem_filter.mpr ⟨hbW₀, ⟨a, haZ, hcl⟩⟩)
      · exact hanti_W₀ a (Finset.mem_sdiff.mp haM).1 b hbW₀ hba hcl
  obtain ⟨p₁, hp₁, hp₁_sec⟩ := exists_forall_ge_section_nonvanishing_on_antichain
    E₁ (InvertibleSheaf.trivial 𝒳) hE₁_ample W hanti_W
  obtain ⟨u₀', hu₀'⟩ := hp₁_sec p₁ le_rfl
  let L₁ := InvertibleSheaf.npow E₁ p₁
  have hmk_L₁ :
      LineBundleClass.mk (InvertibleSheaf.tensorPowLeft E₁ (InvertibleSheaf.trivial 𝒳) p₁) =
        LineBundleClass.mk L₁ := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow]
  obtain ⟨eL₁⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_L₁
  let u₀ : Γ(L₁.obj, ⊤) := eL₁.hom.app ⊤ u₀'
  have hu₀_Z : ∀ z ∈ Z, z ∈ L₁.obj.nonvanishingLocus u₀ := by
    intro z hz
    dsimp only [u₀]
    rw [Scheme.Modules.nonvanishingLocus_hom_app]
    exact hu₀' z (Finset.mem_union_left _ hz)
  have hu₀ : ∀ ξ : 𝒳, p𝒳 ξ = IsLocalRing.closedPoint R →
      Maximal (fun z : 𝒳 ↦ p𝒳 z = IsLocalRing.closedPoint R) ξ →
      ξ ∈ L₁.obj.nonvanishingLocus u₀ := by
    intro ξ hξs hξm
    have hξW₀ : ξ ∈ W₀ := hMs_fin.mem_toFinset.mpr ⟨hξs, hξm⟩
    by_cases hξS : ξ ∈ Scov
    · obtain ⟨z, hzZ, hzcl⟩ := (Finset.mem_filter.mp hξS).2
      have hsp : ξ ⤳ z := specializes_iff_mem_closure.mpr hzcl
      exact hsp.mem_open (L₁.obj.nonvanishingLocus u₀).isOpen (hu₀_Z z hzZ)
    · dsimp only [u₀]
      rw [Scheme.Modules.nonvanishingLocus_hom_app]
      exact hu₀' ξ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hξW₀, hξS⟩))
  let Fset : Set 𝒳 := {z : 𝒳 | p𝒳 z = IsLocalRing.closedPoint R ∧ z ∉ L₁.obj.nonvanishingLocus u₀}
  have hF_comp : ∀ ξ : Ms, ∃ S : Set 𝒳, S.Finite ∧ (∀ z ∈ S, IsClosed ({z} : Set 𝒳)) ∧
      closure ({ξ.1} : Set 𝒳) ∩ (L₁.obj.nonvanishingLocus u₀ : Set 𝒳)ᶜ ⊆ S := by
    intro ξ
    obtain ⟨V, _, _, ιV, _, _, _, hgenV, hdimV⟩ :=
      exists_integral_specialFiber_component K 𝒳 ξ.2.1
    have hVle : V.varietyDim κ ≤ 1 := by
      have h1 : (V.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
        rw [hdimV]
        exact trdeg_residueField_le_varietyDim_of_model K h𝒳 ξ.2.1
      rw [hdim] at h1
      exact Nat.cast_le.mp h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hVle with hV0 | hV1
    · refine ⟨∅, Set.finite_empty, fun _ h ↦ h.elim, fun z ⟨hz_cl, hz_nv⟩ ↦ False.elim ?_⟩
      have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
      have hrange_eq : Set.range ιV = {ξ.1} := by
        ext w
        constructor
        · rintro ⟨v, rfl⟩; rw [Subsingleton.elim v (genericPoint V), hgenV]; rfl
        · rintro rfl; exact ⟨genericPoint V, hgenV⟩
      have hcl_sub : closure ({ξ.1} : Set 𝒳) ⊆ Set.range ιV :=
        ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
      have hz_eq : z = ξ.1 := by
        have := hcl_sub hz_cl; rwa [hrange_eq, Set.mem_singleton_iff] at this
      exact hz_nv (hz_eq ▸ hu₀ ξ.1 ξ.2.1 ξ.2.2)
    · let LV := (InvertibleSheaf.pullback ιV).obj L₁
      let uV : Γ(LV.obj, ιV ⁻¹ᵁ ⊤) := ιV.pullbackSections L₁.obj ⊤ u₀
      let ZV : Set V := (LV.obj.nonvanishingLocus uV : Set V)ᶜ
      have hZV_cl : IsClosed ZV := (LV.obj.nonvanishingLocus uV).isOpen.isClosed_compl
      have hnv_eq : LV.obj.nonvanishingLocus uV = ιV ⁻¹ᵁ L₁.obj.nonvanishingLocus u₀ :=
        Scheme.Modules.nonvanishingLocus_pullbackSections ιV L₁.obj ⊤ u₀
      have hZV_gen : genericPoint V ∉ ZV := by
        dsimp only [ZV]
        rw [Set.mem_compl_iff, not_not, hnv_eq]
        change ιV (genericPoint V) ∈ L₁.obj.nonvanishingLocus u₀
        rw [hgenV]
        exact hu₀ ξ.1 ξ.2.1 ξ.2.2
      have hZV_fin : ZV.Finite := finite_of_isClosed_not_mem_genericPoint hV1 hZV_cl hZV_gen
      refine ⟨ιV '' ZV, hZV_fin.image ιV, fun z ⟨v, hvZV, hzv⟩ ↦ ?_, fun z ⟨hz_cl, hz_nv⟩ ↦ ?_⟩
      · have hv_ne : v ≠ genericPoint V := fun h ↦ hZV_gen (h ▸ hvZV)
        have hv_cl : IsClosed ({v} : Set V) := by
          rw [← closure_eq_iff_isClosed]
          refine subset_antisymm (fun w hw ↦ ?_) subset_closure
          by_contra hwv
          have hvw : v ⤳ w := specializes_iff_mem_closure.mpr hw
          have hgv : genericPoint V ⤳ v := genericPoint_specializes v
          let cw : IrreducibleCloseds V :=
            ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
          let cv : IrreducibleCloseds V :=
            ⟨closure {v}, isIrreducible_singleton.closure, isClosed_closure⟩
          let cg : IrreducibleCloseds V :=
            ⟨closure {genericPoint V}, isIrreducible_singleton.closure, isClosed_closure⟩
          have hchain1 : cw < cv := by
            refine lt_of_le_of_ne
              ((isClosed_closure.closure_subset_iff).mpr (Set.singleton_subset_iff.mpr hw))
              fun heq ↦ ?_
            have hv_cl' : v ∈ closure {w} := by
              have : v ∈ (cv : Set V) := subset_closure rfl
              rwa [← heq] at this
            exact hwv (hvw.antisymm (specializes_iff_mem_closure.mpr hv_cl')).eq.symm
          have hchain2 : cv < cg := by
            refine lt_of_le_of_ne
              ((isClosed_closure.closure_subset_iff).mpr
                (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hgv)))
              fun heq ↦ ?_
            have hg_cl : genericPoint V ∈ closure {v} := by
              have : genericPoint V ∈ (cg : Set V) := subset_closure rfl
              rwa [← heq] at this
            exact hv_ne (hgv.antisymm (specializes_iff_mem_closure.mpr hg_cl)).eq.symm
          have hkd1 : topologicalKrullDim V = (1 : WithBot ℕ∞) := by
            rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hV1]; rfl
          have hle_one : ∀ c : IrreducibleCloseds V, Order.height c ≤ (1 : ℕ∞) := fun c ↦ by
            have hkd_le : (Order.height c : WithBot ℕ∞) ≤ topologicalKrullDim V :=
              Order.height_le_krullDim c
            rw [hkd1] at hkd_le
            exact WithBot.coe_le_coe.mp hkd_le
          have hlt_top : ∀ c : IrreducibleCloseds V, Order.height c < ⊤ := fun c ↦
            lt_of_le_of_lt (hle_one c) (by decide)
          have hlt1 : Order.height cw < Order.height cv :=
            Order.height_strictMono hchain1 (hlt_top cw)
          have hlt2 : Order.height cv < Order.height cg :=
            Order.height_strictMono hchain2 (hlt_top cv)
          obtain ⟨nw, hnw⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cw).ne
          obtain ⟨nv, hnv⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cv).ne
          obtain ⟨ng, hng⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cg).ne
          have hng1 : ng ≤ 1 := by
            have := hle_one cg; rw [← hng] at this; exact WithTop.coe_le_coe.mp this
          have h12 : nw < nv := by rw [← hnw, ← hnv] at hlt1; exact WithTop.coe_lt_coe.mp hlt1
          have h23 : nv < ng := by rw [← hnv, ← hng] at hlt2; exact WithTop.coe_lt_coe.mp hlt2
          omega
        simpa [hzv, Set.image_singleton] using ιV.isClosedEmbedding.isClosedMap {v} hv_cl
      · have hz_range : z ∈ Set.range ιV :=
          (ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)) hz_cl
        obtain ⟨v, rfl⟩ := hz_range
        refine ⟨v, fun hv_nv ↦ hz_nv ?_, rfl⟩
        rw [hnv_eq] at hv_nv
        exact hv_nv
  choose Sξ hSξ_fin hSξ_cl hSξ_sub using hF_comp
  let _ : Fintype Ms := hMs_fin.fintype
  let Fcov : Set 𝒳 := ⋃ ξ : Ms, Sξ ξ
  have hFcov_fin : Fcov.Finite := Set.finite_iUnion fun ξ ↦ hSξ_fin ξ
  have hF_sub : Fset ⊆ Fcov := by
    intro z ⟨hzs, hznv⟩
    obtain ⟨ξ, hξs, hξm, hz_cl⟩ := exists_maximal_specialFiber_specializes K 𝒳 hzs
    exact Set.mem_iUnion.mpr ⟨⟨ξ, hξs, hξm⟩, hSξ_sub ⟨ξ, hξs, hξm⟩ ⟨hz_cl, hznv⟩⟩
  have hF_fin : Fset.Finite := hFcov_fin.subset hF_sub
  have hF_cl : ∀ w : 𝒳, w ∈ hF_fin.toFinset ∨ w ∈ (∅ : Finset 𝒳) → IsClosed ({w} : Set 𝒳) := by
    intro w hw
    rcases hw with hw | hw
    · have hw_cov : w ∈ Fcov := hF_sub (hF_fin.mem_toFinset.mp hw)
      obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hw_cov
      exact hSξ_cl ξ w hξ
    · simp at hw
  obtain ⟨p₂, hp₂, hp₂_sec⟩ := exists_forall_ge_section_separated_on_closed_finsets
    E₁ (InvertibleSheaf.trivial 𝒳) hE₁_ample hF_fin.toFinset ∅ (Finset.disjoint_empty_right _) hF_cl
  obtain ⟨u₁', hu₁', _⟩ := hp₂_sec p₂ le_rfl
  let L₂ := InvertibleSheaf.npow E₁ p₂
  have hmk_L₂ :
      LineBundleClass.mk (InvertibleSheaf.tensorPowLeft E₁ (InvertibleSheaf.trivial 𝒳) p₂) =
        LineBundleClass.mk L₂ := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow]
  obtain ⟨eL₂⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_L₂
  let u₁ : Γ(L₂.obj, ⊤) := eL₂.hom.app ⊤ u₁'
  have hu₁ : ∀ z ∈ Fset, z ∈ L₂.obj.nonvanishingLocus u₁ := by
    intro z hz
    dsimp only [u₁]
    rw [Scheme.Modules.nonvanishingLocus_hom_app]
    exact hu₁' z (hF_fin.mem_toFinset.mpr hz)
  let p : ℕ := p₁ * p₂
  have hp_pos : 1 ≤ p := Nat.mul_pos hp₁ hp₂
  let M := InvertibleSheaf.npow E₁ p
  have hM_ample : (LineBundleClass.mk M).IsAmple := by
    rw [InvertibleSheaf.mk_npow]
    exact hE₁_ample.pow (by omega)
  have hmk_M₀ : LineBundleClass.mk (InvertibleSheaf.npow L₁ p₂) = LineBundleClass.mk M := by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul]
    exact (InvertibleSheaf.mk_npow E₁ p).symm
  have hmk_M₁ : LineBundleClass.mk (InvertibleSheaf.npow L₂ p₁) = LineBundleClass.mk M := by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul, mul_comm p₂ p₁]
    exact (InvertibleSheaf.mk_npow E₁ p).symm
  obtain ⟨eM₀⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_M₀
  obtain ⟨eM₁⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_M₁
  let s₀ : Γ(M.obj, ⊤) := eM₀.hom.app ⊤ (InvertibleSheaf.npowSection L₁ p₂ ⊤ u₀)
  let s₁ : Γ(M.obj, ⊤) := eM₁.hom.app ⊤ (InvertibleSheaf.npowSection L₂ p₁ ⊤ u₁)
  have hs₀_locus : M.obj.nonvanishingLocus s₀ = L₁.obj.nonvanishingLocus u₀ := by
    dsimp only [s₀]
    rw [Scheme.Modules.nonvanishingLocus_hom_app,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L₁ (by omega) ⊤ u₀]
  have hs₁_locus : M.obj.nonvanishingLocus s₁ = L₂.obj.nonvanishingLocus u₁ := by
    dsimp only [s₁]
    rw [Scheme.Modules.nonvanishingLocus_hom_app,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L₂ (by omega) ⊤ u₁]
  refine ⟨m, p, hm_ge, hp_pos, hM_ample, s₀, s₁, fun ξ hξs hξm ↦ ?_, fun z hzZ ↦ ?_, ?_⟩
  · rw [hs₀_locus]; exact hu₀ ξ hξs hξm
  · rw [hs₀_locus]; exact hu₀_Z z hzZ
  · refine opens_eq_top_of_specialFiber_subset (R := R) fun z hz ↦ ?_
    by_cases hznv : z ∈ L₁.obj.nonvanishingLocus u₀
    · exact Opens.mem_sup.mpr (Or.inl (hs₀_locus ▸ hznv))
    · exact Opens.mem_sup.mpr (Or.inr (hs₁_locus ▸ hu₁ z ⟨hz, hznv⟩))

end BasepointFreeAvoiding

section FinitePairModel

private lemma spec_genericPoint_asIdeal (R : Type u) [CommRing R] [IsDomain R] :
    (genericPoint (Spec (.of R))).asIdeal = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  change a ∈ (⊥ : Ideal R)
  by_contra h0
  have hmem_bot : (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R)) ∈ PrimeSpectrum.basicOpen a := h0
  have hgen_mem : genericPoint (Spec (.of R)) ∈ PrimeSpectrum.basicOpen a :=
    ((genericPoint_spec (Spec (.of R))).mem_open_set_iff
      (PrimeSpectrum.isOpen_basicOpen (a := a))).mpr
      ⟨⟨⊥, Ideal.isPrime_bot⟩, trivial, hmem_bot⟩
  exact hgen_mem ha

private lemma isPullback_range_fst {X Y Z W : Scheme.{u}} {fst : X ⟶ Y} {snd : X ⟶ Z}
    {f : Y ⟶ W} {g : Z ⟶ W} (hpb : IsPullback fst snd f g) :
    Set.range fst = f ⁻¹' Set.range g := by
  rw [← hpb.isoPullback_hom_fst]
  have hsurj : Function.Surjective (hpb.isoPullback.hom : X ⟶ pullback f g) :=
    (Scheme.Hom.homeomorph hpb.isoPullback.hom).surjective
  have heq : ⇑(hpb.isoPullback.hom ≫ pullback.fst f g) =
      pullback.fst f g ∘ hpb.isoPullback.hom := rfl
  rw [heq, hsurj.range_comp]
  exact Scheme.Pullback.range_fst f g

private lemma rankOneValuation_prime_eq_bot_or_closedPoint (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (p : Spec (.of (NormedField.valuationSubring K))) :
    p = genericPoint (Spec (.of (NormedField.valuationSubring K))) ∨
      p = IsLocalRing.closedPoint (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  by_cases hbot : p.asIdeal = ⊥
  · left
    apply PrimeSpectrum.ext
    rw [hbot]
    exact (spec_genericPoint_asIdeal R).symm
  · right
    have hne : ∃ a : R, a ∈ p.asIdeal ∧ a ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (Ideal.ext fun r ↦
        ⟨fun ha ↦ h r ha, fun ha ↦ by rw [ha]; exact p.asIdeal.zero_mem⟩)
    obtain ⟨a, ha_mem, ha_ne⟩ := hne
    have hle : p.asIdeal ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal p.isPrime.ne_top
    have hge : IsLocalRing.maximalIdeal R ≤ p.asIdeal := by
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact p.asIdeal.zero_mem
      have hx_lt : ‖(x : K)‖ < 1 := by
        refine lt_of_le_of_ne (NormedField.mem_valuationSubring_iff.mp x.2) fun heq1 ↦ ?_
        have hinv : (x : K)⁻¹ ∈ R := by
          rw [NormedField.mem_valuationSubring_iff, norm_inv, heq1, inv_one]
        have hu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv⟩, Subtype.ext (by
          change (x : K) * (x : K)⁻¹ = 1
          exact mul_inv_cancel₀ fun h0 ↦ hx0 (Subtype.ext h0))⟩
        exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ hx hu)
      have ha_pos : 0 < ‖(a : K)‖ := norm_pos_iff.mpr (fun h0 ↦ ha_ne (Subtype.ext h0))
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha_pos hx_lt
      have hdvd : ((x : K) ^ n) / (a : K) ∈ R := by
        rw [NormedField.mem_valuationSubring_iff, norm_div, norm_pow]
        exact (div_le_one ha_pos).mpr hn.le
      let q : R := ⟨((x : K) ^ n) / (a : K), hdvd⟩
      have hmul : q * a = x ^ n := Subtype.ext (by
        change (((x : K) ^ n) / (a : K)) * (a : K) = (x : K) ^ n
        exact div_mul_cancel₀ _ (fun h0 ↦ ha_ne (Subtype.ext h0)))
      have hpow : x ^ n ∈ p.asIdeal := by
        rw [← hmul]
        exact Ideal.mul_mem_left p.asIdeal q ha_mem
      exact p.isPrime.mem_of_pow_mem n hpow
    exact PrimeSpectrum.ext (le_antisymm hle hge)

private lemma closed_singleton_of_ne_genericPoint {κ : Type u} [Field κ] {V : Scheme.{u}}
    [V.Over (Spec (.of κ))] [IsIntegral V] [LocallyOfFiniteType (V ↘ Spec (.of κ))]
    (hdim : V.varietyDim κ = 1) {v : V} (hv : v ≠ genericPoint V) :
    IsClosed ({v} : Set V) := by
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm (fun w hw ↦ ?_) subset_closure
  by_contra hwv
  have hvw : v ⤳ w := specializes_iff_mem_closure.mpr hw
  have hgv : genericPoint V ⤳ v := genericPoint_specializes v
  let cw : IrreducibleCloseds V := ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
  let cv : IrreducibleCloseds V := ⟨closure {v}, isIrreducible_singleton.closure, isClosed_closure⟩
  let cg : IrreducibleCloseds V :=
    ⟨closure {genericPoint V}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hchain1 : cw < cv := by
    refine lt_of_le_of_ne
      ((isClosed_closure.closure_subset_iff).mpr (Set.singleton_subset_iff.mpr hw)) fun heq ↦ ?_
    have hv_cl : v ∈ closure {w} := by
      have : v ∈ (cv : Set V) := subset_closure rfl
      rwa [← heq] at this
    exact hwv (hvw.antisymm (specializes_iff_mem_closure.mpr hv_cl)).eq.symm
  have hchain2 : cv < cg := by
    refine lt_of_le_of_ne
      ((isClosed_closure.closure_subset_iff).mpr
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hgv))) fun heq ↦ ?_
    have hg_cl : genericPoint V ∈ closure {v} := by
      have : genericPoint V ∈ (cg : Set V) := subset_closure rfl
      rwa [← heq] at this
    exact hv (hgv.antisymm (specializes_iff_mem_closure.mpr hg_cl)).eq.symm
  have hkd1 : topologicalKrullDim V = (1 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]; rfl
  have hle_one : ∀ c : IrreducibleCloseds V, Order.height c ≤ (1 : ℕ∞) := fun c ↦ by
    have hkd_le : (Order.height c : WithBot ℕ∞) ≤ topologicalKrullDim V :=
      Order.height_le_krullDim c
    rw [hkd1] at hkd_le
    exact WithBot.coe_le_coe.mp hkd_le
  have hlt_top : ∀ c : IrreducibleCloseds V, Order.height c < ⊤ := fun c ↦
    lt_of_le_of_lt (hle_one c) (by decide)
  have hlt1 : Order.height cw < Order.height cv := Order.height_strictMono hchain1 (hlt_top cw)
  have hlt2 : Order.height cv < Order.height cg := Order.height_strictMono hchain2 (hlt_top cv)
  obtain ⟨nw, hnw⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cw).ne
  obtain ⟨nv, hnv⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cv).ne
  obtain ⟨ng, hng⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cg).ne
  have hng1 : ng ≤ 1 := by
    have := hle_one cg; rw [← hng] at this; exact WithTop.coe_le_coe.mp this
  have h12 : nw < nv := by rw [← hnw, ← hnv] at hlt1; exact WithTop.coe_lt_coe.mp hlt1
  have h23 : nv < ng := by rw [← hnv, ← hng] at hlt2; exact WithTop.coe_lt_coe.mp hlt2
  omega

private lemma isIso_residue_of_isIntegral {V : Scheme.{u}} [IsIntegral V] :
    IsIso (V.residue (genericPoint V)) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩

private lemma stalkSpecializes_comp_residue_eq {V : Scheme.{u}} {a b : V} (h : a = b) :
    V.presheaf.stalkSpecializes (specializes_of_eq h) ≫ V.residue a =
      V.residue b ≫ (V.residueFieldCongr h.symm).hom := by
  subst h; simp

private lemma residueFieldCongr_algebraMap (C : Scheme.{u}) {k : Type u} [Field k]
    [C.Over (Spec (.of k))] {x y : C} (h : x = y) (c : k) :
    (C.residueFieldCongr h).hom.hom
        (algebraMap k (C.residueField x) c) =
      algebraMap k (C.residueField y) c := by
  subst h; simp

private lemma isDominant_of_ample_pullback_curve (k : Type u) [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
    (hCdim : C.varietyDim k = 1) (f : C ⟶ projectiveLine k)
    (hample : (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj
      ⟨Proj.twistingSheaf (plGrading k) 1, inferInstance⟩)).IsAmple) :
    IsDominant f := by
  by_contra hnd
  have hne : f (genericPoint C) ≠ genericPoint (projectiveLine k) := fun h ↦
    hnd ⟨by
      rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
      intro x
      exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨genericPoint C, h⟩))
        ((genericPoint_spec (projectiveLine k)).symm ▸ Set.mem_univ x)⟩
  have hP1 : (projectiveLine k).varietyDim k = 1 := by
    have hkrull : topologicalKrullDim (projectiveLine k) = 1 :=
      (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim k (X := projectiveLine k)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  have hcl : IsClosed ({f (genericPoint C)} : Set (projectiveLine k)) :=
    closed_singleton_of_ne_genericPoint hP1 hne
  have hrange_sub : Set.range f ⊆ ({f (genericPoint C)} : Set (projectiveLine k)) := by
    rintro _ ⟨c, rfl⟩
    have hsp : genericPoint C ⤳ c := genericPoint_specializes c
    exact (hsp.map f.continuous).mem_closed hcl (Set.mem_singleton _)
  have hcov : ⨆ i : Fin 2, Proj.basicOpen (plGrading k) (coord k i) = ⊤ :=
    iSup_basicOpen_coord_eq_top k
  have hgen_mem : f (genericPoint C) ∈ ⨆ i : Fin 2, Proj.basicOpen (plGrading k) (coord k i) := by
    rw [hcov]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hgen_mem
  have hpre_top : f ⁻¹ᵁ Proj.basicOpen (plGrading k) (coord k i) = ⊤ := by
    apply Opens.ext
    ext c
    simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, Opens.coe_top, Set.mem_univ, iff_true]
    have hfc : f c = f (genericPoint C) := hrange_sub ⟨c, rfl⟩
    rwa [hfc]
  let O1 : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf (plGrading k) 1, inferInstance⟩
  let s : Γ(O1.obj, ⊤) :=
    Proj.toTwistingSheaf (plGrading k) (Nat.cast_one (R := ℤ)) ⊤ ⟨coord k i, coord_mem k i⟩
  have hs_nv : O1.obj.nonvanishingLocus s = Proj.basicOpen (plGrading k) (coord k i) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift.{u} (Fin 2) ↦ coord k j.down) (fun j ↦ coord_mem k j.down)
      (by simp [iSup_basicOpen_coord_eq_top k]) 1 ⟨coord k i, coord_mem k i⟩
  let L := (InvertibleSheaf.pullback f).obj O1
  let hpre_le : (⊤ : C.Opens) ≤ f ⁻¹ᵁ ⊤ := le_of_eq (Opens.ext Set.preimage_univ.symm)
  let t : Γ(L.obj, ⊤) := f.pullbackSectionsLE O1.obj ⊤ ⊤ hpre_le s
  have ht_nv : L.obj.nonvanishingLocus t = ⊤ := by
    dsimp only [t, L]
    rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE, hs_nv, hpre_top, inf_idem]
  have hmk_one : LineBundleClass.mk L = 1 :=
    LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top.mpr ⟨t, ht_nv⟩
  have hqa : C.IsQuasiAffine := LineBundleClass.isAmple_one_iff.mp (hmk_one ▸ hample)
  exact Scheme.not_isQuasiAffine_of_isProper_of_one_le_varietyDim (K := k)
    (by omega) (inferInstance : IsProper (C ↘ Spec (.of k))) hqa

private lemma finite_of_isClosed_ne_univ_of_dim_one {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) {Z : Set C} (hZc : IsClosed Z) (hZu : Z ≠ Set.univ) :
    Z.Finite := by
  have hgen : genericPoint C ∉ Z := fun hmem ↦ hZu <|
    Set.univ_subset_iff.mp <| (genericPoint_spec C).symm ▸ closure_minimal
      (Set.singleton_subset_iff.mpr hmem) hZc
  exact finite_of_isClosed_not_mem_genericPoint hdim hZc hgen

private lemma isFinite_of_isProper_of_ample_pullback_curve (k : Type u) [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
    (hCdim : C.varietyDim k = 1) (f : C ⟶ projectiveLine k) [f.IsOver (Spec (.of k))]
    (hample : (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj
      ⟨Proj.twistingSheaf (plGrading k) 1, inferInstance⟩)).IsAmple) :
    IsFinite f := by
  have _ : LocallyOfFiniteType (C ↘ Spec (.of k)) := inferInstance
  have hcomp_proper : IsProper (f ≫ (projectiveLine k ↘ Spec (.of k))) := by
    rw [‹f.IsOver (Spec (.of k))›.1]
    infer_instance
  have hproper : IsProper f :=
    IsProper.of_comp f (projectiveLine k ↘ Spec (.of k))
  have hf_dom : IsDominant f := isDominant_of_ample_pullback_curve k hCdim f hample
  have hqf : LocallyQuasiFinite f := by
    refine locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun y ↦ ?_
    by_cases hy : y = genericPoint (projectiveLine k)
    · subst hy
      refine Set.Finite.subset (Set.finite_singleton (genericPoint C)) fun x hx ↦ ?_
      rw [Set.mem_singleton_iff]
      by_contra hx_ne
      have hx_closed : IsClosed ({x} : Set C) := closed_singleton_of_ne_genericPoint hCdim hx_ne
      have _ := isClosed_singleton_iff_isClosedImmersion.mp hx_closed
      have hfin_map : IsFinite (C.fromSpecResidueField x ≫ (C ↘ Spec (.of k))) :=
        isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
      let e_gen : (projectiveLine k).functionField ≃+*
          (projectiveLine k).residueField (genericPoint (projectiveLine k)) :=
        RingEquiv.ofBijective ((projectiveLine k).residue (genericPoint (projectiveLine k))).hom
          ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩
      let e_congr := (projectiveLine k).residueFieldCongr hx.symm
      let φ_ring : RatFunc k →+* C.residueField x :=
        ((f.residueFieldMap x).hom.comp e_congr.hom.hom).comp
          (e_gen.toRingHom.comp (functionFieldEquiv k).symm.toRingHom)
      have hφ_comm : ∀ c : k, φ_ring (algebraMap k (RatFunc k) c) =
          algebraMap k (C.residueField x) c := fun c ↦ by
        have h1 : (functionFieldEquiv k).symm (algebraMap k (RatFunc k) c) =
            algebraMap k (projectiveLine k).functionField c :=
          AlgEquiv.commutes (functionFieldEquiv k).symm c
        have h2 : e_gen (algebraMap k (projectiveLine k).functionField c) =
            algebraMap k ((projectiveLine k).residueField (genericPoint (projectiveLine k)))
              c := by
          change ((projectiveLine k).residue (genericPoint _)).hom
              (Scheme.baseRingToFunctionField k (projectiveLine k) c) =
            algebraMap k _ c
          rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply]
          congr 1
          rw [Scheme.baseRingToFunctionField_apply, Scheme.baseRingToStalk_apply]
        have h3 : e_congr.hom.hom (algebraMap k
            ((projectiveLine k).residueField (genericPoint (projectiveLine k))) c) =
            algebraMap k ((projectiveLine k).residueField (f x)) c :=
          residueFieldCongr_algebraMap (projectiveLine k) hx.symm c
        have h4 : (f.residueFieldMap x).hom
            (algebraMap k ((projectiveLine k).residueField (f x)) c) =
            algebraMap k (C.residueField x) c :=
          f.residueFieldMap_algebraMap k x c
        have h12 : e_gen ((functionFieldEquiv k).symm (algebraMap k (RatFunc k) c)) =
            algebraMap k ((projectiveLine k).residueField (genericPoint (projectiveLine k))) c :=
          (congrArg e_gen h1).trans h2
        have h123 : e_congr.hom.hom
            (e_gen ((functionFieldEquiv k).symm (algebraMap k (RatFunc k) c))) =
            algebraMap k ((projectiveLine k).residueField (f x)) c :=
          (congrArg e_congr.hom.hom h12).trans h3
        exact (congrArg (f.residueFieldMap x).hom h123).trans h4
      have hint_ring : (algebraMap k (C.residueField x)).IsIntegral := by
        rw [Scheme.fromSpecResidueField_comp_over k C x] at hfin_map
        exact ((IsFinite.SpecMap_iff _).mp hfin_map).to_isIntegral
      obtain ⟨p, hp_monic, hp_eval⟩ := hint_ring (φ_ring RatFunc.X)
      have hp_eval_rf :
          φ_ring (Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p) = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp_eval
        rw [Polynomial.eval₂_eq_sum_range, map_sum, ← hp_eval]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, hφ_comm]
      have hrf0 : Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p = 0 := by
        by_contra hne0
        have h1 : (1 : C.residueField x) = 0 := by
          calc (1 : C.residueField x)
              = φ_ring ((Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p) *
                  (Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p)⁻¹) := by
                    rw [mul_inv_cancel₀ hne0, map_one]
            _ = φ_ring (Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p) * _ :=
                  map_mul _ _ _
            _ = 0 := by rw [hp_eval_rf, zero_mul]
        exact one_ne_zero h1
      exact (RatFunc.transcendental_X : Transcendental k (RatFunc.X : RatFunc k))
        ⟨p, hp_monic.ne_zero, hrf0⟩
    · let Z : Set C := f ⁻¹' closure ({y} : Set (projectiveLine k))
      have hZc : IsClosed Z := isClosed_closure.preimage f.continuous
      have hZu : Z ≠ Set.univ := fun heq ↦ hy <| by
        have hmem : genericPoint C ∈ Z := heq ▸ Set.mem_univ _
        have hspec : y ⤳ f (genericPoint C) :=
          specializes_iff_mem_closure.mpr hmem
        have hf_gen : f (genericPoint C) = genericPoint (projectiveLine k) :=
          f.genericPoint_eq_of_isDominant
        rw [hf_gen] at hspec
        have hcl_y : closure ({y} : Set (projectiveLine k)) = Set.univ :=
          Set.univ_subset_iff.mp <| (genericPoint_spec (projectiveLine k)).symm ▸
            closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hspec))
              isClosed_closure
        exact (inseparable_iff_closure_eq.mpr
          (hcl_y.trans (genericPoint_spec (projectiveLine k)).symm)).eq
      refine (finite_of_isClosed_ne_univ_of_dim_one hCdim hZc hZu).subset fun x hx ↦ ?_
      exact subset_closure hx
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- For a projective integral proper flat model `𝒳` of a `1`-dimensional proper curve `X` over `K`,
if `M` is ample on `𝒳` and `(s₀, s₁)` is a basepoint-free pair on `M`, then
`pairToProjectiveLine K° M s₀ s₁ hcov : 𝒳 ⟶ ℙ¹_{K°}` is a finite morphism. -/
theorem isFinite_pairToProjectiveLine_model {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (hM : (LineBundleClass.mk M).IsAmple)
    (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤) :
    IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := projectiveLine R
  let PK := projectiveLine K
  let Pκ := projectiveLine κ
  let ψ : 𝒳 ⟶ PR := pairToProjectiveLine R M s₀ s₁ hcov
  have hψ_over : ψ ≫ (PR ↘ Spec (.of R)) = 𝒳 ↘ Spec (.of R) :=
    pairToProjectiveLine_over R M s₀ s₁ hcov
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : IsProper (ψ ≫ (PR ↘ Spec (.of R))) := by rw [hψ_over]; exact h𝒳.isProper_model
  have _ : IsProper ψ := IsProper.of_comp ψ (PR ↘ Spec (.of R))
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  have _ : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of K))).mp inferInstance
  have hpbK := isPullback_baseChangeProjMap R K
  let bK : PK ⟶ PR := baseChangeProjMap R K
  have hsq_K : (j ≫ ψ) ≫ (PR ↘ Spec (.of R)) =
      (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Category.assoc, hψ_over, h𝒳.isPullback.w]
    rfl
  let φ : X ⟶ PK := hpbK.lift (j ≫ ψ) (X ↘ Spec (.of K)) hsq_K
  have hcomm_K : j ≫ ψ = φ ≫ bK := (hpbK.lift_fst _ _ hsq_K).symm
  have hφ_over : φ.IsOver (Spec (.of K)) := ⟨hpbK.lift_snd _ _ hsq_K⟩
  have hφ_ample : (LineBundleClass.mk ((InvertibleSheaf.pullback φ).obj
      ⟨Proj.twistingSheaf (plGrading K) 1, inferInstance⟩)).IsAmple := by
    have hM_X : (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M)).IsAmple := by
      rw [← LineBundleClass.pullback_mk]
      exact hM.pullback_of_isOpenImmersion j
    have hM_pull : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M) =
        LineBundleClass.mk ((InvertibleSheaf.pullback φ).obj
          ⟨Proj.twistingSheaf (plGrading K) 1, inferInstance⟩) := by
      have hM_ψ : LineBundleClass.mk ((InvertibleSheaf.pullback ψ).obj
          ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩) = LineBundleClass.mk M :=
        LineBundleClass.mk_eq_mk_iff.mpr
          ⟨(ObjectProperty.ι _).mapIso (pullbackTwistingIsoOfPair R M s₀ s₁ hcov)⟩
      rw [← LineBundleClass.pullback_mk, ← hM_ψ, ← LineBundleClass.pullback_mk,
        LineBundleClass.pullback_comp, hcomm_K, ← LineBundleClass.pullback_comp,
        LineBundleClass.pullback_mk, pullback_baseChangeProjMap_twistingSheaf R K 1,
        LineBundleClass.pullback_mk]
    exact hM_pull ▸ hM_X
  have hφ_fin : IsFinite φ := isFinite_of_isProper_of_ample_pullback_curve K hdim φ hφ_ample
  suffices hqf : LocallyQuasiFinite ψ from IsFinite.of_isProper_of_locallyQuasiFinite ψ
  refine locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun y ↦ ?_
  rcases rankOneValuation_prime_eq_bot_or_closedPoint K ((PR ↘ Spec (.of R)) y) with hy_gen | hy_cl
  · have hbotK : ∀ x : Spec (.of K), x.asIdeal = ⊥ := fun x ↦
      (Ideal.IsMaximal.eq_of_le Ideal.bot_isMaximal x.isPrime.ne_top bot_le).symm
    have hmap_gen : ∀ x : Spec (.of K),
        Spec.map (CommRingCat.ofHom (algebraMap R K)) x = genericPoint (Spec (.of R)) := by
      intro x
      apply PrimeSpectrum.ext
      rw [spec_genericPoint_asIdeal R]
      change Ideal.comap (algebraMap R K) x.asIdeal = ⊥
      rw [hbotK x, ← RingHom.ker_eq_comap_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp Subtype.coe_injective
    have hy_K : y ∈ Set.range bK := by
      rw [isPullback_range_fst hpbK, Set.mem_preimage]
      change (PR ↘ Spec (.of R)) y ∈ _
      rw [hy_gen]
      exact ⟨genericPoint (Spec (.of K)), hmap_gen _⟩
    obtain ⟨yK, rfl⟩ := hy_K
    have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
      change IsOpenImmersion (Spec.map (CommRingCat.ofHom (NormedField.valuationSubring K).subtype))
      rw [← NormedField.specValuationSubringMap_def]
      exact gp_isOpenImmersion_specValuationSubringMap K
    have _ : IsOpenImmersion bK := MorphismProperty.of_isPullback hpbK.flip inferInstance
    have hpre_sub : ψ ⁻¹' {bK yK} ⊆ j '' (φ ⁻¹' {yK}) := by
      intro z hz
      have hz_gen : (𝒳 ↘ Spec (.of R)) z = genericPoint (Spec (.of R)) := by
        rw [← hψ_over, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply bK,
          hpbK.w, Scheme.Hom.comp_apply]
        exact hmap_gen _
      have hz_range : z ∈ Set.range j := by
        rw [isPullback_range_fst h𝒳.isPullback, Set.mem_preimage,
          NormedField.specValuationSubringMap_def]
        rw [show (𝒳 ↘ Spec (.of R)) z = genericPoint (Spec (.of R)) from hz_gen]
        exact ⟨genericPoint (Spec (.of K)), hmap_gen _⟩
      obtain ⟨x, rfl⟩ := hz_range
      refine ⟨x, ?_, rfl⟩
      apply bK.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← hcomm_K, Scheme.Hom.comp_apply]
      exact hz
    have hfin_K : (φ ⁻¹' {yK}).Finite :=
      locallyQuasiFinite_iff_finite_preimage_singleton.mp inferInstance yK
    exact (hfin_K.image j).subset hpre_sub
  · let Ms : Set 𝒳 := {ξ : 𝒳 | (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R ∧
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ}
    have hMs_fin : Ms.Finite := finite_maximal_specialFiber K 𝒳
    have hsub_union : ψ ⁻¹' {y} ⊆ ⋃ ξ ∈ Ms, closure ({ξ} : Set 𝒳) ∩ ψ ⁻¹' {y} := by
      intro z hz
      have hzs : (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R := by
        rw [← hψ_over, Scheme.Hom.comp_apply, hz]; exact hy_cl
      obtain ⟨ξ, hξs, hξm, hzcl⟩ := exists_maximal_specialFiber_specializes K 𝒳 hzs
      exact Set.mem_iUnion₂.mpr ⟨ξ, ⟨hξs, hξm⟩, hzcl, hz⟩
    refine (hMs_fin.biUnion fun ξ hξ ↦ ?_).subset hsub_union
    obtain ⟨V, _, _, ιV, _, hVprop, hfacV, hgenV, hdimV⟩ :=
      exists_integral_specialFiber_component K 𝒳 hξ.1
    have hVle : V.varietyDim κ ≤ 1 := by
      have h1 : (V.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
        rw [hdimV]
        exact trdeg_residueField_le_varietyDim_of_model K h𝒳 hξ.1
      rw [hdim] at h1
      exact Nat.cast_le.mp h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hVle with hV0 | hV1
    · have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
      have hrange_eq : Set.range ιV = {ξ} := by
        ext w
        constructor
        · rintro ⟨v, rfl⟩; rw [Subsingleton.elim v (genericPoint V), hgenV]; rfl
        · rintro rfl; exact ⟨genericPoint V, hgenV⟩
      have hcl_sub : closure ({ξ} : Set 𝒳) ⊆ {ξ} := by
        refine (closure_minimal (Set.singleton_subset_iff.mpr ?_)
          ιV.isClosedEmbedding.isClosed_range).trans hrange_eq.le
        rw [← hgenV]
        exact Set.mem_range_self _
      exact (Set.finite_singleton ξ).subset (Set.inter_subset_left.trans hcl_sub)
    · have hpbκ := isPullback_baseChangeProjMap R κ
      let bκ : Pκ ⟶ PR := baseChangeProjMap R κ
      have hbκ : IsClosedImmersion bκ := isClosedImmersion_baseChangeProjMap_residue R
      have hsq_R : (ιV ≫ ψ) ≫ (PR ↘ Spec (.of R)) =
          (V ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R κ)) := by
        rw [Category.assoc, hψ_over, hfacV]; rfl
      let g : V ⟶ Pκ := hpbκ.lift (ιV ≫ ψ) (V ↘ Spec (.of κ)) hsq_R
      have hg_comp : g ≫ bκ = ιV ≫ ψ := hpbκ.lift_fst _ _ hsq_R
      have hg_over : g.IsOver (Spec (.of κ)) := ⟨hpbκ.lift_snd _ _ hsq_R⟩
      have hg_ample : (LineBundleClass.mk ((InvertibleSheaf.pullback g).obj
          ⟨Proj.twistingSheaf (plGrading κ) 1, inferInstance⟩)).IsAmple := by
        have hM_V : (LineBundleClass.mk ((InvertibleSheaf.pullback ιV).obj M)).IsAmple := by
          rw [← LineBundleClass.pullback_mk]
          exact hM.pullback_of_isClosedImmersion ιV
        have hM_pull : LineBundleClass.mk ((InvertibleSheaf.pullback ιV).obj M) =
            LineBundleClass.mk ((InvertibleSheaf.pullback g).obj
              ⟨Proj.twistingSheaf (plGrading κ) 1, inferInstance⟩) := by
          have hM_ψ : LineBundleClass.mk ((InvertibleSheaf.pullback ψ).obj
              ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩) = LineBundleClass.mk M :=
            LineBundleClass.mk_eq_mk_iff.mpr
              ⟨(ObjectProperty.ι _).mapIso (pullbackTwistingIsoOfPair R M s₀ s₁ hcov)⟩
          rw [← LineBundleClass.pullback_mk, ← hM_ψ, ← LineBundleClass.pullback_mk,
            LineBundleClass.pullback_comp, ← hg_comp, ← LineBundleClass.pullback_comp,
            LineBundleClass.pullback_mk, pullback_baseChangeProjMap_twistingSheaf R κ 1,
            LineBundleClass.pullback_mk]
        exact hM_pull ▸ hM_V
      have _ : IsFinite g := isFinite_of_isProper_of_ample_pullback_curve κ hV1 g hg_ample
      have hcl_sub : closure ({ξ} : Set 𝒳) ⊆ Set.range ιV :=
        ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
      by_cases hy_rng : y ∈ Set.range bκ
      · obtain ⟨yκ, rfl⟩ := hy_rng
        have hpre_V : closure ({ξ} : Set 𝒳) ∩ ψ ⁻¹' {bκ yκ} ⊆ ιV '' (g ⁻¹' {yκ}) := by
          intro z ⟨hzcl, hzy⟩
          obtain ⟨v, rfl⟩ := hcl_sub hzcl
          refine ⟨v, ?_, rfl⟩
          apply hbκ.isClosedEmbedding.injective
          rw [← Scheme.Hom.comp_apply, hg_comp, Scheme.Hom.comp_apply]
          exact hzy
        have hfin_V : (g ⁻¹' {yκ}).Finite :=
          locallyQuasiFinite_iff_finite_preimage_singleton.mp inferInstance yκ
        exact (hfin_V.image ιV).subset hpre_V
      · have hemp : closure ({ξ} : Set 𝒳) ∩ ψ ⁻¹' {y} = ∅ := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hzcl hzy
          obtain ⟨v, rfl⟩ := hcl_sub hzcl
          apply hy_rng
          refine ⟨g v, ?_⟩
          rw [← Scheme.Hom.comp_apply, hg_comp, Scheme.Hom.comp_apply, hzy]
        rw [hemp]
        exact Set.finite_empty

end FinitePairModel

section HorizontalMultiplicityBridge

/-- On an integral proper flat model `(𝒳, j)` of a `1`-dimensional proper `K`-variety `X`, the
pairwise intersections `closure {ξ₁} ∩ closure {ξ₂}` of distinct irreducible components of the
special fiber form a finite set `F` of closed points of `𝒳`. -/
theorem exists_finite_closed_intersection_specialFiber {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1) :
    ∃ F : Finset 𝒳, (∀ z ∈ F, IsClosed ({z} : Set 𝒳)) ∧
      ∀ ξ₁ ξ₂ : 𝒳,
        (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ₁ =
          IsLocalRing.closedPoint (NormedField.valuationSubring K) →
        Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ₁ →
        (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ₂ =
          IsLocalRing.closedPoint (NormedField.valuationSubring K) →
        Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ₂ →
        ξ₁ ≠ ξ₂ →
        closure ({ξ₁} : Set 𝒳) ∩ closure ({ξ₂} : Set 𝒳) ⊆ (F : Set 𝒳) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let p𝒳 := 𝒳 ↘ Spec (.of R)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  let Ms : Set 𝒳 := {ξ : 𝒳 | p𝒳 ξ = IsLocalRing.closedPoint R ∧
    Maximal (fun z : 𝒳 ↦ p𝒳 z = IsLocalRing.closedPoint R) ξ}
  have hMs_fin : Ms.Finite := finite_maximal_specialFiber K 𝒳
  have hpair : ∀ ξ₁ ξ₂ : Ms, ξ₁ ≠ ξ₂ →
      ∃ S : Finset 𝒳, (∀ z ∈ S, IsClosed ({z} : Set 𝒳)) ∧
        closure ({ξ₁.1} : Set 𝒳) ∩ closure ({ξ₂.1} : Set 𝒳) ⊆ (S : Set 𝒳) := by
    intro ξ₁ ξ₂ hne
    have hξ₁_not : ξ₁.1 ∉ closure ({ξ₂.1} : Set 𝒳) := by
      intro hcl
      have hsp : ξ₂.1 ⤳ ξ₁.1 := specializes_iff_mem_closure.mpr hcl
      have hle : ξ₁.1 ≤ ξ₂.1 := Scheme.le_iff_specializes.mp hsp
      have hle' : ξ₂.1 ≤ ξ₁.1 := ξ₁.2.2.2 ξ₂.2.1 hle
      exact hne (Subtype.ext (hsp.antisymm (Scheme.le_iff_specializes.mp hle')).eq.symm)
    obtain ⟨V, _, _, ιV, _, hV_prop, _, hgenV, hdimV⟩ :=
      exists_integral_specialFiber_component K 𝒳 ξ₁.2.1
    have hV_le : V.varietyDim κ ≤ 1 := by
      have h1 : (V.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
        rw [hdimV]
        exact trdeg_residueField_le_varietyDim_of_model K h𝒳 ξ₁.2.1
      rw [hdim] at h1
      exact Nat.cast_le.mp h1
    have hcl_range : closure ({ξ₁.1} : Set 𝒳) ⊆ Set.range ιV :=
      ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV_le with hV0 | hV1
    · have _ : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
      refine ⟨∅, fun z hz ↦ by simp at hz, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
      obtain ⟨v, rfl⟩ := hcl_range hz1
      have hv : v = genericPoint V := Subsingleton.elim v (genericPoint V)
      rw [hv, hgenV] at hz2
      exact (hξ₁_not hz2).elim
    · have _ : IsProper (V ↘ Spec (.of κ)) := hV_prop
      have _ : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (V ↘ Spec (.of κ))
      have _ : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (V ↘ Spec (.of κ))
      have _ : IsNoetherian V := IsNoetherian.mk
      have _ : NoetherianSpace V := inferInstance
      let Z : Set V := ιV ⁻¹' (closure ({ξ₁.1} : Set 𝒳) ∩ closure ({ξ₂.1} : Set 𝒳))
      have hZc : IsClosed Z :=
        (isClosed_closure.inter isClosed_closure).preimage ιV.continuous
      have hgen_not : genericPoint V ∉ Z := fun hmem ↦ by
        have h1 : ιV (genericPoint V) ∈ closure ({ξ₂.1} : Set 𝒳) := hmem.2
        rw [hgenV] at h1
        exact hξ₁_not h1
      have _ : NoetherianSpace Z := inferInstance
      have hfin_comp : (irreducibleComponents Z).Finite :=
        NoetherianSpace.finite_irreducibleComponents
      have hunion : Z = ⋃ c ∈ irreducibleComponents Z, ((↑) '' c : Set V) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right]
        refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
        have hsu : (⟨x, hx⟩ : Z) ∈ ⋃₀ irreducibleComponents Z := by
          rw [sUnion_irreducibleComponents]; exact Set.mem_univ _
        obtain ⟨c, hc, hx_c⟩ := Set.mem_sUnion.mp hsu
        exact ⟨c, hc, hx, hx_c⟩
      have hZ_fin : Z.Finite := by
        rw [hunion]
        refine hfin_comp.biUnion fun c hc ↦ ?_
        have hc_irr : IsIrreducible c := hc.1
        have hc_clZ : IsClosed c := (hc.eq_of_le hc_irr.closure subset_closure) ▸ isClosed_closure
        let cV : Set V := (↑) '' c
        have hcV_irr : IsIrreducible cV := hc_irr.image _ continuous_subtype_val.continuousOn
        have hcV_cl : IsClosed cV := hZc.isClosedEmbedding_subtypeVal.isClosedMap c hc_clZ
        have hcV_ne : cV ≠ Set.univ := fun heq ↦ hgen_not <| by
          obtain ⟨y, _, hy⟩ := heq ▸ Set.mem_univ (genericPoint V)
          exact hy ▸ y.2
        have hlt : topologicalKrullDim cV < topologicalKrullDim V :=
          hcV_cl.topologicalKrullDim_lt hcV_ne (Scheme.topologicalKrullDim_ne_top κ)
        rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hV1] at hlt
        have _ : IrreducibleSpace cV := Subtype.irreducibleSpace hcV_irr
        obtain ⟨t, ht⟩ := hcV_irr.nonempty
        have hne_irr : Nonempty (IrreducibleCloseds cV) :=
          ⟨⟨closure {⟨t, ht⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
        have hnonneg : 0 ≤ topologicalKrullDim cV := Order.krullDim_nonneg_iff.mpr hne_irr
        have hle0 : topologicalKrullDim cV ≤ 0 := by
          cases h : topologicalKrullDim cV with
          | bot => exact bot_le
          | coe x =>
            cases hx : x with
            | top => simp [h, hx] at hlt
            | coe m =>
              have hlt_m : (m : ℕ) < 1 := by
                rw [h, hx] at hlt
                exact Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
              have hm0 : m = 0 := by omega
              rw [hm0]; rfl
        have h0 : topologicalKrullDim cV = 0 := le_antisymm hle0 hnonneg
        have hsub : Subsingleton cV := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp h0
        exact Set.Subsingleton.finite fun a ha b hb ↦
          congrArg Subtype.val (hsub.elim ⟨a, ha⟩ ⟨b, hb⟩)
      let SZ : Finset 𝒳 := (hZ_fin.image ιV).toFinset
      refine ⟨SZ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨v, hvZ, rfl⟩ := (hZ_fin.image ιV).mem_toFinset.mp hz
        have hv_ne : v ≠ genericPoint V := fun heq ↦ hgen_not (heq ▸ hvZ)
        have hv_cl : IsClosed ({v} : Set V) := closed_singleton_of_ne_genericPoint hV1 hv_ne
        simpa [Set.image_singleton] using ιV.isClosedEmbedding.isClosedMap {v} hv_cl
      · obtain ⟨v, rfl⟩ := hcl_range hz.1
        exact (hZ_fin.image ιV).mem_toFinset.mpr ⟨v, hz, rfl⟩
  let _ : Fintype Ms := hMs_fin.fintype
  let pairS (p : Ms × Ms) : Finset 𝒳 :=
    if h : p.1 ≠ p.2 then (hpair p.1 p.2 h).choose else ∅
  let F : Finset 𝒳 := Finset.univ.biUnion pairS
  refine ⟨F, fun z hz ↦ ?_, fun ξ₁ ξ₂ h₁s h₁m h₂s h₂m hne ↦ ?_⟩
  · obtain ⟨p, _, hpz⟩ := Finset.mem_biUnion.mp hz
    dsimp only [pairS] at hpz
    split_ifs at hpz with hne
    · exact (hpair p.1 p.2 hne).choose_spec.1 z hpz
    · simp at hpz
  · have hp_mem := (hpair ⟨ξ₁, h₁s, h₁m⟩ ⟨ξ₂, h₂s, h₂m⟩ (fun h ↦ hne (congrArg Subtype.val h)))
    refine hp_mem.choose_spec.2.trans ?_
    intro z hz
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨(⟨ξ₁, h₁s, h₁m⟩, ⟨ξ₂, h₂s, h₂m⟩), Finset.mem_univ _, ?_⟩
    dsimp only [pairS]
    split_ifs with h
    · exact hz
    · exact False.elim (h (fun eq ↦ hne (congrArg Subtype.val eq)))

end HorizontalMultiplicityBridge

end AlgebraicGeometry.CurveHorizontalMultScheme
