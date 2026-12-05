module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveLelongProof
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveSupport
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefCurve

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ShilovPoint
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveProjective
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.Picard.Ample

/-!
# Test Blowup Support, Both-Avoiding Pairs, Chart Quotients, and Determinant Powers

Builds the test blowup model with `W`-supported special-fiber degrees, separated basepoint-free
pairs where both `s₀` and `s₁` avoid maximal special-fiber points and given closed points, chart
quotient equivalences, constancy of model-induced potentials on punctured special-fiber components,
and determinant power formulas on principal quotient rings.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.CurveBranchSep AlgebraicGeometry.CurveDegree
open AlgebraicGeometry.CurveHorizontalMult AlgebraicGeometry.CurveHorizontalMultBridge
open AlgebraicGeometry.CurveHorizontalMultFinal
open AlgebraicGeometry.CurveHorizontalMultLocal AlgebraicGeometry.CurveHorizontalMultScheme
open AlgebraicGeometry.CurveLelong AlgebraicGeometry.CurveLelongProof
open AlgebraicGeometry.CurvePunctured AlgebraicGeometry.CurveWeilCurve
open AlgebraicGeometry.FiberMultiplicity AlgebraicGeometry.GraphCompactification
open AlgebraicGeometry.ModelMetric
open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.CurveLelongEval

section TestBlowupSupport

/-- Given a proper regular curve `X` over `K`, a Berkovich point `p₀`, and an open neighborhood
`W ∋ p₀`, there exists a nonnegative test model function `ψ_pos` with `0 < ψ_pos p₀`, induced by an
invertible sheaf `ℒ_ψ` on a projective integral proper flat model `(𝒴_ψ, j_ψ)` equipped with an
ample sheaf `A_ψ` and global generation bound `n_bd`, such that on any dominating model `(𝒳', j')`
every top special-fiber point `η'` whose reduction-center preimage contains a point outside `W`
satisfies `(π'^* ℒ_ψ · V_{η'}) = 0`. -/
theorem exists_testBlowup_model {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (hdim : X.varietyDim K = 1)
    {p₀ : X.BerkovichAnalytification K} {W : Set (X.BerkovichAnalytification K)}
    (hW_open : IsOpen W) (hp₀W : p₀ ∈ W) :
    ∃ (ψ_pos : C(X.BerkovichAnalytification K, ℝ))
      (𝒴_ψ : Scheme.{u}) (_ : 𝒴_ψ.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒴_ψ) (j_ψ : X ⟶ 𝒴_ψ) (h𝒴_ψ : IsProperFlatModelOver K X 𝒴_ψ j_ψ)
      (ℒ_ψ : InvertibleSheaf 𝒴_ψ)
      (e_ψ : (InvertibleSheaf.pullback j_ψ).obj ℒ_ψ ≅ InvertibleSheaf.trivial X)
      (A_ψ : InvertibleSheaf 𝒴_ψ) (n_bd : ℕ),
      (∀ q : X.BerkovichAnalytification K, 0 ≤ ψ_pos q) ∧
      0 < ψ_pos p₀ ∧
      (∀ q : X.BerkovichAnalytification K, q ∉ W → ψ_pos q = 0) ∧
      IsInducedByModel h𝒴_ψ ℒ_ψ e_ψ ((ContinuousMetric.trivialMetric K X).twist ψ_pos) ∧
      (LineBundleClass.mk A_ψ).IsAmple ∧
      ((A_ψ.npow n_bd).tensorProduct ℒ_ψ).IsGloballyGenerated ∧
      ((A_ψ.npow n_bd).tensorProduct ℒ_ψ.dual).IsGloballyGenerated ∧
      ∀ {𝒳' : Scheme.{u}} [𝒳'.Over (Spec (.of (NormedField.valuationSubring K)))]
        [IsIntegral 𝒳'] {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
        (π' : 𝒳' ⟶ 𝒴_ψ),
        π' ≫ (𝒴_ψ ↘ Spec (.of (NormedField.valuationSubring K))) =
          𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) →
        j' ≫ π' = j_ψ →
        ∀ (η' : topSpecialFiberPoints K 𝒳') (q : X.BerkovichAnalytification K),
          reductionCenter h𝒳' q = η'.1 → q ∉ W →
          @specialFiberComponentDeg K _ _ 𝒳' _ h𝒳'.isProper_model η'.1 η'.2.choose
            ((InvertibleSheaf.pullback π').obj ℒ_ψ) = 0 := by
  classical
  let R := NormedField.valuationSubring K
  obtain ⟨ψ, hψ_mem, hψ_p₀, hψ_W⟩ := exists_zModelFunction_pos_support_subset hW_open hp₀W
  obtain ⟨𝒳₁, hOv₁, hInt₁, j₁, h𝒳₁, ℒ₁, e₁, m₁, s_ϖ, hm₁, hm₁_eq, hnv₁⟩ :=
    exists_integral_model_sup_zero_support hψ_mem
  have : IsProper (X ↘ Spec (.of K)) := h𝒳₁.isProper_over
  obtain ⟨𝒴_ψ, hOv_ψ, hInt_ψ, j_ψ, h𝒴_ψ, π_Y, _, hπ_over, hjπ_Y, hProj_ψ⟩ :=
    exists_projective_dominating_model_of_curve h𝒳₁ hdim
  obtain ⟨A_ψ, hA_ψ⟩ := exists_ample_on_projectiveModel (R := R) (Y := 𝒴_ψ)
  have hA_ψ_ample : (LineBundleClass.mk A_ψ).IsAmple := InvertibleSheaf.isAmple_iff.mp hA_ψ
  let ℒ_ψ : InvertibleSheaf 𝒴_ψ := (InvertibleSheaf.pullback π_Y).obj ℒ₁
  obtain ⟨e_ψ, hm_ψ⟩ := hm₁.pullback_self h𝒳₁ h𝒴_ψ π_Y hπ_over hjπ_Y
  let s_ψ : Γ(ℒ_ψ.obj, ⊤) := π_Y.pullbackSections ℒ₁.obj ⊤ s_ϖ
  obtain ⟨n₁, _, hgen₁⟩ := hA_ψ_ample.exists_forall_ge_isGloballyGenerated ℒ_ψ
  obtain ⟨n₂, _, hgen₂⟩ := hA_ψ_ample.exists_forall_ge_isGloballyGenerated ℒ_ψ.dual
  let n_bd : ℕ := max n₁ n₂
  have hgg₁ : ((A_ψ.npow n_bd).tensorProduct ℒ_ψ).IsGloballyGenerated := by
    have hmk : LineBundleClass.mk ((A_ψ.npow n_bd).tensorProduct ℒ_ψ) =
        LineBundleClass.mk A_ψ ^ n_bd * LineBundleClass.mk ℒ_ψ := by
      rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow]
    exact (hgen₁ n_bd (le_max_left n₁ n₂) ((A_ψ.npow n_bd).tensorProduct ℒ_ψ) hmk).1
  have hgg₂ : ((A_ψ.npow n_bd).tensorProduct ℒ_ψ.dual).IsGloballyGenerated := by
    have hmk : LineBundleClass.mk ((A_ψ.npow n_bd).tensorProduct ℒ_ψ.dual) =
        LineBundleClass.mk A_ψ ^ n_bd * LineBundleClass.mk ℒ_ψ.dual := by
      rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow]
    exact (hgen₂ n_bd (le_max_right n₁ n₂) ((A_ψ.npow n_bd).tensorProduct ℒ_ψ.dual) hmk).1
  refine ⟨ψ ⊔ 0, 𝒴_ψ, hOv_ψ, hInt_ψ, j_ψ, h𝒴_ψ, ℒ_ψ, e_ψ, A_ψ, n_bd,
    fun q ↦ le_max_right (ψ q) 0, lt_of_lt_of_le hψ_p₀ (le_max_left (ψ p₀) 0),
    fun q hq ↦ max_eq_right (le_of_lt (by by_contra! hle; exact hq (hψ_W q hle))),
    hm₁_eq ▸ hm_ψ, hA_ψ_ample, hgg₁, hgg₂, ?_⟩
  intro 𝒳' _ _ j' h𝒳' π' hπ'_over hjπ' η' q hq_red hq_notW
  have hq_neg : ψ q < 0 := by
    by_contra! hle
    exact hq_notW (hψ_W q hle)
  have _ : IsProper (𝒳' ↘ Spec (.of R)) := h𝒳'.isProper_model
  let ℒ' : InvertibleSheaf 𝒳' := (InvertibleSheaf.pullback π').obj ℒ_ψ
  let s' : Γ(ℒ'.obj, ⊤) := π'.pullbackSections ℒ_ψ.obj ⊤ s_ψ
  refine specialFiberComponentDeg_eq_zero_of_nonvanishing_closure 𝒳' η'.2 ℒ' s' fun z hz ↦ ?_
  change z ∈ (((Scheme.Modules.pullback π').obj ℒ_ψ.obj).nonvanishingLocus
    (π'.pullbackSections ℒ_ψ.obj ⊤ s_ψ))
  rw [Scheme.Modules.nonvanishingLocus_pullbackSections]
  change π' z ∈ (((Scheme.Modules.pullback π_Y).obj ℒ₁.obj).nonvanishingLocus
    (π_Y.pullbackSections ℒ₁.obj ⊤ s_ϖ))
  rw [Scheme.Modules.nonvanishingLocus_pullbackSections]
  have hred₁ : reductionCenter h𝒳₁ q = π_Y (π' η'.1) := by
    have h1 := reductionCenter_comp_of_modelHom_self h𝒳₁ h𝒴_ψ π_Y hπ_over hjπ_Y q
    have h2 := reductionCenter_comp_of_modelHom_self h𝒴_ψ h𝒳' π' hπ'_over hjπ' q
    rw [hq_red] at h2
    rw [← h1, h2]
  have hmem₁ : π_Y (π' z) ∈ closure ({reductionCenter h𝒳₁ q} : Set 𝒳₁) := by
    rw [hred₁]
    have himg := image_closure_subset_closure_image (π' ≫ π_Y).continuous
      (Set.mem_image_of_mem (π' ≫ π_Y) hz)
    simpa only [Set.image_singleton, Scheme.Hom.comp_apply] using himg
  exact hnv₁ q hq_neg (π_Y (π' z)) hmem₁

end TestBlowupSupport

section BothAvoidingPair

/-- Strengthening of `exists_separated_basepointFree_pair_avoiding` where **both** `s₀` and `s₁`
avoid all maximal special-fiber points `Ms(𝒳)` as well as a given finite set `Z` of closed points
of `𝒳`. -/
theorem exists_separated_basepointFree_pair_both_avoiding {K : Type u} [NontriviallyNormedField K]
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
          ξ ∈ M.obj.nonvanishingLocus s₀ ∧ ξ ∈ M.obj.nonvanishingLocus s₁) ∧
        (∀ z ∈ Z, z ∈ M.obj.nonvanishingLocus s₀ ∧ z ∈ M.obj.nonvanishingLocus s₁) ∧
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
  have make_antichain : ∀ (F : Finset 𝒳), (∀ z ∈ F, IsClosed ({z} : Set 𝒳)) →
      let Sc := W₀.filter fun ξ ↦ ∃ z ∈ F, z ∈ closure ({ξ} : Set 𝒳)
      let W := F ∪ (W₀ \ Sc)
      ∀ a ∈ W, ∀ b ∈ W, b ≠ a → a ∉ closure ({b} : Set 𝒳) := by
    intro F hF Sc W a ha b hb hba hcl
    rcases Finset.mem_union.mp hb with hbF | hbM
    · have hcb : closure ({b} : Set 𝒳) = {b} := (hF b hbF).closure_eq
      rw [hcb, Set.mem_singleton_iff] at hcl
      exact hba hcl.symm
    · have hbW₀ : b ∈ W₀ := (Finset.mem_sdiff.mp hbM).1
      have hbS : b ∉ Sc := (Finset.mem_sdiff.mp hbM).2
      rcases Finset.mem_union.mp ha with haF | haM
      · exact hbS (Finset.mem_filter.mpr ⟨hbW₀, ⟨a, haF, hcl⟩⟩)
      · exact hanti_W₀ a (Finset.mem_sdiff.mp haM).1 b hbW₀ hba hcl
  let Scov₀ : Finset 𝒳 := W₀.filter fun ξ ↦ ∃ z ∈ Z, z ∈ closure ({ξ} : Set 𝒳)
  let W_0 : Finset 𝒳 := Z ∪ (W₀ \ Scov₀)
  obtain ⟨p₁, hp₁, hp₁_sec⟩ := exists_forall_ge_section_nonvanishing_on_antichain
    E₁ (InvertibleSheaf.trivial 𝒳) hE₁_ample W_0 (make_antichain Z hZ)
  obtain ⟨u₀', hu₀'⟩ := hp₁_sec p₁ le_rfl
  let L₁ := InvertibleSheaf.npow E₁ p₁
  have hmk_L₁ :
      LineBundleClass.mk (InvertibleSheaf.tensorPowLeft E₁ (InvertibleSheaf.trivial 𝒳) p₁) =
        LineBundleClass.mk L₁ := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow]
  obtain ⟨eL₁⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_L₁
  let u₀ : Γ(L₁.obj, ⊤) := eL₁.hom.app ⊤ u₀'
  have hu₀_Z : ∀ z ∈ Z, z ∈ L₁.obj.nonvanishingLocus u₀ := fun z hz ↦ by
    dsimp only [u₀]
    rw [Scheme.Modules.nonvanishingLocus_hom_app]
    exact hu₀' z (Finset.mem_union_left _ hz)
  have hu₀ : ∀ ξ : 𝒳, p𝒳 ξ = IsLocalRing.closedPoint R →
      Maximal (fun z : 𝒳 ↦ p𝒳 z = IsLocalRing.closedPoint R) ξ →
      ξ ∈ L₁.obj.nonvanishingLocus u₀ := by
    intro ξ hξs hξm
    have hξW₀ : ξ ∈ W₀ := hMs_fin.mem_toFinset.mpr ⟨hξs, hξm⟩
    by_cases hξS : ξ ∈ Scov₀
    · obtain ⟨z, hzZ, hzcl⟩ := (Finset.mem_filter.mp hξS).2
      exact (specializes_iff_mem_closure.mpr hzcl).mem_open
        (L₁.obj.nonvanishingLocus u₀).isOpen (hu₀_Z z hzZ)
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
  let F₁ : Finset 𝒳 := hF_fin.toFinset ∪ Z
  have hF₁_cl : ∀ w ∈ F₁, IsClosed ({w} : Set 𝒳) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwF | hwZ
    · have hw_cov : w ∈ Fcov := hF_sub (hF_fin.mem_toFinset.mp hwF)
      obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hw_cov
      exact hSξ_cl ξ w hξ
    · exact hZ w hwZ
  let Scov₁ : Finset 𝒳 := W₀.filter fun ξ ↦ ∃ z ∈ F₁, z ∈ closure ({ξ} : Set 𝒳)
  let W_1 : Finset 𝒳 := F₁ ∪ (W₀ \ Scov₁)
  obtain ⟨p₂, hp₂, hp₂_sec⟩ := exists_forall_ge_section_nonvanishing_on_antichain
    E₁ (InvertibleSheaf.trivial 𝒳) hE₁_ample W_1 (make_antichain F₁ hF₁_cl)
  obtain ⟨u₁', hu₁'⟩ := hp₂_sec p₂ le_rfl
  let L₂ := InvertibleSheaf.npow E₁ p₂
  have hmk_L₂ :
      LineBundleClass.mk (InvertibleSheaf.tensorPowLeft E₁ (InvertibleSheaf.trivial 𝒳) p₂) =
        LineBundleClass.mk L₂ := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow]
  obtain ⟨eL₂⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_L₂
  let u₁ : Γ(L₂.obj, ⊤) := eL₂.hom.app ⊤ u₁'
  have hu₁_F₁ : ∀ z ∈ F₁, z ∈ L₂.obj.nonvanishingLocus u₁ := fun z hz ↦ by
    dsimp only [u₁]
    rw [Scheme.Modules.nonvanishingLocus_hom_app]
    exact hu₁' z (Finset.mem_union_left _ hz)
  have hu₁ : ∀ z ∈ Fset, z ∈ L₂.obj.nonvanishingLocus u₁ := fun z hz ↦
    hu₁_F₁ z (Finset.mem_union_left _ (hF_fin.mem_toFinset.mpr hz))
  have hu₁_Z : ∀ z ∈ Z, z ∈ L₂.obj.nonvanishingLocus u₁ := fun z hz ↦
    hu₁_F₁ z (Finset.mem_union_right _ hz)
  have hu₁_ms : ∀ ξ : 𝒳, p𝒳 ξ = IsLocalRing.closedPoint R →
      Maximal (fun z : 𝒳 ↦ p𝒳 z = IsLocalRing.closedPoint R) ξ →
      ξ ∈ L₂.obj.nonvanishingLocus u₁ := by
    intro ξ hξs hξm
    have hξW₀ : ξ ∈ W₀ := hMs_fin.mem_toFinset.mpr ⟨hξs, hξm⟩
    by_cases hξS : ξ ∈ Scov₁
    · obtain ⟨z, hzF₁, hzcl⟩ := (Finset.mem_filter.mp hξS).2
      exact (specializes_iff_mem_closure.mpr hzcl).mem_open
        (L₂.obj.nonvanishingLocus u₁).isOpen (hu₁_F₁ z hzF₁)
    · dsimp only [u₁]
      rw [Scheme.Modules.nonvanishingLocus_hom_app]
      exact hu₁' ξ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hξW₀, hξS⟩))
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
  refine ⟨m, p, hm_ge, hp_pos, hM_ample, s₀, s₁,
    fun ξ hξs hξm ↦ ⟨hs₀_locus.symm ▸ hu₀ ξ hξs hξm, hs₁_locus.symm ▸ hu₁_ms ξ hξs hξm⟩,
    fun z hzZ ↦ ⟨hs₀_locus.symm ▸ hu₀_Z z hzZ, hs₁_locus.symm ▸ hu₁_Z z hzZ⟩, ?_⟩
  refine opens_eq_top_of_specialFiber_subset (R := R) fun z hz ↦ ?_
  by_cases hz₀ : z ∈ M.obj.nonvanishingLocus s₀
  · exact Opens.mem_sup.mpr (Or.inl hz₀)
  · rw [hs₀_locus] at hz₀
    exact Opens.mem_sup.mpr (Or.inr (hs₁_locus.symm ▸ hu₁ z ⟨hz, hz₀⟩))

end BothAvoidingPair

section ChartQuotientEquiv

lemma ringEquiv_map_isMaximal {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) [I.IsMaximal] : (I.map e.toRingHom).IsMaximal := by
  have heq : I.map e.toRingHom = Ideal.comap e.symm.toRingHom I := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx]
      change e.symm (e y) ∈ I
      rw [e.symm_apply_apply]
      exact hy,
      fun hx ↦ ⟨e.symm x, hx, by simp⟩⟩
  rw [heq]
  exact Ideal.comap_isMaximal_of_surjective _ e.symm.surjective

private noncomputable def mkQuotAlgEquiv {K A B : Type u} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (f q : A)
    (hloc : let _ : Algebra A B := φ.toRingHom.toAlgebra; IsLocalization.Away f B)
    (hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {q}) f)) :
    { e : (A ⧸ Ideal.span {q}) ≃ₐ[K] (B ⧸ Ideal.span {φ q}) //
      ∀ a : A, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (φ a) } := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have hloc' : IsLocalization.Away f B := hloc
  let J_A : Ideal A := Ideal.span {q}
  let J_B : Ideal B := Ideal.span {φ q}
  have hmap : J_A.map φ.toRingHom = J_B := by
    rw [show J_A = Ideal.span {q} from rfl, Ideal.map_span, Set.image_singleton]; rfl
  let toHom : (A ⧸ J_A) →ₐ[K] (B ⧸ J_B) :=
    Ideal.Quotient.liftₐ J_A ((Ideal.Quotient.mkₐ K J_B).comp φ) fun a ha ↦ by
      rw [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        ← RingHom.mem_ker, Ideal.mk_ker]
      exact hmap ▸ Ideal.mem_map_of_mem φ.toRingHom ha
  let invRing : B →+* (A ⧸ J_A) :=
    IsLocalization.lift (M := Submonoid.powers f) (S := B) (g := Ideal.Quotient.mk J_A) fun y ↦ by
      obtain ⟨k, hk⟩ := y.2
      rw [← hk]
      exact hunit.pow k
  have hinv_J : ∀ b ∈ J_B, invRing b = 0 := fun b hb ↦ by
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [map_mul]
    have hq : invRing (φ q) = 0 := by
      change invRing (algebraMap A B q) = 0
      rw [IsLocalization.lift_eq (S := B)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hq, zero_mul]
  let invHom : (B ⧸ J_B) →ₐ[K] (A ⧸ J_A) :=
    { __ := Ideal.Quotient.lift J_B invRing hinv_J
      commutes' := fun c ↦ by
        change Ideal.Quotient.lift J_B invRing hinv_J
          (Ideal.Quotient.mk J_B (algebraMap K B c)) = _
        rw [Ideal.Quotient.lift_mk, ← φ.commutes c]
        change invRing (algebraMap A B (algebraMap K A c)) = _
        rw [IsLocalization.lift_eq (S := B)]
        rfl }
  have hleft : invHom.toRingHom.comp toHom.toRingHom = RingHom.id (A ⧸ J_A) := by
    apply Ideal.Quotient.ringHom_ext
    ext a
    change invRing (algebraMap A B a) = Ideal.Quotient.mk J_A a
    exact IsLocalization.lift_eq (S := B) _ a
  have hright : toHom.toRingHom.comp invHom.toRingHom = RingHom.id (B ⧸ J_B) := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (M := Submonoid.powers f) (S := B)
    ext a
    change toHom (Ideal.Quotient.lift J_B invRing hinv_J
      (Ideal.Quotient.mk J_B (algebraMap A B a))) = Ideal.Quotient.mk J_B (algebraMap A B a)
    rw [Ideal.Quotient.lift_mk, IsLocalization.lift_eq (S := B)]
    rfl
  exact ⟨AlgEquiv.ofAlgHom toHom invHom
    (AlgHom.ext fun x ↦ congrArg (fun g : _ →+* _ ↦ g x) hright)
    (AlgHom.ext fun x ↦ congrArg (fun g : _ →+* _ ↦ g x) hleft), fun _ ↦ rfl⟩

private lemma isLocalization_away_of_ringEquiv {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] (f : R) [IsLocalization.Away f S] (φ : R →+* T)
    (e : S ≃+* T) (he : ∀ r, e (algebraMap R S r) = φ r) :
    let _ : Algebra R T := φ.toAlgebra
    IsLocalization.Away f T := by
  let _ : Algebra R T := φ.toAlgebra
  let e_alg : S ≃ₐ[R] T := { __ := e, commutes' := he }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers f) e_alg

lemma comap_mk_isPrime {A : Type u} [CommRing A] (J : Ideal A) (𝔪 : MaximalSpectrum (A ⧸ J)) :
    (𝔪.asIdeal.comap (Ideal.Quotient.mk J)).IsPrime := by
  have _ := 𝔪.isMaximal
  exact (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective).isPrime

/-- On a scheme `X` over `Spec K`, if `t, u, v` are global sections of an invertible sheaf `L`
such that `D(t) ⊔ D(u) = ⊤` and `D(t) ⊔ D(v) = ⊤` with `U := D(u)` and `V := D(v)` affine opens,
then `Γ(X, U) ⧸ (t / u)` and `Γ(X, V) ⧸ (t / v)` are both `K`-algebra isomorphic to
`Γ(X, U ⊓ V) ⧸ (t / u)|_{U ⊓ V}` and hence to each other, identifying corresponding maximal
ideals as points of `X`. -/
theorem quotient_sectionRatio_equiv {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) (t u v : Γ(L.obj, ⊤))
    (hcov_u : L.obj.nonvanishingLocus t ⊔ L.obj.nonvanishingLocus u = ⊤)
    (hcov_v : L.obj.nonvanishingLocus t ⊔ L.obj.nonvanishingLocus v = ⊤)
    (hU : IsAffineOpen (L.obj.nonvanishingLocus u))
    (hV : IsAffineOpen (L.obj.nonvanishingLocus v)) :
    let U := L.obj.nonvanishingLocus u
    let V := L.obj.nonvanishingLocus v
    let B_U := Γ(X, U)
    let B_V := Γ(X, V)
    let _ : Algebra K B_U :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
    let _ : Algebra K B_V :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ V le_top).hom.toAlgebra
    let q_U : B_U := InvertibleSheaf.sectionRatio L u t le_rfl
    let q_V : B_V := InvertibleSheaf.sectionRatio L v t le_rfl
    let Q_U := B_U ⧸ Ideal.span {q_U}
    let Q_V := B_V ⧸ Ideal.span {q_V}
    ∃ e : Q_U ≃ₐ[K] Q_V,
      (∀ (r : Γ(X, U ⊓ V)) (a : B_U) (b : B_V),
        X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a = r →
        X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b = r →
        e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
      (∀ 𝔪 : MaximalSpectrum Q_U,
        let 𝔪' : MaximalSpectrum Q_V :=
          ⟨𝔪.asIdeal.map e.toRingHom, ringEquiv_map_isMaximal e.toRingEquiv 𝔪.asIdeal⟩
        hU.fromSpec ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk _), comap_mk_isPrime _ 𝔪⟩ =
        hV.fromSpec ⟨𝔪'.asIdeal.comap (Ideal.Quotient.mk _), comap_mk_isPrime _ 𝔪'⟩) := by
  classical
  intro U V B_U B_V _ _ q_U q_V Q_U Q_V
  let UV : X.Opens := U ⊓ V
  let f_U : B_U := InvertibleSheaf.sectionRatio L u v le_rfl
  let f_V : B_V := InvertibleSheaf.sectionRatio L v u le_rfl
  have hUV_U : UV = X.basicOpen f_U := by
    dsimp only [UV, U, V, f_U]
    rw [InvertibleSheaf.basicOpen_sectionRatio]
  have hUV_V : UV = X.basicOpen f_V := by
    dsimp only [UV, U, V, f_V]
    rw [InvertibleSheaf.basicOpen_sectionRatio]
    exact inf_comm _ _
  have hUq_loc : U ⊓ L.obj.nonvanishingLocus t = X.basicOpen q_U := by
    dsimp only [U, q_U]
    rw [InvertibleSheaf.basicOpen_sectionRatio, inf_comm]
  have hVq_loc : V ⊓ L.obj.nonvanishingLocus t = X.basicOpen q_V := by
    dsimp only [V, q_V]
    rw [InvertibleSheaf.basicOpen_sectionRatio, inf_comm]
  have hUV_aff : IsAffineOpen UV := hUV_U ▸ hU.basicOpen f_U
  let B_UV := Γ(X, UV)
  let _ : Algebra K B_UV :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ UV le_top).hom.toAlgebra
  let res_U : B_U →ₐ[K] B_UV :=
    { __ := (X.presheaf.map (homOfLE (inf_le_left : UV ≤ U)).op).hom
      commutes' := fun c ↦ by
        exact ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of K)).inv ≫ ·)
          (Scheme.Hom.appLE_map (X ↘ Spec (.of K))
            (show U ≤ (X ↘ Spec (.of K)) ⁻¹ᵁ ⊤ from le_top)
            (homOfLE (inf_le_left : UV ≤ U)).op)) c }
  let res_V : B_V →ₐ[K] B_UV :=
    { __ := (X.presheaf.map (homOfLE (inf_le_right : UV ≤ V)).op).hom
      commutes' := fun c ↦ by
        exact ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of K)).inv ≫ ·)
          (Scheme.Hom.appLE_map (X ↘ Spec (.of K))
            (show V ≤ (X ↘ Spec (.of K)) ⁻¹ᵁ ⊤ from le_top)
            (homOfLE (inf_le_right : UV ≤ V)).op)) c }
  have hcov_locU : X.basicOpen q_U ⊔ X.basicOpen f_U = U := by
    rw [← hUq_loc, ← hUV_U, show UV = U ⊓ V from rfl, ← inf_sup_left, hcov_v, inf_top_eq]
  have hcov_locV : X.basicOpen q_V ⊔ X.basicOpen f_V = V := by
    rw [← hVq_loc, ← hUV_V, show UV = V ⊓ U from inf_comm U V, ← inf_sup_left, hcov_u, inf_top_eq]
  have hunit_fU : IsUnit (Ideal.Quotient.mk (Ideal.span {q_U}) f_U) :=
    isUnit_quot_of_nonvanishing_sup hU hcov_locU
  have hunit_fV : IsUnit (Ideal.Quotient.mk (Ideal.span {q_V}) f_V) :=
    isUnit_quot_of_nonvanishing_sup hV hcov_locV
  have hrel_UV : res_U q_U = res_U f_U * res_V q_V := by
    have hUV_nv_u : UV ≤ L.obj.nonvanishingLocus u := inf_le_left
    have hu_nv' : UV ≤ L.obj.nonvanishingLocus
        (L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op u) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hUV_nv_u
    refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hu_nv' ?_
    have hcomp_L : ∀ x : Γ(L.obj, ⊤),
        L.obj.presheaf.map (homOfLE (inf_le_left : UV ≤ U)).op
          (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) =
        L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op x := fun x ↦
      ConcreteCategory.congr_hom (L.obj.presheaf.map_comp _ _).symm x
    have hcomp_R : ∀ x : Γ(L.obj, ⊤),
        L.obj.presheaf.map (homOfLE (inf_le_right : UV ≤ V)).op
          (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x) =
        L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op x := fun x ↦
      ConcreteCategory.congr_hom (L.obj.presheaf.map_comp _ _).symm x
    have hsmul_L : res_U q_U • L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op u =
        L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op t := by
      have h1 := congrArg (L.obj.val.map (homOfLE (inf_le_left : UV ≤ U)).op)
        (InvertibleSheaf.sectionRatio_smul L u t le_rfl)
      have h2 := (PresheafOfModules.map_smul L.obj.val (homOfLE (inf_le_left : UV ≤ U)).op
        q_U (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u)).symm.trans h1
      change res_U q_U • (L.obj.presheaf.map (homOfLE (inf_le_left : UV ≤ U)).op)
          (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u) =
        (L.obj.presheaf.map (homOfLE (inf_le_left : UV ≤ U)).op)
          (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t) at h2
      rwa [hcomp_L u, hcomp_L t] at h2
    have hsmul_R1 : res_V q_V • L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op v =
        L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op t := by
      have h1 := congrArg (L.obj.val.map (homOfLE (inf_le_right : UV ≤ V)).op)
        (InvertibleSheaf.sectionRatio_smul L v t le_rfl)
      have h2 := (PresheafOfModules.map_smul L.obj.val (homOfLE (inf_le_right : UV ≤ V)).op
        q_V (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op v)).symm.trans h1
      change res_V q_V • (L.obj.presheaf.map (homOfLE (inf_le_right : UV ≤ V)).op)
          (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op v) =
        (L.obj.presheaf.map (homOfLE (inf_le_right : UV ≤ V)).op)
          (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t) at h2
      rwa [hcomp_R v, hcomp_R t] at h2
    have hsmul_R2 : res_U f_U • L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op u =
        L.obj.presheaf.map (homOfLE (le_top : UV ≤ ⊤)).op v := by
      have h1 := congrArg (L.obj.val.map (homOfLE (inf_le_left : UV ≤ U)).op)
        (InvertibleSheaf.sectionRatio_smul L u v le_rfl)
      have h2 := (PresheafOfModules.map_smul L.obj.val (homOfLE (inf_le_left : UV ≤ U)).op
        f_U (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u)).symm.trans h1
      change res_U f_U • (L.obj.presheaf.map (homOfLE (inf_le_left : UV ≤ U)).op)
          (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u) =
        (L.obj.presheaf.map (homOfLE (inf_le_left : UV ≤ U)).op)
          (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op v) at h2
      rwa [hcomp_L u, hcomp_L v] at h2
    dsimp only
    rw [hsmul_L, mul_comm (res_U f_U) (res_V q_V), mul_smul, hsmul_R2, hsmul_R1]
  have hunit_fUV : IsUnit (res_U f_U) := by
    let _ : Algebra B_U Γ(X, X.basicOpen f_U) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f_U)).op).hom.toAlgebra
    have : IsLocalization.Away f_U Γ(X, X.basicOpen f_U) := hU.isLocalization_basicOpen f_U
    have hu_basic : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f_U)).op f_U) :=
      IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen f_U)) f_U
    have hres_comp : X.presheaf.map (homOfLE (X.basicOpen_le f_U)).op ≫
        X.presheaf.map (homOfLE hUV_U.le).op =
        X.presheaf.map (homOfLE (inf_le_left : UV ≤ U)).op := by
      rw [← X.presheaf.map_comp, ← op_comp]; rfl
    have heq : res_U f_U =
        (X.presheaf.map (homOfLE hUV_U.le).op).hom
          (X.presheaf.map (homOfLE (X.basicOpen_le f_U)).op f_U) :=
      ConcreteCategory.congr_hom hres_comp.symm f_U
    rw [heq]
    exact hu_basic.map _
  have hloc_U : let _ : Algebra B_U B_UV := res_U.toRingHom.toAlgebra
      IsLocalization.Away f_U B_UV := by
    let _ : Algebra B_U Γ(X, X.basicOpen f_U) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f_U)).op).hom.toAlgebra
    have _ : IsLocalization.Away f_U Γ(X, X.basicOpen f_U) := hU.isLocalization_basicOpen f_U
    let e_iso : Γ(X, X.basicOpen f_U) ≃+* B_UV :=
      (X.presheaf.mapIso (eqToIso hUV_U.symm).op).commRingCatIsoToRingEquiv.symm
    refine isLocalization_away_of_ringEquiv f_U res_U.toRingHom e_iso fun a ↦ ?_
    change ((X.presheaf.mapIso (eqToIso hUV_U.symm).op).inv.hom)
      ((X.presheaf.map (homOfLE (X.basicOpen_le f_U)).op).hom a) = res_U a
    have hinv : (X.presheaf.mapIso (eqToIso hUV_U.symm).op).inv =
        X.presheaf.map (eqToIso hUV_U).hom.op := by
      rw [Functor.mapIso_inv]; rfl
    rw [hinv]
    change (X.presheaf.map (homOfLE (X.basicOpen_le f_U)).op ≫
        X.presheaf.map (eqToIso hUV_U).hom.op).hom a = res_U a
    rw [← X.presheaf.map_comp, ← op_comp]; rfl
  have hloc_V : let _ : Algebra B_V B_UV := res_V.toRingHom.toAlgebra
      IsLocalization.Away f_V B_UV := by
    let _ : Algebra B_V Γ(X, X.basicOpen f_V) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f_V)).op).hom.toAlgebra
    have _ : IsLocalization.Away f_V Γ(X, X.basicOpen f_V) := hV.isLocalization_basicOpen f_V
    let e_iso : Γ(X, X.basicOpen f_V) ≃+* B_UV :=
      (X.presheaf.mapIso (eqToIso hUV_V.symm).op).commRingCatIsoToRingEquiv.symm
    refine isLocalization_away_of_ringEquiv f_V res_V.toRingHom e_iso fun a ↦ ?_
    change ((X.presheaf.mapIso (eqToIso hUV_V.symm).op).inv.hom)
      ((X.presheaf.map (homOfLE (X.basicOpen_le f_V)).op).hom a) = res_V a
    have hinv : (X.presheaf.mapIso (eqToIso hUV_V.symm).op).inv =
        X.presheaf.map (eqToIso hUV_V).hom.op := by
      rw [Functor.mapIso_inv]; rfl
    rw [hinv]
    change (X.presheaf.map (homOfLE (X.basicOpen_le f_V)).op ≫
        X.presheaf.map (eqToIso hUV_V).hom.op).hom a = res_V a
    rw [← X.presheaf.map_comp, ← op_comp]; rfl
  obtain ⟨eU, heU_mk⟩ := mkQuotAlgEquiv res_U f_U q_U hloc_U hunit_fU
  obtain ⟨eV, heV_mk⟩ := mkQuotAlgEquiv res_V f_V q_V hloc_V hunit_fV
  have hJ_eq : Ideal.span {res_U q_U} = Ideal.span {res_V q_V} := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, hrel_UV]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hdiv : res_V q_V = (hunit_fUV.unit⁻¹ : B_UVˣ).1 * res_U q_U := by
        rw [hrel_UV, ← mul_assoc]
        have hinv : (hunit_fUV.unit⁻¹ : B_UVˣ).1 * res_U f_U = 1 := hunit_fUV.unit.inv_mul
        rw [hinv, one_mul]
      rw [hdiv]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  let eUV : (B_UV ⧸ Ideal.span {res_U q_U}) ≃ₐ[K] (B_UV ⧸ Ideal.span {res_V q_V}) :=
    { __ := Ideal.quotEquivOfEq hJ_eq
      commutes' := fun _ ↦ rfl }
  let e : Q_U ≃ₐ[K] Q_V := (eU.trans eUV).trans eV.symm
  refine ⟨e, fun r a b ha hb ↦ ?_, fun 𝔪 ↦ ?_⟩
  · have ha_q : eU (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ r := by
      rw [heU_mk a]
      change Ideal.Quotient.mk _ ((X.presheaf.map (homOfLE (inf_le_left : UV ≤ U)).op) a) = _
      rw [ha]
    have hb_q : eV (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ r := by
      rw [heV_mk b]
      change Ideal.Quotient.mk _ ((X.presheaf.map (homOfLE (inf_le_right : UV ≤ V)).op) b) = _
      rw [hb]
    dsimp only [e]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, ha_q]
    have heUV : eUV (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r := rfl
    rw [heUV, ← hb_q, eV.symm_apply_apply]
  · dsimp only
    let 𝔪' : MaximalSpectrum Q_V :=
      ⟨𝔪.asIdeal.map e.toRingHom, ringEquiv_map_isMaximal e.toRingEquiv 𝔪.asIdeal⟩
    let 𝔪_UV : MaximalSpectrum (B_UV ⧸ Ideal.span {res_U q_U}) :=
      ⟨𝔪.asIdeal.map eU.toRingHom, ringEquiv_map_isMaximal eU.toRingEquiv 𝔪.asIdeal⟩
    let 𝔭_UV : PrimeSpectrum B_UV :=
      ⟨𝔪_UV.asIdeal.comap (Ideal.Quotient.mk _), comap_mk_isPrime _ 𝔪_UV⟩
    have hfacU : Spec.map (CommRingCat.ofHom res_U.toRingHom) ≫ hU.fromSpec = hUV_aff.fromSpec := by
      have h1 := IsAffineOpen.SpecMap_appLE_fromSpec (𝟙 X) hU hUV_aff inf_le_left
      have happ : Scheme.Hom.appLE (𝟙 X) U UV inf_le_left = CommRingCat.ofHom res_U.toRingHom := by
        simp [Scheme.Hom.appLE]; rfl
      rwa [happ] at h1
    have hfacV : Spec.map (CommRingCat.ofHom res_V.toRingHom) ≫ hV.fromSpec = hUV_aff.fromSpec := by
      have h1 := IsAffineOpen.SpecMap_appLE_fromSpec (𝟙 X) hV hUV_aff inf_le_right
      have happ : Scheme.Hom.appLE (𝟙 X) V UV inf_le_right = CommRingCat.ofHom res_V.toRingHom := by
        simp [Scheme.Hom.appLE]; rfl
      rwa [happ] at h1
    have hpU : Spec.map (CommRingCat.ofHom res_U.toRingHom) 𝔭_UV =
        ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk _), comap_mk_isPrime _ 𝔪⟩ := by
      apply PrimeSpectrum.ext
      ext a
      simp only [Ideal.mem_comap, 𝔭_UV, 𝔪_UV]
      change Ideal.Quotient.mk _ (res_U a) ∈ 𝔪.asIdeal.map eU.toRingHom ↔ _
      rw [← heU_mk a]
      exact ⟨fun h ↦ by
        obtain ⟨y, hy, hy_eq⟩ :=
          (Ideal.mem_map_iff_of_surjective eU.toRingHom eU.surjective).mp h
        exact (eU.injective hy_eq) ▸ hy,
        fun h ↦ Ideal.mem_map_of_mem _ h⟩
    have hpV : Spec.map (CommRingCat.ofHom res_V.toRingHom) 𝔭_UV =
        ⟨𝔪'.asIdeal.comap (Ideal.Quotient.mk _), comap_mk_isPrime _ 𝔪'⟩ := by
      apply PrimeSpectrum.ext
      ext b
      simp only [Ideal.mem_comap, 𝔭_UV, 𝔪_UV, 𝔪']
      change Ideal.Quotient.mk _ (res_V b) ∈ 𝔪.asIdeal.map eU.toRingHom ↔
        Ideal.Quotient.mk _ b ∈ 𝔪.asIdeal.map e.toRingHom
      rw [Ideal.mem_map_iff_of_surjective eU.toRingHom eU.surjective,
        Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      constructor
      · rintro ⟨y, hy, hy_eq⟩
        refine ⟨y, hy, ?_⟩
        change eV.symm (eUV (eU y)) = Ideal.Quotient.mk (Ideal.span {q_V}) b
        have hy_uv : eUV (eU y) = Ideal.Quotient.mk (Ideal.span {res_V q_V}) (res_V b) := by
          change eUV (eU.toRingHom y) = _
          rw [hy_eq]; rfl
        rw [hy_uv, ← heV_mk b, eV.symm_apply_apply]
      · rintro ⟨y, hy, hy_eq⟩
        refine ⟨y, hy, ?_⟩
        have hy_e : eV (e y) = eV (Ideal.Quotient.mk (Ideal.span {q_V}) b) :=
          congrArg eV hy_eq
        change eV (eV.symm (eUV (eU y))) = eV (Ideal.Quotient.mk (Ideal.span {q_V}) b) at hy_e
        rw [eV.apply_symm_apply, heV_mk b] at hy_e
        have hy_u : eUV.symm (eUV (eU y)) =
            eUV.symm (Ideal.Quotient.mk (Ideal.span {res_V q_V}) (res_V b)) :=
          congrArg eUV.symm hy_e
        rw [eUV.symm_apply_apply] at hy_u
        exact hy_u
    change hU.fromSpec ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk _), _⟩ =
      hV.fromSpec ⟨𝔪'.asIdeal.comap (Ideal.Quotient.mk _), _⟩
    rw [← hpU, ← hpV]
    change (Spec.map (CommRingCat.ofHom res_U.toRingHom) ≫ hU.fromSpec) 𝔭_UV =
      (Spec.map (CommRingCat.ofHom res_V.toRingHom) ≫ hV.fromSpec) 𝔭_UV
    rw [hfacU, hfacV]

end ChartQuotientEquiv

section PuncturedConstPotential

/-- For any global section `s` of an invertible sheaf `M` on `𝒳` avoiding all maximal special-fiber
points `Ms(𝒳)`, the special-fiber vanishing locus `{z ∈ 𝒳_κ | z ∉ D(s)}` is a finite set of closed
points of `𝒳`. -/
theorem specialFiber_nonvanishing_compl_finite_closed {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s : Γ(M.obj, ⊤))
    (hs : ∀ ξ : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ →
      ξ ∈ M.obj.nonvanishingLocus s) :
    let R := NormedField.valuationSubring K
    let Fset : Set 𝒳 := {z : 𝒳 | (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R ∧
      z ∉ M.obj.nonvanishingLocus s}
    Fset.Finite ∧ ∀ z ∈ Fset, IsClosed ({z} : Set 𝒳) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let p𝒳 := 𝒳 ↘ Spec (.of R)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  let Ms : Set 𝒳 := {ξ : 𝒳 | p𝒳 ξ = IsLocalRing.closedPoint R ∧
    Maximal (fun z : 𝒳 ↦ p𝒳 z = IsLocalRing.closedPoint R) ξ}
  have hMs_fin : Ms.Finite := finite_maximal_specialFiber K 𝒳
  let Fset : Set 𝒳 := {z : 𝒳 | p𝒳 z = IsLocalRing.closedPoint R ∧ z ∉ M.obj.nonvanishingLocus s}
  have hF_comp : ∀ ξ : Ms, ∃ S : Set 𝒳, S.Finite ∧ (∀ z ∈ S, IsClosed ({z} : Set 𝒳)) ∧
      closure ({ξ.1} : Set 𝒳) ∩ (M.obj.nonvanishingLocus s : Set 𝒳)ᶜ ⊆ S := by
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
        ext w; constructor
        · rintro ⟨v, rfl⟩; rw [Subsingleton.elim v (genericPoint V), hgenV]; exact rfl
        · rintro rfl; exact ⟨genericPoint V, hgenV⟩
      have hcl_sub : closure ({ξ.1} : Set 𝒳) ⊆ Set.range ιV :=
        ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
      have hz_eq : z = ξ.1 := by
        have := hcl_sub hz_cl; rwa [hrange_eq, Set.mem_singleton_iff] at this
      exact hz_nv (hz_eq ▸ hs ξ.1 ξ.2.1 ξ.2.2)
    · let LV := (InvertibleSheaf.pullback ιV).obj M
      let sV : Γ(LV.obj, ιV ⁻¹ᵁ ⊤) := ιV.pullbackSections M.obj ⊤ s
      let ZV : Set V := (LV.obj.nonvanishingLocus sV : Set V)ᶜ
      have hZV_cl : IsClosed ZV := (LV.obj.nonvanishingLocus sV).isOpen.isClosed_compl
      have hnv_eq : LV.obj.nonvanishingLocus sV = ιV ⁻¹ᵁ M.obj.nonvanishingLocus s :=
        Scheme.Modules.nonvanishingLocus_pullbackSections ιV M.obj ⊤ s
      have hZV_gen : genericPoint V ∉ ZV := by
        dsimp only [ZV]
        rw [Set.mem_compl_iff, not_not, hnv_eq]
        change ιV (genericPoint V) ∈ M.obj.nonvanishingLocus s
        rw [hgenV]
        exact hs ξ.1 ξ.2.1 ξ.2.2
      have hZV_fin : ZV.Finite := finite_of_isClosed_not_mem_genericPoint hV1 hZV_cl hZV_gen
      refine ⟨ιV '' ZV, hZV_fin.image ιV, fun z ⟨v, hvZV, hzv⟩ ↦ ?_, fun z ⟨hz_cl, hz_nv⟩ ↦ ?_⟩
      · have hv_ne : v ≠ genericPoint V := fun h ↦ hZV_gen (h ▸ hvZV)
        have hv_cl : IsClosed ({v} : Set V) := closed_singleton_of_ne_genericPoint_curve hV1 hv_ne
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
  refine ⟨hFcov_fin.subset hF_sub, fun z hz ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp (hF_sub hz)
  exact hSξ_cl ξ z hξ

/-- On a branch-separated projective regular curve model `(𝒳, j)`, given two model-induced
potentials `φ₁, φ₂` induced by `(M₁, e₁)` and `(M₂, e₂)`, there exists a Shilov selector `pOf`
and a finite set `Z_bad` of closed points containing all component intersections `closure {η₁} ∩
closure {η₂}` such that `φ₁` and `φ₂` are constant (equal to their value at `pOf η`) on
`red⁻¹(closure {η} \ Z_bad)`. -/
theorem exists_finite_closed_const_relPotential {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (hsep : ∀ η' ∈ topSpecialFiberPoints K 𝒳, ∀ p q : X.BerkovichAnalytification K,
      reductionCenter h𝒳 p = η' → reductionCenter h𝒳 q = η' → p = q)
    (M₁ M₂ : InvertibleSheaf 𝒳)
    (e₁ : (InvertibleSheaf.pullback j).obj M₁ ≅ InvertibleSheaf.trivial X)
    (e₂ : (InvertibleSheaf.pullback j).obj M₂ ≅ InvertibleSheaf.trivial X)
    (φ₁ φ₂ : C(X.BerkovichAnalytification K, ℝ))
    (hm₁ : IsInducedByModel h𝒳 M₁ e₁ ((ContinuousMetric.trivialMetric K X).twist φ₁))
    (hm₂ : IsInducedByModel h𝒳 M₂ e₂ ((ContinuousMetric.trivialMetric K X).twist φ₂)) :
    ∃ (pOf : topSpecialFiberPoints K 𝒳 → X.BerkovichAnalytification K) (Z_bad : Finset 𝒳),
      (∀ η, (pOf η).point = genericPoint X ∧ reductionCenter h𝒳 (pOf η) = η.1) ∧
      (∀ z ∈ Z_bad, IsClosed ({z} : Set 𝒳)) ∧
      (∀ η₁ η₂ : topSpecialFiberPoints K 𝒳, η₁ ≠ η₂ →
        closure ({η₁.1} : Set 𝒳) ∩ closure ({η₂.1} : Set 𝒳) ⊆ (Z_bad : Set 𝒳)) ∧
      ∀ (η : topSpecialFiberPoints K 𝒳) (q : X.BerkovichAnalytification K),
        reductionCenter h𝒳 q ∈ closure ({η.1} : Set 𝒳) \ (Z_bad : Set 𝒳) →
        φ₁ q = φ₁ (pOf η) ∧ φ₂ q = φ₂ (pOf η) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have htop_fin : (topSpecialFiberPoints K 𝒳).Finite := finite_topSpecialFiberPoints h𝒳 hdim
  let _ : Fintype (topSpecialFiberPoints K 𝒳) := htop_fin.fintype
  have hshilov : ∀ η : topSpecialFiberPoints K 𝒳,
      ∃ p : X.BerkovichAnalytification K, p.point = genericPoint X ∧ reductionCenter h𝒳 p = η.1 :=
    fun η ↦ exists_shilovPoint_of_trdeg_eq h𝒳 η.2.1 (by dsimp only; rw [η.2.2, hdim, Nat.cast_one])
  choose pOf hpOf_gen hpOf_red using hshilov
  have hcomp_one : ∀ (M : InvertibleSheaf 𝒳)
      (e : (InvertibleSheaf.pullback j).obj M ≅ InvertibleSheaf.trivial X)
      (φ : C(X.BerkovichAnalytification K, ℝ))
      (_hm : IsInducedByModel h𝒳 M e ((ContinuousMetric.trivialMetric K X).twist φ))
      (η : topSpecialFiberPoints K 𝒳),
      ∃ F : Set 𝒳, F.Finite ∧ (∀ z ∈ F, IsClosed ({z} : Set 𝒳)) ∧
        ∀ q : X.BerkovichAnalytification K,
          reductionCenter h𝒳 q ∈ closure ({η.1} : Set 𝒳) \ F → φ q = φ (pOf η) := by
    intro M e φ hm η
    obtain ⟨𝒰, t, hη𝒰⟩ := Scheme.Modules.exists_mem_trivialization M.obj η.1
    let s := Scheme.Modules.trivializationGenerator M.obj t
    have hs : η.1 ∈ M.obj.nonvanishingLocus s := by
      rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hη𝒰
    let U : X.Opens := j ⁻¹ᵁ 𝒰
    have hj_gen : j (genericPoint X) = genericPoint 𝒳 :=
      j.genericPoint_eq_of_isDominant
    have hη_sp : genericPoint 𝒳 ⤳ η.1 := genericPoint_specializes η.1
    have hU_gen : genericPoint X ∈ U := by
      change j (genericPoint X) ∈ 𝒰
      rw [hj_gen]
      exact hη_sp.mem_open 𝒰.isOpen hη𝒰
    let s_pb : Γ(((InvertibleSheaf.pullback j).obj M).obj, U) := j.pullbackSections M.obj 𝒰 s
    let s_X : Γ(X, U) :=
      (InvertibleSheaf.trivialObjIsoUnit X).hom.app U (e.hom.hom.app U s_pb)
    have hs_X_nv : genericPoint X ∈ X.basicOpen s_X := by
      rw [← Scheme.Modules.nonvanishingLocus_unit]
      change genericPoint X ∈ (𝟙_ X.Modules).nonvanishingLocus
        ((InvertibleSheaf.trivialObjIsoUnit X).hom.app U (e.hom.hom.app U s_pb))
      let eMod : ((InvertibleSheaf.pullback j).obj M).obj ≅ (InvertibleSheaf.trivial X).obj :=
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e
      rw [Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X)]
      change genericPoint X ∈
        (InvertibleSheaf.trivial X).obj.nonvanishingLocus (eMod.hom.app U s_pb)
      rw [Scheme.Modules.nonvanishingLocus_hom_app eMod s_pb]
      change genericPoint X ∈ ((Scheme.Modules.pullback j).obj M.obj).nonvanishingLocus
        (j.pullbackSections M.obj 𝒰 s)
      rw [Scheme.Modules.nonvanishingLocus_pullbackSections j M.obj 𝒰 s]
      change j (genericPoint X) ∈ M.obj.nonvanishingLocus s
      rw [hj_gen]
      exact hη_sp.mem_open (M.obj.nonvanishingLocus s).isOpen hs
    let _ : Nonempty U := ⟨⟨genericPoint X, hU_gen⟩⟩
    have hs_X0 : X.germToFunctionField U s_X ≠ 0 := by
      intro h0
      have hs0 : s_X = 0 := X.germToFunctionField_injective U (h0.trans (map_zero _).symm)
      rw [hs0, X.basicOpen_zero] at hs_X_nv
      exact hs_X_nv
    obtain ⟨p₀, F₀, _, hp₀_red, hF₀_fin, hF₀⟩ :=
      evalNorm_const_on_punctured_component hdim h𝒳 hsep η.2 U s_X hU_gen hs_X0
    have hp₀_eq : p₀ = pOf η := hsep η.1 η.2 p₀ (pOf η) hp₀_red (hpOf_red η)
    obtain ⟨V, _, _, ιV, _, _, _, hgenV, hdimV⟩ :=
      exists_integral_specialFiber_component K 𝒳 η.2.1
    have hV1 : V.varietyDim κ = 1 := Nat.cast_injective (hdimV.trans η.2.2)
    have hcl_sub : closure ({η.1} : Set 𝒳) ⊆ Set.range ιV :=
      ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
    let ZV : Set V := ιV ⁻¹' (M.obj.nonvanishingLocus s : Set 𝒳)ᶜ
    have hZV_cl : IsClosed ZV :=
      (M.obj.nonvanishingLocus s).isOpen.isClosed_compl.preimage ιV.continuous
    have hZV_gen : genericPoint V ∉ ZV := by
      change ιV (genericPoint V) ∉ (M.obj.nonvanishingLocus s : Set 𝒳)ᶜ
      rw [hgenV, Set.mem_compl_iff, not_not]
      exact hs
    have hZV_fin : ZV.Finite := finite_of_isClosed_not_mem_genericPoint hV1 hZV_cl hZV_gen
    let F : Set 𝒳 := ((F₀ ∩ closure ({η.1} : Set 𝒳)) \ {η.1}) ∪ (ιV '' ZV)
    have hF_fin : F.Finite := ((hF₀_fin.inter_of_left _).sdiff).union (hZV_fin.image ιV)
    have hF_cl : ∀ z ∈ F, IsClosed ({z} : Set 𝒳) := by
      intro z hz
      have hsub_cl : z ∈ closure ({η.1} : Set 𝒳) ∧ z ≠ η.1 := by
        rcases hz with ⟨⟨_, hz_cl⟩, hz_ne⟩ | ⟨v, hv, rfl⟩
        · exact ⟨hz_cl, hz_ne⟩
        · have hv_ne : v ≠ genericPoint V := fun h ↦ hZV_gen (h ▸ hv)
          have hsp : η.1 ⤳ ιV v := hgenV ▸ (genericPoint_specializes v).map ιV.continuous
          exact ⟨specializes_iff_mem_closure.mp hsp,
            fun heq ↦ hv_ne (ιV.isClosedEmbedding.injective (heq.trans hgenV.symm))⟩
      obtain ⟨v, rfl⟩ := hcl_sub hsub_cl.1
      have hv_ne : v ≠ genericPoint V := fun h ↦ hsub_cl.2 (h ▸ hgenV)
      have hv_cl : IsClosed ({v} : Set V) := closed_singleton_of_ne_genericPoint_curve hV1 hv_ne
      simpa [Set.image_singleton] using ιV.isClosedEmbedding.isClosedMap {v} hv_cl
    refine ⟨F, hF_fin, hF_cl, fun q hq ↦ ?_⟩
    by_cases hq_η : reductionCenter h𝒳 q = η.1
    · have hqp : q = pOf η := hsep η.1 η.2 q (pOf η) hq_η (hpOf_red η)
      rw [hqp]
    · have hq_not_F₀ : reductionCenter h𝒳 q ∉ F₀ := fun hmem ↦
        hq.2 (Or.inl ⟨⟨hmem, hq.1⟩, hq_η⟩)
      have hq_nv : reductionCenter h𝒳 q ∈ M.obj.nonvanishingLocus s := by
        by_contra hnot
        obtain ⟨v, hv⟩ := hcl_sub hq.1
        exact hq.2 (Or.inr ⟨v, show ιV v ∉ M.obj.nonvanishingLocus s from hv ▸ hnot, hv⟩)
      obtain ⟨hqU, heval⟩ := hF₀ q ⟨hq.1, hq_not_F₀⟩
      have hm_eq : ∀ r : X.BerkovichAnalytification K,
          reductionCenter h𝒳 r ∈ M.obj.nonvanishingLocus s →
          Real.exp (-φ r) * X.evalNorm K U s_X r = 1 := fun r hr ↦ by
        have h1 := (isInducedByModel_iff h𝒳 M e ((ContinuousMetric.trivialMetric K X).twist φ)).mp
          hm r 𝒰 s hr
        rw [ContinuousMetric.twist_norm] at h1
        exact h1
      have hq_exp := hm_eq q hq_nv
      have hp₀_exp := hm_eq p₀ (hp₀_red.symm ▸ hs)
      rw [heval] at hq_exp
      have hev_pos : 0 < X.evalNorm K U s_X p₀ := by
        have hpos1 : (0 : ℝ) < 1 := zero_lt_one
        rw [← hp₀_exp] at hpos1
        exact pos_of_mul_pos_right hpos1 (Real.exp_pos _).le
      have hexp_eq : Real.exp (-φ q) = Real.exp (-φ p₀) :=
        mul_right_cancel₀ hev_pos.ne' (hq_exp.trans hp₀_exp.symm)
      rw [← hp₀_eq]
      exact neg_inj.mp (Real.exp_injective hexp_eq)
  choose F₁ hF₁_fin hF₁_cl hF₁ using fun η ↦ hcomp_one M₁ e₁ φ₁ hm₁ η
  choose F₂ hF₂_fin hF₂_cl hF₂ using fun η ↦ hcomp_one M₂ e₂ φ₂ hm₂ η
  have hinter : ∀ (η₁ η₂ : topSpecialFiberPoints K 𝒳), η₁ ≠ η₂ →
      ∃ G : Set 𝒳, G.Finite ∧ (∀ z ∈ G, IsClosed ({z} : Set 𝒳)) ∧
        closure ({η₁.1} : Set 𝒳) ∩ closure ({η₂.1} : Set 𝒳) ⊆ G := by
    intro η₁ η₂ hne
    obtain ⟨V₁, _, _, ιV₁, _, _, _, hgenV₁, hdimV₁⟩ :=
      exists_integral_specialFiber_component K 𝒳 η₁.2.1
    have hV₁ : V₁.varietyDim κ = 1 := Nat.cast_injective (hdimV₁.trans η₁.2.2)
    let ZV : Set V₁ := ιV₁ ⁻¹' closure ({η₂.1} : Set 𝒳)
    have hZV_cl : IsClosed ZV := isClosed_closure.preimage ιV₁.continuous
    have hmax₁ : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) η₁.1 :=
      maximal_specialFiber_of_trdeg_ge K 𝒳 1 (fun w hw ↦ by
        simpa [hdim] using trdeg_residueField_le_varietyDim_of_model K h𝒳 hw) η₁.2.1 η₁.2.2.ge
    have hZV_gen : genericPoint V₁ ∉ ZV := by
      change ιV₁ (genericPoint V₁) ∈ closure ({η₂.1} : Set 𝒳) → False
      rw [hgenV₁]
      intro hcl
      have hsp : η₂.1 ⤳ η₁.1 := specializes_iff_mem_closure.mpr hcl
      have hsp' : η₁.1 ⤳ η₂.1 :=
        Scheme.le_iff_specializes.mp (hmax₁.2 η₂.2.1 (Scheme.le_iff_specializes.mpr hsp))
      exact hne (Subtype.ext (hsp.antisymm hsp').eq.symm)
    have hZV_fin : ZV.Finite := finite_of_isClosed_not_mem_genericPoint hV₁ hZV_cl hZV_gen
    refine ⟨ιV₁ '' ZV, hZV_fin.image ιV₁, fun z ⟨v, hv, hzv⟩ ↦ ?_,
      fun z ⟨hz₁, hz₂⟩ ↦ ?_⟩
    · have hv_ne : v ≠ genericPoint V₁ := fun h ↦ hZV_gen (h ▸ hv)
      have hv_cl : IsClosed ({v} : Set V₁) := closed_singleton_of_ne_genericPoint_curve hV₁ hv_ne
      simpa [hzv, Set.image_singleton] using ιV₁.isClosedEmbedding.isClosedMap {v} hv_cl
    · have hcl_sub : closure ({η₁.1} : Set 𝒳) ⊆ Set.range ιV₁ :=
        ιV₁.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint V₁, hgenV₁⟩)
      obtain ⟨v, rfl⟩ := hcl_sub hz₁
      exact ⟨v, hz₂, rfl⟩
  let G_fn : topSpecialFiberPoints K 𝒳 → topSpecialFiberPoints K 𝒳 → Set 𝒳 := fun η₁ η₂ ↦
    if h : η₁ ≠ η₂ then (hinter η₁ η₂ h).choose else ∅
  have hG_fn_fin : ∀ η₁ η₂, (G_fn η₁ η₂).Finite := fun η₁ η₂ ↦ by
    dsimp only [G_fn]; split_ifs with h
    · exact (hinter η₁ η₂ h).choose_spec.1
    · exact Set.finite_empty
  have hG_fn_cl : ∀ η₁ η₂, ∀ z ∈ G_fn η₁ η₂, IsClosed ({z} : Set 𝒳) := fun η₁ η₂ z hz ↦ by
    dsimp only [G_fn] at hz; split_ifs at hz with h
    · exact (hinter η₁ η₂ h).choose_spec.2.1 z hz
    · exact hz.elim
  let G_set : Set 𝒳 := ⋃ (η₁ : topSpecialFiberPoints K 𝒳) (η₂ : topSpecialFiberPoints K 𝒳),
    G_fn η₁ η₂
  have hG_fin : G_set.Finite := Set.finite_iUnion fun η₁ ↦ Set.finite_iUnion (hG_fn_fin η₁)
  have hG_cl : ∀ z ∈ G_set, IsClosed ({z} : Set 𝒳) := by
    intro z hz
    rw [Set.mem_iUnion] at hz; obtain ⟨η₁, hz⟩ := hz
    rw [Set.mem_iUnion] at hz; obtain ⟨η₂, hz⟩ := hz
    exact hG_fn_cl η₁ η₂ z hz
  let Z_all : Set 𝒳 := G_set ∪ (⋃ η, F₁ η) ∪ (⋃ η, F₂ η)
  have hZ_fin : Z_all.Finite :=
    (hG_fin.union (Set.finite_iUnion hF₁_fin)).union (Set.finite_iUnion hF₂_fin)
  have hZ_cl : ∀ z ∈ Z_all, IsClosed ({z} : Set 𝒳) := by
    rintro z ((hz | hz) | hz)
    · exact hG_cl z hz
    · obtain ⟨η, hη⟩ := Set.mem_iUnion.mp hz; exact hF₁_cl η z hη
    · obtain ⟨η, hη⟩ := Set.mem_iUnion.mp hz; exact hF₂_cl η z hη
  refine ⟨pOf, hZ_fin.toFinset, fun η ↦ ⟨hpOf_gen η, hpOf_red η⟩,
    fun z hz ↦ hZ_cl z (hZ_fin.mem_toFinset.mp hz),
    fun η₁ η₂ hne z hz ↦ hZ_fin.mem_toFinset.mpr
      (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨η₁, Set.mem_iUnion.mpr ⟨η₂, by
        dsimp only [G_fn]
        split_ifs
        exact (hinter η₁ η₂ hne).choose_spec.2.2 hz⟩⟩))),
    fun η q hq ↦ ⟨hF₁ η q ⟨hq.1, fun h1 ↦ hq.2 (hZ_fin.mem_toFinset.mpr
      (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨η, h1⟩))))⟩,
      hF₂ η q ⟨hq.1, fun h2 ↦ hq.2 (hZ_fin.mem_toFinset.mpr
        (Or.inr (Set.mem_iUnion.mpr ⟨η, h2⟩)))⟩⟩⟩

end PuncturedConstPotential

section DeterminantPowers

/-- Determinant of an endomorphism preserves short exact sequences of finite-dimensional
vector spaces over a field `K`. -/
theorem det_eq_mul_of_ses {K : Type u} [Field K]
    {M₁ M M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
    [AddCommGroup M] [Module K M]
    [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
    (i : M₁ →ₗ[K] M) (hi : Function.Injective i)
    (p : M →ₗ[K] M₂) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (f₁ : M₁ →ₗ[K] M₁) (f : M →ₗ[K] M) (f₂ : M₂ →ₗ[K] M₂)
    (hf₁ : f.comp i = i.comp f₁) (hf₂ : p.comp f = f₂.comp p) :
    f.det = f₁.det * f₂.det := by
  classical
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have hs_lin : ∃ s_lin : M₂ →ₗ[K] M, p.comp s_lin = LinearMap.id := by
    let b₂ := Module.Free.chooseBasis K M₂
    refine ⟨b₂.constr K (fun idx ↦ s (b₂ idx)), b₂.ext fun idx ↦ ?_⟩
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply]
    exact hs (b₂ idx)
  obtain ⟨s_lin, hs_lin⟩ := hs_lin
  let toM : M₁ × M₂ →ₗ[K] M := i.coprod s_lin
  have htoM_bij : Function.Bijective toM := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x₁, x₂⟩ hx
      rw [LinearMap.mem_ker] at hx
      have hpx : p (i x₁ + s_lin x₂) = 0 := by
        rw [show i x₁ + s_lin x₂ = toM (x₁, x₂) from rfl, hx, map_zero]
      have hpi : p (i x₁) = 0 := by
        rw [← LinearMap.mem_ker, ← hex]; exact ⟨x₁, rfl⟩
      rw [map_add, hpi, zero_add] at hpx
      have hx₂ : x₂ = 0 := by
        have h1 := LinearMap.congr_fun hs_lin x₂
        simpa [hpx] using h1.symm
      have hx0 : i x₁ = 0 := by
        simpa [toM, hx₂] using hx
      have hx₁ : x₁ = 0 := hi (hx0.trans (map_zero i).symm)
      simp [hx₁, hx₂]
    · intro y
      have hy_ker : y - s_lin (p y) ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : p (s_lin (p y)) = p y := LinearMap.congr_fun hs_lin (p y)
        rw [h1, sub_self]
      rw [← hex] at hy_ker
      obtain ⟨x₁, hx₁⟩ := hy_ker
      refine ⟨(x₁, p y), ?_⟩
      change i x₁ + s_lin (p y) = y
      rw [hx₁, sub_add_cancel]
  let e : (M₁ × M₂) ≃ₗ[K] M := LinearEquiv.ofBijective toM htoM_bij
  rw [← LinearMap.det_conj f e.symm, LinearEquiv.symm_symm]
  let b₁ := Module.Free.chooseBasis K M₁
  let b₂ := Module.Free.chooseBasis K M₂
  let b := b₁.prod b₂
  rw [← LinearMap.det_toMatrix b]
  let A := LinearMap.toMatrix b₁ b₁ f₁
  let D := LinearMap.toMatrix b₂ b₂ f₂
  have hs_mem : ∀ x₂ : M₂, ∃ x₁ : M₁, i x₁ = f (s_lin x₂) - s_lin (f₂ x₂) := fun x₂ ↦ by
    rw [← LinearMap.mem_range, hex, LinearMap.mem_ker, map_sub]
    have h1 : p (f (s_lin x₂)) = f₂ (p (s_lin x₂)) := LinearMap.congr_fun hf₂ (s_lin x₂)
    have h2 : p (s_lin x₂) = x₂ := LinearMap.congr_fun hs_lin x₂
    have h3 : p (s_lin (f₂ x₂)) = f₂ x₂ := LinearMap.congr_fun hs_lin (f₂ x₂)
    rw [h1, h2, h3, sub_self]
  let g₁₂ : M₂ →ₗ[K] M₁ :=
    { toFun := fun x₂ ↦ (hs_mem x₂).choose
      map_add' := fun a b ↦ hi (by
        have ha := (hs_mem a).choose_spec
        have hb := (hs_mem b).choose_spec
        have hab := (hs_mem (a + b)).choose_spec
        rw [map_add i, hab, ha, hb]
        simp only [map_add]
        abel)
      map_smul' := fun c a ↦ hi (by
        have ha := (hs_mem a).choose_spec
        have hca := (hs_mem (c • a)).choose_spec
        dsimp only [RingHom.id_apply]
        rw [map_smul i, hca, ha]
        simp only [map_smul, smul_sub]) }
  have hg₁₂ : ∀ x₂, i (g₁₂ x₂) = f (s_lin x₂) - s_lin (f₂ x₂) := fun x₂ ↦
    (hs_mem x₂).choose_spec
  let B := LinearMap.toMatrix b₂ b₁ g₁₂
  have hmat : LinearMap.toMatrix b b (e.symm.toLinearMap.comp (f.comp e.toLinearMap)) =
      Matrix.fromBlocks A B 0 D := by
    ext idx₁ idx₂
    rcases idx₁ with j₁ | j₂ <;> rcases idx₂ with k₁ | k₂
    · have hb_in : b (Sum.inl k₁) = (b₁ k₁, 0) :=
        Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)
      have h1 : e (b₁ k₁, 0) = i (b₁ k₁) := by simp [e, toM]
      have h2 : f (i (b₁ k₁)) = e (f₁ (b₁ k₁), 0) := by
        have := LinearMap.congr_fun hf₁ (b₁ k₁)
        simpa [e, toM] using this
      rw [LinearMap.toMatrix_apply]
      change b.repr (e.symm (f (e (b (Sum.inl k₁))))) (Sum.inl j₁) = A j₁ k₁
      rw [hb_in, h1, h2, e.symm_apply_apply]
      simp only [b, Module.Basis.prod_repr_inl, A, LinearMap.toMatrix_apply]
    · have hb_in : b (Sum.inr k₂) = (0, b₂ k₂) :=
        Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _) (Module.Basis.prod_apply_inr_snd _ _ _)
      have h1 : e (0, b₂ k₂) = s_lin (b₂ k₂) := by simp [e, toM]
      have h2 : f (s_lin (b₂ k₂)) = e (g₁₂ (b₂ k₂), f₂ (b₂ k₂)) := by
        change f (s_lin (b₂ k₂)) = i (g₁₂ (b₂ k₂)) + s_lin (f₂ (b₂ k₂))
        rw [hg₁₂, sub_add_cancel]
      rw [LinearMap.toMatrix_apply]
      change b.repr (e.symm (f (e (b (Sum.inr k₂))))) (Sum.inl j₁) = B j₁ k₂
      rw [hb_in, h1, h2, e.symm_apply_apply]
      simp only [b, Module.Basis.prod_repr_inl, B, LinearMap.toMatrix_apply]
    · have hb_in : b (Sum.inl k₁) = (b₁ k₁, 0) :=
        Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)
      have h1 : e (b₁ k₁, 0) = i (b₁ k₁) := by simp [e, toM]
      have h2 : f (i (b₁ k₁)) = e (f₁ (b₁ k₁), 0) := by
        have := LinearMap.congr_fun hf₁ (b₁ k₁)
        simpa [e, toM] using this
      rw [LinearMap.toMatrix_apply]
      change b.repr (e.symm (f (e (b (Sum.inl k₁))))) (Sum.inr j₂) = (0 : Matrix _ _ K) j₂ k₁
      rw [hb_in, h1, h2, e.symm_apply_apply]
      simp [b, Module.Basis.prod_repr_inr]
    · have hb_in : b (Sum.inr k₂) = (0, b₂ k₂) :=
        Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _) (Module.Basis.prod_apply_inr_snd _ _ _)
      have h1 : e (0, b₂ k₂) = s_lin (b₂ k₂) := by simp [e, toM]
      have h2 : f (s_lin (b₂ k₂)) = e (g₁₂ (b₂ k₂), f₂ (b₂ k₂)) := by
        change f (s_lin (b₂ k₂)) = i (g₁₂ (b₂ k₂)) + s_lin (f₂ (b₂ k₂))
        rw [hg₁₂, sub_add_cancel]
      rw [LinearMap.toMatrix_apply]
      change b.repr (e.symm (f (e (b (Sum.inr k₂))))) (Sum.inr j₂) = D j₂ k₂
      rw [hb_in, h1, h2, e.symm_apply_apply]
      simp only [b, Module.Basis.prod_repr_inr, D, LinearMap.toMatrix_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix b₁, LinearMap.det_toMatrix b₂]

/-- For an integral domain `B` over `K` and nonzero `t : B` with `B ⧸ Ideal.span {t}` finite over
`K`, `B ⧸ Ideal.span {t ^ r}` is finite over `K` for all `r : ℕ`, and the determinant of `mulLeft u`
on `B ⧸ Ideal.span {t ^ r}` equals the `r`-th power of its determinant on `B ⧸ Ideal.span {t}`. -/
theorem det_mulLeft_quot_pow {K B : Type u} [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    (t : B) (ht : t ≠ 0) (hfin : Module.Finite K (B ⧸ Ideal.span {t})) (u : B) :
    ∀ r : ℕ, Module.Finite K (B ⧸ Ideal.span {t ^ r}) ∧
      (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {t ^ r}) u)).det =
        ((LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {t}) u)).det) ^ r
  | 0 => by
    have htop : Ideal.span ({t ^ 0} : Set B) = ⊤ := by simp
    have hsub : Subsingleton (B ⧸ Ideal.span {t ^ 0}) :=
      Subsingleton.intro fun a b ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact Ideal.Quotient.eq.mpr (htop.symm ▸ trivial)
    refine ⟨⟨⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ by
      rw [hsub.elim x 0]; exact Submodule.zero_mem _⟩⟩, ?_⟩
    have hid : LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {t ^ 0}) u) = LinearMap.id :=
      LinearMap.ext fun x ↦ hsub.elim _ _
    rw [hid, LinearMap.det_id, pow_zero]
  | r + 1 => by
    obtain ⟨hfin_r, hdet_r⟩ := det_mulLeft_quot_pow t ht hfin u r
    let I_r : Ideal B := Ideal.span {t ^ r}
    let I_r1 : Ideal B := Ideal.span {t ^ (r + 1)}
    let I_1 : Ideal B := Ideal.span {t}
    let Q_r := B ⧸ I_r
    let Q_r1 := B ⧸ I_r1
    let Q_1 := B ⧸ I_1
    have hle : I_r1 ≤ I_1 := Ideal.span_singleton_le_span_singleton.mpr
      (by rw [pow_succ]; exact dvd_mul_left t (t ^ r))
    let p_ring : Q_r1 →+* Q_1 := Ideal.Quotient.factor hle
    let p : Q_r1 →ₗ[K] Q_1 :=
      { toFun := p_ring
        map_add' := fun x y ↦ map_add p_ring x y
        map_smul' := fun c x ↦ by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [Algebra.smul_def, Algebra.smul_def]
          change p_ring (Ideal.Quotient.mk I_r1 (algebraMap K B c) * Ideal.Quotient.mk I_r1 y) =
            algebraMap K Q_1 c * p_ring (Ideal.Quotient.mk I_r1 y)
          rw [map_mul]
          rfl }
    have hp_surj : Function.Surjective p := Ideal.Quotient.factor_surjective hle
    let i_hom : B →ₗ[K] Q_r1 :=
      { toFun := fun x ↦ Ideal.Quotient.mk I_r1 (t * x)
        map_add' := fun x y ↦ by rw [mul_add, map_add]
        map_smul' := fun c x ↦ by
          rw [Algebra.smul_def, Algebra.smul_def]
          change Ideal.Quotient.mk I_r1 (t * (algebraMap K B c * x)) =
            algebraMap K Q_r1 c * Ideal.Quotient.mk I_r1 (t * x)
          rw [← mul_assoc, mul_comm t (algebraMap K B c), mul_assoc]
          exact map_mul (Ideal.Quotient.mk I_r1) (algebraMap K B c) (t * x) }
    have hi_ker : I_r.restrictScalars K ≤ LinearMap.ker i_hom := by
      intro x hx
      rw [LinearMap.mem_ker]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      change Ideal.Quotient.mk I_r1 (t * (t ^ r * c)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨c, by rw [pow_succ', mul_assoc]⟩
    let i : Q_r →ₗ[K] Q_r1 := Submodule.liftQ (I_r.restrictScalars K) i_hom hi_ker
    have hi_inj : Function.Injective i := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.mem_ker] at hq
      change Ideal.Quotient.mk I_r1 (t * x) = 0 at hq
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
      obtain ⟨c, hc⟩ := hq
      rw [pow_succ', mul_assoc] at hc
      have hx_mem : x = t ^ r * c := mul_left_cancel₀ ht hc
      change Ideal.Quotient.mk I_r x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨c, hx_mem⟩
    have hex : LinearMap.range i = LinearMap.ker p := by
      refine Submodule.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨q', hq'⟩
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q'
        have h' : Ideal.Quotient.mk I_r1 (t * y) = Ideal.Quotient.mk I_r1 x := hq'
        change p (Ideal.Quotient.mk I_r1 x) = 0
        rw [← h']
        change Ideal.Quotient.mk I_1 (t * y) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨y, rfl⟩
      · intro hx
        change Ideal.Quotient.mk I_1 x = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
        obtain ⟨y, rfl⟩ := hx
        exact ⟨Ideal.Quotient.mk I_r y, rfl⟩
    have hfin_r1 : Module.Finite K Q_r1 := by
      have hi_range : (LinearMap.range i : Submodule K Q_r1) = LinearMap.ker p := hex
      have h1 : Module.Finite K (LinearMap.ker p) := by
        rw [← hi_range]
        exact Module.Finite.range i
      have h2 : Module.Finite K (Q_r1 ⧸ LinearMap.ker p) :=
        Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective p hp_surj).symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker p)
    refine ⟨hfin_r1, ?_⟩
    have hf₁ : (LinearMap.mulLeft K (Ideal.Quotient.mk I_r1 u)).comp i =
        i.comp (LinearMap.mulLeft K (Ideal.Quotient.mk I_r u)) :=
      LinearMap.ext fun x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk I_r1 u * Ideal.Quotient.mk I_r1 (t * y) =
          Ideal.Quotient.mk I_r1 (t * (u * y))
        rw [← map_mul, mul_left_comm]
    have hf₂ : p.comp (LinearMap.mulLeft K (Ideal.Quotient.mk I_r1 u)) =
        (LinearMap.mulLeft K (Ideal.Quotient.mk I_1 u)).comp p :=
      LinearMap.ext fun x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk I_1 (u * y) = Ideal.Quotient.mk I_1 u * Ideal.Quotient.mk I_1 y
        exact map_mul _ _ _
    rw [det_eq_mul_of_ses i hi_inj p hp_surj hex
      (LinearMap.mulLeft K (Ideal.Quotient.mk I_r u))
      (LinearMap.mulLeft K (Ideal.Quotient.mk I_r1 u))
      (LinearMap.mulLeft K (Ideal.Quotient.mk I_1 u)) hf₁ hf₂, hdet_r, pow_succ]

end DeterminantPowers

end AlgebraicGeometry.CurveLelongEval

