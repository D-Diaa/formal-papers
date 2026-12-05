module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefBase
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDensity

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BerkovichRegular
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BlowupComposition
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Evaluation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.IdealGluing
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Localization
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence

/-!
# Preparatory Lemmas for Local Nefness on Models

Provides topological, model-theoretic, and intersection-theoretic lemmas for Berkovich
analytifications and proper flat models over a nontrivially valued ultrametric field `K`.

## Main results

- `AlgebraicGeometry.exists_basic_berkovich_nhds`: every open neighborhood of a Berkovich point
  contains a basic neighborhood cut out by a scheme-open condition and finitely many
  evaluation-norm intervals.
- `AlgebraicGeometry.intersectionNumber_eq_zero_of_trdeg_eq_zero`: a vertical curve whose generic
  point maps to a special-fiber point of residue transcendence degree `0` has intersection number
  `0` with any invertible sheaf on the model.
- `AlgebraicGeometry.exists_zModelFunction_pos_support_subset`: on a proper variety with compact
  Berkovich analytification, every open neighborhood of a point `p` contains `{q | 0 ≤ ψ q}` for
  some `ℤ`-model function `ψ` with `0 < ψ p`.
- `AlgebraicGeometry.exists_model_affine_nhds_subset`: any open Berkovich neighborhood of `p`
  contains the reduction preimage of an affine open neighborhood of the reduction center of `p`
  on a dominating integral proper flat model.
-/

public section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section LocalNefCurve

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- Every open neighborhood `W` of a Berkovich point `p ∈ X^{\mathrm{an}}` contains a basic
neighborhood cut out by finitely many scheme-open conditions `p.point ∈ A i` and evaluation-norm
intervals `X.evalNorm K (U i) (f i) q ∈ (lo i, hi i)`. -/
theorem exists_basic_berkovich_nhds {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {p : X.BerkovichAnalytification K} {W : Set (X.BerkovichAnalytification K)}
    (hW_open : IsOpen W) (hpW : p ∈ W) :
    ∃ (n : ℕ) (U : Fin n → X.Opens) (f : ∀ i, Γ(X, U i)) (lo hi : Fin n → ℝ)
      (A : X.Opens),
      p.point ∈ A ∧
      (∀ i, p.point ∈ U i ∧ lo i < X.evalNorm K (U i) (f i) p ∧
        X.evalNorm K (U i) (f i) p < hi i) ∧
      ∀ q : X.BerkovichAnalytification K,
        q.point ∈ A →
        (∀ i, q.point ∈ U i ∧ lo i < X.evalNorm K (U i) (f i) q ∧
          X.evalNorm K (U i) (f i) q < hi i) →
        q ∈ W := by
  classical
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
    (rfl : (Scheme.BerkovichAnalytification.instTopologicalSpace (K := K) (X := X)) =
      TopologicalSpace.generateFrom (Scheme.berkovichSubbasis K X))
  obtain ⟨t, ⟨S, hS_mem, rfl⟩, hp_mem, htW⟩ := hbasis.mem_nhds_iff.mp (hW_open.mem_nhds hpW)
  obtain ⟨hS_fin, hS_sub⟩ := hS_mem
  suffices h : ∃ (n : ℕ) (D : Fin n → Σ U : X.Opens, Γ(X, U) × ℝ × ℝ) (A : X.Opens),
      p.point ∈ A ∧
      (∀ i, p.point ∈ (D i).1 ∧ (D i).2.2.1 < X.evalNorm K (D i).1 (D i).2.1 p ∧
        X.evalNorm K (D i).1 (D i).2.1 p < (D i).2.2.2) ∧
      ∀ q : X.BerkovichAnalytification K, q.point ∈ A →
        (∀ i, q.point ∈ (D i).1 ∧ (D i).2.2.1 < X.evalNorm K (D i).1 (D i).2.1 q ∧
          X.evalNorm K (D i).1 (D i).2.1 q < (D i).2.2.2) → q ∈ ⋂₀ S by
    obtain ⟨n, D, A, hpA, hpi, hsub⟩ := h
    exact ⟨n, fun i ↦ (D i).1, fun i ↦ (D i).2.1, fun i ↦ (D i).2.2.1, fun i ↦ (D i).2.2.2,
      A, hpA, hpi, fun q hqA hqi ↦ htW (hsub q hqA hqi)⟩
  clear htW hW_open hbasis
  revert hp_mem hS_sub
  induction S, hS_fin using Set.Finite.induction_on with
  | empty =>
    intro _ _
    exact ⟨0, Fin.elim0, ⊤, trivial, fun i ↦ i.elim0, fun _ _ _ _ hs ↦ False.elim hs⟩
  | @insert s S _ _ ih =>
    intro hp_mem hS_sub
    have hps : p ∈ s := Set.mem_sInter.mp hp_mem s (Set.mem_insert s S)
    have hpS : p ∈ ⋂₀ S := Set.mem_sInter.mpr fun u hu ↦
      Set.mem_sInter.mp hp_mem u (Set.mem_insert_of_mem s hu)
    have hsubS : S ⊆ Scheme.berkovichSubbasis K X := fun u hu ↦ hS_sub (Set.mem_insert_of_mem s hu)
    obtain ⟨n, D, A, hpA, hpi, hqS⟩ := ih hpS hsubS
    rcases hS_sub (Set.mem_insert s S) with ⟨U₀, rfl⟩ | ⟨U₀, f₀, V₀, hV₀, rfl⟩
    · refine ⟨n, D, A ⊓ U₀, ⟨hpA, hps⟩, hpi, fun q hq hqi u hu ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hu with rfl | huS
      · exact hq.2
      · exact hqS q hq.1 hqi u huS
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV₀ _ hps.2
      let lo₀ := X.evalNorm K U₀ f₀ p - ε
      let hi₀ := X.evalNorm K U₀ f₀ p + ε
      have hp_Ioo : lo₀ < X.evalNorm K U₀ f₀ p ∧ X.evalNorm K U₀ f₀ p < hi₀ := by
        dsimp only [lo₀, hi₀]; constructor <;> linarith
      have hIoo_sub : Set.Ioo lo₀ hi₀ ⊆ V₀ := by
        rw [← Real.ball_eq_Ioo]
        exact hball
      let d₀ : Σ U : X.Opens, Γ(X, U) × ℝ × ℝ := ⟨U₀, f₀, lo₀, hi₀⟩
      refine ⟨n + 1, Fin.cons d₀ D, A, hpA, fun i ↦ ?_, fun q hqA hqi u hu ↦ ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero, d₀]
          exact ⟨hps.1, hp_Ioo.1, hp_Ioo.2⟩
        · simp only [Fin.cons_succ]
          exact hpi j
      · rcases Set.mem_insert_iff.mp hu with rfl | huS
        · have hl := hqi 0
          simp only [Fin.cons_zero, d₀] at hl
          exact ⟨hl.1, hIoo_sub ⟨hl.2.1, hl.2.2⟩⟩
        · refine hqS q hqA (fun j ↦ ?_) u huS
          have hj := hqi j.succ
          simp only [Fin.cons_succ] at hj
          exact hj

/-- Any vertical curve `f : C ⟶ 𝒳` whose generic point maps to a special-fiber point `ξ` of
residue transcendence degree `0` over `κ` has `(ℒ · C) = 0`. -/
theorem intersectionNumber_eq_zero_of_trdeg_eq_zero {X 𝒳 C : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [C.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    [IsIntegral C]
    (f : C ⟶ 𝒳)
    (hf : f ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K))))
    (h0 : let ξ : 𝒳 := f (genericPoint C)
      have hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
          IsLocalRing.closedPoint (NormedField.valuationSubring K) := by
        change (f ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))) (genericPoint C) = _
        rw [hf, Scheme.Hom.comp_apply]
        have hpt : (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))
            (genericPoint C) = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
        rw [hpt]
        exact IsLocalRing.comap_closedPoint (IsLocalRing.residue _)
      (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
       Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
         (𝒳.residueField ξ)) = 0)
    (ℒ : InvertibleSheaf 𝒳) :
    LineBundleClass.intersectionNumber
      (IsLocalRing.ResidueField (NormedField.valuationSubring K)) f (LineBundleClass.mk ℒ) = 0 := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let ξ : 𝒳 := f (genericPoint C)
  have hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R := by
    change (f ≫ (𝒳 ↘ Spec (.of R))) (genericPoint C) = IsLocalRing.closedPoint R
    rw [hf, Scheme.Hom.comp_apply]
    have hpt : (C ↘ Spec (.of κ)) (genericPoint C) = IsLocalRing.closedPoint κ :=
      Subsingleton.elim _ _
    rw [hpt]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  obtain ⟨V, _, _, ιV, _, _, _, hgenV, hdimV⟩ :=
    let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
    exists_integral_specialFiber_component K 𝒳 hξ
  have htr0 : (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg κ (𝒳.residueField ξ)) = 0 := h0
  have hdimV0 : V.varietyDim κ = 0 := by
    have hcard : (V.varietyDim κ : Cardinal) = (0 : ℕ) := by
      rw [hdimV, htr0, Nat.cast_zero]
    exact Nat.cast_injective hcard
  have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hdimV0
  have hclosed_range : IsClosed (Set.range ιV) := ιV.isClosedEmbedding.isClosed_range
  have hξ_mem : ξ ∈ Set.range ιV := ⟨genericPoint V, hgenV⟩
  have hclosed_ξ : closure ({ξ} : Set 𝒳) = Set.range ιV := by
    apply subset_antisymm
    · exact hclosed_range.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξ_mem)
    · rintro _ ⟨v, rfl⟩
      rw [Subsingleton.elim v (genericPoint V), hgenV]
      exact subset_closure (Set.mem_singleton ξ)
  have hsub_ξ : Set.range ιV = {ξ} := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      rw [Subsingleton.elim v (genericPoint V), hgenV]
      exact rfl
    · rintro rfl
      exact hξ_mem
  have hsp_ξ : ∀ c : C, ξ ⤳ f c := fun c ↦ (genericPoint_specializes c).map f.continuous
  have hconst : ∀ c : C, f c = ξ := fun c ↦ by
    have hmem : f c ∈ closure ({ξ} : Set 𝒳) := specializes_iff_mem_closure.mp (hsp_ξ c)
    rw [hclosed_ξ, hsub_ξ, Set.mem_singleton_iff] at hmem
    exact hmem
  let Z : TopologicalSpace.Closeds 𝒳 := ⟨closure {ξ}, isClosed_closure⟩
  let I : 𝒳.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hle_ker : I.subschemeι.ker ≤ f.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset f ?_
    rintro _ ⟨c, rfl⟩
    rw [hconst c]
    exact subset_closure (Set.mem_singleton ξ)
  let f' : C ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι f hle_ker
  have hf'_comp : f' ≫ I.subschemeι = f := IsClosedImmersion.lift_fac I.subschemeι f hle_ker
  have hsubI : Subsingleton I.subscheme := by
    refine ⟨fun a b ↦ I.subschemeι.isClosedEmbedding.injective ?_⟩
    have ha : I.subschemeι a ∈ closure ({ξ} : Set 𝒳) := by
      have : I.subschemeι a ∈ Set.range I.subschemeι := ⟨a, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    have hb : I.subschemeι b ∈ closure ({ξ} : Set 𝒳) := by
      have : I.subschemeι b ∈ Set.range I.subschemeι := ⟨b, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    rw [hclosed_ξ, hsub_ξ, Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  let t₀ : I.subscheme := genericPoint I.subscheme
  have ht₀ : ∀ y : I.subscheme, y ⤳ t₀ := fun y ↦ by rw [Subsingleton.elim y t₀]
  exact LineBundleClass.intersectionNumber_eq_zero_of_eq_comp κ f f' I.subschemeι
    hf'_comp.symm ht₀ (LineBundleClass.mk ℒ)

/-- On a proper variety `X` over `K` with compact Berkovich analytification, for any point `p` in
an open set `W`, there exists a `ℤ`-model function `ψ ∈ zModelFunctions K X` with `ψ p > 0`
and `{q | 0 ≤ ψ q} ⊆ W`. -/
theorem exists_zModelFunction_pos_support_subset {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    {p : X.BerkovichAnalytification K} {W : Set (X.BerkovichAnalytification K)}
    (hW_open : IsOpen W) (hpW : p ∈ W) :
    ∃ ψ ∈ zModelFunctions K X, 0 < ψ p ∧ ∀ q : X.BerkovichAnalytification K, 0 ≤ ψ q → q ∈ W := by
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  obtain ⟨χ, hχp, hχW, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := p)) hW_open.isClosed_compl
    (Set.disjoint_singleton_left.mpr fun h ↦ h hpW)
  let f₀ : C(X.BerkovichAnalytification K, ℝ) :=
    ContinuousMap.const (X.BerkovichAnalytification K) (1 : ℝ) - χ -
      ContinuousMap.const (X.BerkovichAnalytification K) (1 / 2 : ℝ)
  have hf₀_p : f₀ p = 1 / 2 := by
    have hp0 : χ p = 0 := hχp (Set.mem_singleton p)
    simp only [f₀, ContinuousMap.sub_apply, ContinuousMap.const_apply, hp0]
    norm_num
  have hf₀_compl : ∀ q, q ∉ W → f₀ q = -(1 / 2) := by
    intro q hqW
    have hq1 : χ q = 1 := hχW hqW
    simp only [f₀, ContinuousMap.sub_apply, ContinuousMap.const_apply, hq1]
    norm_num
  obtain ⟨g, hball, hg_mem⟩ :=
    Metric.dense_iff.mp (gubler_model_function_density_proof K X) f₀ (1 / 4) (by norm_num)
  have hdist : ‖f₀ - g‖ < 1 / 4 := by
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hball
  obtain ⟨k, hk_pos, hkg⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hg_mem
  refine ⟨k • g, hkg, ?_, fun q hq_nonneg ↦ ?_⟩
  · have hgp : |f₀ p - g p| < 1 / 4 := by
      simpa [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        ((f₀ - g).norm_coe_le_norm p).trans_lt hdist
    have hgp2 : f₀ p - g p < (1 / 4 : ℝ) := (abs_lt.mp hgp).2
    have hfp : f₀ p = 1 / 2 := hf₀_p
    have hgp_pos : 0 < g p := by linarith
    simpa [ContinuousMap.smul_apply, nsmul_eq_mul] using mul_pos (Nat.cast_pos.mpr hk_pos) hgp_pos
  · by_contra hqW
    have hgq_neg : g q < 0 := by
      have hqg : |f₀ q - g q| < 1 / 4 := by
        simpa [Real.norm_eq_abs, ContinuousMap.sub_apply] using
          ((f₀ - g).norm_coe_le_norm q).trans_lt hdist
      have hqg1 : -(1 / 4 : ℝ) < f₀ q - g q := (abs_lt.mp hqg).1
      have hfq : f₀ q = -(1 / 2) := hf₀_compl q hqW
      linarith
    have hkg_neg : (k • g) q < 0 := by
      simpa [ContinuousMap.smul_apply, nsmul_eq_mul] using
        mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hk_pos) hgq_neg
    exact absurd hq_nonneg hkg_neg.not_ge

private lemma comap_sup_modelUniformizer_pow_eq_top' {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ϖ : NormedField.valuationSubring K) (hϖ0 : (ϖ : K) ≠ 0) (N : ℕ)
    (ℐ₀ : 𝒳.IdealSheafData) :
    (ℐ₀ ⊔ Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).comap j = ⊤ := by
  refine top_unique ?_
  have hle : (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).comap j ≤
      (ℐ₀ ⊔ Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).comap j :=
    Scheme.IdealSheafData.comap_mono j le_sup_right
  refine le_trans ?_ hle
  rw [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
  have hunit : IsUnit (j.appTop (modelUniformizerTop 𝒳 ϖ ^ N)) := by
    rw [map_pow]
    refine IsUnit.pow N ?_
    have h1 : j.appTop (modelUniformizerTop 𝒳 ϖ) =
        (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (ϖ : K)) := by
      have h := app_modelUniformizer h𝒳 ϖ ⊤
      rw [modelUniformizer_top] at h
      exact h.trans (by
        change (X.presheaf.map (𝟙 (op (⊤ : X.Opens)))) _ = _
        rw [X.presheaf.map_id]; rfl)
    rw [h1]
    exact IsUnit.map (X ↘ Spec (.of K)).appTop.hom
      (IsUnit.map (Scheme.ΓSpecIso (.of K)).inv.hom (isUnit_iff_ne_zero.mpr hϖ0))
  have htop : Ideal.span {j.appTop (modelUniformizerTop 𝒳 ϖ ^ N)} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr hunit
  rw [htop]
  exact le_of_eq (by ext U : 2; simp [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top])

private lemma ideal_ofIdealTop_modelUniformizer_pow' {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) (N : ℕ) (U : 𝒳.affineOpens) :
    (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).ideal U =
      Ideal.span {modelUniformizer 𝒳 ϖ U.1 ^ N} := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  simp only [map_pow, map_modelUniformizerTop]

/-- Given a proper flat model `(𝒳, j)` of `X` and an open Berkovich neighborhood `W ∋ p`, there
is a dominating integral proper flat model `(𝒳', j')` over `𝒳` and an affine open `𝒰 ⊆ 𝒳'` such
that `reductionCenter h𝒳' p ∈ 𝒰` and every point `q` reducing into `𝒰` lies in `W`. -/
theorem exists_model_affine_nhds_subset {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {p : X.BerkovichAnalytification K} {W : Set (X.BerkovichAnalytification K)}
    (hW_open : IsOpen W) (hpW : p ∈ W) :
    ∃ (𝒳' : Scheme.{u}) (_ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳') (j' : X ⟶ 𝒳') (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
      (π : 𝒳' ⟶ 𝒳) (_ : IsProper π)
      (_ : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)))
      (_ : j' ≫ π = j) (𝒰 : 𝒳'.affineOpens),
      reductionCenter h𝒳' p ∈ 𝒰.1 ∧
      ∀ q : X.BerkovichAnalytification K, reductionCenter h𝒳' q ∈ 𝒰.1 → q ∈ W := by
  classical
  obtain ⟨ψ, hψ_mem, hψ_p, hψ_W⟩ := exists_zModelFunction_pos_support_subset hW_open hpW
  obtain ⟨𝒳_ψ, hOv_ψ, j_ψ, h𝒳_ψ, ℒ_ψ, e_ψ, hind_ψ⟩ :=
    (isAlgebraicModelMetric_iff K _).mp ((mem_zModelFunctions_iff K).mp hψ_mem)
  let 𝒳s : Bool → Scheme.{u} := fun b ↦
    match b with
    | true => 𝒳
    | false => 𝒳_ψ
  let hOvs : ∀ b, Scheme.Over (𝒳s b) (Spec (.of (NormedField.valuationSubring K))) := fun b ↦
    match b with
    | true => inferInstance
    | false => hOv_ψ
  let js : ∀ b, X ⟶ 𝒳s b := fun b ↦
    match b with
    | true => j
    | false => j_ψ
  have h𝒳s : ∀ b, @IsProperFlatModelOver K _ _ X _ (𝒳s b) (hOvs b) (js b) := fun b ↦
    match b with
    | true => h𝒳
    | false => h𝒳_ψ
  obtain ⟨𝒳₁, _, _, j₁, h𝒳₁, πb, hπb_prop, hπb_over, hj₁_πb⟩ :=
    exists_common_integral_model K 𝒳s hOvs js h𝒳s
  let π_𝒳 : 𝒳₁ ⟶ 𝒳 := πb true
  let π_ψ : 𝒳₁ ⟶ 𝒳_ψ := πb false
  have hπ_𝒳_prop : IsProper π_𝒳 := hπb_prop true
  have hπ_𝒳_over : π_𝒳 ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)) := hπb_over true
  have hj₁π_𝒳 : j₁ ≫ π_𝒳 = j := hj₁_πb true
  let _ : Scheme.Over 𝒳_ψ (Spec (.of (NormedField.valuationSubring K))) := hOv_ψ
  have hπ_ψ_over : π_ψ ≫ (𝒳_ψ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)) := hπb_over false
  have hj₁π_ψ : j₁ ≫ π_ψ = j_ψ := hj₁_πb false
  let ℒ_ψ1 : InvertibleSheaf 𝒳₁ := (InvertibleSheaf.pullback π_ψ).obj ℒ_ψ
  obtain ⟨e_ψ1, hind_ψ1⟩ := IsInducedByModel.pullback_model h𝒳₁ π_ψ hj₁π_ψ hπ_ψ_over hind_ψ
  obtain ⟨U_t, t, hpUt⟩ :=
    Scheme.Modules.exists_mem_trivialization ℒ_ψ1.obj (reductionCenter h𝒳₁ p)
  obtain ⟨_, ⟨𝒱_op, h𝒱_aff, rfl⟩, hp𝒱, h𝒱Ut⟩ :=
    𝒳₁.isBasis_affineOpens.exists_subset_of_mem_open hpUt U_t.isOpen
  let 𝒱 : 𝒳₁.affineOpens := ⟨𝒱_op, h𝒱_aff⟩
  let σ : Γ(ℒ_ψ1.obj, 𝒱.1) :=
    ℒ_ψ1.obj.presheaf.map (homOfLE (show 𝒱.1 ≤ U_t from h𝒱Ut)).op
      (Scheme.Modules.trivializationGenerator ℒ_ψ1.obj t)
  have hσ_nv : 𝒱.1 ≤ ℒ_ψ1.obj.nonvanishingLocus σ := by
    dsimp only [σ]
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl (show 𝒱.1 ≤ U_t from h𝒱Ut)
  let s_X : Γ((InvertibleSheaf.trivial X).obj, j₁ ⁻¹ᵁ 𝒱.1) :=
    e_ψ1.hom.hom.app (j₁ ⁻¹ᵁ 𝒱.1) (j₁.pullbackSections ℒ_ψ1.obj 𝒱.1 σ)
  let u : Γ(X, j₁ ⁻¹ᵁ 𝒱.1) :=
    (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j₁ ⁻¹ᵁ 𝒱.1) s_X
  have hs_X_nv : j₁ ⁻¹ᵁ 𝒱.1 ≤ (InvertibleSheaf.trivial X).obj.nonvanishingLocus s_X := by
    let eMod : (Scheme.Modules.pullback j₁).obj ℒ_ψ1.obj ≅ (InvertibleSheaf.trivial X).obj :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e_ψ1
    change j₁ ⁻¹ᵁ 𝒱.1 ≤ (InvertibleSheaf.trivial X).obj.nonvanishingLocus
      (eMod.hom.app (j₁ ⁻¹ᵁ 𝒱.1) (j₁.pullbackSections ℒ_ψ1.obj 𝒱.1 σ))
    rw [Scheme.Modules.nonvanishingLocus_hom_app eMod]
    exact fun z hz ↦ mem_nonvanishingLocus_pullbackSections_of_mem j₁ ℒ_ψ1 σ (hσ_nv hz)
  have hu_nv : j₁ ⁻¹ᵁ 𝒱.1 ≤ (𝟙_ X.Modules).nonvanishingLocus u := by
    change j₁ ⁻¹ᵁ 𝒱.1 ≤ (𝟙_ X.Modules).nonvanishingLocus
      ((InvertibleSheaf.trivialObjIsoUnit X).hom.app (j₁ ⁻¹ᵁ 𝒱.1) s_X)
    rw [Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X)]
    exact hs_X_nv
  obtain ⟨u_inv, hu_inv⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (show j₁ ⁻¹ᵁ 𝒱.1 ≤ (𝟙_ X.Modules).nonvanishingLocus
      (show Γ(𝟙_ X.Modules, j₁ ⁻¹ᵁ 𝒱.1) from u) from hu_nv)
    (show Γ(𝟙_ X.Modules, j₁ ⁻¹ᵁ 𝒱.1) from (1 : Γ(X, j₁ ⁻¹ᵁ 𝒱.1)))
  have hu_inv' : u_inv * u = 1 := hu_inv
  have hu_inv_eval : ∀ q : X.BerkovichAnalytification K, reductionCenter h𝒳₁ q ∈ 𝒱.1 →
      X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) u_inv q = Real.exp (-ψ q) := by
    intro q hq𝒱
    have hnorm1 : ((ContinuousMetric.trivialMetric K X).twist ψ).norm
        (j₁ ⁻¹ᵁ 𝒱.1) s_X q = 1 :=
      (isInducedByModel_iff h𝒳₁ ℒ_ψ1 e_ψ1 _).mp hind_ψ1 q 𝒱.1 σ (hσ_nv hq𝒱)
    rw [ContinuousMetric.twist_norm] at hnorm1
    change Real.exp (-ψ q) * X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) u q = 1 at hnorm1
    have hmul : X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) u_inv q *
        X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) u q = 1 := by
      rw [← X.evalNorm_mul, hu_inv', X.evalNorm_one (mem_of_reductionCenter_mem h𝒳₁ hq𝒱)]
    have hu_pos : 0 < X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) u q := by
      by_contra! hle
      have h0' : X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) u q = 0 :=
        le_antisymm hle (X.evalNorm_nonneg _ _ _)
      rw [h0', mul_zero] at hmul
      exact zero_ne_one hmul
    nlinarith [Real.exp_pos (-ψ q)]
  obtain ⟨ϖ, hϖ0, hϖ1, _⟩ := exists_pseudoUniformizer K
  obtain ⟨n, g, hg⟩ := exists_mul_pow_eq_model_app h𝒳₁ ϖ 𝒱 u_inv
  have hgp_lt : X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) (j₁.app 𝒱.1 g) p < ‖(ϖ : K)‖ ^ n := by
    rw [hg, X.evalNorm_mul, evalNorm_pow _ _ _ (mem_of_reductionCenter_mem h𝒳₁ hp𝒱),
      evalNorm_modelUniformizer h𝒳₁ ϖ 𝒱.1 (mem_of_reductionCenter_mem h𝒳₁ hp𝒱),
      hu_inv_eval p hp𝒱]
    have hpow_pos : 0 < ‖(ϖ : K)‖ ^ n := pow_pos (norm_pos_iff.mpr hϖ0) n
    have hexp_lt : Real.exp (-ψ p) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hψ_p)
    exact mul_lt_of_lt_one_right hpow_pos hexp_lt
  have : IsProper (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳₁.isProper_model
  have : IsSeparated (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) := inferInstance
  have : CompactSpace 𝒳₁ :=
    QuasiCompact.compactSpace_of_compactSpace
      (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
  have hinf : ∀ U V : 𝒳₁.affineOpens, IsAffineOpen (U.1 ⊓ V.1) := fun U V ↦
    (isAffineOpen_inter_and_exists_sum_mul
      (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) U.2 V.2).1
  let ϖn := modelUniformizer 𝒳₁ ϖ 𝒱.1 ^ n
  let I₀ : Ideal Γ(𝒳₁, 𝒱.1) := Ideal.span {g, ϖn}
  have : IsAffineHom 𝒱.1.ι := isAffineHom_ι_of_forall_inf hinf 𝒱
  let 𝒥 : 𝒳₁.IdealSheafData :=
    (Scheme.IdealSheafData.ofIdealTop (I₀.map 𝒱.1.topIso.inv.hom)).map 𝒱.1.ι
  have h𝒥𝒱 : 𝒥.ideal 𝒱 = I₀ := by
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map]
    let e_top : Γ(𝒱.1.toScheme, 𝒱.1.ι ⁻¹ᵁ 𝒱.1) ≅ Γ(𝒱.1.toScheme, ⊤) :=
      𝒱.1.toScheme.presheaf.mapIso (eqToIso 𝒱.1.ι_preimage_self.symm).op
    have hcomp : 𝒱.1.ι.app 𝒱.1 ≫ e_top.hom = 𝒱.1.topIso.inv := by
      have h1 : 𝒱.1.ι.app 𝒱.1 ≫ e_top.hom =
          𝒱.1.ι.appLE 𝒱.1 ⊤ 𝒱.1.ι_preimage_self.ge := by
        rw [Scheme.Hom.appLE]; congr 1
      rw [h1, Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      exact congrArg 𝒳₁.presheaf.map (Subsingleton.elim _ _)
    have hι : 𝒱.1.ι.app 𝒱.1 = 𝒱.1.topIso.inv ≫ e_top.inv := by
      rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have heinv : 𝒱.1.toScheme.presheaf.map (homOfLE (le_top : 𝒱.1.ι ⁻¹ᵁ 𝒱.1 ≤ ⊤)).op =
        e_top.inv := by
      dsimp only [e_top]; rw [Functor.mapIso_inv]
      exact congrArg 𝒱.1.toScheme.presheaf.map (Subsingleton.elim _ _)
    rw [← CommRingCat.hom_comp, heinv, hι]
    exact Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (𝒱.1.topIso.inv ≫ e_top.inv))
  let S : Finset Γ(𝒳₁, 𝒱.1) := {g, ϖn}
  have hI₀_fg : I₀.FG := ⟨S, by simp [I₀, S]⟩
  obtain ⟨ℐ₀, hℐ₀_fg, _, hℐ₀_𝒱⟩ :=
    exists_fg_idealSheaf_le_and_ideal_eq hinf 𝒥 𝒱 I₀ hI₀_fg (le_of_eq h𝒥𝒱.symm)
  let ℐ : 𝒳₁.IdealSheafData :=
    ℐ₀ ⊔ Scheme.IdealSheafData.ofIdealTop (Ideal.span {modelUniformizerTop 𝒳₁ ϖ ^ n})
  have hℐ_fg : ∀ U : 𝒳₁.affineOpens, (ℐ.ideal U).FG := fun U ↦ by
    change (ℐ₀.ideal U ⊔ _).FG
    rw [ideal_ofIdealTop_modelUniformizer_pow' ϖ n U]
    exact Submodule.FG.sup (hℐ₀_fg U) ⟨{modelUniformizer 𝒳₁ ϖ U.1 ^ n}, by simp⟩
  have hℐ_gen : ℐ.comap j₁ = ⊤ := comap_sup_modelUniformizer_pow_eq_top' h𝒳₁ ϖ hϖ0 n ℐ₀
  let 𝒳' := ℐ.blowup
  let π₁ : 𝒳' ⟶ 𝒳₁ := ℐ.blowupToBase
  let _ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))) :=
    ⟨π₁ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))⟩
  obtain ⟨j', hj'π₁, h𝒳'⟩ := isProperFlatModelOver_blowup h𝒳₁ ℐ hℐ_fg hℐ_gen
  have hℐ_ne : ℐ ≠ ⊥ := by
    intro h0
    have htop := hℐ_gen
    rw [h0, Scheme.IdealSheafData.comap_bot] at htop
    have : Nonempty X := inferInstance
    obtain ⟨x⟩ := this
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open trivial
      (⊤ : X.Opens).isOpen
    have h1 : (1 : Γ(X, U)) ∈ (⊥ : X.IdealSheafData).ideal ⟨U, hU⟩ := by
      rw [htop]; trivial
    have h10 : (1 : Γ(X, U)) = 0 := Ideal.mem_bot.mp h1
    have hgerm := congrArg (X.presheaf.germ U x hxU) h10
    rw [map_one, map_zero] at hgerm
    exact one_ne_zero hgerm
  have _ : IsIntegral 𝒳' := isIntegral_blowup hℐ_ne
  have _ : IsProper π₁ := ℐ.isProper_blowupToBase hℐ_fg
  have hSpan : Ideal.span (S : Set Γ(𝒳₁, 𝒱.1)) = ℐ.ideal 𝒱 := by
    change Ideal.span (S : Set Γ(𝒳₁, 𝒱.1)) = ℐ₀.ideal 𝒱 ⊔ _
    rw [hℐ₀_𝒱, ideal_ofIdealTop_modelUniformizer_pow' ϖ n 𝒱]
    have hsub : Ideal.span {ϖn} ≤ I₀ :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp [ϖn])))
    rw [sup_eq_left.mpr hsub]
    simp [I₀, S, ϖn]
  have haS : ϖn ∈ S := by simp [S]
  have ha_pos : 0 < X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) (j₁.app 𝒱.1 ϖn) p := by
    dsimp only [ϖn]
    rw [map_pow, evalNorm_pow _ _ _ (mem_of_reductionCenter_mem h𝒳₁ hp𝒱),
      evalNorm_modelUniformizer h𝒳₁ ϖ 𝒱.1 (mem_of_reductionCenter_mem h𝒳₁ hp𝒱)]
    exact pow_pos (norm_pos_iff.mpr hϖ0) n
  have ha_max : ∀ r ∈ S, X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) (j₁.app 𝒱.1 r) p ≤
      X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) (j₁.app 𝒱.1 ϖn) p := by
    intro r hr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · refine hgp_lt.le.trans_eq ?_
      dsimp only [ϖn]
      rw [map_pow, evalNorm_pow _ _ _ (mem_of_reductionCenter_mem h𝒳₁ hp𝒱),
        evalNorm_modelUniformizer h𝒳₁ ϖ 𝒱.1 (mem_of_reductionCenter_mem h𝒳₁ hp𝒱)]
    · exact le_rfl
  obtain ⟨𝒰_good, h𝒰_aff, h𝒰_le, hred_good, hℰ_good, _⟩ :=
    exists_reductionLift_blowup_chart h𝒳₁ ℐ hℐ_gen rfl hj'π₁ h𝒳' p 𝒱 hp𝒱 S hSpan haS
      ha_max ha_pos
  have hg_mem_comap : π₁.appLE 𝒱.1 𝒰_good h𝒰_le g ∈
      (ℐ.comap π₁).ideal ⟨𝒰_good, h𝒰_aff⟩ := by
    have hcomap_eq :=
      Scheme.IdealSheafData.ideal_comap_of_le ℐ π₁ 𝒱 ⟨𝒰_good, h𝒰_aff⟩ h𝒰_le
    rw [hcomap_eq]
    have hgℐ : g ∈ ℐ.ideal 𝒱 := by rw [← hSpan]; exact Ideal.subset_span (by simp [S])
    exact Ideal.mem_map_of_mem _ hgℐ
  rw [hℰ_good, Ideal.mem_span_singleton] at hg_mem_comap
  obtain ⟨h_good, hh_good⟩ := hg_mem_comap
  refine ⟨𝒳', inferInstance, inferInstance, j', h𝒳', π₁ ≫ π_𝒳, inferInstance, ?_, ?_,
    ⟨𝒰_good, h𝒰_aff⟩, hred_good, fun q hq_good ↦ ?_⟩
  · rw [Category.assoc, hπ_𝒳_over]; rfl
  · rw [← Category.assoc, hj'π₁, hj₁π_𝒳]
  · have hq𝒱 : reductionCenter h𝒳₁ q ∈ 𝒱.1 := by
      have hrc := reductionCenter_comp_of_morphism h𝒳₁ h𝒳' π₁ hj'π₁ rfl q
      rw [← hrc]
      exact h𝒰_le hq_good
    have hle_j : j' ⁻¹ᵁ 𝒰_good ≤ j₁ ⁻¹ᵁ 𝒱.1 := by
      rw [← hj'π₁, Scheme.Hom.comp_preimage]
      exact Set.preimage_mono h𝒰_le
    have hj'_pull : ∀ r : Γ(𝒳₁, 𝒱.1),
        j'.app 𝒰_good (π₁.appLE 𝒱.1 𝒰_good h𝒰_le r) =
          X.presheaf.map (homOfLE hle_j).op (j₁.app 𝒱.1 r) := by
      intro r
      have h1 : π₁.appLE 𝒱.1 𝒰_good h𝒰_le ≫ j'.app 𝒰_good =
          (j' ≫ π₁).appLE 𝒱.1 (j' ⁻¹ᵁ 𝒰_good)
            (by rw [Scheme.Hom.comp_preimage]; exact Set.preimage_mono h𝒰_le) := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      have h2 : (j' ≫ π₁).appLE 𝒱.1 (j' ⁻¹ᵁ 𝒰_good)
          (by rw [Scheme.Hom.comp_preimage]; exact Set.preimage_mono h𝒰_le) =
          j₁.appLE 𝒱.1 (j' ⁻¹ᵁ 𝒰_good) hle_j := by
        subst hj'π₁; rfl
      exact ConcreteCategory.congr_hom (h1.trans h2) r
    have hpull_eq :
        X.presheaf.map (homOfLE hle_j).op (j₁.app 𝒱.1 g) =
          X.presheaf.map (homOfLE hle_j).op (j₁.app 𝒱.1 ϖn) * j'.app 𝒰_good h_good := by
      rw [← hj'_pull g, ← hj'_pull ϖn, hh_good, map_mul]
    have hq_j' : q.point ∈ j' ⁻¹ᵁ 𝒰_good := mem_of_reductionCenter_mem h𝒳' hq_good
    have hnorm_le : X.evalNorm K (j' ⁻¹ᵁ 𝒰_good) (j'.app 𝒰_good h_good) q ≤ 1 :=
      evalNorm_pullback_le_one_of_reductionCenter_mem h𝒳' q h_good hq_good
    have hnorm_eq :
        X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) (j₁.app 𝒱.1 g) q =
          ‖(ϖ : K)‖ ^ n * X.evalNorm K (j' ⁻¹ᵁ 𝒰_good) (j'.app 𝒰_good h_good) q := by
      rw [← X.evalNorm_res hle_j (j₁.app 𝒱.1 g) hq_j', hpull_eq, X.evalNorm_mul,
        X.evalNorm_res hle_j (j₁.app 𝒱.1 ϖn) hq_j']
      dsimp only [ϖn]
      rw [map_pow, evalNorm_pow _ _ _ (mem_of_reductionCenter_mem h𝒳₁ hq𝒱),
        evalNorm_modelUniformizer h𝒳₁ ϖ 𝒱.1 (mem_of_reductionCenter_mem h𝒳₁ hq𝒱)]
    have hLHS : X.evalNorm K (j₁ ⁻¹ᵁ 𝒱.1) (j₁.app 𝒱.1 g) q =
        ‖(ϖ : K)‖ ^ n * Real.exp (-ψ q) := by
      rw [hg, X.evalNorm_mul, evalNorm_pow _ _ _ (mem_of_reductionCenter_mem h𝒳₁ hq𝒱),
        evalNorm_modelUniformizer h𝒳₁ ϖ 𝒱.1 (mem_of_reductionCenter_mem h𝒳₁ hq𝒱),
        hu_inv_eval q hq𝒱]
    have hpow_pos : 0 < ‖(ϖ : K)‖ ^ n := pow_pos (norm_pos_iff.mpr hϖ0) n
    have hexp_le : Real.exp (-ψ q) ≤ 1 := by
      nlinarith
    have hψ_nonneg : 0 ≤ ψ q := by
      linarith [Real.exp_le_one_iff.mp hexp_le]
    exact hψ_W q hψ_nonneg

end LocalNefCurve

end AlgebraicGeometry
