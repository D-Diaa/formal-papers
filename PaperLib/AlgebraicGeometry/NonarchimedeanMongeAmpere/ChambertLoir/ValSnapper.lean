module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValEuler
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperInvariant

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.Modules.Pullback.Affine
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Valuation Snapper Alternating Sums

Defines `valSnapperSheaf K 𝒳 n 𝒢 ht ℒs`, the alternating sum of `valChi K 𝒳` of an
`R`-torsion coherent sheaf `𝒢` twisted by invertible sheaves on a projective flat
`Spec K°`-scheme `𝒳`, and proves symmetry, congruence, vanishing on zero sheaves,
first-difference recursion, short-exact additivity, and `valSnapperSheaf_quotient_smul`. -/

public section

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open AlgebraicGeometry.ValEuler
open scoped BigOperators

namespace AlgebraicGeometry.ValSnapper

lemma isCoherent_tensor_invertible_proj {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [𝒳.IsProjectiveOver R]
    [Flat (𝒳 ↘ Spec (.of R))] (L : InvertibleSheaf 𝒳) (𝒢 : 𝒳.Modules)
    [𝒢.IsCoherent] : (L.obj ⊗ 𝒢).IsCoherent := by
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : L.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := L.obj)
  exact inferInstance

lemma isSeparated_terminal_of_isProjectiveOver {R : Type u} [CommRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [𝒳.IsProjectiveOver R] :
    IsSeparated (terminal.from 𝒳) := by
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  rw [← Limits.terminal.comp_from (𝒳 ↘ Spec (.of R))]
  exact inferInstanceAs (IsSeparated ((𝒳 ↘ Spec (.of R)) ≫ terminal.from (Spec (.of R))))

/-- Valuation Euler characteristic `valChi K 𝒳 (L ⊗ 𝒢)` descended to
`LineBundleClass 𝒳`. -/
noncomputable def valChiTensorClass (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢) :
    LineBundleClass 𝒳 → ℝ :=
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  LineBundleClass.lift
    (fun L ↦
      have _ : (L.obj ⊗ 𝒢).IsCoherent := isCoherent_tensor_invertible_proj (R := R) L 𝒢
      valChi K 𝒳 (L.obj ⊗ 𝒢)
        (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat (L.obj ⊗ 𝒢) q)
        (isBaseTorsion_tensor_invertible L ht))
    (fun _ _ h ↦ by
      obtain ⟨e⟩ := h
      exact valChi_congr_iso K 𝒳 (whiskerRightIso e 𝒢) _ _ _ _)

/-- Evaluating `valChiTensorClass` on the class of an invertible sheaf `L`. -/
@[simp]
theorem valChiTensorClass_mk (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (L : InvertibleSheaf 𝒳) :
    valChiTensorClass K 𝒳 𝒢 ht (LineBundleClass.mk L) =
      let R := NormedField.valuationSubring K
      have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
      have _ : CompactSpace 𝒳 :=
        QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
      have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
      have _ : (L.obj ⊗ 𝒢).IsCoherent := isCoherent_tensor_invertible_proj (R := R) L 𝒢
      valChi K 𝒳 (L.obj ⊗ 𝒢)
        (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat (L.obj ⊗ 𝒢) q)
        (isBaseTorsion_tensor_invertible L ht) :=
  LineBundleClass.lift_mk L

/-- The valuation Snapper alternating sum of an `R`-torsion coherent sheaf `𝒢` on a projective
flat `Spec K°`-scheme `𝒳` against `n` invertible sheaves `ℒs`:
`∑_{S ⊆ Fin n} (-1)^{|S|} valChi K 𝒳 ((∏_{i ∈ S} [ℒ_i]^{-1}) ⊗ 𝒢)`. -/
noncomputable def valSnapperSheaf (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (ℒs : Fin n → InvertibleSheaf 𝒳) : ℝ :=
  ∑ S : Finset (Fin n), (-1 : ℝ) ^ S.card *
    valChiTensorClass K 𝒳 𝒢 ht (∏ i ∈ S, (LineBundleClass.mk (ℒs i))⁻¹)

/-- Definitional unfolding of `valSnapperSheaf`. -/
theorem valSnapperSheaf_def (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 n 𝒢 ht ℒs =
      ∑ S : Finset (Fin n), (-1 : ℝ) ^ S.card *
        valChiTensorClass K 𝒳 𝒢 ht (∏ i ∈ S, (LineBundleClass.mk (ℒs i))⁻¹) := by rfl

/-- `valSnapperSheaf` is symmetric under permutations of the `n` invertible sheaves. -/
theorem valSnapperSheaf_perm (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {n : ℕ} (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (σ : Equiv.Perm (Fin n)) (ℒs : Fin n → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 n 𝒢 ht (ℒs ∘ σ) = valSnapperSheaf K 𝒳 n 𝒢 ht ℒs := by
  simp only [valSnapperSheaf_def]
  let e : Finset (Fin n) ≃ Finset (Fin n) := Equiv.finsetCongr σ
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : (e S).card = S.card := Finset.card_map σ.toEmbedding
  have hprod : ∏ i ∈ e S, (LineBundleClass.mk (ℒs i))⁻¹ =
      ∏ i ∈ S, (LineBundleClass.mk ((ℒs ∘ σ) i))⁻¹ := by
    change ∏ i ∈ S.map σ.toEmbedding, _ = _
    rw [Finset.prod_map]; rfl
  rw [hcard, hprod]

/-- `valSnapperSheaf` is invariant under isomorphism of the sheaf `𝒢`. -/
theorem valSnapperSheaf_congr_iso (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) {𝒢₁ 𝒢₂ : 𝒳.Modules} [𝒢₁.IsCoherent] [𝒢₂.IsCoherent]
    (e : 𝒢₁ ≅ 𝒢₂)
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢₁)
    (ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢₂)
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 n 𝒢₁ ht₁ ℒs = valSnapperSheaf K 𝒳 n 𝒢₂ ht₂ ℒs := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  rw [valSnapperSheaf_def, valSnapperSheaf_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨L, hL⟩ :=
    LineBundleClass.mk_surjective (∏ i ∈ S, (LineBundleClass.mk (ℒs i))⁻¹)
  rw [← hL, valChiTensorClass_mk, valChiTensorClass_mk]
  congr 1
  exact valChi_congr_iso K 𝒳 (whiskerLeftIso L.obj e) _ _ _ _

/-- Congruence in the invertible-sheaf tuple for `valSnapperSheaf` modulo `LineBundleClass`. -/
theorem valSnapperSheaf_congr_mk (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    {ℒs ℒs' : Fin n → InvertibleSheaf 𝒳}
    (h : ∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℒs' i)) :
    valSnapperSheaf K 𝒳 n 𝒢 ht ℒs' = valSnapperSheaf K 𝒳 n 𝒢 ht ℒs := by
  rw [valSnapperSheaf_def, valSnapperSheaf_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [h i]

/-- Congruence in the invertible-sheaf tuple for `valSnapperSheaf`. -/
theorem valSnapperSheaf_congr_Ls (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    {ℒs ℒs' : Fin n → InvertibleSheaf 𝒳} (e : ∀ i, ℒs i ≅ ℒs' i) :
    valSnapperSheaf K 𝒳 n 𝒢 ht ℒs' = valSnapperSheaf K 𝒳 n 𝒢 ht ℒs :=
  valSnapperSheaf_congr_mk K 𝒳 n 𝒢 ht fun i ↦ LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳).ι.mapIso (e i)⟩

/-- `valSnapperSheaf` vanishes on zero sheaves. -/
@[simp]
theorem valSnapperSheaf_isZero (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) {𝒢 : 𝒳.Modules} [𝒢.IsCoherent] (hz : IsZero 𝒢)
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 n 𝒢 ht ℒs = 0 := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  rw [valSnapperSheaf_def]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  obtain ⟨L, hL⟩ :=
    LineBundleClass.mk_surjective (∏ i ∈ S, (LineBundleClass.mk (ℒs i))⁻¹)
  rw [← hL, valChiTensorClass_mk]
  have hzL : IsZero (L.obj ⊗ 𝒢) := (MonoidalCategory.tensorLeft L.obj).map_isZero hz
  rw [valChi_isZero K 𝒳 hzL _ _, mul_zero]

/-- For `n = 0`, `valSnapperSheaf` reduces to `valChi`. -/
@[simp]
theorem valSnapperSheaf_zero (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (ℒs : Fin 0 → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 0 𝒢 ht ℒs =
      let R := NormedField.valuationSubring K
      have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
      have _ : CompactSpace 𝒳 :=
        QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
      have _ : IsSeparated (terminal.from 𝒳) :=
        isSeparated_terminal_of_isProjectiveOver (R := R)
      valChi K 𝒳 𝒢
        (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat 𝒢 q) ht := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S; simp [Finset.eq_empty_of_isEmpty]
  rw [valSnapperSheaf_def, huniv, Finset.sum_singleton]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty]
  rw [← LineBundleClass.mk_trivial, valChiTensorClass_mk]
  have e : (InvertibleSheaf.trivial 𝒳).obj ⊗ 𝒢 ≅ 𝒢 :=
    whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit 𝒳) 𝒢 ≪≫ λ_ 𝒢
  exact valChi_congr_iso K 𝒳 e _ _ _ _

/-- First-difference recursion splitting off `ℒs 0` from `valSnapperSheaf`. -/
theorem valSnapperSheaf_succ (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) (𝒢 : 𝒳.Modules) [𝒢.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (ℒs : Fin (n + 1) → InvertibleSheaf 𝒳) :
    have _ : ((InvertibleSheaf.dual (ℒs 0)).obj ⊗ 𝒢).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := NormedField.valuationSubring K)
        (InvertibleSheaf.dual (ℒs 0)) 𝒢
    valSnapperSheaf K 𝒳 (n + 1) 𝒢 ht ℒs =
      valSnapperSheaf K 𝒳 n 𝒢 ht (ℒs ∘ Fin.succ) -
        valSnapperSheaf K 𝒳 n ((InvertibleSheaf.dual (ℒs 0)).obj ⊗ 𝒢)
          (isBaseTorsion_tensor_invertible (InvertibleSheaf.dual (ℒs 0)) ht)
          (ℒs ∘ Fin.succ) := by
  classical
  dsimp only
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  simp only [valSnapperSheaf_def]
  let f : Finset (Fin (n + 1)) → ℝ := fun S ↦
    (-1 : ℝ) ^ S.card *
      valChiTensorClass K 𝒳 𝒢 ht (∏ i ∈ S, (LineBundleClass.mk (ℒs i))⁻¹)
  have hsplit : ∑ S : Finset (Fin (n + 1)), f S =
      (∑ S ∈ Finset.univ.filter
        (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∉ S), f S) +
      (∑ S ∈ Finset.univ.filter
        (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S), f S) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S) f).symm.trans (add_comm _ _)
  change ∑ S : Finset (Fin (n + 1)), f S = _
  rw [hsplit, sub_eq_add_neg]
  congr 1
  · refine (Finset.sum_bij (fun S _ ↦ S.map (Fin.succEmb n))
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun S₁ _ S₂ _ h ↦ Finset.map_injective (Fin.succEmb n) h)
      (fun T hT ↦ ?_) (fun S _ ↦ ?_)).symm
    · have h0 : (0 : Fin (n + 1)) ∉ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext j
      refine Fin.cases ?_ (fun i ↦ by simp) j
      simp [h0]
    · dsimp only [f]
      rw [Finset.card_map, Finset.prod_map]
      rfl
  · rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun S _ ↦ insert 0 (S.map (Fin.succEmb n)))
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
      (fun S₁ _ S₂ _ h ↦ ?_)
      (fun T hT ↦ ?_) (fun S _ ↦ ?_)).symm
    · apply Finset.map_injective (Fin.succEmb n)
      have h1 : (0 : Fin (n + 1)) ∉ S₁.map (Fin.succEmb n) := by simp
      have h2 : (0 : Fin (n + 1)) ∉ S₂.map (Fin.succEmb n) := by simp
      have heq := congrArg (fun U ↦ U.erase 0) h
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using heq
    · have h0 : (0 : Fin (n + 1)) ∈ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext j
      refine Fin.cases ?_ (fun i ↦ by simp) j
      simp [h0]
    · dsimp only [f]
      have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp
      rw [Finset.card_insert_of_notMem h0not, Finset.card_map, pow_succ,
        Finset.prod_insert h0not, Finset.prod_map]
      have _ : ((InvertibleSheaf.dual (ℒs 0)).obj ⊗ 𝒢).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) (InvertibleSheaf.dual (ℒs 0)) 𝒢
      have heul : valChiTensorClass K 𝒳 𝒢 ht
          ((LineBundleClass.mk (ℒs 0))⁻¹ *
            ∏ i ∈ S, (LineBundleClass.mk ((ℒs ∘ Fin.succ) i))⁻¹) =
          valChiTensorClass K 𝒳 ((InvertibleSheaf.dual (ℒs 0)).obj ⊗ 𝒢)
            (isBaseTorsion_tensor_invertible (InvertibleSheaf.dual (ℒs 0)) ht)
            (∏ i ∈ S, (LineBundleClass.mk ((ℒs ∘ Fin.succ) i))⁻¹) := by
        obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective
          (∏ i ∈ S, (LineBundleClass.mk ((ℒs ∘ Fin.succ) i))⁻¹)
        rw [← hL, valChiTensorClass_mk]
        have hmul : (LineBundleClass.mk (ℒs 0))⁻¹ * LineBundleClass.mk L =
            LineBundleClass.mk (L.tensorProduct (InvertibleSheaf.dual (ℒs 0))) := by
          rw [mul_comm, LineBundleClass.mk_tensorProduct, LineBundleClass.inv_mk]
        rw [hmul, valChiTensorClass_mk]
        have e : (L.tensorProduct (InvertibleSheaf.dual (ℒs 0))).obj ⊗ 𝒢 ≅
            L.obj ⊗ ((InvertibleSheaf.dual (ℒs 0)).obj ⊗ 𝒢) :=
          whiskerRightIso
            (InvertibleSheaf.tensorProductObjIso L (InvertibleSheaf.dual (ℒs 0))) 𝒢
            ≪≫ α_ L.obj (InvertibleSheaf.dual (ℒs 0)).obj 𝒢
        exact valChi_congr_iso K 𝒳 e _ _ _ _
      change -((-1 : ℝ) ^ S.card * _) =
        (-1 : ℝ) ^ S.card * -1 * valChiTensorClass K 𝒳 𝒢 ht
          ((LineBundleClass.mk (ℒs 0))⁻¹ *
            ∏ i ∈ S, (LineBundleClass.mk ((ℒs ∘ Fin.succ) i))⁻¹)
      rw [← heul]
      ring

/-- `valSnapperSheaf` is additive on short exact sequences of torsion coherent sheaves. -/
theorem valSnapperSheaf_add_of_shortExact (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) {S : ShortComplex 𝒳.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent]
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₁)
    (ht₃ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₃)
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    let ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₂ :=
      isBaseTorsion_of_shortExact hS ht₁ ht₃
    valSnapperSheaf K 𝒳 n S.X₂ ht₂ ℒs =
      valSnapperSheaf K 𝒳 n S.X₁ ht₁ ℒs + valSnapperSheaf K 𝒳 n S.X₃ ht₃ ℒs := by
  dsimp only
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : S.X₁.IsQuasicoherent := inferInstance
  have _ : S.X₂.IsQuasicoherent := inferInstance
  have _ : S.X₃.IsQuasicoherent := inferInstance
  let ht₂ : IsBaseTorsion R 𝒳 S.X₂ := isBaseTorsion_of_shortExact hS ht₁ ht₃
  rw [valSnapperSheaf_def, valSnapperSheaf_def, valSnapperSheaf_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  obtain ⟨L, hL⟩ :=
    LineBundleClass.mk_surjective (∏ i ∈ T, (LineBundleClass.mk (ℒs i))⁻¹)
  rw [← hL, valChiTensorClass_mk, valChiTensorClass_mk, valChiTensorClass_mk, ← mul_add]
  congr 1
  have _ : L.obj.IsLocallyFree :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj L).property.1
  have _ : L.obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj L).property.2
  have _ : L.obj.IsFiniteType := inferInstance
  have _ : (L.obj ⊗ S.X₁).IsCoherent := isCoherent_tensor_invertible_proj (R := R) L S.X₁
  have _ : (L.obj ⊗ S.X₂).IsCoherent := isCoherent_tensor_invertible_proj (R := R) L S.X₂
  have _ : (L.obj ⊗ S.X₃).IsCoherent := isCoherent_tensor_invertible_proj (R := R) L S.X₃
  have _ : (S.map (MonoidalCategory.tensorLeft L.obj)).X₁.IsQuasicoherent :=
    show (L.obj ⊗ S.X₁).IsQuasicoherent from inferInstance
  have _ : (S.map (MonoidalCategory.tensorLeft L.obj)).X₂.IsQuasicoherent :=
    show (L.obj ⊗ S.X₂).IsQuasicoherent from inferInstance
  have _ : (S.map (MonoidalCategory.tensorLeft L.obj)).X₃.IsQuasicoherent :=
    show (L.obj ⊗ S.X₃).IsQuasicoherent from inferInstance
  have hST : (S.map (MonoidalCategory.tensorLeft L.obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft L.obj hS
  exact valChi_add_of_shortExact K 𝒳 hST _ _ _
    (isBaseTorsion_tensor_invertible L ht₁) (isBaseTorsion_tensor_invertible L ht₃)

/-- Valuation Snapper invariant of `ℒ / r ℒ` (`r ∈ K° \ {0}`) equals
`(-Real.log ‖r‖) · snapperSheaf(j^* ℒ, j^* ℒs)` on the generic fiber. -/
theorem valSnapperSheaf_quotient_smul (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (j : X ⟶ 𝒳)
    (H : IsPullback j (X ↘ Spec (.of K)) (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (NormedField.valuationSubring K) K))))
    [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    (n : ℕ) (ℒ : InvertibleSheaf 𝒳) {r : NormedField.valuationSubring K} (hr0 : r ≠ 0)
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let f_r := ℒ.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)
    let 𝒬 := cokernel f_r
    have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    have _ : ℒ.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℒ.obj)
    have _ : ℒ.obj.IsCoherent := inferInstance
    have _ : 𝒬.IsCoherent := inferInstance
    have ht : IsBaseTorsion R 𝒳 𝒬 := by
      refine ⟨r, hr0, (cancel_epi (cokernel.π f_r)).mp ?_⟩
      rw [← Scheme.Modules.globalSectionsSmul_naturality (cokernel.π f_r)]
      exact (cokernel.condition f_r).trans (Limits.comp_zero.symm)
    valSnapperSheaf K 𝒳 n 𝒬 ht ℒs =
      (-Real.log ‖(r : K)‖) *
        (snapperSheaf K d n ((Scheme.Modules.pullback j).obj ℒ.obj)
          (fun i ↦ (InvertibleSheaf.pullback j).obj (ℒs i)) : ℝ) := by
  dsimp only
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : ℒ.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℒ.obj)
  have _ : ℒ.obj.IsCoherent := inferInstance
  let r_glob := Scheme.Modules.baseRingToGlobalSections R 𝒳 r
  let f_r := ℒ.obj.globalSectionsSmul r_glob
  let 𝒬 := cokernel f_r
  have _ : 𝒬.IsCoherent := inferInstance
  have _ : 𝒬.IsQuasicoherent := inferInstance
  have _ : Mono f_r := mono_globalSectionsSmul_of_invertible ℒ hr0
  let S_r := ShortComplex.cokernelSequence f_r
  have hS_r : S_r.ShortExact := TauCeti.cokernelSequence_shortExact f_r
  rw [valSnapperSheaf_def, snapperSheaf_def, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  obtain ⟨M, hM⟩ :=
    LineBundleClass.mk_surjective (∏ i ∈ T, (LineBundleClass.mk (ℒs i))⁻¹)
  have hMpb : (∏ i ∈ T, (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj (ℒs i)))⁻¹) =
      LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M) := by
    have h1 : LineBundleClass.pullbackHom j (LineBundleClass.mk M) =
        LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M) := by
      rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
    rw [← h1, hM, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_inv, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
  rw [← hM, valChiTensorClass_mk, hMpb, eulerCharTensorClass_mk]
  have _ : M.obj.IsLocallyFree :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj M).property.1
  have _ : M.obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj M).property.2
  have _ : M.obj.IsFiniteType := inferInstance
  have _ : M.obj.IsQuasicoherent := inferInstance
  have hST : (S_r.map (MonoidalCategory.tensorLeft M.obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft M.obj hS_r
  let ML := M.tensorProduct ℒ
  let f_ML := ML.obj.globalSectionsSmul r_glob
  have e_ML : M.obj ⊗ ℒ.obj ≅ ML.obj := (InvertibleSheaf.tensorProductObjIso M ℒ).symm
  have hcomm : M.obj ◁ f_r ≫ e_ML.hom = e_ML.hom ≫ f_ML := by
    dsimp [f_r, f_ML]
    rw [← globalSectionsSmul_tensor_eq_whiskerLeft M.obj ℒ.obj r_glob]
    exact Scheme.Modules.globalSectionsSmul_naturality e_ML.hom r_glob
  let e_cok : M.obj ⊗ 𝒬 ≅ cokernel f_ML :=
    hST.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
      cokernel.mapIso (M.obj ◁ f_r) f_ML e_ML e_ML hcomm
  have _ : ML.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ML.obj)
  have _ : ML.obj.IsCoherent := inferInstance
  have _ : (cokernel f_ML).IsCoherent := inferInstance
  have _ : Mono f_ML := mono_globalSectionsSmul_of_invertible ML hr0
  have htML : IsBaseTorsion R 𝒳 (cokernel f_ML) := by
    refine ⟨r, hr0, (cancel_epi (cokernel.π f_ML)).mp ?_⟩
    rw [← Scheme.Modules.globalSectionsSmul_naturality (cokernel.π f_ML)]
    exact (cokernel.condition f_ML).trans (Limits.comp_zero.symm)
  have epb : ((Scheme.Modules.pullback j).obj ML.obj) ≅
      ((InvertibleSheaf.pullback j).obj M).obj ⊗ ((Scheme.Modules.pullback j).obj ℒ.obj) :=
    (Scheme.Modules.pullback j).mapIso e_ML.symm ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) M.obj ℒ.obj) ≪≫
      whiskerRightIso (eqToIso (InvertibleSheaf.pullback_obj_obj j M).symm) _
  have heul := Scheme.Modules.eulerCharBelow_congr K epb (d + 1)
  push_cast
  rw [mul_left_comm]
  congr 1
  refine (valChi_congr_iso K 𝒳 e_cok _ _
    (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat (cokernel f_ML) q) htML).trans ?_
  rw [valChi_quotient_smul K 𝒳 j H hd ML hr0, heul]

end AlgebraicGeometry.ValSnapper
