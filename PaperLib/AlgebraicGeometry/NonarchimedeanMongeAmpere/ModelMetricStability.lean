module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.ModelFunction

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Construction
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Evaluation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Helpers

/-!
# Gubler–Martin Stability of Nonarchimedean Model Metrics

Proves Gubler–Martin stability of (semipositive) model metrics on a proper variety `X` over a
nontrivially valued ultrametric field `K` and any invertible sheaf `L` on `X`:
1. The lattice join `m₁ ⊔ m₂` of two (semipositive) model metrics on `L` is again a (semipositive)
   model metric.
2. The section truncation `m₁.truncateBySection s₀` of a (semipositive) model metric on `L` against
   a global section `s₀ : Γ(L.obj, ⊤)` is again a (semipositive) model metric.

## Main declarations

- `AlgebraicGeometry.tensorPowSection`: iterated pure tensor power `s^{\otimes n}` of a local
  section `s : Γ(L.obj, U)`.
- `AlgebraicGeometry.ContinuousMetric.pow_sup`: `(m₁ ⊔ m₂).pow n = m₁.pow n ⊔ m₂.pow n`.
- `AlgebraicGeometry.ContinuousMetric.pow_truncateBySection`: tensor powers commute with
  `truncateBySection`.
- `AlgebraicGeometry.isAlgebraicModelMetric_sup_and_semipositive`: join stability for algebraic
  (semipositive) model metrics via common dominating models and blowups.
- `AlgebraicGeometry.isAlgebraicModelMetric_truncateBySection_and_semipositive`: truncation
  stability for algebraic (semipositive) model metrics via blowups.
- `AlgebraicGeometry.gubler_martin_model_metric_stability_proof`: complete proof in Lean with
  standard axioms of
  `gubler_martin_model_metric_stability`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section TensorPowerStability

variable {K : Type u} [NormedField K]

/-- Iterated pure tensor power `s^{\otimes n}` of a section `s : Γ(L.obj, U)`. -/
noncomputable def tensorPowSection {X : Scheme.{u}} {L : InvertibleSheaf X}
    (U : X.Opens) (s : Γ(L.obj, U)) : ∀ n : ℕ, Γ((L.npow n).obj, U)
  | 0 => (InvertibleSheaf.trivialObjIsoUnit X).inv.app U
      (show Γ(𝟙_ X.Modules, U) from (1 : Γ(X, U)))
  | n + 1 => ContinuousMetric.tensorSection U (tensorPowSection U s n) s

private lemma mem_nonvanishingLocus_tensorPowSection {X : Scheme.{u}} {L : InvertibleSheaf X}
    {U : X.Opens} {s : Γ(L.obj, U)} {x : X} (hs : x ∈ L.obj.nonvanishingLocus s) (n : ℕ) :
    x ∈ (L.npow n).obj.nonvanishingLocus (tensorPowSection U s n) := by
  induction n with
  | zero =>
    have hxU : x ∈ U := L.obj.nonvanishingLocus_le s hs
    let one : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
    have h1 := ModelMetric.app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) U one
    change x ∈ (InvertibleSheaf.trivial X).obj.nonvanishingLocus
      ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U one)
    rw [← Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X), h1]
    have hmem : x ∈ X.basicOpen (1 : Γ(X, U)) :=
      (X.mem_basicOpen (1 : Γ(X, U)) x hxU).mpr (by rw [map_one]; exact isUnit_one)
    rwa [← Scheme.Modules.nonvanishingLocus_unit] at hmem
  | succ n ih =>
    exact ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem ih hs

private lemma pow_norm_tensorPowSection {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.BerkovichAnalytification K) (hpU : p.point ∈ U) (n : ℕ) :
    (m.pow n).norm U (tensorPowSection U s n) p = (m.norm U s p) ^ n := by
  induction n with
  | zero =>
    let one : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
    have h1 := ModelMetric.app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) U one
    change X.evalNorm K U
      (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U
        ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U one)) p = 1
    rw [h1]
    exact X.evalNorm_one hpU
  | succ n ih =>
    change ((m.pow n).tensorProduct m).norm U
      (ContinuousMetric.tensorSection U (tensorPowSection U s n) s) p = _
    rw [ContinuousMetric.tensorProduct_norm_tensorSection, ih, pow_succ]

/-- Taking the `n`-th tensor power of continuous metrics commutes with the join `m₁ ⊔ m₂`. -/
theorem ContinuousMetric.pow_sup {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m₁ m₂ : ContinuousMetric K L) (n : ℕ) :
    (m₁ ⊔ m₂).pow n = m₁.pow n ⊔ m₂.pow n := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨U, tr, hpU⟩ := Scheme.Modules.exists_mem_trivialization L.obj p.point
  let s := Scheme.Modules.trivializationGenerator L.obj tr
  have hs : p.point ∈ L.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact hpU
  refine ⟨U, tensorPowSection U s n, mem_nonvanishingLocus_tensorPowSection hs n, ?_⟩
  rw [pow_norm_tensorPowSection (m₁ ⊔ m₂) U s p hpU n, ContinuousMetric.sup_norm,
    ContinuousMetric.sup_norm, pow_norm_tensorPowSection m₁ U s p hpU n,
    pow_norm_tensorPowSection m₂ U s p hpU n]
  rcases le_total (m₁.norm U s p) (m₂.norm U s p) with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (m₁.norm_nonneg _ _ _) h n)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ (m₂.norm_nonneg _ _ _) h n)]

/-- Taking the `n`-th tensor power of a continuous metric commutes with `truncateBySection`,
replacing the global section `s₀` by `tensorPowSection ⊤ s₀ n`. -/
theorem ContinuousMetric.pow_truncateBySection {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m₁ : ContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)) (n : ℕ) :
    (m₁.truncateBySection s₀).pow n =
      (m₁.pow n).truncateBySection (tensorPowSection ⊤ s₀ n) := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨U, tr, hpU⟩ := Scheme.Modules.exists_mem_trivialization L.obj p.point
  let s := Scheme.Modules.trivializationGenerator L.obj tr
  have hs : p.point ∈ L.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact hpU
  refine ⟨U, tensorPowSection U s n, mem_nonvanishingLocus_tensorPowSection hs n, ?_⟩
  rw [pow_norm_tensorPowSection (m₁.truncateBySection s₀) U s p hpU n,
    ContinuousMetric.truncateBySection_norm, ContinuousMetric.truncateBySection_norm,
    pow_norm_tensorPowSection m₁ ⊤ s₀ p trivial n, pow_norm_tensorPowSection m₁ U s p hpU n,
    mul_pow, inv_pow]
  have hmax : (max (1 : ℝ) (m₁.norm ⊤ s₀ p)) ^ n = max 1 ((m₁.norm ⊤ s₀ p) ^ n) := by
    rcases le_total (1 : ℝ) (m₁.norm ⊤ s₀ p) with h | h
    · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
    · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (m₁.norm_nonneg _ _ _) h)]
  rw [hmax]

end TensorPowerStability

section AlgebraicStability

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Join stability for algebraic (semipositive) model metrics on a separated quasi-compact
`K`-scheme `X`. -/
theorem isAlgebraicModelMetric_sup_and_semipositive {X 𝒳₁ 𝒳₂ : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))] [QuasiCompact (X ↘ Spec (.of K))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₂ (Spec (.of (NormedField.valuationSubring K)))]
    {j₁ : X ⟶ 𝒳₁} {j₂ : X ⟶ 𝒳₂}
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁) (h𝒳₂ : IsProperFlatModelOver K X 𝒳₂ j₂)
    {L : InvertibleSheaf X} {ℒ₁ : InvertibleSheaf 𝒳₁} {ℒ₂ : InvertibleSheaf 𝒳₂}
    {e₁ : (InvertibleSheaf.pullback j₁).obj ℒ₁ ≅ L}
    {e₂ : (InvertibleSheaf.pullback j₂).obj ℒ₂ ≅ L}
    {m₁ m₂ : ContinuousMetric K L}
    (hind₁ : IsInducedByModel h𝒳₁ ℒ₁ e₁ m₁) (hind₂ : IsInducedByModel h𝒳₂ ℒ₂ e₂ m₂) :
    IsAlgebraicModelMetric K (m₁ ⊔ m₂) ∧
      (IsVerticallyNefOver K 𝒳₁ ℒ₁ → IsVerticallyNefOver K 𝒳₂ ℒ₂ →
        IsAlgebraicSemipositiveModelMetric K (m₁ ⊔ m₂)) := by
  obtain ⟨ϖ, hϖ_pos, -, -, hloc⟩ := exists_uniformizer_isLocalization_away K
  obtain ⟨𝒳, _, j, h𝒳, π₁, π₂, hj₁, hj₂, hπ₁, hπ₂⟩ := exists_common_dominating_model h𝒳₁ h𝒳₂
  let ℒ₁' : InvertibleSheaf 𝒳 := (InvertibleSheaf.pullback π₁).obj ℒ₁
  let ℒ₂' : InvertibleSheaf 𝒳 := (InvertibleSheaf.pullback π₂).obj ℒ₂
  let e₁' : (InvertibleSheaf.pullback j).obj ℒ₁' ≅ L := pullbackDominationIso hj₁ ℒ₁ ≪≫ e₁
  let e₂' : (InvertibleSheaf.pullback j).obj ℒ₂' ≅ L := pullbackDominationIso hj₂ ℒ₂ ≪≫ e₂
  have hind₁' : IsInducedByModel h𝒳 ℒ₁' e₁' m₁ := hind₁.stab_pullback h𝒳 π₁ hj₁ hπ₁
  have hind₂' : IsInducedByModel h𝒳 ℒ₂' e₂' m₂ := hind₂.stab_pullback h𝒳 π₂ hj₂ hπ₂
  let ψ : (Scheme.Modules.pullback j).obj ℒ₂'.obj ⟶ (Scheme.Modules.pullback j).obj ℒ₁'.obj :=
    (e₂' ≪≫ e₁'.symm).hom.hom
  obtain ⟨N, φ, hφ⟩ := exists_pow_extend_hom (ϖ := ϖ) h𝒳 ℒ₁' ℒ₂' ψ
  have hmain := exists_blowup_model_of_hom h𝒳 e₁' φ N (m₁ ⊔ m₂)
    (fun p 𝒰 s₁ s₂ g hred hs₁ hs₂ hg ↦ by
      let t₁ : Γ(L.obj, j ⁻¹ᵁ 𝒰) := e₁'.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₁'.obj 𝒰 s₁)
      let t₂ : Γ(L.obj, j ⁻¹ᵁ 𝒰) := e₂'.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂'.obj 𝒰 s₂)
      have hp𝒰 : p.point ∈ j ⁻¹ᵁ 𝒰.1 := mem_of_reductionCenter_mem h𝒳 hred
      have hm₁_t₁ : m₁.norm (j ⁻¹ᵁ 𝒰) t₁ p = 1 :=
        (isInducedByModel_iff ..).mp hind₁' p 𝒰.1 s₁ (hs₁ hred)
      have hm₂_t₂ : m₂.norm (j ⁻¹ᵁ 𝒰) t₂ p = 1 :=
        (isInducedByModel_iff ..).mp hind₂' p 𝒰.1 s₂ (hs₂ hred)
      have hsec_eq : j.app 𝒰 g • t₁ =
          X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
            (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) • t₂ := by
        have hLHS : ((Scheme.Modules.pullback j).map φ).app (j ⁻¹ᵁ 𝒰)
            (j.pullbackSections ℒ₂'.obj 𝒰 s₂) =
            j.app 𝒰 g • j.pullbackSections ℒ₁'.obj 𝒰 s₁ := by
          rw [Scheme.Hom.pullbackSections_naturality, hg, map_smulₛₗ]
        have hRHS : ((Scheme.Modules.pullback j).map φ).app (j ⁻¹ᵁ 𝒰)
            (j.pullbackSections ℒ₂'.obj 𝒰 s₂) =
            X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
              (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) •
              (e₁'.inv.hom.app (j ⁻¹ᵁ 𝒰) t₂) := by
          have happ := congrArg (fun m ↦ m.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂'.obj 𝒰 s₂)) hφ
          rw [happ]
          change (scalarEndo (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) _).app (j ⁻¹ᵁ 𝒰)
            (e₁'.inv.hom.app (j ⁻¹ᵁ 𝒰) t₂) = _
          rw [scalarEndo_app]
        have heq := congrArg (e₁'.hom.hom.app (j ⁻¹ᵁ 𝒰)) (hLHS.symm.trans hRHS)
        have hcancel : e₁'.hom.hom.app (j ⁻¹ᵁ 𝒰) (e₁'.inv.hom.app (j ⁻¹ᵁ 𝒰) t₂) = t₂ := by
          change (e₁'.inv.hom.app (j ⁻¹ᵁ 𝒰) ≫ e₁'.hom.hom.app (j ⁻¹ᵁ 𝒰)) t₂ = t₂
          rw [← Scheme.Modules.Hom.comp_app]
          have hid : e₁'.inv.hom ≫ e₁'.hom.hom = 𝟙 L.obj := congrArg (fun m ↦ m.hom) e₁'.inv_hom_id
          rw [hid, Scheme.Modules.Hom.id_app]
          rfl
        let w₁ : Γ(((InvertibleSheaf.pullback j).obj ℒ₁').obj, j ⁻¹ᵁ 𝒰) :=
          j.pullbackSections ℒ₁'.obj 𝒰 s₁
        have hsm₁ : e₁'.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g • w₁) = j.app 𝒰 g • t₁ :=
          Scheme.Modules.Hom.app_smul e₁'.hom.hom (j.app 𝒰 g) w₁
        have hsm₂ : e₁'.hom.hom.app (j ⁻¹ᵁ 𝒰)
            (X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
              (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) •
              e₁'.inv.hom.app (j ⁻¹ᵁ 𝒰) t₂) =
            X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
              (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) • t₂ := by
          rw [Scheme.Modules.Hom.app_smul, hcancel]
        exact hsm₁.symm.trans (heq.trans hsm₂)
      have hnorm_eq : X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g) p * m₂.norm (j ⁻¹ᵁ 𝒰) t₁ p =
          ‖(ϖ : K)‖ ^ N := by
        have hn := congrArg (fun s ↦ m₂.norm (j ⁻¹ᵁ 𝒰) s p) hsec_eq
        rw [m₂.norm_smul, m₂.norm_smul, hm₂_t₂, mul_one, map_pow, j_appTop_modelUniformizer h𝒳 ϖ,
          ← map_pow, ← map_pow, evalNorm_baseScalar ((ϖ : K) ^ N) (j ⁻¹ᵁ 𝒰) hp𝒰, norm_pow] at hn
        exact hn
      let r : ℝ := ‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g) p
      have hr_mul : r * m₂.norm (j ⁻¹ᵁ 𝒰) t₁ p = 1 := by
        dsimp only [r]
        rw [mul_assoc, hnorm_eq, inv_pow, inv_mul_cancel₀ (pow_ne_zero N hϖ_pos.ne')]
      have hr_pos : 0 < r := by
        have hr_nn : 0 ≤ r := mul_nonneg (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
          (X.evalNorm_nonneg _ _ _)
        refine lt_of_le_of_ne hr_nn (fun h0 ↦ ?_)
        rw [← h0, zero_mul] at hr_mul
        exact zero_ne_one hr_mul
      have hm₂_eq : m₂.norm (j ⁻¹ᵁ 𝒰) t₁ p = r⁻¹ := by
        calc m₂.norm (j ⁻¹ᵁ 𝒰) t₁ p
            = r⁻¹ * (r * m₂.norm (j ⁻¹ᵁ 𝒰) t₁ p) := by
              rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
          _ = r⁻¹ := by rw [hr_mul, mul_one]
      change (m₁ ⊔ m₂).norm (j ⁻¹ᵁ 𝒰) t₁ p = (max 1 r)⁻¹
      rw [ContinuousMetric.sup_norm, hm₁_t₁, hm₂_eq]
      rcases le_total (1 : ℝ) r with h1r | hr1
      · rw [max_eq_right h1r, min_eq_right (inv_le_one_of_one_le₀ h1r)]
      · rw [max_eq_left hr1, inv_one, min_eq_left ((one_le_inv₀ hr_pos).mpr hr1)])
  exact ⟨hmain.1, fun hnef₁ hnef₂ ↦
    hmain.2 (hnef₁.stab_pullback π₁ hπ₁) (hnef₂.stab_pullback π₂ hπ₂)⟩

/-- Section-truncation stability for algebraic (semipositive) model metrics: if `m₁` is induced by
a model `(𝒳, ℒ₁, e₁)`, then `m₁.truncateBySection s₀` is an algebraic model metric for every
global section `s₀ : Γ(L.obj, ⊤)`, and is algebraic semipositive whenever `ℒ₁` is vertically nef. -/
theorem isAlgebraicModelMetric_truncateBySection_and_semipositive {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {L : InvertibleSheaf X} {ℒ₁ : InvertibleSheaf 𝒳}
    {e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L}
    {m₁ : ContinuousMetric K L} (hind₁ : IsInducedByModel h𝒳 ℒ₁ e₁ m₁)
    (s₀ : Γ(L.obj, ⊤)) :
    IsAlgebraicModelMetric K (m₁.truncateBySection s₀) ∧
      (IsVerticallyNefOver K 𝒳 ℒ₁ →
        IsAlgebraicSemipositiveModelMetric K (m₁.truncateBySection s₀)) := by
  obtain ⟨ϖ, hϖ_pos, -, -, hloc⟩ := exists_uniformizer_isLocalization_away K
  let ℒ₂ : InvertibleSheaf 𝒳 := InvertibleSheaf.trivial 𝒳
  let ψ : (Scheme.Modules.pullback j).obj ℒ₂.obj ⟶ (Scheme.Modules.pullback j).obj ℒ₁.obj :=
    (Scheme.Modules.pullback j).map (InvertibleSheaf.trivialObjIsoUnit 𝒳).hom ≫
      (Scheme.Modules.pullbackObjUnitIso j).hom ≫
      L.obj.unitHomEquivTop.symm s₀ ≫
      e₁.inv.hom
  obtain ⟨N, φ, hφ⟩ := exists_pow_extend_hom (ϖ := ϖ) h𝒳 ℒ₁ ℒ₂ ψ
  have hmain := exists_blowup_model_of_hom h𝒳 e₁ φ N (m₁.truncateBySection s₀)
    (fun p 𝒰 s₁ s₂ g hred hs₁ hs₂ hg ↦ by
      let t₁ : Γ(L.obj, j ⁻¹ᵁ 𝒰) := e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₁.obj 𝒰 s₁)
      have hp𝒰 : p.point ∈ j ⁻¹ᵁ 𝒰.1 := mem_of_reductionCenter_mem h𝒳 hred
      have hm₁_t₁ : m₁.norm (j ⁻¹ᵁ 𝒰) t₁ p = 1 :=
        (isInducedByModel_iff ..).mp hind₁ p 𝒰.1 s₁ (hs₁ hred)
      let u : Γ(𝒳, 𝒰) := (InvertibleSheaf.trivialObjIsoUnit 𝒳).hom.app 𝒰 s₂
      have hu : reductionCenter h𝒳 p ∈ 𝒳.basicOpen u := by
        rw [← Scheme.Modules.nonvanishingLocus_unit]
        change reductionCenter h𝒳 p ∈ (𝟙_ 𝒳.Modules).nonvanishingLocus
          ((InvertibleSheaf.trivialObjIsoUnit 𝒳).hom.app 𝒰 s₂)
        rw [Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit 𝒳) s₂]
        exact hs₂ hred
      have hev_u : X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 u) p = 1 :=
        evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter h𝒳 p u hu
      have hψ_eval : e₁.hom.hom.app (j ⁻¹ᵁ 𝒰)
          (ψ.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 s₂)) =
          j.app 𝒰 u • L.obj.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op s₀ := by
        have hstep1 : ((Scheme.Modules.pullback j).map
            (InvertibleSheaf.trivialObjIsoUnit 𝒳).hom).app (j ⁻¹ᵁ 𝒰)
            (j.pullbackSections ℒ₂.obj 𝒰 s₂) =
            j.pullbackSections (𝟙_ 𝒳.Modules) 𝒰
              (show Γ(𝟙_ 𝒳.Modules, 𝒰) from u) :=
          Scheme.Hom.pullbackSections_naturality j ℒ₂.obj 𝒰
            (InvertibleSheaf.trivialObjIsoUnit 𝒳).hom s₂
        have hstep2 : (Scheme.Modules.pullbackObjUnitIso j).hom.app (j ⁻¹ᵁ 𝒰)
            (j.pullbackSections (𝟙_ 𝒳.Modules) 𝒰 (show Γ(𝟙_ 𝒳.Modules, 𝒰) from u)) =
            (show Γ(𝟙_ X.Modules, j ⁻¹ᵁ 𝒰) from j.app 𝒰 u) := by
          have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε j 𝒰 u
          simp only [Scheme.Modules.sectionsFunctor_ε] at hε
          exact hε
        have hstep3 : (L.obj.unitHomEquivTop.symm s₀).val.app (op (j ⁻¹ᵁ 𝒰))
            (show Γ(𝟙_ X.Modules, j ⁻¹ᵁ 𝒰) from j.app 𝒰 u) =
            j.app 𝒰 u • L.obj.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op s₀ :=
          L.obj.unitHomEquivTop_symm_val_app s₀ (j ⁻¹ᵁ 𝒰) (j.app 𝒰 u)
        have hcancel : ∀ x : Γ(L.obj, j ⁻¹ᵁ 𝒰),
            e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) (e₁.inv.hom.app (j ⁻¹ᵁ 𝒰) x) = x := fun x ↦ by
          change (e₁.inv.hom.app (j ⁻¹ᵁ 𝒰) ≫ e₁.hom.hom.app (j ⁻¹ᵁ 𝒰)) x = x
          rw [← Scheme.Modules.Hom.comp_app]
          have hid : e₁.inv.hom ≫ e₁.hom.hom = 𝟙 L.obj := congrArg (fun m ↦ m.hom) e₁.inv_hom_id
          rw [hid, Scheme.Modules.Hom.id_app]
          rfl
        change e₁.hom.hom.app (j ⁻¹ᵁ 𝒰)
          (e₁.inv.hom.app (j ⁻¹ᵁ 𝒰)
            ((L.obj.unitHomEquivTop.symm s₀).val.app (op (j ⁻¹ᵁ 𝒰))
              ((Scheme.Modules.pullbackObjUnitIso j).hom.app (j ⁻¹ᵁ 𝒰)
                (((Scheme.Modules.pullback j).map
                  (InvertibleSheaf.trivialObjIsoUnit 𝒳).hom).app (j ⁻¹ᵁ 𝒰)
                  (j.pullbackSections ℒ₂.obj 𝒰 s₂))))) = _
        rw [hstep1, hstep2, hstep3, hcancel]
      have hsec_eq : j.app 𝒰 g • t₁ =
          X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
            (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) •
          (j.app 𝒰 u • L.obj.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op s₀) := by
        have hLHS : ((Scheme.Modules.pullback j).map φ).app (j ⁻¹ᵁ 𝒰)
            (j.pullbackSections ℒ₂.obj 𝒰 s₂) =
            j.app 𝒰 g • j.pullbackSections ℒ₁.obj 𝒰 s₁ := by
          rw [Scheme.Hom.pullbackSections_naturality, hg, map_smulₛₗ]
        have hRHS : ((Scheme.Modules.pullback j).map φ).app (j ⁻¹ᵁ 𝒰)
            (j.pullbackSections ℒ₂.obj 𝒰 s₂) =
            X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
              (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) •
              (ψ.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 s₂)) := by
          have happ := congrArg (fun m ↦ m.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 s₂)) hφ
          rw [happ]
          change (scalarEndo (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) _).app (j ⁻¹ᵁ 𝒰)
            (ψ.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 s₂)) = _
          rw [scalarEndo_app]
        have heq := congrArg (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰)) (hLHS.symm.trans hRHS)
        let w₁ : Γ(((InvertibleSheaf.pullback j).obj ℒ₁).obj, j ⁻¹ᵁ 𝒰) :=
          j.pullbackSections ℒ₁.obj 𝒰 s₁
        let w₂ : Γ(((InvertibleSheaf.pullback j).obj ℒ₁).obj, j ⁻¹ᵁ 𝒰) :=
          ψ.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 s₂)
        have hsm₁ : e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g • w₁) = j.app 𝒰 g • t₁ :=
          Scheme.Modules.Hom.app_smul e₁.hom.hom (j.app 𝒰 g) w₁
        have hsm₂ : e₁.hom.hom.app (j ⁻¹ᵁ 𝒰)
            (X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
              (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) • w₂) =
            X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
              (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) •
              (j.app 𝒰 u • L.obj.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op s₀) := by
          rw [Scheme.Modules.Hom.app_smul]
          exact congrArg (_ • ·) hψ_eval
        exact hsm₁.symm.trans (heq.trans hsm₂)
      have hnorm_eq : X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g) p =
          ‖(ϖ : K)‖ ^ N * m₁.norm ⊤ s₀ p := by
        have hn := congrArg (fun s ↦ m₁.norm (j ⁻¹ᵁ 𝒰) s p) hsec_eq
        rw [m₁.norm_smul, hm₁_t₁, mul_one, m₁.norm_smul, m₁.norm_smul, hev_u, one_mul,
          m₁.norm_res le_top s₀ p hp𝒰, map_pow, j_appTop_modelUniformizer h𝒳 ϖ,
          ← map_pow, ← map_pow, evalNorm_baseScalar ((ϖ : K) ^ N) (j ⁻¹ᵁ 𝒰) hp𝒰, norm_pow] at hn
        exact hn
      have hs₀_norm : m₁.norm ⊤ s₀ p =
          ‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g) p := by
        rw [hnorm_eq, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero N hϖ_pos.ne'), one_mul]
      change (m₁.truncateBySection s₀).norm (j ⁻¹ᵁ 𝒰) t₁ p = _
      rw [ContinuousMetric.truncateBySection_norm, hm₁_t₁, mul_one, hs₀_norm])
  exact ⟨hmain.1, fun hnef₁ ↦ hmain.2 hnef₁ (isVerticallyNefOver_trivial K 𝒳)⟩

end AlgebraicStability

section MainTheorem

/-- Complete proof under standard Lean axioms of Gubler–Martin stability of (semipositive) model
metrics under join
`m₁ ⊔ m₂` and section truncation `m₁.truncateBySection s₀`. -/
theorem gubler_martin_model_metric_stability_proof (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] {L : InvertibleSheaf X} :
    (∀ m₁ m₂ : ContinuousMetric K L,
      IsModelMetric K m₁ → IsModelMetric K m₂ → IsModelMetric K (m₁ ⊔ m₂)) ∧
    (∀ m₁ m₂ : ContinuousMetric K L,
      IsSemipositiveModelMetric K m₁ → IsSemipositiveModelMetric K m₂ →
      IsSemipositiveModelMetric K (m₁ ⊔ m₂)) ∧
    (∀ (m₁ : ContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)), s₀ ≠ 0 →
      (IsModelMetric K m₁ → IsModelMetric K (m₁.truncateBySection s₀)) ∧
      (IsSemipositiveModelMetric K m₁ →
        IsSemipositiveModelMetric K (m₁.truncateBySection s₀))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m₁ m₂ h₁ h₂
    obtain ⟨n₁, hn₁, halg₁⟩ := (isModelMetric_iff K m₁).mp h₁
    obtain ⟨n₂, hn₂, halg₂⟩ := (isModelMetric_iff K (m₂.pow n₁)).mp
      ((isModelMetric_pow_iff m₂ hn₁).mpr h₂)
    obtain ⟨𝒳₁, _, j₁, h𝒳₁, ℒ₁, e₁, hind₁⟩ :=
      (isAlgebraicModelMetric_iff K ((m₁.pow n₁).pow n₂)).mp (halg₁.pow n₂)
    obtain ⟨𝒳₂, _, j₂, h𝒳₂, ℒ₂, e₂, hind₂⟩ :=
      (isAlgebraicModelMetric_iff K ((m₂.pow n₁).pow n₂)).mp halg₂
    have hsup_alg : IsAlgebraicModelMetric K (((m₁ ⊔ m₂).pow n₁).pow n₂) := by
      rw [ContinuousMetric.pow_sup, ContinuousMetric.pow_sup]
      exact (isAlgebraicModelMetric_sup_and_semipositive h𝒳₁ h𝒳₂ hind₁ hind₂).1
    exact (isModelMetric_pow_iff (m₁ ⊔ m₂) hn₁).mp
      ((isModelMetric_iff K ((m₁ ⊔ m₂).pow n₁)).mpr ⟨n₂, hn₂, hsup_alg⟩)
  · intro m₁ m₂ h₁ h₂
    obtain ⟨n₁, hn₁, halg₁⟩ := (isSemipositiveModelMetric_iff K m₁).mp h₁
    obtain ⟨n₂, hn₂, halg₂⟩ := (isSemipositiveModelMetric_iff K (m₂.pow n₁)).mp
      ((isSemipositiveModelMetric_pow_iff m₂ hn₁).mpr h₂)
    obtain ⟨𝒳₁, _, j₁, h𝒳₁, ℒ₁, e₁, hnef₁, hind₁⟩ :=
      (isAlgebraicSemipositiveModelMetric_iff K ((m₁.pow n₁).pow n₂)).mp (halg₁.pow n₂)
    obtain ⟨𝒳₂, _, j₂, h𝒳₂, ℒ₂, e₂, hnef₂, hind₂⟩ :=
      (isAlgebraicSemipositiveModelMetric_iff K ((m₂.pow n₁).pow n₂)).mp halg₂
    have hsup_alg : IsAlgebraicSemipositiveModelMetric K (((m₁ ⊔ m₂).pow n₁).pow n₂) := by
      rw [ContinuousMetric.pow_sup, ContinuousMetric.pow_sup]
      exact (isAlgebraicModelMetric_sup_and_semipositive h𝒳₁ h𝒳₂ hind₁ hind₂).2 hnef₁ hnef₂
    exact (isSemipositiveModelMetric_pow_iff (m₁ ⊔ m₂) hn₁).mp
      ((isSemipositiveModelMetric_iff K ((m₁ ⊔ m₂).pow n₁)).mpr ⟨n₂, hn₂, hsup_alg⟩)
  · intro m₁ s₀ _
    refine ⟨fun h₁ ↦ ?_, fun h₁ ↦ ?_⟩
    · obtain ⟨n, hn, halg₁⟩ := (isModelMetric_iff K m₁).mp h₁
      obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hind⟩ := (isAlgebraicModelMetric_iff K (m₁.pow n)).mp halg₁
      refine (isModelMetric_iff K (m₁.truncateBySection s₀)).mpr ⟨n, hn, ?_⟩
      rw [ContinuousMetric.pow_truncateBySection]
      exact (isAlgebraicModelMetric_truncateBySection_and_semipositive
        h𝒳 hind (tensorPowSection ⊤ s₀ n)).1
    · obtain ⟨n, hn, halg₁⟩ := (isSemipositiveModelMetric_iff K m₁).mp h₁
      obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hnef, hind⟩ :=
        (isAlgebraicSemipositiveModelMetric_iff K (m₁.pow n)).mp halg₁
      refine (isSemipositiveModelMetric_iff K (m₁.truncateBySection s₀)).mpr ⟨n, hn, ?_⟩
      rw [ContinuousMetric.pow_truncateBySection]
      exact (isAlgebraicModelMetric_truncateBySection_and_semipositive
        h𝒳 hind (tensorPowSection ⊤ s₀ n)).2 hnef

end MainTheorem

end AlgebraicGeometry
