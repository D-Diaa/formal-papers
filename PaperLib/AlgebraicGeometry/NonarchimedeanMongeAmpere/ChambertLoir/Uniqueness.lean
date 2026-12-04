module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.Variety.Basic

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BerkovichRegular
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelSeparation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectionReduction
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection

/-!
# Uniqueness of Chambert–Loir Measure Families

Proves (under standard Lean axioms) the uniqueness half of the Chambert–Loir / Gubler theorem
(`chambertLoir_eq_of_isChambertLoirMeasureFamily`) on any integral proper `K`-variety `X` over a
nontrivially normed ultrametric field `K` with compact Berkovich analytification:

1. **Algebraic semipositive model metrics**: two valid Chambert–Loir measure families agree on any
   tuple of algebraic semipositive model metrics, by passing to a common integral proper flat model
   `(𝒳, j)` (`exists_common_model_of_algebraicSemipositiveModelMetrics`), concentrating both
   measures on the finite set `S` of top-dimensional reduction points
   (`finite_topDim_reduction_points`), separating `S` on a dominating integral model `(𝒳', j')`
   (`exists_separating_integral_model`), and matching singleton masses via Axiom 7.
2. **Semipositive model metrics (`ℚ`-powers)**: coordinate power scaling
   (`IsChambertLoirMeasureFamily.pow_all`) extends equality to `IsSemipositiveModelMetric`.
3. **Continuous semipositive metrics**: uniform `metricDist` approximation, Axiom 6 weak
   continuity, Axiom 8 Radon regularity, and `measure_eq_of_testAgainstNN_eq` yield full
   uniqueness.
-/

public section

universe u

open CategoryTheory Filter MeasureTheory TopologicalSpace
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

section ChambertLoirUniqueness

private lemma measure_eq_of_inter_eq_uniq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {S A B : Set α} (hS : ν Sᶜ = 0) (heq : A ∩ S = B ∩ S) : ν A = ν B := by
  have hle : ∀ {P Q : Set α}, P ∩ S ⊆ Q → ν P ≤ ν Q := fun {P Q} hPQ ↦ by
    calc ν P ≤ ν (P ∩ S ∪ Sᶜ) := measure_mono fun z hz ↦ by
          by_cases h : z ∈ S
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr h
      _ ≤ ν (P ∩ S) + ν Sᶜ := measure_union_le _ _
      _ = ν (P ∩ S) := by rw [hS, add_zero]
      _ ≤ ν Q := measure_mono hPQ
  exact le_antisymm (hle (heq ▸ Set.inter_subset_left)) (hle (heq.symm ▸ Set.inter_subset_left))

private lemma measure_eq_zero_of_real_eq_zero_uniq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {A : Set α} (h : ν.real A = 0) : ν A = 0 := by
  have hfin : ν A ≠ ∞ := measure_ne_top ν A
  rw [Measure.real_def] at h
  exact ((ENNReal.toReal_eq_zero_iff (ν A)).mp h).resolve_right hfin

private lemma measure_eq_of_finite_support_uniq {α : Type*} [TopologicalSpace α] [T1Space α]
    [MeasurableSpace α] [BorelSpace α] {ν₁ ν₂ : Measure α} {T : Set α} (hT : T.Finite)
    (h1 : ν₁ Tᶜ = 0) (h2 : ν₂ Tᶜ = 0) (hpt : ∀ x ∈ T, ν₁ {x} = ν₂ {x}) : ν₁ = ν₂ := by
  ext s hs
  have hs1 : ν₁ s = ν₁ (s ∩ T) :=
    measure_eq_of_inter_eq_uniq ν₁ h1 (by rw [Set.inter_assoc, Set.inter_self])
  have hs2 : ν₂ s = ν₂ (s ∩ T) :=
    measure_eq_of_inter_eq_uniq ν₂ h2 (by rw [Set.inter_assoc, Set.inter_self])
  rw [hs1, hs2]
  have hST : (s ∩ T).Finite := hT.subset Set.inter_subset_right
  let F : Finset α := hST.toFinset
  have hU : s ∩ T = ⋃ x ∈ F, ({x} : Set α) := by
    ext x
    simp [F]
  have hdisj : (F : Set α).PairwiseDisjoint (fun x ↦ ({x} : Set α)) := fun x _ y _ hxy ↦
    Set.disjoint_singleton.mpr hxy
  have hmeas : ∀ x ∈ F, MeasurableSet ({x} : Set α) := fun _ _ ↦ isClosed_singleton.measurableSet
  rw [hU, measure_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun x hx ↦ hpt x ?_
  exact (hST.mem_toFinset.mp hx).2

private lemma measure_topDim_compl_eq_zero_uniq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (μ : ChambertLoirFamily K X (X.varietyDim K))
    (hμ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i))
    (hind : ∀ i, IsInducedByModel h𝒳 (ℒs i) (es i) (ms i)) :
    (μ Ls ms : Measure (X.BerkovichAnalytification K))
      {p : X.BerkovichAnalytification K |
        Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          IsLocalRing.closedPoint (NormedField.valuationSubring K)) (reductionCenter h𝒳 p) ∧
        (let _ := (specialFiberResidueFieldHom K 𝒳
          (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
         Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
           (𝒳.residueField (reductionCenter h𝒳 p)) = (X.varietyDim K : Cardinal))}ᶜ = 0 := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let ν : Measure (X.BerkovichAnalytification K) := (μ Ls ms : Measure _)
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have hax7 := ((isChambertLoirMeasureFamily_def K (X.varietyDim K) μ).mp hμ).2.2.2.2.2.2.1
    𝒳 j h𝒳 Ls ms ℒs es hnef hind
  let S_max : Set (X.BerkovichAnalytification K) :=
    {p | Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
      (reductionCenter h𝒳 p)}
  have hmax_null : ν S_maxᶜ = 0 := by
    have hS_eq : S_maxᶜ = {p | Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z =
        (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p)) (reductionCenter h𝒳 p)}ᶜ := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_max]
      rw [reductionCenter_over_eq_closedPoint h𝒳 p]
    exact hS_eq.symm ▸ hax7.1
  let M : Set 𝒳 := {ξ : 𝒳 | (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R ∧
    Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ}
  have hM_fin : M.Finite := finite_maximal_specialFiber K 𝒳
  let Mlt : Set 𝒳 := {ξ : 𝒳 | ∃ hξ : ξ ∈ M,
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ.1).toAlgebra
    Algebra.trdeg κ (𝒳.residueField ξ) < (X.varietyDim K : Cardinal)}
  have hMlt_fin : Mlt.Finite := hM_fin.subset fun _ h ↦ h.1
  have hsub : {p : X.BerkovichAnalytification K |
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒳 p) ∧
      (let _ := (specialFiberResidueFieldHom K 𝒳
        (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
       Algebra.trdeg κ (𝒳.residueField (reductionCenter h𝒳 p)) =
         (X.varietyDim K : Cardinal))}ᶜ ⊆
      S_maxᶜ ∪ ⋃ ξ ∈ Mlt, {p : X.BerkovichAnalytification K | reductionCenter h𝒳 p = ξ} := by
    intro p hp
    by_cases hpm : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒳 p)
    · right
      refine Set.mem_biUnion ?_ rfl
      refine ⟨⟨reductionCenter_over_eq_closedPoint h𝒳 p, hpm⟩, ?_⟩
      have hle := trdeg_residueField_le_varietyDim_of_model K h𝒳
        (reductionCenter_over_eq_closedPoint h𝒳 p)
      have hne : ¬ (let _ := (specialFiberResidueFieldHom K 𝒳
          (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
        Algebra.trdeg κ (𝒳.residueField (reductionCenter h𝒳 p)) =
          (X.varietyDim K : Cardinal)) := fun heq ↦ hp ⟨hpm, heq⟩
      exact lt_of_le_of_ne hle hne
    · exact Or.inl hpm
  refine measure_mono_null hsub (measure_union_null hmax_null ?_)
  refine (measure_biUnion_null_iff hMlt_fin.countable).mpr fun ξ hξlt ↦ ?_
  obtain ⟨⟨hξs, hξmax⟩, hlt⟩ := hξlt
  obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξs
  have hVlt : V.varietyDim κ < X.varietyDim K := by
    have hcard : (V.varietyDim κ : Cardinal) < (X.varietyDim K : Cardinal) := by
      rw [hdimV]
      exact hlt
    exact Nat.cast_lt.mp hcard
  have hsnap : snapperIntersection κ (X.varietyDim K)
      (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs i)) = 0 :=
    snapperIntersection_eq_zero_of_varietyDim_lt κ hVlt _
  have hmaxV : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z =
      (𝒳 ↘ Spec (.of R)) (ιV (genericPoint V))) (ιV (genericPoint V)) := by
    rw [hgenV, hξs]; exact hξmax
  have hreal := hax7.2 V ιV hfacV hmaxV
  rw [hgenV, hsnap, Int.cast_zero, mul_zero] at hreal
  exact measure_eq_zero_of_real_eq_zero_uniq ν hreal

private lemma smul_cancel_of_pos_uniq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {c : ℕ} (hc : 0 < c) (h : ((c : ℕ) : ℝ≥0∞) • μ = ((c : ℕ) : ℝ≥0∞) • ν) : μ = ν := by
  ext s hs
  have hs' := congrArg (fun m : Measure α ↦ m s) h
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hs'
  have hc0 : ((c : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hctop : ((c : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top c
  exact (ENNReal.mul_right_inj hc0 hctop).mp hs'

private lemma eq_of_algebraicSemipositiveModelMetric {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of K))]
    {μ₁ μ₂ : ChambertLoirFamily K X (X.varietyDim K)}
    (hμ₁ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ₁)
    (hμ₂ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ₂)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    μ₁ Ls ms = μ₂ Ls ms := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  let ν₁ : Measure (X.BerkovichAnalytification K) := (μ₁ Ls ms : Measure _)
  let ν₂ : Measure (X.BerkovichAnalytification K) := (μ₂ Ls ms : Measure _)
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  obtain ⟨𝒳, _, _, j, h𝒳, ℒs, es, hnef, hind⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  let S : Set (X.BerkovichAnalytification K) :=
    {p : X.BerkovichAnalytification K |
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒳 p) ∧
      (let _ := (specialFiberResidueFieldHom K 𝒳
        (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
       Algebra.trdeg κ (𝒳.residueField (reductionCenter h𝒳 p)) = (d : Cardinal))}
  obtain ⟨hS_fin, hS_gen⟩ := finite_topDim_reduction_points h𝒳
  have hS_null₁ : ν₁ Sᶜ = 0 :=
    measure_topDim_compl_eq_zero_uniq h𝒳 μ₁ hμ₁ Ls ms ℒs es hnef hind
  have hS_null₂ : ν₂ Sᶜ = 0 :=
    measure_topDim_compl_eq_zero_uniq h𝒳 μ₂ hμ₂ Ls ms ℒs es hnef hind
  obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 S hS_fin hS_gen
  let ℒs' : Fin d → InvertibleSheaf 𝒳' := fun i ↦ (InvertibleSheaf.pullback π).obj (ℒs i)
  have hnef' : ∀ i, IsVerticallyNefOver K 𝒳' (ℒs' i) := fun i ↦
    (hnef i).pullback π hπ_over
  have hind'_ex : ∀ i, ∃ e : (InvertibleSheaf.pullback j').obj (ℒs' i) ≅ Ls i,
      IsInducedByModel h𝒳' (ℒs' i) e (ms i) := fun i ↦
    (hind i).pullback_self h𝒳 h𝒳' π hπ_over hπ_comm
  choose es' hind' using hind'_ex
  apply Subtype.ext
  refine measure_eq_of_finite_support_uniq (ν₁ := ν₁) (ν₂ := ν₂)
    hS_fin hS_null₁ hS_null₂ fun x hxS ↦ ?_
  let ξ : 𝒳' := reductionCenter h𝒳' x
  have hmass_eq : ∀ (ν : Measure (X.BerkovichAnalytification K)), ν Sᶜ = 0 →
      ν {x} = ν {p | reductionCenter h𝒳' p = ξ} := fun ν hν ↦ by
    refine measure_eq_of_inter_eq_uniq ν hν ?_
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, hpS⟩; exact ⟨rfl, hpS⟩
    · rintro ⟨hred, hpS⟩; exact ⟨hInj hpS hxS hred, hpS⟩
  rw [hmass_eq ν₁ hS_null₁, hmass_eq ν₂ hS_null₂]
  have hax₁ := ((isChambertLoirMeasureFamily_def K d μ₁).mp hμ₁).2.2.2.2.2.2.1
    𝒳' j' h𝒳' Ls ms ℒs' es' hnef' hind'
  have hax₂ := ((isChambertLoirMeasureFamily_def K d μ₂).mp hμ₂).2.2.2.2.2.2.1
    𝒳' j' h𝒳' Ls ms ℒs' es' hnef' hind'
  have hξ : (𝒳' ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R :=
    reductionCenter_over_eq_closedPoint h𝒳' x
  by_cases hmax : Maximal (fun z : 𝒳' ↦ (𝒳' ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ
  · have _ : IsProper (𝒳' ↘ Spec (.of R)) := h𝒳'.isProper_model
    obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, _⟩ :=
      exists_integral_specialFiber_component K 𝒳' hξ
    have hmaxV : Maximal (fun z : 𝒳' ↦ (𝒳' ↘ Spec (.of R)) z =
        (𝒳' ↘ Spec (.of R)) (ιV (genericPoint V))) (ιV (genericPoint V)) := by
      rw [hgenV, hξ]; exact hmax
    have hreal₁ := hax₁.2 V ιV hfacV hmaxV
    have hreal₂ := hax₂.2 V ιV hfacV hmaxV
    rw [hgenV] at hreal₁ hreal₂
    have hreal_eq : ν₁.real {p | reductionCenter h𝒳' p = ξ} =
        ν₂.real {p | reductionCenter h𝒳' p = ξ} := hreal₁.trans hreal₂.symm
    have hfin₁ : ν₁ {p | reductionCenter h𝒳' p = ξ} ≠ ∞ := measure_ne_top ν₁ _
    have hfin₂ : ν₂ {p | reductionCenter h𝒳' p = ξ} ≠ ∞ := measure_ne_top ν₂ _
    rw [← ENNReal.ofReal_toReal hfin₁, ← ENNReal.ofReal_toReal hfin₂,
      ← Measure.real_def, ← Measure.real_def, hreal_eq]
  · have hsub : {p : X.BerkovichAnalytification K | reductionCenter h𝒳' p = ξ} ⊆
        {p : X.BerkovichAnalytification K | Maximal (fun z : 𝒳' ↦
          (𝒳' ↘ Spec (.of R)) z = (𝒳' ↘ Spec (.of R)) (reductionCenter h𝒳' p))
          (reductionCenter h𝒳' p)}ᶜ := fun p hp hpm ↦ by
      have hp' : reductionCenter h𝒳' p = ξ := hp
      dsimp only [Set.mem_ofPred_eq] at hpm
      rw [hp', hξ] at hpm
      exact hmax hpm
    rw [measure_mono_null hsub hax₁.1, measure_mono_null hsub hax₂.1]

/-- Any two valid Chambert–Loir measure families on an integral proper `K`-variety `X` agree on
all `d`-tuples of continuous semipositive metrics. -/
theorem eq_of_isChambertLoirMeasureFamily_pure {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of K))] [CompactSpace (X.BerkovichAnalytification K)]
    {μ₁ μ₂ : ChambertLoirFamily K X (X.varietyDim K)}
    (hμ₁ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ₁)
    (hμ₂ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ₂)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    μ₁ Ls ms = μ₂ Ls ms := by
  have hmodel : ∀ (Ls' : Fin (X.varietyDim K) → InvertibleSheaf X)
      (ms' : ∀ i, ContinuousMetric K (Ls' i)),
      (∀ i, IsSemipositiveModelMetric K (ms' i)) → μ₁ Ls' ms' = μ₂ Ls' ms' := by
    intro Ls' ms' hms'
    have hms'_ex : ∀ i, ∃ k : ℕ, 0 < k ∧ IsAlgebraicSemipositiveModelMetric K ((ms' i).pow k) :=
      fun i ↦ (isSemipositiveModelMetric_iff K (ms' i)).mp (hms' i)
    choose ks hks_pos hks_alg using hms'_ex
    have hprod_pos : 0 < ∏ i : Fin (X.varietyDim K), ks i := Finset.prod_pos fun i _ ↦ hks_pos i
    have hpow₁ := hμ₁.pow_all Ls' ms'
      (fun i ↦ IsSemipositiveModelMetric.isContinuousSemipositive (hms' i)) ks hks_pos
    have hpow₂ := hμ₂.pow_all Ls' ms'
      (fun i ↦ IsSemipositiveModelMetric.isContinuousSemipositive (hms' i)) ks hks_pos
    have heq_pow := eq_of_algebraicSemipositiveModelMetric hμ₁ hμ₂
      (fun i ↦ (Ls' i).npow (ks i)) (fun i ↦ (ms' i).pow (ks i)) hks_alg
    rw [hpow₁, hpow₂] at heq_pow
    have hcoe_nsmul : ∀ {α : Type u} [MeasurableSpace α] (m : ℕ) (ν : FiniteMeasure α),
        ((m • ν : FiniteMeasure α) : Measure α) = ((m : ℕ) : ℝ≥0∞) • (ν : Measure α) := by
      intro α _ m ν
      induction m with
      | zero => simp
      | succ m ih =>
        rw [succ_nsmul]
        change ((m • ν : FiniteMeasure α) : Measure α) + (ν : Measure α) = _
        rw [ih, Nat.cast_succ, add_smul, one_smul]
    have hmeas_pow := congrArg (fun ν : FiniteMeasure (X.BerkovichAnalytification K) ↦
      (ν : Measure (X.BerkovichAnalytification K))) heq_pow
    rw [hcoe_nsmul, hcoe_nsmul] at hmeas_pow
    exact Subtype.ext (smul_cancel_of_pos_uniq hprod_pos hmeas_pow)
  have hseq_exists : ∀ i : Fin (X.varietyDim K), ∃ seq : ℕ → ContinuousMetric K (Ls i),
      (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
      Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
    fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (hms i)
  choose seq hseq_model hseq_tend using hseq_exists
  have hseq_csp : ∀ i j, IsContinuousSemipositive K (seq i j) :=
    fun i j ↦ IsSemipositiveModelMetric.isContinuousSemipositive (hseq_model i j)
  have hμ₁' := (isChambertLoirMeasureFamily_def K (X.varietyDim K) μ₁).mp hμ₁
  have hμ₂' := (isChambertLoirMeasureFamily_def K (X.varietyDim K) μ₂).mp hμ₂
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  let _ : (μ₁ Ls ms : Measure (X.BerkovichAnalytification K)).Regular :=
    hμ₁'.2.2.2.2.2.2.2 Ls ms hms
  let _ : (μ₂ Ls ms : Measure (X.BerkovichAnalytification K)).Regular :=
    hμ₂'.2.2.2.2.2.2.2 Ls ms hms
  apply Subtype.ext
  refine measure_eq_of_testAgainstNN_eq
    (μ := (μ₁ Ls ms : Measure (X.BerkovichAnalytification K)))
    (ν := (μ₂ Ls ms : Measure (X.BerkovichAnalytification K))) fun f ↦ ?_
  have hlim₁ := hμ₁'.2.2.2.2.2.1 Ls seq ms hseq_csp hms hseq_tend f
  have hlim₂ := hμ₂'.2.2.2.2.2.1 Ls seq ms hseq_csp hms hseq_tend f
  have heq_seq : ∀ j : ℕ,
      (μ₁ Ls (fun i ↦ seq i j)).testAgainstNN f =
        (μ₂ Ls (fun i ↦ seq i j)).testAgainstNN f := fun j ↦ by
    rw [hmodel Ls (fun i ↦ seq i j) (fun i ↦ hseq_model i j)]
  have hlim_eq : (μ₁ Ls ms).testAgainstNN f = (μ₂ Ls ms).testAgainstNN f :=
    tendsto_nhds_unique (hlim₁.congr heq_seq) hlim₂
  rw [← FiniteMeasure.testAgainstNN_coe_eq, ← FiniteMeasure.testAgainstNN_coe_eq, hlim_eq]

end ChambertLoirUniqueness

end AlgebraicGeometry
