module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import TauCeti.Probability.Martingale.NullAugmentation
public import TauCeti.Probability.Process.Predictable.Basic

/-!
# Null-Augmented Product Filtered Extensions and Martingale Immersion

This module constructs the null-augmented completed product filtered probability space
`(NullMeasurableSpace (Ω × Ω_W) (P.prod P_W), (extProdFiltration ℱ ℱ_W).nullAugment (P.prod P_W),
(P.prod P_W).completion)` used to enlarge a filtered probability space by an independent
cylindrical Brownian space without typeclass diamonds, and proves:

1. Measure preservation of the first projection (`measurePreserving_fst_prod_completion`).
2. Immersion of conditional expectations (`condExp_comp_fst_prod_nullAugment`).
3. Lifting of cylindrical pre-Brownian motions (`isCylindricalPreBrownian_prod_snd_nullAugment`).
4. Product orthogonality of independent martingales (`martingale_mul_prod_fst_snd`).
5. Null-set cleaning (`cleanContinuousZeroProcess`) upgrading a.s. continuous, a.s. zero-at-zero
   processes to everywhere continuous, strongly adapted, strongly predictable modifications.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section NullAugmentedProduct

/-- Product filtration `(ℱ t).comap Prod.fst ⊔ (ℱ_W t).comap Prod.snd` on `Ω × Ω_W`. -/
def extProdFiltration {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω] [mΩ_W : MeasurableSpace Ω_W]
    (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Ω_W)) where
  seq t := (ℱ t).comap Prod.fst ⊔ (ℱ_W t).comap Prod.snd
  mono' _ _ hst :=
    sup_le_sup (MeasurableSpace.comap_mono (ℱ.mono hst))
      (MeasurableSpace.comap_mono (ℱ_W.mono hst))
  le' t :=
    sup_le ((MeasurableSpace.comap_mono (ℱ.le t)).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono (ℱ_W.le t)).trans measurable_snd.comap_le)

/-- Pointwise evaluation of `extProdFiltration`. -/
@[simp] theorem extProdFiltration_apply {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W)
    (t : ℝ≥0) :
    extProdFiltration ℱ ℱ_W t = (ℱ t).comap Prod.fst ⊔ (ℱ_W t).comap Prod.snd := rfl

private lemma extProdFiltration_eq_generateFrom {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W)
    (t : ℝ≥0) :
    extProdFiltration ℱ ℱ_W t =
      MeasurableSpace.generateFrom
        {s : Set (Ω × Ω_W) |
          ∃ A B, MeasurableSet[ℱ t] A ∧ MeasurableSet[ℱ_W t] B ∧ s = A ×ˢ B} := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro s ⟨A, hA, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨A, Set.univ, hA, MeasurableSet.univ, by ext ⟨_, _⟩; simp⟩
  · rintro s ⟨B, hB, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, B, MeasurableSet.univ, hB, by ext ⟨_, _⟩; simp⟩
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    have hprod : A ×ˢ B = (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) := by ext ⟨_, _⟩; simp
    have h1 : MeasurableSet[extProdFiltration ℱ ℱ_W t] (Prod.fst ⁻¹' A) :=
      (le_sup_left : (ℱ t).comap Prod.fst ≤ extProdFiltration ℱ ℱ_W t) _ ⟨A, hA, rfl⟩
    have h2 : MeasurableSet[extProdFiltration ℱ ℱ_W t] (Prod.snd ⁻¹' B) :=
      (le_sup_right : (ℱ_W t).comap Prod.snd ≤ extProdFiltration ℱ ℱ_W t) _ ⟨B, hB, rfl⟩
    rw [hprod]; exact h1.inter h2

private lemma isPiSystem_prodRects {Ω Ω_W : Type*} {m₁ : MeasurableSpace Ω}
    {m₂ : MeasurableSpace Ω_W} :
    IsPiSystem {s : Set (Ω × Ω_W) |
      ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ×ˢ B} := by
  rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
  exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩

private lemma setIntegral_eq_of_prodRects {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] {ℱ : Filtration ℝ≥0 mΩ} {ℱ_W : Filtration ℝ≥0 mΩ_W}
    {P : Measure Ω} {P_W : Measure Ω_W}
    {s : ℝ≥0} {f g : Ω × Ω_W → ℝ} (hf : Integrable f (P.prod P_W))
    (hg : Integrable g (P.prod P_W))
    (hrect : ∀ A B, MeasurableSet[ℱ s] A → MeasurableSet[ℱ_W s] B →
      ∫ p in A ×ˢ B, f p ∂(P.prod P_W) = ∫ p in A ×ˢ B, g p ∂(P.prod P_W)) :
    ∀ E, MeasurableSet[extProdFiltration ℱ ℱ_W s] E →
      ∫ p in E, f p ∂(P.prod P_W) = ∫ p in E, g p ∂(P.prod P_W) := by
  let S : Set (Set (Ω × Ω_W)) :=
    {E | ∃ A B, MeasurableSet[ℱ s] A ∧ MeasurableSet[ℱ_W s] B ∧ E = A ×ˢ B}
  have hgen := extProdFiltration_eq_generateFrom ℱ ℱ_W s
  have hpi : IsPiSystem S := isPiSystem_prodRects
  intro E hE
  refine MeasurableSpace.induction_on_inter hgen hpi (by simp)
    (fun E hE ↦ by rcases hE with ⟨A, B, hA, hB, rfl⟩; exact hrect A B hA hB) ?_ ?_ E hE
  · intro E hE ih
    have hEm : MeasurableSet E := (extProdFiltration ℱ ℱ_W).le s E hE
    have h1 := integral_add_compl hEm hf
    have h2 := integral_add_compl hEm hg
    have huniv : ∫ p, f p ∂(P.prod P_W) = ∫ p, g p ∂(P.prod P_W) := by
      simpa only [Set.univ_prod_univ, Measure.restrict_univ] using
        hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    linarith
  · intro F hdisj hFm ih
    have hF : ∀ i, MeasurableSet (F i) := fun i ↦ (extProdFiltration ℱ ℱ_W).le s _ (hFm i)
    rw [integral_iUnion hF hdisj hf.integrableOn, integral_iUnion hF hdisj hg.integrableOn]
    exact tsum_congr ih

/-- Explicit identity coercion from `NullMeasurableSpace α μ` to `α` that keeps projections
well-typed under `implicit` transparency. -/
def fromNullMeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    NullMeasurableSpace α μ → α := id

/-- Null-augmented product filtration on `NullMeasurableSpace (Ω × Ω_W) (P.prod P_W)`. -/
def nullProdFiltration {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω] [mΩ_W : MeasurableSpace Ω_W]
    (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W)
    (P : Measure Ω) (P_W : Measure Ω_W) :
    Filtration ℝ≥0
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω × Ω_W) (P.prod P_W))) :=
  (extProdFiltration ℱ ℱ_W).nullAugment (P.prod P_W)

/-- Completed product measure on `NullMeasurableSpace (Ω × Ω_W) (P.prod P_W)`. -/
def nullProdMeasure {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω] [mΩ_W : MeasurableSpace Ω_W]
    (P : Measure Ω) (P_W : Measure Ω_W) :
    Measure (NullMeasurableSpace (Ω × Ω_W) (P.prod P_W)) :=
  (P.prod P_W).completion

/-- `nullProdMeasure P P_W` is a probability measure whenever `P` and `P_W` are. -/
instance instIsProbabilityMeasureNullProdMeasure {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (P : Measure Ω) (P_W : Measure Ω_W) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P_W] :
    IsProbabilityMeasure (nullProdMeasure P P_W) :=
  ⟨((P.prod P_W).completion_apply Set.univ).trans measure_univ⟩

private lemma measurePreserving_fromNullMeasurable {α : Type*} [mα : MeasurableSpace α]
    (μ : Measure α) :
    MeasurePreserving (fromNullMeasurable : NullMeasurableSpace α μ → α) μ.completion μ :=
  μ.measurePreserving_id_completion

/-- The first projection from `NullMeasurableSpace (Ω × Ω_W) (P.prod P_W)` equipped with
`nullProdMeasure P P_W` to `(Ω, P)` is measure-preserving. -/
theorem measurePreserving_fst_prod_completion {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (P : Measure Ω) (P_W : Measure Ω_W)
    [IsProbabilityMeasure P_W] :
    MeasurePreserving
      (fun p : NullMeasurableSpace (Ω × Ω_W) (P.prod P_W) ↦ (fromNullMeasurable p).1)
      (nullProdMeasure P P_W) P :=
  (MeasureTheory.measurePreserving_fst (μ := P) (ν := P_W)).comp
    (measurePreserving_fromNullMeasurable (P.prod P_W))

/-- The pullback of `ℱ t` along the first projection is contained in `nullProdFiltration`. -/
theorem comap_fst_le_nullProdFiltration {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W)
    (P : Measure Ω) (P_W : Measure Ω_W) (t : ℝ≥0) :
    (ℱ t).comap
        (fun p : NullMeasurableSpace (Ω × Ω_W) (P.prod P_W) ↦ (fromNullMeasurable p).1) ≤
      nullProdFiltration ℱ ℱ_W P P_W t :=
  (le_sup_left : (ℱ t).comap Prod.fst ≤ extProdFiltration ℱ ℱ_W t).trans
    ((extProdFiltration ℱ ℱ_W).le_nullAugment (P.prod P_W) t)

/-- Lifting a conditional expectation from `(Ω, ℱ, P)` to the null-augmented product space
preserves conditional expectation almost everywhere. -/
theorem condExp_comp_fst_prod_nullAugment {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W)
    (P : Measure Ω) (P_W : Measure Ω_W) [IsProbabilityMeasure P] [IsProbabilityMeasure P_W]
    {s : ℝ≥0} {f : Ω → ℝ} (hf : Integrable f P) :
    (nullProdMeasure P P_W)[
        (fun p : NullMeasurableSpace (Ω × Ω_W) (P.prod P_W) ↦ f (fromNullMeasurable p).1) |
        nullProdFiltration ℱ ℱ_W P P_W s] =ᵐ[nullProdMeasure P P_W]
      fun p : NullMeasurableSpace (Ω × Ω_W) (P.prod P_W) ↦
        P[f | ℱ s] (fromNullMeasurable p).1 := by
  let P₀ : Measure (Ω × Ω_W) := P.prod P_W
  let ℱ₀ := extProdFiltration ℱ ℱ_W
  have hf₀ : Integrable (fun p : Ω × Ω_W ↦ f p.1) P₀ :=
    MeasureTheory.measurePreserving_fst.integrable_comp_of_integrable hf
  have hce_base : P₀[(fun p : Ω × Ω_W ↦ f p.1) | ℱ₀ s] =ᵐ[P₀]
      fun p : Ω × Ω_W ↦ P[f | ℱ s] p.1 := by
    have hg_int : Integrable (fun p : Ω × Ω_W ↦ P[f | ℱ s] p.1) P₀ :=
      MeasureTheory.measurePreserving_fst.integrable_comp_of_integrable integrable_condExp
    have hg_sm : StronglyMeasurable[ℱ₀ s] (fun p : Ω × Ω_W ↦ P[f | ℱ s] p.1) :=
      (stronglyMeasurable_condExp.comp_measurable (comap_measurable Prod.fst)).mono le_sup_left
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ₀.le s) hf₀
      (fun _ _ _ ↦ hg_int.integrableOn) (fun E hE _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
    exact setIntegral_eq_of_prodRects hg_int hf₀ (fun A B hA hB ↦ by
      rw [← Measure.prod_restrict]
      have h1 := integral_prod_mul (μ := P.restrict A) (ν := P_W.restrict B)
        (f := fun ω ↦ P[f | ℱ s] ω) (g := fun _ : Ω_W ↦ (1 : ℝ))
      have h2 := integral_prod_mul (μ := P.restrict A) (ν := P_W.restrict B)
        (f := f) (g := fun _ : Ω_W ↦ (1 : ℝ))
      simp only [mul_one] at h1 h2
      rw [h1, h2, setIntegral_condExp (ℱ.le s) hf hA]) E hE
  refine (ℱ₀.condExp_nullAugment_completion (P := P₀) s hf₀.aestronglyMeasurable).trans ?_
  rw [P₀.ae_completion]
  exact hce_base

private lemma indep_comap_snd_prod_sup {Ω Ω_W : Type*} {m₁ : MeasurableSpace Ω}
    {m₂ m₃ : MeasurableSpace Ω_W} [mΩ : MeasurableSpace Ω] [mΩ_W : MeasurableSpace Ω_W]
    {P : Measure Ω} {P_W : Measure Ω_W} [IsProbabilityMeasure P] [IsProbabilityMeasure P_W]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ_W) (hm₃ : m₃ ≤ mΩ_W) (hind : Indep m₂ m₃ P_W) :
    Indep (m₂.comap Prod.snd) (m₁.comap Prod.fst ⊔ m₃.comap Prod.snd) (P.prod P_W) := by
  let S₁₃ : Set (Set (Ω × Ω_W)) :=
    {s | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₃] B ∧ s = A ×ˢ B}
  have hle₂ : m₂.comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω_W)) :=
    (MeasurableSpace.comap_mono hm₂).trans measurable_snd.comap_le
  have hle₁₃ :
      m₁.comap Prod.fst ⊔ m₃.comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω_W)) :=
    sup_le ((MeasurableSpace.comap_mono hm₁).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hm₃).trans measurable_snd.comap_le)
  have hgen₁₃ : m₁.comap Prod.fst ⊔ m₃.comap Prod.snd = MeasurableSpace.generateFrom S₁₃ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro s ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by ext ⟨_, _⟩; simp⟩
    · rintro s ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by ext ⟨_, _⟩; simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      have hprod : A ×ˢ B = (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) := by ext ⟨_, _⟩; simp
      have h1 : MeasurableSet[m₁.comap Prod.fst ⊔ m₃.comap Prod.snd] (Prod.fst ⁻¹' A) :=
        (le_sup_left : m₁.comap Prod.fst ≤ m₁.comap Prod.fst ⊔ m₃.comap Prod.snd) _ ⟨A, hA, rfl⟩
      have h2 : MeasurableSet[m₁.comap Prod.fst ⊔ m₃.comap Prod.snd] (Prod.snd ⁻¹' B) :=
        (le_sup_right : m₃.comap Prod.snd ≤ m₁.comap Prod.fst ⊔ m₃.comap Prod.snd) _ ⟨B, hB, rfl⟩
      rw [hprod]; exact h1.inter h2
  refine IndepSets.indep hle₂ hle₁₃
    (@MeasurableSpace.isPiSystem_measurableSet _ (m₂.comap Prod.snd)) isPiSystem_prodRects
    (@MeasurableSpace.generateFrom_measurableSet _ (m₂.comap Prod.snd)).symm hgen₁₃ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨C, hC, rfl⟩ ⟨A, B, hA, hB, rfl⟩
  have hinter : (Prod.snd ⁻¹' C) ∩ (A ×ˢ B) = A ×ˢ (C ∩ B) := by ext ⟨_, _⟩; simp [and_left_comm]
  have hpre : (Prod.snd : Ω × Ω_W → Ω_W) ⁻¹' C = (Set.univ : Set Ω) ×ˢ C := by ext ⟨_, _⟩; simp
  rw [hinter, hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, (Indep_iff _ _ _).1 hind C B hC hB, mul_left_comm]

/-- A cylindrical pre-Brownian motion `W` on `(Ω_W, ℱ_W, P_W)` lifts via `Prod.snd` to a
cylindrical pre-Brownian motion on the null-augmented completed product space. -/
theorem isCylindricalPreBrownian_prod_snd_nullAugment {Ω Ω_W κ : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W)
    (P : Measure Ω) (P_W : Measure Ω_W) [IsProbabilityMeasure P] [IsProbabilityMeasure P_W]
    {W : κ → ℝ≥0 → Ω_W → ℝ} (hW : IsCylindricalPreBrownian ℱ_W W P_W) :
    IsCylindricalPreBrownian (nullProdFiltration ℱ ℱ_W P P_W)
      (fun k t (p : NullMeasurableSpace (Ω × Ω_W) (P.prod P_W)) ↦ W k t (fromNullMeasurable p).2)
      (nullProdMeasure P P_W) := by
  let P₀ : Measure (Ω × Ω_W) := P.prod P_W
  let ℱ₀ := extProdFiltration ℱ ℱ_W
  let snd₀ : NullMeasurableSpace (Ω × Ω_W) P₀ → Ω_W := fun p ↦ (fromNullMeasurable p).2
  have hsnd : MeasurePreserving snd₀ (nullProdMeasure P P_W) P_W :=
    (MeasureTheory.measurePreserving_snd (μ := P) (ν := P_W)).comp
      (measurePreserving_fromNullMeasurable P₀)
  have hmeas_inc_k : ∀ k s t, Measurable (W k t - W k s) := fun k s t ↦
    ((hW.adapted k t).mono (ℱ_W.le t) le_rfl).sub ((hW.adapted k s).mono (ℱ_W.le s) le_rfl)
  refine ⟨fun k ↦ ⟨fun I ↦ ((hW.isPreBrownianReal k).hasLaw I).comp hsnd.hasLaw⟩,
    fun k t ↦ (((hW.adapted k t).comp (comap_measurable Prod.snd)).mono le_sup_right le_rfl).mono
      (ℱ₀.le_nullAugment P₀ t) le_rfl, ?_, ?_⟩
  · intro s t hst
    have hmeas_inc : Measurable (fun ω₂ (k : κ) ↦ W k t ω₂ - W k s ω₂) :=
      Measurable.of_eval fun k ↦ hmeas_inc_k k s t
    have hind₀ := indep_comap_snd_prod_sup (P := P) (P_W := P_W) (ℱ.le s)
      hmeas_inc.comap_le (ℱ_W.le s) (hW.indep_pi_sub hst)
    have hcomp :
        MeasurableSpace.comap (fun p (k : κ) ↦ W k t (snd₀ p) - W k s (snd₀ p)) inferInstance =
          (MeasurableSpace.comap (fun ω₂ (k : κ) ↦ W k t ω₂ - W k s ω₂)
            inferInstance).comap snd₀ := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hcomp, Indep_iff]
    intro C A hC hA
    obtain ⟨A₀, hA₀, hAA₀⟩ := (ℱ₀.measurableSet_nullAugment_iff P₀ s A).mp hA
    have hC' : MeasurableSet[(MeasurableSpace.comap (fun ω₂ (k : κ) ↦ W k t ω₂ - W k s ω₂)
        inferInstance).comap Prod.snd] (C : Set (Ω × Ω_W)) := hC
    have hinter_ae : (C ∩ A : Set (Ω × Ω_W)) =ᵐ[P₀] C ∩ A₀ :=
      EventuallyEqSet.inter EventuallyEqSet.rfl hAA₀
    change P₀.completion (C ∩ A) = P₀.completion C * P₀.completion A
    calc P₀.completion (C ∩ A)
        = P₀ (C ∩ A) := P₀.completion_apply _
      _ = P₀ (C ∩ A₀) := measure_congr hinter_ae
      _ = P₀ C * P₀ A₀ := (Indep_iff _ _ _).mp hind₀ C A₀ hC' hA₀
      _ = P₀.completion C * P₀.completion A :=
          congrArg₂ (· * ·) (P₀.completion_apply _).symm
            ((measure_congr hAA₀).symm.trans (P₀.completion_apply _).symm)
  · intro k l hkl s t hst
    let f : Ω_W → ℝ := W k t - W k s
    let g : Ω_W → ℝ := W l t - W l s
    have hf : Measurable f := hmeas_inc_k k s t
    have hg : Measurable g := hmeas_inc_k l s t
    have hind : IndepFun f g P_W := hW.indepFun_sub_of_ne hkl hst
    rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at hind
    change IndepFun (f ∘ snd₀) (g ∘ snd₀) (nullProdMeasure P P_W)
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (hf.comp hsnd.measurable).aemeasurable (hg.comp hsnd.measurable).aemeasurable]
    have hpair : (fun p ↦ ((f ∘ snd₀) p, (g ∘ snd₀) p)) = (fun ω₂ ↦ (f ω₂, g ω₂)) ∘ snd₀ := rfl
    rw [hpair, ← Measure.map_map (hf.prodMk hg) hsnd.measurable,
      ← Measure.map_map hf hsnd.measurable, ← Measure.map_map hg hsnd.measurable, hsnd.map_eq]
    exact hind

/-- Product orthogonality: if `X` is a square-integrable `ℱ`-martingale on `(Ω, P)` and `Y` is a
square-integrable `ℱ_W`-martingale on `(Ω_W, P_W)`, then the lifted product `X(p.1) * Y(p.2)` is
a martingale on the null-augmented completed product space. -/
theorem martingale_mul_prod_fst_snd {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] {ℱ : Filtration ℝ≥0 mΩ} {ℱ_W : Filtration ℝ≥0 mΩ_W}
    {P : Measure Ω} {P_W : Measure Ω_W} [IsProbabilityMeasure P] [IsProbabilityMeasure P_W]
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω_W → ℝ}
    (hX : Martingale X ℱ P) (hY : Martingale Y ℱ_W P_W)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P_W) :
    Martingale
      (fun t (p : NullMeasurableSpace (Ω × Ω_W) (P.prod P_W)) ↦
        X t (fromNullMeasurable p).1 * Y t (fromNullMeasurable p).2)
      (nullProdFiltration ℱ ℱ_W P P_W) (nullProdMeasure P P_W) := by
  let P₀ : Measure (Ω × Ω_W) := P.prod P_W
  let ℱ₀ := extProdFiltration ℱ ℱ_W
  have hbase : Martingale (fun t (p : Ω × Ω_W) ↦ X t p.1 * Y t p.2) ℱ₀ P₀ := by
    have hsa : StronglyAdapted ℱ₀ (fun t (p : Ω × Ω_W) ↦ X t p.1 * Y t p.2) := fun t ↦
      ((hX.stronglyAdapted t).comp_measurable (comap_measurable Prod.fst) |>.mono le_sup_left).mul
        ((hY.stronglyAdapted t).comp_measurable (comap_measurable Prod.snd) |>.mono le_sup_right)
    refine ⟨hsa, fun s t hst ↦ ?_⟩
    have hint (r : ℝ≥0) : Integrable (fun p : Ω × Ω_W ↦ X r p.1 * Y r p.2) P₀ :=
      ((hX₂ r).comp_measurePreserving MeasureTheory.measurePreserving_fst).integrable_mul
        ((hY₂ r).comp_measurePreserving MeasureTheory.measurePreserving_snd)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ₀.le s) (hint t)
      (fun _ _ _ ↦ (hint s).integrableOn) (fun E hE _ ↦ ?_)
      (hsa s).aestronglyMeasurable).symm
    exact setIntegral_eq_of_prodRects (hint s) (hint t) (fun A B hA hB ↦ by
      rw [← Measure.prod_restrict, integral_prod_mul, integral_prod_mul,
        ← hX.setIntegral_eq hst hA, ← hY.setIntegral_eq hst hB]) E hE
  exact hbase.nullAugment

/-- Null-set cleaning on a null-augmented filtration: given a process `X` on
`(NullMeasurableSpace Ω₀ P₀, ℱ₀.nullAugment P₀, P₀.completion)` that is a.s. continuous, vanishes
a.s. at `0`, and is a.e. `ℱ₀.nullAugment P₀ t`-strongly measurable at every `t`, setting `X` to `0`
off the continuity-and-zero event yields an everywhere-continuous, everywhere-zero-at-`0`, strongly
adapted (hence strongly predictable) modification indistinguishable from `X`. -/
theorem cleanContinuousZeroProcess {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {P₀ : Measure Ω₀}
    {X : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    (hsa : ∀ t : ℝ≥0, ∃ g : NullMeasurableSpace Ω₀ P₀ → ℝ,
      StronglyMeasurable[ℱ₀.nullAugment P₀ t] g ∧ X t =ᵐ[P₀.completion] g)
    (hc : ∀ᵐ ω ∂P₀.completion, Continuous (fun t ↦ X t ω))
    (h0 : X 0 =ᵐ[P₀.completion] 0) :
    ∃ Y : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧ (∀ ω, Y 0 ω = 0) ∧
      StronglyAdapted (ℱ₀.nullAugment P₀) Y ∧ IsStronglyPredictable (ℱ₀.nullAugment P₀) Y ∧
      (∀ᵐ ω ∂P₀.completion, ∀ t : ℝ≥0, Y t ω = X t ω) := by
  let G : Set (NullMeasurableSpace Ω₀ P₀) := {ω | Continuous (fun t ↦ X t ω) ∧ X 0 ω = 0}
  have hG_ae : ∀ᵐ ω ∂P₀.completion, ω ∈ G := by
    filter_upwards [hc, h0] with ω h1 h2; exact ⟨h1, h2⟩
  have hG_null : P₀ (Gᶜ : Set Ω₀) = 0 :=
    (P₀.completion_apply (Gᶜ : Set Ω₀)).symm.trans (ae_iff.mp hG_ae)
  have hG_meas (t : ℝ≥0) : MeasurableSet[ℱ₀.nullAugment P₀ t] G :=
    compl_compl G ▸ (ℱ₀.measurableSet_nullAugment_of_null P₀ t hG_null).compl
  have hX_sm (t : ℝ≥0) : StronglyMeasurable[ℱ₀.nullAugment P₀ t] (X t) := by
    obtain ⟨g, hg, hXg⟩ := hsa t
    have hX_meas : Measurable[ℱ₀.nullAugment P₀ t] (X t) := fun s hs ↦ by
      obtain ⟨B, hB, hgB⟩ := (ℱ₀.measurableSet_nullAugment_iff P₀ t _).mp (hg.measurable hs)
      refine (ℱ₀.measurableSet_nullAugment_iff P₀ t _).mpr ⟨B, hB, ?_⟩
      have hXg₀ : ∀ᵐ ω ∂P₀, X t ω = g ω := by rwa [P₀.ae_completion] at hXg
      have hpre : (X t ⁻¹' s : Set Ω₀) =ᵐ[P₀] (g ⁻¹' s : Set Ω₀) :=
        hXg₀.mono fun ω hω ↦ show X t ω ∈ s ↔ g ω ∈ s by rw [hω]
      exact hpre.trans hgB
    exact hX_meas.stronglyMeasurable
  let Y : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun t ω ↦ G.indicator (X t) ω
  have hY_cont (ω : NullMeasurableSpace Ω₀ P₀) : Continuous (fun t ↦ Y t ω) := by
    by_cases hω : ω ∈ G
    · simpa only [Y, Set.indicator_of_mem hω] using hω.1
    · simpa only [Y, Set.indicator_of_notMem hω] using continuous_const
  have hY_zero (ω : NullMeasurableSpace Ω₀ P₀) : Y 0 ω = 0 := by
    by_cases hω : ω ∈ G
    · rw [show Y 0 ω = G.indicator (X 0) ω from rfl, Set.indicator_of_mem hω, hω.2]
    · rw [show Y 0 ω = G.indicator (X 0) ω from rfl, Set.indicator_of_notMem hω]
  have hY_sa : StronglyAdapted (ℱ₀.nullAugment P₀) Y := fun t ↦ (hX_sm t).indicator (hG_meas t)
  exact ⟨Y, hY_cont, hY_zero, hY_sa, hY_sa.isStronglyPredictable_of_continuous hY_cont,
    hG_ae.mono fun ω hω t ↦ Set.indicator_of_mem hω (X t)⟩

end NullAugmentedProduct

end ProbabilityTheory
