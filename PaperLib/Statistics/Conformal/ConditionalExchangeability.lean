module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Exchangeability.Family

/-!
# Conditional Exchangeability and Disjoint Index Splitting

Foundations for conditional exchangeability of random families indexed by arbitrary or finite
index sets:

1. **Finite-tuple equivalence (`PaperLib.ProbabilityTheory.exchangeableFamily_fin_iff_perm`,
   `PaperLib.ProbabilityTheory.ExchangeableAt.exchangeableFamily_fin`)**: equates
   `TauCeti.Probability.ExchangeableFamily` on `Fin m` with permutation invariance of the joint
   law under `Equiv.Perm (Fin m)`, and lifts `TauCeti.Probability.ExchangeableAt μ X m` to
   `ExchangeableFamily` on `Fin m`.
2. **Conditional exchangeability (`PaperLib.ProbabilityTheory.ConditionallyExchangeableFamily`)**:
   joint permutation invariance `(fun ω i ↦ X (σ i) ω, Θ ω) =ᵈ (fun ω i ↦ X i ω, Θ ω)` on
   arbitrary index types, avoiding standard Borel or regular conditional probability assumptions.
3. **Closure properties**: unconditional exchangeability (`exchangeableFamily`), reindexing along
   injective embeddings (`comp_embed`), coordinatewise jointly measurable transformations
   (`comp_measurable`), independence from the conditioning variable (`of_indepFun`), and disjoint
   subset conditioning of finite exchangeable families (`split_disjoint`).

## Main declarations

- `PaperLib.ProbabilityTheory.exchangeableFamily_fin_iff_perm`
- `PaperLib.ProbabilityTheory.ExchangeableAt.exchangeableFamily_fin`
- `PaperLib.ProbabilityTheory.ConditionallyExchangeableFamily`
- `PaperLib.ProbabilityTheory.conditionallyExchangeableFamily_iff`
- `PaperLib.ProbabilityTheory.ConditionallyExchangeableFamily.exchangeableFamily`
- `PaperLib.ProbabilityTheory.ConditionallyExchangeableFamily.comp_embed`
- `PaperLib.ProbabilityTheory.ConditionallyExchangeableFamily.comp_measurable`
- `PaperLib.ProbabilityTheory.ConditionallyExchangeableFamily.of_indepFun`
- `PaperLib.ProbabilityTheory.ConditionallyExchangeableFamily.split_disjoint`
-/

public section

open MeasureTheory Set ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section PermExtension

private noncomputable def extendInjectionsToPerm {m r : ℕ} (k l : Fin r → Fin m)
    (hk : Function.Injective k) (hl : Function.Injective l) : Equiv.Perm (Fin m) := by
  classical
  let eIn : {i : Fin m // i ∈ Set.range k} ≃ {i : Fin m // i ∈ Set.range l} :=
    (Equiv.ofInjective k hk).symm.trans (Equiv.ofInjective l hl)
  have hcard : Fintype.card {i : Fin m // i ∉ Set.range k} =
      Fintype.card {i : Fin m // i ∉ Set.range l} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr eIn]
  let eOut : {i : Fin m // i ∉ Set.range k} ≃ {i : Fin m // i ∉ Set.range l} :=
    Fintype.equivOfCardEq hcard
  exact (Equiv.sumCompl (· ∈ Set.range k)).symm.trans
    ((eIn.sumCongr eOut).trans (Equiv.sumCompl (· ∈ Set.range l)))

private theorem extendInjectionsToPerm_apply {m r : ℕ} (k l : Fin r → Fin m)
    (hk : Function.Injective k) (hl : Function.Injective l) (j : Fin r) :
    extendInjectionsToPerm k l hk hl (k j) = l j := by
  classical
  have h1 : (Equiv.sumCompl (· ∈ Set.range k)).symm (k j) =
      Sum.inl ⟨k j, ⟨j, rfl⟩⟩ :=
    (Equiv.symm_apply_eq (Equiv.sumCompl (· ∈ Set.range k))).mpr rfl
  simp [extendInjectionsToPerm, h1]

end PermExtension

/-- A sequence `X : ℕ → Ω → α` that is finitely exchangeable at length `m` with a.e. measurable
coordinates forms a `TauCeti.Probability.ExchangeableFamily` on `Fin m`. -/
theorem ExchangeableAt.exchangeableFamily_fin {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : ℕ → Ω → α} {m : ℕ} (h : TauCeti.Probability.ExchangeableAt μ X m)
    (hX : ∀ i : Fin m, AEMeasurable (X i.1) μ) :
    TauCeti.Probability.ExchangeableFamily μ (fun i : Fin m ↦ X i.1) := by
  refine TauCeti.Probability.ExchangeableFamily.intro fun r k l hk hl ↦ ?_
  let σ : Equiv.Perm (Fin m) := extendInjectionsToPerm k l hk hl
  have hmeas : Measurable (fun y : Fin m → α ↦ fun j : Fin r ↦ y (k j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (k j)
  have hX' : AEMeasurable (fun ω (i : Fin m) ↦ X i.1 ω) μ := AEMeasurable.of_eval hX
  have hσX : AEMeasurable (fun ω (i : Fin m) ↦ X (σ i).1 ω) μ :=
    AEMeasurable.of_eval fun i ↦ hX (σ i)
  have h1 : TauCeti.Probability.blockLaw μ (fun i : Fin m ↦ X i.1) l =
      (TauCeti.Probability.blockLaw μ X (fun i : Fin m ↦ (σ i).1)).map
        (fun y j ↦ y (k j)) := by
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hσX]
    congr 1 with ω j
    simp [σ, extendInjectionsToPerm_apply]
  have h2 : TauCeti.Probability.blockLaw μ (fun i : Fin m ↦ X i.1) k =
      (TauCeti.Probability.prefixLaw μ X m).map (fun y j ↦ y (k j)) := by
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
      TauCeti.Probability.blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hX']
    rfl
  rw [h1, h2, h σ]

section ConditionalExchangeability

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- On `Fin m`, for a.e. measurable coordinates, `TauCeti.Probability.ExchangeableFamily` is
equivalent to invariance of the joint law `μ.map (fun ω i ↦ X i ω)` under every permutation
`σ : Equiv.Perm (Fin m)`. -/
theorem exchangeableFamily_fin_iff_perm {m : ℕ} {μ : Measure Ω} {X : Fin m → Ω → α}
    (hX : ∀ i : Fin m, AEMeasurable (X i) μ) :
    TauCeti.Probability.ExchangeableFamily μ X ↔
      ∀ σ : Equiv.Perm (Fin m), μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω) := by
  refine ⟨fun h σ ↦ ?_, fun h ↦ TauCeti.Probability.ExchangeableFamily.intro fun r k l hk hl ↦ ?_⟩
  · have hblk := h.blockLaw_eq σ (Equiv.refl (Fin m)) σ.injective (Equiv.refl _).injective
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def] at hblk
    exact hblk
  · let σ : Equiv.Perm (Fin m) := extendInjectionsToPerm k l hk hl
    have hmeas : Measurable (fun y : Fin m → α ↦ fun j : Fin r ↦ y (k j)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (k j)
    have hX' : AEMeasurable (fun ω i ↦ X i ω) μ := AEMeasurable.of_eval hX
    have hσX : AEMeasurable (fun ω i ↦ X (σ i) ω) μ := AEMeasurable.of_eval fun i ↦ hX (σ i)
    have h1 : TauCeti.Probability.blockLaw μ X l =
        (μ.map (fun ω i ↦ X (σ i) ω)).map (fun y j ↦ y (k j)) := by
      rw [TauCeti.Probability.blockLaw_def,
        AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hσX]
      congr 1 with ω j
      simp [σ, extendInjectionsToPerm_apply]
    have h2 : TauCeti.Probability.blockLaw μ X k =
        (μ.map (fun ω i ↦ X i ω)).map (fun y j ↦ y (k j)) := by
      rw [TauCeti.Probability.blockLaw_def,
        AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hX']
      rfl
    rw [h1, h2, h σ]

/-- Conditional exchangeability of a family `X : ι → Ω → α` given `Θ : Ω → τ`: the joint law
`(fun ω i ↦ X (σ i) ω, Θ ω)` is invariant under every permutation `σ : Equiv.Perm ι`. -/
def ConditionallyExchangeableFamily {τ : Type*} [MeasurableSpace τ]
    (μ : Measure Ω) (X : ι → Ω → α) (Θ : Ω → τ) : Prop :=
  ∀ σ : Equiv.Perm ι,
    μ.map (fun ω ↦ (fun i ↦ X (σ i) ω, Θ ω)) = μ.map (fun ω ↦ (fun i ↦ X i ω, Θ ω))

/-- Definitional unfolding of `ConditionallyExchangeableFamily`. -/
theorem conditionallyExchangeableFamily_iff {τ : Type*} [MeasurableSpace τ]
    (μ : Measure Ω) (X : ι → Ω → α) (Θ : Ω → τ) :
    ConditionallyExchangeableFamily μ X Θ ↔
      ∀ σ : Equiv.Perm ι,
        μ.map (fun ω ↦ (fun i ↦ X (σ i) ω, Θ ω)) = μ.map (fun ω ↦ (fun i ↦ X i ω, Θ ω)) :=
  Iff.rfl

/-- Dropping the conditioning variable from a conditionally exchangeable finite family yields an
unconditionally exchangeable family. -/
theorem ConditionallyExchangeableFamily.exchangeableFamily {m : ℕ} {τ : Type*}
    [MeasurableSpace τ] {μ : Measure Ω} {X : Fin m → Ω → α} {Θ : Ω → τ}
    (h : ConditionallyExchangeableFamily μ X Θ)
    (hX : ∀ i : Fin m, AEMeasurable (X i) μ) (hΘ : AEMeasurable Θ μ) :
    TauCeti.Probability.ExchangeableFamily μ X := by
  rw [exchangeableFamily_fin_iff_perm hX]
  intro σ
  have h1 : μ.map (fun ω i ↦ X (σ i) ω) =
      (μ.map (fun ω ↦ (fun i ↦ X (σ i) ω, Θ ω))).map Prod.fst := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((AEMeasurable.of_eval fun i ↦ hX (σ i)).prodMk hΘ)]
    rfl
  have h2 : μ.map (fun ω i ↦ X i ω) =
      (μ.map (fun ω ↦ (fun i ↦ X i ω, Θ ω))).map Prod.fst := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((AEMeasurable.of_eval hX).prodMk hΘ)]
    rfl
  rw [h1, h2, h σ]

/-- Conditional exchangeability is preserved under reindexing along an embedding `e : κ ↪ ι`. -/
theorem ConditionallyExchangeableFamily.comp_embed [Countable ι] {κ τ : Type*} [MeasurableSpace τ]
    {μ : Measure Ω} {X : ι → Ω → α} {Θ : Ω → τ}
    (h : ConditionallyExchangeableFamily μ X Θ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hΘ : AEMeasurable Θ μ) (e : κ ↪ ι) :
    ConditionallyExchangeableFamily μ (fun j ↦ X (e j)) Θ := by
  classical
  intro σ
  let σtilde : Equiv.Perm ι :=
    { toFun := fun i ↦ if hi : ∃ j : κ, e j = i then e (σ hi.choose) else i
      invFun := fun i ↦ if hi : ∃ j : κ, e j = i then e (σ.symm hi.choose) else i
      left_inv := fun i ↦ by
        by_cases hi : ∃ j : κ, e j = i
        · have hi' : ∃ j : κ, e j = e (σ hi.choose) := ⟨σ hi.choose, rfl⟩
          simp only [hi, hi', ↓reduceDIte]
          have hch : hi'.choose = σ hi.choose := e.injective hi'.choose_spec
          rw [hch, Equiv.symm_apply_apply, hi.choose_spec]
        · simp only [hi, ↓reduceDIte]
      right_inv := fun i ↦ by
        by_cases hi : ∃ j : κ, e j = i
        · have hi' : ∃ j : κ, e j = e (σ.symm hi.choose) := ⟨σ.symm hi.choose, rfl⟩
          simp only [hi, hi', ↓reduceDIte]
          have hch : hi'.choose = σ.symm hi.choose := e.injective hi'.choose_spec
          rw [hch, Equiv.apply_symm_apply, hi.choose_spec]
        · simp only [hi, ↓reduceDIte] }
  have hσtilde : ∀ j : κ, σtilde (e j) = e (σ j) := fun j ↦ by
    have hj : ∃ j' : κ, e j' = e j := ⟨j, rfl⟩
    simp only [σtilde, Equiv.coe_fn_mk, hj, ↓reduceDIte]
    rw [e.injective hj.choose_spec]
  let proj : (ι → α) × τ → (κ → α) × τ := fun p ↦ (fun j ↦ p.1 (e j), p.2)
  have hproj : Measurable proj :=
    (Measurable.of_eval fun j ↦ (measurable_pi_apply (e j)).comp measurable_fst).prodMk
      measurable_snd
  have h1 : μ.map (fun ω ↦ (fun j ↦ X (e (σ j)) ω, Θ ω)) =
      (μ.map (fun ω ↦ (fun i ↦ X (σtilde i) ω, Θ ω))).map proj := by
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      ((AEMeasurable.of_eval fun i ↦ hX (σtilde i)).prodMk hΘ)]
    refine congrArg μ.map (funext fun ω ↦ ?_)
    dsimp only [Function.comp_apply, proj]
    congr 1
    exact funext fun j ↦ congrArg (fun i ↦ X i ω) (hσtilde j).symm
  have h2 : μ.map (fun ω ↦ (fun j ↦ X (e j) ω, Θ ω)) =
      (μ.map (fun ω ↦ (fun i ↦ X i ω, Θ ω))).map proj := by
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      ((AEMeasurable.of_eval hX).prodMk hΘ)]
    rfl
  rw [h1, h2, h σtilde]

/-- Conditional exchangeability given `Θ` is preserved under applying a jointly measurable function
`φ : τ → α → β` to `(Θ ω, X i ω)` at each coordinate `i`. -/
theorem ConditionallyExchangeableFamily.comp_measurable [Countable ι] {β τ : Type*}
    [MeasurableSpace β] [MeasurableSpace τ] {μ : Measure Ω} {X : ι → Ω → α} {Θ : Ω → τ}
    (h : ConditionallyExchangeableFamily μ X Θ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hΘ : AEMeasurable Θ μ)
    {φ : τ → α → β} (hφ : Measurable (Function.uncurry φ)) :
    ConditionallyExchangeableFamily μ (fun i ω ↦ φ (Θ ω) (X i ω)) Θ := by
  intro σ
  let g : (ι → α) × τ → (ι → β) × τ := fun p ↦ (fun i ↦ φ p.2 (p.1 i), p.2)
  have hg : Measurable g :=
    (Measurable.of_eval fun i ↦
      hφ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).prodMk
      measurable_snd
  have h1 : μ.map (fun ω ↦ (fun i ↦ φ (Θ ω) (X (σ i) ω), Θ ω)) =
      (μ.map (fun ω ↦ (fun i ↦ X (σ i) ω, Θ ω))).map g := by
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      ((AEMeasurable.of_eval fun i ↦ hX (σ i)).prodMk hΘ)]
    rfl
  have h2 : μ.map (fun ω ↦ (fun i ↦ φ (Θ ω) (X i ω), Θ ω)) =
      (μ.map (fun ω ↦ (fun i ↦ X i ω, Θ ω))).map g := by
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      ((AEMeasurable.of_eval hX).prodMk hΘ)]
    rfl
  rw [h1, h2, h σ]

/-- If `X : Fin m → Ω → α` is exchangeable and `Θ : Ω → τ` is independent of `(fun ω i ↦ X i ω)`,
then `X` is conditionally exchangeable given `Θ`. -/
theorem ConditionallyExchangeableFamily.of_indepFun {m : ℕ} {τ : Type*} [MeasurableSpace τ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin m → Ω → α} {Θ : Ω → τ}
    (hX_exch : TauCeti.Probability.ExchangeableFamily μ X)
    (hX : ∀ i : Fin m, Measurable (X i)) (hΘ : Measurable Θ)
    (hindep : IndepFun (fun ω i ↦ X i ω) Θ μ) :
    ConditionallyExchangeableFamily μ X Θ := by
  intro σ
  have hperm : Measurable (fun x : Fin m → α ↦ fun i : Fin m ↦ x (σ i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have hindep_perm : IndepFun (fun ω i ↦ X (σ i) ω) Θ μ :=
    hindep.comp hperm measurable_id
  have hX_meas : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX
  have hXσ_meas : Measurable (fun ω i ↦ X (σ i) ω) := Measurable.of_eval fun i ↦ hX (σ i)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hXσ_meas.aemeasurable hΘ.aemeasurable).mp hindep_perm,
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hΘ.aemeasurable).mp hindep,
    (exchangeableFamily_fin_iff_perm fun i ↦ (hX i).aemeasurable).mp hX_exch σ]

/-- **Disjoint index splitting**: if `Z : Fin m → Ω → α` is exchangeable on `Fin m` and
`e₁ : ι₁ ↪ Fin m`, `e₂ : ι₂ ↪ Fin m` have disjoint ranges
(`Disjoint (Set.range e₁) (Set.range e₂)`),
then `fun j ↦ Z (e₁ j)` is conditionally exchangeable given `fun ω k ↦ Z (e₂ k) ω`. -/
theorem ConditionallyExchangeableFamily.split_disjoint {m : ℕ} {ι₁ ι₂ : Type*}
    {μ : Measure Ω} {Z : Fin m → Ω → α}
    (hZ_exch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hZ : ∀ i : Fin m, AEMeasurable (Z i) μ)
    (e₁ : ι₁ ↪ Fin m) (e₂ : ι₂ ↪ Fin m)
    (hdisj : Disjoint (Set.range e₁) (Set.range e₂)) :
    ConditionallyExchangeableFamily μ (fun j ↦ Z (e₁ j)) (fun ω k ↦ Z (e₂ k) ω) := by
  classical
  intro σ
  let σtilde : Equiv.Perm (Fin m) :=
    { toFun := fun i ↦ if hi : ∃ j : ι₁, e₁ j = i then e₁ (σ hi.choose) else i
      invFun := fun i ↦ if hi : ∃ j : ι₁, e₁ j = i then e₁ (σ.symm hi.choose) else i
      left_inv := fun i ↦ by
        by_cases hi : ∃ j : ι₁, e₁ j = i
        · have hi' : ∃ j : ι₁, e₁ j = e₁ (σ hi.choose) := ⟨σ hi.choose, rfl⟩
          simp only [hi, hi', ↓reduceDIte]
          rw [e₁.injective hi'.choose_spec, Equiv.symm_apply_apply, hi.choose_spec]
        · simp only [hi, ↓reduceDIte]
      right_inv := fun i ↦ by
        by_cases hi : ∃ j : ι₁, e₁ j = i
        · have hi' : ∃ j : ι₁, e₁ j = e₁ (σ.symm hi.choose) := ⟨σ.symm hi.choose, rfl⟩
          simp only [hi, hi', ↓reduceDIte]
          rw [e₁.injective hi'.choose_spec, Equiv.apply_symm_apply, hi.choose_spec]
        · simp only [hi, ↓reduceDIte] }
  have hσ₁ : ∀ j : ι₁, σtilde (e₁ j) = e₁ (σ j) := fun j ↦ by
    have hj : ∃ j' : ι₁, e₁ j' = e₁ j := ⟨j, rfl⟩
    simp only [σtilde, Equiv.coe_fn_mk, hj, ↓reduceDIte]
    rw [e₁.injective hj.choose_spec]
  have hσ₂ : ∀ k : ι₂, σtilde (e₂ k) = e₂ k := fun k ↦ by
    have hk : ¬ ∃ j : ι₁, e₁ j = e₂ k := by
      rintro ⟨j, hj⟩
      exact Set.disjoint_left.mp hdisj ⟨j, hj⟩ ⟨k, rfl⟩
    simp only [σtilde, Equiv.coe_fn_mk, hk, ↓reduceDIte]
  let proj : (Fin m → α) → (ι₁ → α) × (ι₂ → α) :=
    fun z ↦ (fun j ↦ z (e₁ j), fun k ↦ z (e₂ k))
  have hproj : Measurable proj :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply (e₁ j)).prodMk
      (Measurable.of_eval fun k ↦ measurable_pi_apply (e₂ k))
  have h1 : μ.map (fun ω ↦ (fun j ↦ Z (e₁ (σ j)) ω, fun k ↦ Z (e₂ k) ω)) =
      (μ.map (fun ω i ↦ Z (σtilde i) ω)).map proj := by
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      (AEMeasurable.of_eval fun i ↦ hZ (σtilde i))]
    refine congrArg μ.map (funext fun ω ↦ ?_)
    dsimp only [Function.comp_apply, proj]
    congr 1
    · exact funext fun j ↦ congrArg (fun i ↦ Z i ω) (hσ₁ j).symm
    · exact funext fun k ↦ congrArg (fun i ↦ Z i ω) (hσ₂ k).symm
  have h2 : μ.map (fun ω ↦ (fun j ↦ Z (e₁ j) ω, fun k ↦ Z (e₂ k) ω)) =
      (μ.map (fun ω i ↦ Z i ω)).map proj := by
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (AEMeasurable.of_eval hZ)]
    rfl
  rw [h1, h2, (exchangeableFamily_fin_iff_perm hZ).mp hZ_exch σtilde]

end ConditionalExchangeability

end PaperLib.ProbabilityTheory
