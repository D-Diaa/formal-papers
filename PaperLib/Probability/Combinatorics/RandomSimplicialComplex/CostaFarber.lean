module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

/-!
# The Costa–Farber Multi-Parameter Random Simplicial Complex

Canonical measurable space and finiteness on `AbstractSimplicialComplex V`, product-Bernoulli
construction of the Costa–Farber random simplicial complex $K(n; \mathbf{p})$ on
`AbstractSimplicialComplex (Fin n)`, exact cylinder, subcomplex, complete-skeleton, recursive
skeleton, and disjoint-block free-simplex laws, binomial stochastic domination for $k$-simplex
counts, the general reverse Markov inequality, and concrete witnesses on `Fin 3` and `Bool`.

## Main declarations

- `AbstractSimplicialComplex.CostaFarber.instFinite`,
  `AbstractSimplicialComplex.CostaFarber.instMeasurableSpace`,
  `AbstractSimplicialComplex.CostaFarber.measurable_iff_mem`,
  `AbstractSimplicialComplex.CostaFarber.measurable_mem_face`,
  `AbstractSimplicialComplex.CostaFarber.instMeasurableSingletonClass`,
  `AbstractSimplicialComplex.CostaFarber.measurableSpace_eq_top`.
- `AbstractSimplicialComplex.HigherSimplex`,
  `AbstractSimplicialComplex.ofHigherSimplexIndicators`,
  `AbstractSimplicialComplex.ofHigherSimplexIndicators_def`,
  `AbstractSimplicialComplex.mem_ofHigherSimplexIndicators_iff`,
  `AbstractSimplicialComplex.le_ofHigherSimplexIndicators_iff`,
  `AbstractSimplicialComplex.measurable_ofHigherSimplexIndicators`,
  `AbstractSimplicialComplex.costaFarberBernoulli`,
  `AbstractSimplicialComplex.costaFarberBernoulli_def`,
  `AbstractSimplicialComplex.instIsProbabilityMeasureCostaFarberBernoulli`,
  `AbstractSimplicialComplex.costaFarberMeasure`,
  `AbstractSimplicialComplex.costaFarberMeasure_def`,
  `AbstractSimplicialComplex.instIsProbabilityMeasureCostaFarberMeasure`,
  `AbstractSimplicialComplex.costaFarberMeasure_real_apply`.
- `AbstractSimplicialComplex.costaFarberBernoulli_real_cylinder`,
  `AbstractSimplicialComplex.costaFarberMeasure_real_le`,
  `AbstractSimplicialComplex.costaFarberMeasure_real_le_of_dim`,
  `AbstractSimplicialComplex.costaFarberMeasure_real_completeSkeleton_le`,
  `AbstractSimplicialComplex.potentialSimplices`,
  `AbstractSimplicialComplex.potentialSimplices_def`,
  `AbstractSimplicialComplex.mem_potentialSimplices_iff`,
  `AbstractSimplicialComplex.costaFarberMeasure_real_skeleton_and_faces`,
  `AbstractSimplicialComplex.costaFarberMeasure_real_disjointBlocks`,
  `AbstractSimplicialComplex.costaFarberMeasure_real_disjointBlocks_inter_free`,
  `AbstractSimplicialComplex.costaFarberMeasure_real_faceCount_ge_le_binomial`.
- `ProbabilityTheory.measureReal_inter_ge_sub_mul_ge`,
  `ProbabilityTheory.measureReal_inter_ge_half_mul_ge`,
  `ProbabilityTheory.measureReal_inter_ge_quarter_mul_ge`,
  `ProbabilityTheory.measureReal_ge_half_mul_ge`.
- `AbstractSimplicialComplex.costaFarberMeasure_real_top_fin_three_half`,
  `AbstractSimplicialComplex.exists_nontrivial_costaFarber_fin_three_witness`,
  `ProbabilityTheory.exists_nontrivial_reverseMarkov_witness`.
-/

@[expose] public section

open Function MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory

namespace AbstractSimplicialComplex

/-! ### 1. Measurable space and finiteness on `AbstractSimplicialComplex V` -/

section Measurable

namespace CostaFarber

variable {V : Type*}

/-- Abstract simplicial complexes on a finite vertex type form a finite type. -/
scoped instance instFinite [Finite V] : Finite (AbstractSimplicialComplex V) :=
  Finite.of_injective (fun K : AbstractSimplicialComplex V ↦ K.faces)
    (fun _ _ h ↦ AbstractSimplicialComplex.ext h)

/-- Canonical face-coordinate $\sigma$-algebra on `AbstractSimplicialComplex V`. -/
scoped instance instMeasurableSpace (V : Type*) : MeasurableSpace (AbstractSimplicialComplex V) :=
  MeasurableSpace.comap (fun K (σ : Finset V) ↦ σ ∈ K) inferInstance

/-- A map into `AbstractSimplicialComplex V` is measurable iff every face-membership map is. -/
theorem measurable_iff_mem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Ω → AbstractSimplicialComplex V} :
    Measurable f ↔ ∀ σ : Finset V, Measurable fun ω ↦ σ ∈ f ω := by
  simp [measurable_comap_iff, measurable_pi_iff]

/-- Evaluation of membership for a fixed face `σ` is measurable. -/
@[scoped fun_prop]
theorem measurable_mem_face (σ : Finset V) :
    Measurable fun K : AbstractSimplicialComplex V ↦ σ ∈ K :=
  measurable_iff_mem.mp measurable_id σ

/-- On a countable vertex type, every singleton abstract simplicial complex is measurable. -/
scoped instance instMeasurableSingletonClass [Countable V] :
    MeasurableSingletonClass (AbstractSimplicialComplex V) where
  measurableSet_singleton K := by
    have hEq : ({K} : Set (AbstractSimplicialComplex V)) =
        ⋂ σ : Finset V, (fun L : AbstractSimplicialComplex V ↦ σ ∈ L) ⁻¹' {σ ∈ K} := by
      ext L; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h σ ↦ h ▸ rfl, fun h ↦ SetLike.ext fun σ ↦ (h σ).to_iff⟩
    rw [hEq]
    exact MeasurableSet.iInter fun σ ↦ (measurable_mem_face σ) (MeasurableSet.singleton _)

/-- On a finite vertex type, `AbstractSimplicialComplex V` has the discrete $\sigma$-algebra. -/
theorem measurableSpace_eq_top [Finite V] :
    CostaFarber.instMeasurableSpace V = ⊤ :=
  eq_top_iff.mpr fun s _ ↦ (Set.toFinite s).measurableSet

end CostaFarber

end Measurable

open scoped AbstractSimplicialComplex.CostaFarber

/-! ### 2. Product-Bernoulli construction of the Costa–Farber measure -/

section CostaFarberDef

/-- A higher simplex on `Fin n`: a subset of `Fin n` with at least two vertices. -/
abbrev HigherSimplex (n : ℕ) := {σ : Finset (Fin n) // 2 ≤ σ.card}

/-- The abstract simplicial complex on `Fin n` determined by Boolean indicators on higher
simplices: a nonempty subset `σ` is a face iff every subface `τ ⊆ σ` of card $\ge 2$ is active. -/
def ofHigherSimplexIndicators {n : ℕ} (ω : HigherSimplex n → Bool) :
    AbstractSimplicialComplex (Fin n) where
  faces := {σ : Finset (Fin n) |
    σ.Nonempty ∧ ∀ τ ⊆ σ, (hτ : 2 ≤ τ.card) → ω ⟨τ, hτ⟩ = true}
  isRelLowerSet_faces := fun {σ} ⟨hσne, hσ⟩ ↦
    ⟨hσne, fun {ρ} hρσ hρne ↦ ⟨hρne, fun τ hτρ hτ ↦ hσ τ (hτρ.trans hρσ) hτ⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun τ hτ hcard ↦ by
    have : τ.card ≤ 1 := by simpa using Finset.card_le_card hτ
    omega⟩

/-- Definitional characterization of `ofHigherSimplexIndicators`. -/
theorem ofHigherSimplexIndicators_def {n : ℕ} (ω : HigherSimplex n → Bool) :
    (ofHigherSimplexIndicators ω).faces =
      {σ : Finset (Fin n) | σ.Nonempty ∧ ∀ τ ⊆ σ, (hτ : 2 ≤ τ.card) → ω ⟨τ, hτ⟩ = true} :=
  rfl

@[simp, grind =]
theorem mem_ofHigherSimplexIndicators_iff {n : ℕ} {ω : HigherSimplex n → Bool}
    {σ : Finset (Fin n)} :
    σ ∈ ofHigherSimplexIndicators ω ↔
      σ.Nonempty ∧ ∀ τ ⊆ σ, (hτ : 2 ≤ τ.card) → ω ⟨τ, hτ⟩ = true :=
  Iff.rfl

@[simp, grind =]
theorem le_ofHigherSimplexIndicators_iff {n : ℕ} {ω : HigherSimplex n → Bool}
    {F : PreAbstractSimplicialComplex (Fin n)} :
    F ≤ (ofHigherSimplexIndicators ω).toPreAbstractSimplicialComplex ↔
      ∀ σ : HigherSimplex n, σ.1 ∈ F → ω σ = true := by
  refine ⟨fun hle σ hσF ↦ (mem_ofHigherSimplexIndicators_iff.mp (hle hσF)).2 σ.1
    Finset.Subset.rfl σ.2, fun hω ρ hρF ↦ mem_ofHigherSimplexIndicators_iff.mpr
      ⟨(F.isRelLowerSet_faces hρF).1, fun τ hτρ hτ ↦ ?_⟩⟩
  exact hω ⟨τ, hτ⟩ ((F.isRelLowerSet_faces hρF).2 hτρ (Finset.card_pos.mp (by omega : 0 < τ.card)))

/-- `ofHigherSimplexIndicators` is measurable. -/
@[fun_prop]
theorem measurable_ofHigherSimplexIndicators {n : ℕ} :
    Measurable (ofHigherSimplexIndicators (n := n)) :=
  measurable_of_finite _

/-- Product-Bernoulli law on `HigherSimplex n → Bool` with dimension-dependent parameters `p`. -/
noncomputable def costaFarberBernoulli (n : ℕ) (p : ℕ → unitInterval) :
    Measure (HigherSimplex n → Bool) :=
  Measure.pi fun σ : HigherSimplex n ↦
    ProbabilityTheory.bernoulliMeasure true false (p (σ.1.card - 1))

/-- Definitional unfolding of `costaFarberBernoulli`. -/
theorem costaFarberBernoulli_def (n : ℕ) (p : ℕ → unitInterval) :
    costaFarberBernoulli n p =
      Measure.pi fun σ : HigherSimplex n ↦
        ProbabilityTheory.bernoulliMeasure true false (p (σ.1.card - 1)) :=
  rfl

/-- `costaFarberBernoulli n p` is a probability measure. -/
instance instIsProbabilityMeasureCostaFarberBernoulli (n : ℕ) (p : ℕ → unitInterval) :
    IsProbabilityMeasure (costaFarberBernoulli n p) := by
  rw [costaFarberBernoulli_def]; infer_instance

/-- The Costa–Farber random simplicial complex law $K(n; \mathbf{p})$. -/
noncomputable def costaFarberMeasure (n : ℕ) (p : ℕ → unitInterval) :
    Measure (AbstractSimplicialComplex (Fin n)) :=
  (costaFarberBernoulli n p).map ofHigherSimplexIndicators

/-- Definitional unfolding of `costaFarberMeasure`. -/
theorem costaFarberMeasure_def (n : ℕ) (p : ℕ → unitInterval) :
    costaFarberMeasure n p = (costaFarberBernoulli n p).map ofHigherSimplexIndicators :=
  rfl

/-- `costaFarberMeasure n p` is a probability measure. -/
instance instIsProbabilityMeasureCostaFarberMeasure (n : ℕ) (p : ℕ → unitInterval) :
    IsProbabilityMeasure (costaFarberMeasure n p) := by
  rw [costaFarberMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_ofHigherSimplexIndicators.aemeasurable).mpr inferInstance

/-- Real probability of an event under `costaFarberMeasure n p` via pullback to indicators. -/
theorem costaFarberMeasure_real_apply (n : ℕ) (p : ℕ → unitInterval)
    (s : Set (AbstractSimplicialComplex (Fin n))) :
    (costaFarberMeasure n p).real s =
      (costaFarberBernoulli n p).real (ofHigherSimplexIndicators ⁻¹' s) := by
  rw [costaFarberMeasure_def, MeasureTheory.map_measureReal_apply
    measurable_ofHigherSimplexIndicators (Set.toFinite s).measurableSet]

end CostaFarberDef

/-! ### 3. Coordinate-block independence, cylinders, subcomplexes, and recursive skeleta -/

section CylindersAndSkeleta

private lemma card_filter_higherSimplex_mem {n : ℕ} (U : Finset (Finset (Fin n)))
    (hU : ∀ σ ∈ U, 2 ≤ σ.card) :
    (Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1 ∈ U).card = U.card :=
  Finset.card_bij (fun σ _ ↦ σ.1) (fun _ hσ ↦ (Finset.mem_filter.mp hσ).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun σ hσ ↦ ⟨⟨σ, hU σ hσ⟩, by simp [hσ], rfl⟩)

private lemma prod_higherSimplex_fiberwise {n a b : ℕ} (p : ℕ → unitInterval)
    (S : Finset (HigherSimplex n)) (hmaps : ∀ τ ∈ S, τ.1.card - 1 ∈ Finset.Icc a b) :
    ∏ τ ∈ S, (p (τ.1.card - 1) : ℝ) =
      ∏ i ∈ Finset.Icc a b, (p i : ℝ) ^ (S.filter fun τ ↦ τ.1.card - 1 = i).card := by
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2], Finset.prod_const]

private lemma prod_higherSimplex_const {n i : ℕ} (f : ℕ → ℝ) (S : Finset (HigherSimplex n))
    (hS : ∀ τ ∈ S, τ.1.card = i + 1) :
    ∏ τ ∈ S, f (τ.1.card - 1) = f i ^ S.card := by
  rw [Finset.prod_congr rfl fun τ hτ ↦ by rw [hS τ hτ, Nat.add_sub_cancel], Finset.prod_const]

private lemma measureReal_pi_inter_of_disjoint_support {ι : Type*} [Fintype ι]
    (μ : ι → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) {E₁ E₂ : Set (ι → Bool)}
    (hE₁ : ∀ ω₁ ω₂ : ι → Bool, (∀ i ∈ S₁, ω₁ i = ω₂ i) → (ω₁ ∈ E₁ ↔ ω₂ ∈ E₁))
    (hE₂ : ∀ ω₁ ω₂ : ι → Bool, (∀ i ∈ S₂, ω₁ i = ω₂ i) → (ω₁ ∈ E₂ ↔ ω₂ ∈ E₂)) :
    (Measure.pi μ).real (E₁ ∩ E₂) = (Measure.pi μ).real E₁ * (Measure.pi μ).real E₂ := by
  classical
  let P : ι → Prop := fun i ↦ i ∈ S₁
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Bool) P
  have he := measurePreserving_piEquivPiSubtypeProd μ P
  let A₁ : Set ({i // P i} → Bool) := {x | e.symm (x, fun _ ↦ false) ∈ E₁}
  let A₂ : Set ({i // ¬ P i} → Bool) := {y | e.symm (fun _ ↦ false, y) ∈ E₂}
  have hpre₁ : e ⁻¹' (A₁ ×ˢ Set.univ) = E₁ := Set.ext fun ω ↦ by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A₁, Set.mem_ofPred_eq]
    exact hE₁ _ ω fun i hi ↦ by
      change (Equiv.piEquivPiSubtypeProd P (fun _ : ι ↦ Bool)).symm ((e ω).1, fun _ ↦ false) i = _
      simp [e, P, hi, Equiv.piEquivPiSubtypeProd_symm_apply]
  have hpre₂ : e ⁻¹' (Set.univ ×ˢ A₂) = E₂ := Set.ext fun ω ↦ by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, A₂, Set.mem_ofPred_eq]
    exact hE₂ _ ω fun i hi ↦ by
      have hi' : ¬ P i := Finset.disjoint_right.mp hdisj hi
      change (Equiv.piEquivPiSubtypeProd P (fun _ : ι ↦ Bool)).symm (fun _ ↦ false, (e ω).2) i = _
      simp [e, P, hi', Equiv.piEquivPiSubtypeProd_symm_apply]
  have hpre₁₂ : e ⁻¹' (A₁ ×ˢ A₂) = E₁ ∩ E₂ := by
    rw [← hpre₁, ← hpre₂, ← Set.preimage_inter, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  have hm₁ := he.measure_preimage (Set.toFinite (A₁ ×ˢ Set.univ)).measurableSet.nullMeasurableSet
  have hm₂ := he.measure_preimage (Set.toFinite (Set.univ ×ˢ A₂)).measurableSet.nullMeasurableSet
  have hm₁₂ := he.measure_preimage (Set.toFinite (A₁ ×ˢ A₂)).measurableSet.nullMeasurableSet
  rw [hpre₁, Measure.prod_prod, measure_univ, mul_one] at hm₁
  rw [hpre₂, Measure.prod_prod, measure_univ, one_mul] at hm₂
  rw [hpre₁₂, Measure.prod_prod] at hm₁₂
  simp only [measureReal_def, hm₁₂, hm₁, hm₂, ENNReal.toReal_mul]

private lemma measureReal_pi_biInter_of_pairwise_disjoint_support
    {ι κ : Type*} [Fintype ι] (μ : ι → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (I : Finset κ) (D : κ → Finset ι) (E : κ → Set (ι → Bool))
    (hsupp : ∀ a ∈ I, ∀ ω₁ ω₂ : ι → Bool, (∀ i ∈ D a, ω₁ i = ω₂ i) → (ω₁ ∈ E a ↔ ω₂ ∈ E a))
    (hdisj : (I : Set κ).Pairwise (Disjoint on D)) :
    (Measure.pi μ).real (⋂ a ∈ I, E a) = ∏ a ∈ I, (Measure.pi μ).real (E a) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_as : Disjoint (D a) (s.biUnion D) :=
      (Finset.disjoint_biUnion_right (D a) s D).mpr fun b hb ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    have hsupp_s : ∀ ω₁ ω₂ : ι → Bool, (∀ i ∈ s.biUnion D, ω₁ i = ω₂ i) →
        (ω₁ ∈ ⋂ b ∈ s, E b ↔ ω₂ ∈ ⋂ b ∈ s, E b) := fun ω₁ ω₂ hω ↦ by
      simp only [Set.mem_iInter]
      exact forall₂_congr fun b hb ↦ hsupp b (Finset.mem_insert_of_mem hb) ω₁ ω₂
        fun i hi ↦ hω i (Finset.mem_biUnion.mpr ⟨b, hb, hi⟩)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      measureReal_pi_inter_of_disjoint_support μ hdisj_as
        (hsupp a (Finset.mem_insert_self a s)) hsupp_s,
      ih (fun b hb ↦ hsupp b (Finset.mem_insert_of_mem hb))
        (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- Two-sided cylinder probability on `costaFarberBernoulli n p` for disjoint `S` and `T`. -/
theorem costaFarberBernoulli_real_cylinder (n : ℕ) (p : ℕ → unitInterval)
    {S T : Finset (HigherSimplex n)} (hST : Disjoint S T) :
    (costaFarberBernoulli n p).real
      {ω | (∀ σ ∈ S, ω σ = true) ∧ (∀ τ ∈ T, ω τ = false)} =
      (∏ σ ∈ S, (p (σ.1.card - 1) : ℝ)) * (∏ τ ∈ T, (1 - (p (τ.1.card - 1) : ℝ))) := by
  let f : HigherSimplex n → Set Bool := fun σ ↦ if σ ∈ S then {true} else {false}
  have hEq : {ω : HigherSimplex n → Bool | (∀ σ ∈ S, ω σ = true) ∧ (∀ τ ∈ T, ω τ = false)} =
      ((S ∪ T : Finset (HigherSimplex n)) : Set (HigherSimplex n)).pi f := Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_union, f]
    refine ⟨fun ⟨hS, hT⟩ σ hσ ↦ hσ.elim (fun h ↦ by simp [h, hS σ h])
      (fun h ↦ by simp [Finset.disjoint_right.mp hST h, hT σ h]), fun h ↦
      ⟨fun σ hσ ↦ by simpa [hσ] using h σ (Or.inl hσ),
        fun τ hτ ↦ by simpa [Finset.disjoint_right.mp hST hτ] using h τ (Or.inr hτ)⟩⟩
  rw [hEq, costaFarberBernoulli_def, measureReal_def, Measure.pi_pi_finset,
    Finset.prod_union hST, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun σ hσ ↦ by simp [f, hσ])
    (Finset.prod_congr rfl fun τ hτ ↦ by simp [f, Finset.disjoint_right.mp hST hτ])

private lemma costaFarberBernoulli_real_forall_true (n : ℕ) (p : ℕ → unitInterval)
    (S : Finset (HigherSimplex n)) :
    (costaFarberBernoulli n p).real {ω | ∀ σ ∈ S, ω σ = true} =
      ∏ σ ∈ S, (p (σ.1.card - 1) : ℝ) := by
  simpa using
    costaFarberBernoulli_real_cylinder n p (S := S) (T := ∅) (Finset.disjoint_empty_right S)

private lemma card_higherSimplex_filter_eq_faceCount {n : ℕ}
    (F : PreAbstractSimplicialComplex (Fin n)) [DecidablePred (· ∈ F)] {i : ℕ} (hi : 1 ≤ i) :
    ((Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1 ∈ F).filter
      fun σ : HigherSimplex n ↦ σ.1.card - 1 = i).card = F.faceCount i := by
  let A : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦ σ ∈ F ∧ σ.card = i + 1
  have hA : (A : Set (Finset (Fin n))) = {σ : Finset (Fin n) | σ ∈ F ∧ σ.card = i + 1} := by
    ext σ; simp [A]
  have hflt : ((Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1 ∈ F).filter
      fun σ : HigherSimplex n ↦ σ.1.card - 1 = i) =
      Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1 ∈ A := by
    ext σ; have := σ.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
    exact and_congr_right fun _ ↦ by omega
  rw [PreAbstractSimplicialComplex.faceCount_def, ← hA, Set.ncard_coe_finset, hflt,
    card_filter_higherSimplex_mem A fun σ hσ ↦ by have := (Finset.mem_filter.mp hσ).2.2; omega]

/-- Exact subcomplex containment probability:
$\mathbb{P}_{K(n; \mathbf{p})}(F \le K) = \prod_{i=1}^{n-1} p_i^{f_i(F)}$. -/
theorem costaFarberMeasure_real_le (n : ℕ) (p : ℕ → unitInterval)
    (F : PreAbstractSimplicialComplex (Fin n)) :
    (costaFarberMeasure n p).real {K | F ≤ K.toPreAbstractSimplicialComplex} =
      ∏ i ∈ Finset.Icc 1 (n - 1), (p i : ℝ) ^ F.faceCount i := by
  classical
  let S : Finset (HigherSimplex n) := Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1 ∈ F
  have hpre : ofHigherSimplexIndicators ⁻¹' {K | F ≤ K.toPreAbstractSimplicialComplex} =
      {ω | ∀ σ ∈ S, ω σ = true} := by ext ω; simp [S]
  rw [costaFarberMeasure_real_apply, hpre, costaFarberBernoulli_real_forall_true,
    prod_higherSimplex_fiberwise (a := 1) (b := n - 1) p S fun σ _ ↦ by
      have := σ.2; have : σ.1.card ≤ n := by simpa using Finset.card_le_univ σ.1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [card_higherSimplex_filter_eq_faceCount F (Finset.mem_Icc.mp hi).1]

/-- Subcomplex containment probability for a precomplex `F` with all face cards `≤ k + 1`. -/
theorem costaFarberMeasure_real_le_of_dim (n k : ℕ) (p : ℕ → unitInterval)
    (F : PreAbstractSimplicialComplex (Fin n)) (hF : ∀ σ ∈ F, σ.card ≤ k + 1) :
    (costaFarberMeasure n p).real {K | F ≤ K.toPreAbstractSimplicialComplex} =
      ∏ i ∈ Finset.Icc 1 k, (p i : ℝ) ^ F.faceCount i := by
  rw [costaFarberMeasure_real_le]
  let M := max (n - 1) k
  have hleft : ∏ i ∈ Finset.Icc 1 (n - 1), (p i : ℝ) ^ F.faceCount i =
      ∏ i ∈ Finset.Icc 1 M, (p i : ℝ) ^ F.faceCount i :=
    Finset.prod_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun i hiM hni ↦ by
      simp only [Finset.mem_Icc] at hiM hni
      rw [PreAbstractSimplicialComplex.faceCount_eq_zero_of_bound (d := n)
        (fun σ _ ↦ by simpa using Finset.card_le_univ σ) (by omega), pow_zero]
  have hright : ∏ i ∈ Finset.Icc 1 k, (p i : ℝ) ^ F.faceCount i =
      ∏ i ∈ Finset.Icc 1 M, (p i : ℝ) ^ F.faceCount i :=
    Finset.prod_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun i hiM hki ↦ by
      simp only [Finset.mem_Icc] at hiM hki
      rw [PreAbstractSimplicialComplex.faceCount_eq_zero_of_bound hF (by omega), pow_zero]
  rw [hleft, hright]

/-- Exact probability that $K \sim K(n; \mathbf{p})$ contains the complete `k`-skeleton. -/
theorem costaFarberMeasure_real_completeSkeleton_le (n k : ℕ) (p : ℕ → unitInterval) :
    (costaFarberMeasure n p).real
      {K | (⊤ : AbstractSimplicialComplex (Fin n)).skeleton k ≤ K} =
      ∏ i ∈ Finset.Icc 1 k, (p i : ℝ) ^ (n.choose (i + 1)) := by
  let F : PreAbstractSimplicialComplex (Fin n) :=
    ((⊤ : AbstractSimplicialComplex (Fin n)).skeleton k).toPreAbstractSimplicialComplex
  rw [show {K : AbstractSimplicialComplex (Fin n) |
      (⊤ : AbstractSimplicialComplex (Fin n)).skeleton k ≤ K} =
      {K | F ≤ K.toPreAbstractSimplicialComplex} from
      Set.ext fun _ ↦ toPreAbstractSimplicialComplex_le_iff.symm,
    costaFarberMeasure_real_le_of_dim n k p F (fun _ hσ ↦ (mem_skeleton.mp hσ).2)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  have heq : {σ : Finset (Fin n) | σ ∈ F ∧ σ.card = i + 1} =
      (((Finset.univ : Finset (Fin n)).powersetCard (i + 1) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := Set.ext fun σ ↦ by
    have hmem : σ ∈ F ↔ σ.Nonempty ∧ σ.card ≤ k + 1 := by
      rw [mem_toPreAbstractSimplicialComplex, mem_skeleton]; rfl
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, hmem]
    exact ⟨fun h ↦ h.2, fun hc ↦ ⟨⟨Finset.card_pos.mp (by omega), by omega⟩, hc⟩⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, heq, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Potential `i`-simplices over `S`: `(i + 1)`-subsets whose nonempty proper faces lie in `S`. -/
noncomputable def potentialSimplices {n : ℕ} (S : AbstractSimplicialComplex (Fin n)) (i : ℕ) :
    Finset (Finset (Fin n)) :=
  let _ := Classical.decPred (· ∈ S)
  (Finset.univ.powersetCard (i + 1)).filter fun σ ↦ ∀ τ ⊂ σ, τ.Nonempty → τ ∈ S

/-- Definitional characterization of `potentialSimplices`. -/
theorem potentialSimplices_def {n : ℕ} (S : AbstractSimplicialComplex (Fin n)) (i : ℕ) :
    S.potentialSimplices i =
      let _ := Classical.decPred (· ∈ S)
      (Finset.univ.powersetCard (i + 1)).filter fun σ ↦ ∀ τ ⊂ σ, τ.Nonempty → τ ∈ S :=
  rfl

@[simp, grind =]
theorem mem_potentialSimplices_iff {n : ℕ} {S : AbstractSimplicialComplex (Fin n)} {i : ℕ}
    {σ : Finset (Fin n)} :
    σ ∈ S.potentialSimplices i ↔ σ.card = i + 1 ∧ ∀ τ ⊂ σ, τ.Nonempty → τ ∈ S := by
  classical
  simp [potentialSimplices_def]

private lemma mem_ofHigherSimplexIndicators_eq_card_iff {n i : ℕ} (hi : 1 ≤ i)
    {S : AbstractSimplicialComplex (Fin n)} {ω : HigherSimplex n → Bool}
    (hskel : (ofHigherSimplexIndicators ω).skeleton (i - 1) = S)
    {σ : Finset (Fin n)} (hcard : σ.card = i + 1) :
    σ ∈ ofHigherSimplexIndicators ω ↔
      σ ∈ S.potentialSimplices i ∧ ω ⟨σ, by omega⟩ = true := by
  rw [mem_ofHigherSimplexIndicators_iff, mem_potentialSimplices_iff]
  refine ⟨fun ⟨_, hω⟩ ↦ ⟨⟨hcard, fun τ hτσ hτne ↦ ?_⟩, hω σ Finset.Subset.rfl (by omega)⟩,
    fun ⟨⟨_, hpot⟩, hσt⟩ ↦ ⟨Finset.card_pos.mp (by omega), fun τ hτσ hτ2 ↦ ?_⟩⟩
  · rw [← hskel, mem_skeleton, mem_ofHigherSimplexIndicators_iff]
    have := Finset.card_lt_card hτσ
    exact ⟨⟨hτne, fun ρ hρτ hρ2 ↦ hω ρ (hρτ.trans hτσ.subset) hρ2⟩, by omega⟩
  · rcases eq_or_ssubset_of_subset hτσ with rfl | hss
    · exact hσt
    · have hτS : τ ∈ S := hpot τ hss (Finset.card_pos.mp (by omega : 0 < τ.card))
      rw [← hskel, mem_skeleton, mem_ofHigherSimplexIndicators_iff] at hτS
      exact hτS.1.2 τ Finset.Subset.rfl hτ2

/-- Exact recursive conditional skeleton characterization of $K(n; \mathbf{p})$: for $i \ge 1$,
any `S`, and any `T ⊆ S.potentialSimplices i`, the joint probability that `K.skeleton (i - 1) = S`
and the `i`-simplices of `K` equal `T` is
$\mathbb{P}(K^{(i-1)} = S)\, p_i^{|T|} (1 - p_i)^{|\mathrm{pot}_i(S)| - |T|}$. -/
theorem costaFarberMeasure_real_skeleton_and_faces (n i : ℕ) (hi : 1 ≤ i)
    (p : ℕ → unitInterval) (S : AbstractSimplicialComplex (Fin n))
    {T : Finset (Finset (Fin n))} (hT : T ⊆ S.potentialSimplices i) :
    (costaFarberMeasure n p).real
      {K | K.skeleton (i - 1) = S ∧
        {σ : Finset (Fin n) | σ ∈ K ∧ σ.card = i + 1} = (T : Set (Finset (Fin n)))} =
      (costaFarberMeasure n p).real {K | K.skeleton (i - 1) = S} *
        (p i : ℝ) ^ T.card *
        (1 - (p i : ℝ)) ^ ((S.potentialSimplices i).card - T.card) := by
  classical
  let E_S := ofHigherSimplexIndicators ⁻¹' {K : AbstractSimplicialComplex (Fin n) |
    K.skeleton (i - 1) = S}
  let potH := Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1 ∈ S.potentialSimplices i
  let TH := Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1 ∈ T
  have hTH_sub : TH ⊆ potH := fun _ hσ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT (Finset.mem_filter.mp hσ).2⟩
  let C_T : Set (HigherSimplex n → Bool) :=
    {ω | (∀ σ ∈ TH, ω σ = true) ∧ (∀ τ ∈ potH \ TH, ω τ = false)}
  have hpre : ofHigherSimplexIndicators ⁻¹'
      {K | K.skeleton (i - 1) = S ∧
        {σ : Finset (Fin n) | σ ∈ K ∧ σ.card = i + 1} = (T : Set (Finset (Fin n)))} =
      E_S ∩ C_T := Set.ext fun ω ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, E_S, C_T]
    refine and_congr_right fun hskel ↦ ⟨fun hfaces ↦ ⟨fun σ hσ ↦ ?_, fun τ hτ ↦ ?_⟩, ?_⟩
    · have hσT := (Finset.mem_filter.mp hσ).2
      have hc : σ.1.card = i + 1 := (mem_potentialSimplices_iff.mp (hT hσT)).1
      exact ((mem_ofHigherSimplexIndicators_eq_card_iff hi hskel hc).mp
        ((Set.ext_iff.mp hfaces σ.1).mpr hσT).1).2
    · have hτpot := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hτ).1).2
      have hc : τ.1.card = i + 1 := (mem_potentialSimplices_iff.mp hτpot).1
      cases hval : ω τ
      · rfl
      · exfalso
        exact (Finset.mem_sdiff.mp hτ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Set.ext_iff.mp hfaces τ.1).mp
            ⟨(mem_ofHigherSimplexIndicators_eq_card_iff hi hskel hc).mpr ⟨hτpot, hval⟩, hc⟩⟩)
    · rintro ⟨hTtrue, hFfalse⟩
      refine Set.ext fun σ ↦ ⟨fun ⟨hmem, hc⟩ ↦ ?_, fun hσT ↦ ?_⟩
      · have ⟨hpot, hval⟩ := (mem_ofHigherSimplexIndicators_eq_card_iff hi hskel hc).mp hmem
        by_contra hnotT
        have hf := hFfalse ⟨σ, by omega⟩ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpot⟩,
            fun h ↦ hnotT (Finset.mem_filter.mp h).2⟩)
        simp [hval] at hf
      · have hpot := hT hσT; have hc : σ.card = i + 1 := (mem_potentialSimplices_iff.mp hpot).1
        exact ⟨(mem_ofHigherSimplexIndicators_eq_card_iff hi hskel hc).mpr ⟨hpot,
          hTtrue ⟨σ, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσT⟩)⟩, hc⟩
  let S₁ := Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1.card ≤ i
  have hdisj : Disjoint S₁ potH := Finset.disjoint_left.mpr fun σ hσ₁ hσ₂ ↦ by
    have := (Finset.mem_filter.mp hσ₁).2
    have := (mem_potentialSimplices_iff.mp (Finset.mem_filter.mp hσ₂).2).1; omega
  have hsupp₁ : ∀ ω₁ ω₂ : HigherSimplex n → Bool, (∀ σ ∈ S₁, ω₁ σ = ω₂ σ) →
      (ω₁ ∈ E_S ↔ ω₂ ∈ E_S) := fun ω₁ ω₂ hω ↦ by
    have hskel_eq : (ofHigherSimplexIndicators ω₁).skeleton (i - 1) =
        (ofHigherSimplexIndicators ω₂).skeleton (i - 1) := SetLike.ext fun ρ ↦ by
      simp only [mem_skeleton, mem_ofHigherSimplexIndicators_iff]
      refine and_congr_left fun hρc ↦ and_congr_right fun _ ↦
        forall₃_congr fun τ hτρ hτ2 ↦ ?_
      have := Finset.card_le_card hτρ
      rw [hω ⟨τ, hτ2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show τ.card ≤ i by omega⟩)]
    simp only [E_S, Set.mem_preimage, Set.mem_ofPred_eq, hskel_eq]
  have hcardTH : TH.card = T.card := card_filter_higherSimplex_mem T fun σ hσ ↦ by
    have := (mem_potentialSimplices_iff.mp (hT hσ)).1; omega
  have hcardPotH : potH.card = (S.potentialSimplices i).card :=
    card_filter_higherSimplex_mem (S.potentialSimplices i) fun σ hσ ↦ by
      have := (mem_potentialSimplices_iff.mp hσ).1; omega
  rw [costaFarberMeasure_real_apply, costaFarberMeasure_real_apply, hpre, costaFarberBernoulli_def,
    measureReal_pi_inter_of_disjoint_support _ hdisj hsupp₁ (fun _ _ hω ↦
      and_congr (forall₂_congr fun σ hσ ↦ by rw [hω σ (hTH_sub hσ)])
        (forall₂_congr fun τ hτ ↦ by rw [hω τ (Finset.mem_sdiff.mp hτ).1])),
    ← costaFarberBernoulli_def, costaFarberBernoulli_real_cylinder n p Finset.disjoint_sdiff,
    prod_higherSimplex_const (fun d ↦ (p d : ℝ)) TH fun _ hσ ↦
      (mem_potentialSimplices_iff.mp (hT (Finset.mem_filter.mp hσ).2)).1,
    prod_higherSimplex_const (fun d ↦ 1 - (p d : ℝ)) (potH \ TH) fun _ hτ ↦
      (mem_potentialSimplices_iff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hτ).1).2).1,
    Finset.card_sdiff_of_subset hTH_sub, hcardPotH, hcardTH, mul_assoc]

end CylindersAndSkeleta

/-! ### 4. Disjoint-block free-simplex conditional probability -/

section DisjointBlocks

private lemma costaFarberBernoulli_real_inter_of_low_ones {n q : ℕ} {p : ℕ → unitInterval}
    (hp : ∀ i ∈ Finset.Ico 1 q, p i = 1) (E : Set (HigherSimplex n → Bool)) :
    (costaFarberBernoulli n p).real
      ({ω | ∀ τ : HigherSimplex n, τ.1.card ≤ q → ω τ = true} ∩ E) =
      (costaFarberBernoulli n p).real E := by
  let Ω₁ : Set (HigherSimplex n → Bool) :=
    {ω | ∀ τ : HigherSimplex n, τ.1.card ≤ q → ω τ = true}
  have hΩ₁_one : (costaFarberBernoulli n p).real Ω₁ = 1 := by
    rw [show Ω₁ = {ω | ∀ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦ τ.1.card ≤ q),
        ω τ = true} by ext ω; simp [Ω₁], costaFarberBernoulli_real_forall_true]
    refine Finset.prod_eq_one fun τ hτ ↦ ?_
    have := (Finset.mem_filter.mp hτ).2; have := τ.2
    simp [hp (τ.1.card - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
  have hdiff_zero : (costaFarberBernoulli n p).real (E \ (Ω₁ ∩ E)) = 0 :=
    measureReal_mono_null (s₂ := Ω₁ᶜ) (by rintro ω ⟨hE, hnot⟩ hΩ₁; exact hnot ⟨hΩ₁, hE⟩)
      (by rw [measureReal_compl (Set.toFinite Ω₁).measurableSet, probReal_univ, hΩ₁_one, sub_self])
  rw [← add_zero ((costaFarberBernoulli n p).real (Ω₁ ∩ E)), ← hdiff_zero,
    ← measureReal_union disjoint_sdiff_self_right (Set.toFinite _).measurableSet,
    Set.union_sdiff_cancel Set.inter_subset_right]

private lemma preimage_disjointBlocks_inter_low {n q L : ℕ} (hq : 1 ≤ q)
    (B : Fin L → Finset (Fin n)) :
    ({ω : HigherSimplex n → Bool | ∀ τ : HigherSimplex n, τ.1.card ≤ q → ω τ = true} ∩
      ofHigherSimplexIndicators ⁻¹'
        {K | ∀ r : Fin L, ∀ τ : Finset (Fin n), τ ⊆ B r → τ.card = q + 1 → τ ∈ K}) =
      {ω : HigherSimplex n → Bool | ∀ τ : HigherSimplex n, τ.1.card ≤ q → ω τ = true} ∩
        {ω | ∀ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦
          τ.1.card = q + 1 ∧ ∃ r : Fin L, τ.1 ⊆ B r), ω τ = true} := Set.ext fun ω ↦ by
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun hlow ↦ ⟨fun hA τ hτ ↦ ?_, fun hSA r τ hsub hc ↦ ?_⟩
  · obtain ⟨hc, r, hsub⟩ := (Finset.mem_filter.mp hτ).2
    exact (mem_ofHigherSimplexIndicators_iff.mp (hA r τ.1 hsub hc)).2 τ.1 Finset.Subset.rfl τ.2
  · refine mem_ofHigherSimplexIndicators_iff.mpr
      ⟨Finset.card_pos.mp (by omega), fun ρ hρτ hρ2 ↦ ?_⟩
    by_cases hle : ρ.card ≤ q
    · exact hlow ⟨ρ, hρ2⟩ hle
    · have hρeq : ρ = τ := Finset.eq_of_subset_of_card_le hρτ (by omega)
      exact hSA ⟨ρ, hρ2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρeq ▸ hc, r, hρeq ▸ hsub⟩)

private lemma prod_insert_higherSimplex {n k a : ℕ} (ha : 1 ≤ a) (p : ℕ → unitInterval)
    {σ : Finset (Fin n)} (hσcard : σ.card = k + 1) {w : Fin n} (hw : w ∉ σ) :
    ∏ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦
        w ∈ τ.1 ∧ τ.1 ⊆ insert w σ ∧ a + 1 ≤ τ.1.card), (p (τ.1.card - 1) : ℝ) =
      ∏ i ∈ Finset.Icc a (k + 1), (p i : ℝ) ^ ((k + 1).choose i) := by
  let D := Finset.univ.filter fun τ : HigherSimplex n ↦
    w ∈ τ.1 ∧ τ.1 ⊆ insert w σ ∧ a + 1 ≤ τ.1.card
  rw [prod_higherSimplex_fiberwise (a := a) (b := k + 1) p D fun τ hτ ↦ by
    obtain ⟨_, hsub, hge⟩ := (Finset.mem_filter.mp hτ).2
    have hle : τ.1.card ≤ (insert w σ).card := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw, hσcard] at hle
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩]
  refine Finset.prod_congr rfl fun i hi ↦ congrArg _ ?_
  have hi_ge : a ≤ i := (Finset.mem_Icc.mp hi).1
  rw [← hσcard, ← Finset.card_powersetCard i σ]
  refine Finset.card_bij (fun τ _ ↦ τ.1.erase w) (fun τ hτ ↦ ?_) (fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ ?_)
    (fun ρ hρ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hτ
    exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦
      (Finset.mem_insert.mp (hτ.1.2.1 (Finset.mem_erase.mp hx).2)).resolve_left
        (Finset.mem_erase.mp hx).1, by rw [Finset.card_erase_of_mem hτ.1.1, hτ.2]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hτ₁ hτ₂
    exact Subtype.ext (by rw [← Finset.insert_erase hτ₁.1.1, ← Finset.insert_erase hτ₂.1.1, heq])
  · obtain ⟨hρσ, hρcard⟩ := Finset.mem_powersetCard.mp hρ
    have hwρ : w ∉ ρ := fun h ↦ hw (hρσ h)
    have hinsc : (insert w ρ).card = i + 1 := by rw [Finset.card_insert_of_notMem hwρ, hρcard]
    refine ⟨⟨insert w ρ, by omega⟩, ?_, Finset.erase_insert hwρ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]
    exact ⟨⟨Finset.mem_insert_self w ρ, Finset.insert_subset_insert w hρσ, by omega⟩, by omega⟩

private lemma prod_subset_higherSimplex {n q k : ℕ} (hq : 1 ≤ q) (p : ℕ → unitInterval)
    {σ : Finset (Fin n)} (hσcard : σ.card = k + 1) :
    ∏ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦ τ.1 ⊆ σ ∧ q + 2 ≤ τ.1.card),
      (p (τ.1.card - 1) : ℝ) =
      ∏ i ∈ Finset.Icc (q + 1) k, (p i : ℝ) ^ ((k + 1).choose (i + 1)) := by
  let S_σ := Finset.univ.filter fun τ : HigherSimplex n ↦ τ.1 ⊆ σ ∧ q + 2 ≤ τ.1.card
  rw [prod_higherSimplex_fiberwise (a := q + 1) (b := k) p S_σ fun τ hτ ↦ by
    obtain ⟨hsub, hge⟩ := (Finset.mem_filter.mp hτ).2
    have : τ.1.card ≤ k + 1 := hσcard ▸ Finset.card_le_card hsub
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩]
  refine Finset.prod_congr rfl fun i hi ↦ congrArg _ ?_
  have hi_ge : q + 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hflt : S_σ.filter (fun τ ↦ τ.1.card - 1 = i) =
      Finset.univ.filter fun τ : HigherSimplex n ↦ τ.1 ∈ σ.powersetCard (i + 1) := by
    ext τ; have := τ.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, S_σ]
    exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ ↦ ⟨hsub, by omega⟩, fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub, by omega⟩, by omega⟩⟩
  rw [hflt, card_filter_higherSimplex_mem (σ.powersetCard (i + 1)) fun ρ hρ ↦ by
    have := (Finset.mem_powersetCard.mp hρ).2; omega, Finset.card_powersetCard, hσcard]

/-- Exact probability that $K \sim K(n; \mathbf{p})$ contains all `q`-simplices inside each of `L`
pairwise disjoint vertex blocks of size `m`, assuming `1 ≤ q` and `p i = 1` for `1 ≤ i < q`. -/
theorem costaFarberMeasure_real_disjointBlocks (n q L m : ℕ) (hq : 1 ≤ q)
    (p : ℕ → unitInterval) (hp : ∀ i ∈ Finset.Ico 1 q, p i = 1)
    (B : Fin L → Finset (Fin n)) (hB_disj : Pairwise (Disjoint on B))
    (hB_card : ∀ r, (B r).card = m) :
    (costaFarberMeasure n p).real
      {K | ∀ r : Fin L, ∀ τ : Finset (Fin n), τ ⊆ B r → τ.card = q + 1 → τ ∈ K} =
      (p q : ℝ) ^ (L * m.choose (q + 1)) := by
  let S_A := Finset.univ.filter fun τ : HigherSimplex n ↦ τ.1.card = q + 1 ∧ ∃ r : Fin L, τ.1 ⊆ B r
  let U := (Finset.univ : Finset (Fin L)).biUnion fun r ↦ (B r).powersetCard (q + 1)
  have hSA_eq : S_A = Finset.univ.filter fun τ : HigherSimplex n ↦ τ.1 ∈ U := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, S_A, U]
    exact ⟨fun ⟨hc, r, hsub⟩ ↦ ⟨r, hsub, hc⟩, fun ⟨r, hsub, hc⟩ ↦ ⟨hc, r, hsub⟩⟩
  have hcardU : U.card = L * m.choose (q + 1) := by
    rw [Finset.card_biUnion]
    · simp [Finset.card_powersetCard, hB_card]
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun τ h₁ h₂ ↦ ?_
      obtain ⟨hsub₁, hc₁⟩ := Finset.mem_powersetCard.mp h₁
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
      exact Finset.disjoint_left.mp (hB_disj hne) (hsub₁ hv) ((Finset.mem_powersetCard.mp h₂).1 hv)
  have hcardSA : S_A.card = L * m.choose (q + 1) := by
    rw [hSA_eq, card_filter_higherSimplex_mem U fun τ hτ ↦ by
      obtain ⟨_, -, h⟩ := Finset.mem_biUnion.mp hτ
      have := (Finset.mem_powersetCard.mp h).2; omega, hcardU]
  rw [costaFarberMeasure_real_apply, ← costaFarberBernoulli_real_inter_of_low_ones hp,
    preimage_disjointBlocks_inter_low hq B, costaFarberBernoulli_real_inter_of_low_ones hp,
    costaFarberBernoulli_real_forall_true,
    prod_higherSimplex_const (fun d ↦ (p d : ℝ)) S_A fun _ hτ ↦ (Finset.mem_filter.mp hτ).2.1,
    hcardSA]

private lemma disjointBlocks_free_preimage {n q k L : ℕ} (hq : 1 ≤ q)
    (B : Fin L → Finset (Fin n)) (r : Fin L) {σ : Finset (Fin n)}
    (hσB : σ ⊆ B r) (hσcard : σ.card = k + 1) :
    ({ω : HigherSimplex n → Bool | ∀ τ : HigherSimplex n, τ.1.card ≤ q → ω τ = true} ∩
      ofHigherSimplexIndicators ⁻¹'
        ({K | ∀ r' : Fin L, ∀ τ : Finset (Fin n), τ ⊆ B r' → τ.card = q + 1 → τ ∈ K} ∩
          {K | σ ∈ K ∧ ∀ w : Fin n, w ∉ σ → insert w σ ∉ K})) =
      {ω : HigherSimplex n → Bool | ∀ τ : HigherSimplex n, τ.1.card ≤ q → ω τ = true} ∩
        ({ω | ∀ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦
            τ.1.card = q + 1 ∧ ∃ r' : Fin L, τ.1 ⊆ B r'), ω τ = true} ∩
          ({ω | ∀ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦
              τ.1 ⊆ σ ∧ q + 2 ≤ τ.1.card), ω τ = true} ∩
            ⋂ w ∈ (Finset.univ \ σ : Finset (Fin n)),
              {ω | ¬ ∀ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦
                w ∈ τ.1 ∧ τ.1 ⊆ insert w σ ∧ (if w ∈ B r then q + 2 else q + 1) ≤ τ.1.card),
                ω τ = true})) := Set.ext fun ω ↦ by
  have hA_low := preimage_disjointBlocks_inter_low hq B
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  refine and_congr_right fun hlow ↦ ?_
  have hA_iff : (∀ r' : Fin L, ∀ τ : Finset (Fin n), τ ⊆ B r' → τ.card = q + 1 →
        τ ∈ ofHigherSimplexIndicators ω) ↔
      (∀ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦
        τ.1.card = q + 1 ∧ ∃ r' : Fin L, τ.1 ⊆ B r'), ω τ = true) := by
    have h := Set.ext_iff.mp hA_low ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq] at h
    exact ⟨fun hA ↦ (h.mp ⟨hlow, hA⟩).2, fun hE ↦ (h.mpr ⟨hlow, hE⟩).2⟩
  rw [hA_iff]
  refine and_congr_right fun hEA ↦ ?_
  have hσ_iff : σ ∈ ofHigherSimplexIndicators ω ↔
      ∀ τ ∈ Finset.univ.filter (fun τ : HigherSimplex n ↦ τ.1 ⊆ σ ∧ q + 2 ≤ τ.1.card),
        ω τ = true := by
    rw [mem_ofHigherSimplexIndicators_iff]
    refine ⟨fun ⟨_, hK⟩ τ hτ ↦ hK τ.1 (Finset.mem_filter.mp hτ).2.1 τ.2, fun hEσ ↦
      ⟨Finset.card_pos.mp (by omega), fun ρ hρσ hρ2 ↦ ?_⟩⟩
    by_cases hle : ρ.card ≤ q
    · exact hlow ⟨ρ, hρ2⟩ hle
    · by_cases hq1 : ρ.card = q + 1
      · exact hEA ⟨ρ, hρ2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1, r, hρσ.trans hσB⟩)
      · exact hEσ ⟨ρ, hρ2⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρσ, show q + 2 ≤ ρ.card by omega⟩)
  rw [hσ_iff]
  refine and_congr_right fun hEσ ↦ forall₂_congr fun w hw ↦ not_congr ?_
  rw [mem_ofHigherSimplexIndicators_iff]
  refine ⟨fun ⟨_, hK⟩ τ hτ ↦ hK τ.1 (Finset.mem_filter.mp hτ).2.2.1 τ.2, fun hDw ↦
    ⟨Finset.insert_nonempty w σ, fun ρ hρins hρ2 ↦ ?_⟩⟩
  by_cases hwρ : w ∈ ρ
  · by_cases hle : ρ.card ≤ q
    · exact hlow ⟨ρ, hρ2⟩ hle
    · by_cases hcase : w ∈ B r ∧ ρ.card = q + 1
      · exact hEA ⟨ρ, hρ2⟩ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hcase.2, r, hρins.trans (Finset.insert_subset hcase.1 hσB)⟩)
      · refine hDw ⟨ρ, hρ2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwρ, hρins, ?_⟩)
        change (if w ∈ B r then q + 2 else q + 1) ≤ ρ.card
        split_ifs with hwB
        · have : ρ.card ≠ q + 1 := fun h ↦ hcase ⟨hwB, h⟩; omega
        · omega
  · have hρσ : ρ ⊆ σ := fun x hx ↦
      (Finset.mem_insert.mp (hρins hx)).resolve_left fun hxw ↦ hwρ (hxw ▸ hx)
    exact (mem_ofHigherSimplexIndicators_iff.mp (hσ_iff.mpr hEσ)).2 ρ hρσ hρ2

/-- Exact joint probability in $K(n; \mathbf{p})$ that all `q`-simplices in `L` pairwise disjoint
size-`m` blocks are present and a fixed `k`-simplex `σ ⊆ B r` is present and free, assuming
`1 ≤ q` and `p i = 1` for `1 ≤ i < q`. -/
theorem costaFarberMeasure_real_disjointBlocks_inter_free (n q k L m : ℕ)
    (hq : 1 ≤ q) (p : ℕ → unitInterval) (hp : ∀ i ∈ Finset.Ico 1 q, p i = 1)
    (B : Fin L → Finset (Fin n)) (hB_disj : Pairwise (Disjoint on B))
    (hB_card : ∀ r, (B r).card = m)
    (r : Fin L) (σ : Finset (Fin n)) (hσB : σ ⊆ B r) (hσcard : σ.card = k + 1) :
    (costaFarberMeasure n p).real
      ({K | ∀ r' : Fin L, ∀ τ : Finset (Fin n), τ ⊆ B r' → τ.card = q + 1 → τ ∈ K} ∩
        {K | σ ∈ K ∧ ∀ w : Fin n, w ∉ σ → insert w σ ∉ K}) =
      (costaFarberMeasure n p).real
        {K | ∀ r' : Fin L, ∀ τ : Finset (Fin n), τ ⊆ B r' → τ.card = q + 1 → τ ∈ K} *
        (∏ i ∈ Finset.Icc (q + 1) k, (p i : ℝ) ^ ((k + 1).choose (i + 1))) *
        (1 - ∏ i ∈ Finset.Icc (q + 1) (k + 1), (p i : ℝ) ^ ((k + 1).choose i)) ^ (m - (k + 1)) *
        (1 - ∏ i ∈ Finset.Icc q (k + 1), (p i : ℝ) ^ ((k + 1).choose i)) ^ (n - m) := by
  let A : Set (AbstractSimplicialComplex (Fin n)) :=
    {K | ∀ r' : Fin L, ∀ τ : Finset (Fin n), τ ⊆ B r' → τ.card = q + 1 → τ ∈ K}
  let S_A := Finset.univ.filter fun τ : HigherSimplex n ↦
    τ.1.card = q + 1 ∧ ∃ r' : Fin L, τ.1 ⊆ B r'
  let S_σ := Finset.univ.filter fun τ : HigherSimplex n ↦ τ.1 ⊆ σ ∧ q + 2 ≤ τ.1.card
  let D : Fin n → Finset (HigherSimplex n) := fun w ↦
    Finset.univ.filter fun τ : HigherSimplex n ↦
      w ∈ τ.1 ∧ τ.1 ⊆ insert w σ ∧ (if w ∈ B r then q + 2 else q + 1) ≤ τ.1.card
  let E_A : Set (HigherSimplex n → Bool) := {ω | ∀ τ ∈ S_A, ω τ = true}
  let E_w : Fin n → Set (HigherSimplex n → Bool) := fun w ↦ {ω | ¬ ∀ τ ∈ D w, ω τ = true}
  let W : Finset (Fin n) := Finset.univ \ σ
  have hdisj_SA_rest : Disjoint S_A (S_σ ∪ W.biUnion D) := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun τ h₁ h₂ ↦ by
      have := (Finset.mem_filter.mp h₁).2.1; have := (Finset.mem_filter.mp h₂).2.2; omega,
      (Finset.disjoint_biUnion_right S_A W D).mpr fun w _ ↦
        Finset.disjoint_left.mpr fun τ h₁ h₂ ↦ ?_⟩
    obtain ⟨hc, r', hτBr'⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨hwτ, hτins, hge⟩ := (Finset.mem_filter.mp h₂).2
    by_cases hwB : w ∈ B r
    · simp only [hwB, ↓reduceIte] at hge; omega
    · have herc : (τ.1.erase w).card = q := by
        rw [Finset.card_erase_of_mem hwτ, hc, Nat.add_sub_cancel]
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (τ.1.erase w).card)
      have hvτ := (Finset.mem_erase.mp hv).2
      have hvBr := hσB ((Finset.mem_insert.mp (hτins hvτ)).resolve_left (Finset.mem_erase.mp hv).1)
      have hrr' : r = r' := by
        by_contra hne; exact Finset.disjoint_left.mp (hB_disj hne) hvBr (hτBr' hvτ)
      exact hwB (hrr' ▸ hτBr' hwτ)
  have hdisj_Sσ_W : Disjoint S_σ (W.biUnion D) :=
    (Finset.disjoint_biUnion_right S_σ W D).mpr fun w hw ↦ Finset.disjoint_left.mpr fun τ h₁ h₂ ↦
      (Finset.mem_sdiff.mp hw).2 ((Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1)
  have hdisj_W : (W : Set (Fin n)).Pairwise (Disjoint on D) := fun w₁ _ w₂ hw₂ hne ↦
    Finset.disjoint_left.mpr fun τ h₁ h₂ ↦
      (Finset.mem_insert.mp ((Finset.mem_filter.mp h₁).2.2.1 (Finset.mem_filter.mp h₂).2.1)).elim
        (fun h ↦ hne h.symm) (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw₂)).2
  have hA_real : (costaFarberMeasure n p).real A = (costaFarberBernoulli n p).real E_A := by
    rw [costaFarberMeasure_real_apply, ← costaFarberBernoulli_real_inter_of_low_ones hp,
      preimage_disjointBlocks_inter_low hq B, costaFarberBernoulli_real_inter_of_low_ones hp]
  have hEw_eval : ∀ (w : Fin n) (hwσ : w ∉ σ) (a : ℕ) (ha : 1 ≤ a)
      (hD : D w = Finset.univ.filter (fun τ : HigherSimplex n ↦
        w ∈ τ.1 ∧ τ.1 ⊆ insert w σ ∧ a + 1 ≤ τ.1.card)),
      (costaFarberBernoulli n p).real (E_w w) =
        1 - ∏ i ∈ Finset.Icc a (k + 1), (p i : ℝ) ^ ((k + 1).choose i) := fun w hwσ a ha hD ↦ by
    rw [show E_w w = ({ω | ∀ τ ∈ D w, ω τ = true})ᶜ from rfl,
      measureReal_compl (Set.toFinite _).measurableSet, probReal_univ,
      costaFarberBernoulli_real_forall_true, hD, prod_insert_higherSimplex ha p hσcard hwσ]
  have hW_split : W = (B r \ σ) ∪ (Finset.univ \ B r) := by
    ext w; simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ if hb : w ∈ B r then Or.inl ⟨hb, h⟩ else Or.inr hb,
      fun h ↦ h.elim (fun x ↦ x.2) (fun hb hσ ↦ hb (hσB hσ))⟩
  have hprodW : ∏ w ∈ W, (costaFarberBernoulli n p).real (E_w w) =
      (1 - ∏ i ∈ Finset.Icc (q + 1) (k + 1), (p i : ℝ) ^ ((k + 1).choose i)) ^ (m - (k + 1)) *
      (1 - ∏ i ∈ Finset.Icc q (k + 1), (p i : ℝ) ^ ((k + 1).choose i)) ^ (n - m) := by
    rw [hW_split, Finset.prod_union (Finset.disjoint_left.mpr fun w h₁ h₂ ↦
        (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1),
      Finset.prod_congr rfl fun w hw ↦ hEw_eval w (Finset.mem_sdiff.mp hw).2 (q + 1) (by omega)
        (by ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, D,
          (Finset.mem_sdiff.mp hw).1, ↓reduceIte]),
      Finset.prod_congr rfl fun w hw ↦ hEw_eval w (fun h ↦ (Finset.mem_sdiff.mp hw).2 (hσB h)) q hq
        (by ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, D,
          (Finset.mem_sdiff.mp hw).2, ↓reduceIte]),
      Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hσB, hB_card r, hσcard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hB_card r]
  have hsupp_Ew : ∀ w ∈ W, ∀ ω₁ ω₂ : HigherSimplex n → Bool, (∀ τ ∈ D w, ω₁ τ = ω₂ τ) →
      (ω₁ ∈ E_w w ↔ ω₂ ∈ E_w w) := fun _ _ _ _ hω ↦
    not_congr (forall₂_congr fun τ hτ ↦ by rw [hω τ hτ])
  change (costaFarberMeasure n p).real
    (A ∩ {K | σ ∈ K ∧ ∀ w : Fin n, w ∉ σ → insert w σ ∉ K}) = _
  rw [costaFarberMeasure_real_apply, ← costaFarberBernoulli_real_inter_of_low_ones hp,
    disjointBlocks_free_preimage hq B r hσB hσcard, costaFarberBernoulli_real_inter_of_low_ones hp,
    costaFarberBernoulli_def,
    measureReal_pi_inter_of_disjoint_support _ hdisj_SA_rest
      (fun _ _ hω ↦ forall₂_congr fun τ hτ ↦ by rw [hω τ hτ])
      (fun ω₁ ω₂ hω ↦ and_congr
        (forall₂_congr fun τ hτ ↦ by rw [hω τ (Finset.mem_union_left _ hτ)])
        (by simp only [Set.mem_iInter]; exact forall₂_congr fun w hw ↦
          hsupp_Ew w hw ω₁ ω₂ fun τ hτ ↦
            hω τ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hτ⟩)))),
    measureReal_pi_inter_of_disjoint_support _ hdisj_Sσ_W
      (fun _ _ hω ↦ forall₂_congr fun τ hτ ↦ by rw [hω τ hτ])
      (fun ω₁ ω₂ hω ↦ by
        simp only [Set.mem_iInter]
        exact forall₂_congr fun w hw ↦ hsupp_Ew w hw ω₁ ω₂ fun τ hτ ↦
          hω τ (Finset.mem_biUnion.mpr ⟨w, hw, hτ⟩)),
    measureReal_pi_biInter_of_pairwise_disjoint_support _ W D E_w hsupp_Ew hdisj_W,
    ← costaFarberBernoulli_def, ← hA_real, costaFarberBernoulli_real_forall_true,
    prod_subset_higherSimplex hq p hσcard, hprodW]
  ring

end DisjointBlocks

/-! ### 5. Binomial stochastic domination of `k`-simplex counts -/

section BinomialDomination

/-- Stochastic domination of the `k`-simplex count in $K(n; \mathbf{p})$ by
$\mathrm{Bin}(\binom{n}{k+1}, p_k)$ for $k \ge 1$. -/
theorem costaFarberMeasure_real_faceCount_ge_le_binomial (n k : ℕ) (hk : 1 ≤ k)
    (p : ℕ → unitInterval) (t : ℝ) :
    (costaFarberMeasure n p).real {K | t ≤ (K.faceCount k : ℝ)} ≤
      (ProbabilityTheory.binomial (n.choose (k + 1)) (p k)).real {j : ℕ | t ≤ (j : ℝ)} := by
  let S_k := Finset.univ.filter fun σ : HigherSimplex n ↦ σ.1.card = k + 1
  let Y : (HigherSimplex n → Bool) → ℕ := fun ω ↦ (S_k.filter fun σ ↦ ω σ = true).card
  have hSk_card : S_k.card = n.choose (k + 1) := by
    rw [show S_k = Finset.univ.filter fun σ : HigherSimplex n ↦
        σ.1 ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1) by ext σ; simp [S_k],
      card_filter_higherSimplex_mem _ fun σ hσ ↦ by
        have := (Finset.mem_powersetCard.mp hσ).2; omega,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hY_law : (costaFarberBernoulli n p).map Y =
      ProbabilityTheory.binomial (n.choose (k + 1)) (p k) := by
    refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
    rw [MeasureTheory.map_measureReal_apply (measurable_of_finite Y) (MeasurableSet.singleton j),
      ProbabilityTheory.binomial_real_singleton]
    have hpre : Y ⁻¹' {j} =
        ⋃ U ∈ S_k.powersetCard j,
          {ω : HigherSimplex n → Bool | (∀ σ ∈ U, ω σ = true) ∧ (∀ τ ∈ S_k \ U, ω τ = false)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Y]
      refine ⟨fun hj ↦ ⟨S_k.filter fun σ ↦ ω σ = true,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hj⟩,
        fun σ hσ ↦ (Finset.mem_filter.mp hσ).2, fun τ hτ ↦ by
          have hm := Finset.mem_sdiff.mp hτ; cases h : ω τ <;> simp_all⟩, ?_⟩
      rintro ⟨U, hU, htrue, hfalse⟩
      obtain ⟨hUS, hUcard⟩ := Finset.mem_powersetCard.mp hU
      have hfilt : (S_k.filter fun σ ↦ ω σ = true) = U := Finset.ext fun σ ↦ by
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hσS, hσt⟩ ↦ ?_, fun hσU ↦ ⟨hUS hσU, htrue σ hσU⟩⟩
        by_contra hσU; have hf := hfalse σ (Finset.mem_sdiff.mpr ⟨hσS, hσU⟩); simp [hσt] at hf
      rw [hfilt, hUcard]
    have hdisj : (S_k.powersetCard j : Set (Finset (HigherSimplex n))).PairwiseDisjoint
        fun U ↦ {ω : HigherSimplex n → Bool |
          (∀ σ ∈ U, ω σ = true) ∧ (∀ τ ∈ S_k \ U, ω τ = false)} := fun U₁ hU₁ U₂ hU₂ hne ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (Finset.ext fun σ ↦ ⟨fun hσ₁ ↦ by
        by_contra hσ₂
        have hf := h₂.2 σ (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU₁)).1 hσ₁, hσ₂⟩)
        simp [h₁.1 σ hσ₁] at hf, fun hσ₂ ↦ by
        by_contra hσ₁
        have hf := h₁.2 σ (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU₂)).1 hσ₂, hσ₁⟩)
        simp [h₂.1 σ hσ₂] at hf⟩)
    rw [hpre, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet),
      Finset.sum_congr rfl fun U hU ↦ by
        obtain ⟨hUS, hUcard⟩ := Finset.mem_powersetCard.mp hU
        rw [costaFarberBernoulli_real_cylinder n p Finset.disjoint_sdiff,
          prod_higherSimplex_const (fun d ↦ (p d : ℝ)) U fun _ hσ ↦
            (Finset.mem_filter.mp (hUS hσ)).2,
          prod_higherSimplex_const (fun d ↦ 1 - (p d : ℝ)) (S_k \ U) fun _ hτ ↦
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hτ).1).2,
          Finset.card_sdiff_of_subset hUS, hSk_card, hUcard],
      Finset.sum_const, Finset.card_powersetCard, hSk_card, nsmul_eq_mul, mul_assoc]
  have hle : ∀ ω : HigherSimplex n → Bool, (ofHigherSimplexIndicators ω).faceCount k ≤ Y ω := by
    intro ω; classical
    rw [AbstractSimplicialComplex.faceCount_def,
      ← card_higherSimplex_filter_eq_faceCount
        (ofHigherSimplexIndicators ω).toPreAbstractSimplicialComplex hk]
    refine Finset.card_le_card fun σ hσ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_toPreAbstractSimplicialComplex,
      S_k] at hσ ⊢
    exact ⟨by have := σ.2; omega,
      (mem_ofHigherSimplexIndicators_iff.mp hσ.1).2 σ.1 Finset.Subset.rfl σ.2⟩
  rw [costaFarberMeasure_real_apply, ← hY_law,
    MeasureTheory.map_measureReal_apply (measurable_of_finite Y) MeasurableSet.of_discrete]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (Nat.cast_le.mpr (hle ω))

end BinomialDomination

end AbstractSimplicialComplex

/-! ### 6. Reverse Markov inequality -/

namespace ProbabilityTheory

section ReverseMarkov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **General-threshold reverse Markov inequality**: if `S` is measurable with `0 ≤ S ω ≤ M` on
measurable `A`, `M > 0`, and `M * p * μ.real A ≤ ∫ ω in A, S ω ∂μ`, then for every `θ : ℝ`,
`(p - θ) * μ.real A ≤ (1 - θ) * μ.real (A ∩ {ω | M * θ ≤ S ω})`. -/
theorem measureReal_inter_ge_sub_mul_ge {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {S : Ω → ℝ} (hS : Measurable S)
    {M p θ : ℝ} (hM : 0 < M) (hbound : ∀ ω ∈ A, 0 ≤ S ω ∧ S ω ≤ M)
    (hint : M * p * μ.real A ≤ ∫ ω in A, S ω ∂μ) :
    (p - θ) * μ.real A ≤ (1 - θ) * μ.real (A ∩ {ω | M * θ ≤ S ω}) := by
  let B : Set Ω := A ∩ {ω | M * θ ≤ S ω}
  let C : Set Ω := A ∩ {ω | S ω < M * θ}
  have hB : MeasurableSet B := hA.inter (measurableSet_le measurable_const hS)
  have hC : MeasurableSet C := hA.inter (measurableSet_lt hS measurable_const)
  have hBC_disj : Disjoint B C := Set.disjoint_left.mpr fun ω hωB hωC ↦ by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, C] at hωB hωC
    exact not_lt_of_ge hωB.2 hωC.2
  have hBC_union : B ∪ C = A := Set.ext fun ω ↦ by
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, B, C]
    exact ⟨fun h ↦ h.elim (fun x ↦ x.1) (fun x ↦ x.1), fun h ↦
      (le_or_gt (M * θ) (S ω)).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hlt ↦ Or.inr ⟨h, hlt⟩)⟩
  have hS_intA : IntegrableOn S A μ := by
    refine Integrable.mono' (integrableOn_const (C := M)) hS.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA] with ω hω
    rw [Real.norm_of_nonneg (hbound ω hω).1]; exact (hbound ω hω).2
  have hS_intB := hS_intA.mono_set (s := B) Set.inter_subset_left
  have hS_intC := hS_intA.mono_set (s := C) Set.inter_subset_left
  have hIntB : ∫ ω in B, S ω ∂μ ≤ M * μ.real B :=
    (setIntegral_mono_on hS_intB (integrableOn_const (C := M)) hB
      (fun ω hω ↦ (hbound ω hω.1).2)).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have hIntC : ∫ ω in C, S ω ∂μ ≤ (M * θ) * μ.real C :=
    (setIntegral_mono_on hS_intC (integrableOn_const (C := M * θ)) hC
      (fun ω hω ↦ le_of_lt hω.2)).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have hmeas_sum : μ.real B + μ.real C = μ.real A := by
    rw [← measureReal_union hBC_disj hC, hBC_union]
  have hIntA : ∫ ω in A, S ω ∂μ ≤ M * μ.real B + (M * θ) * μ.real C := by
    rw [← hBC_union, setIntegral_union hBC_disj hC hS_intB hS_intC]
    exact add_le_add hIntB hIntC
  have hCeq : μ.real C = μ.real A - μ.real B := by linarith
  rw [hCeq] at hIntA
  exact le_of_mul_le_mul_left (by nlinarith :
    M * ((p - θ) * μ.real A) ≤ M * ((1 - θ) * μ.real B)) hM

/-- **Reverse Markov inequality (half-threshold form)**: for `0 ≤ S ≤ M` on `A` with `M > 0`,
`p ≥ 0`, and `M * p * μ.real A ≤ ∫ ω in A, S ω ∂μ`,
`(p / 2) * μ.real A ≤ μ.real (A ∩ {ω | M * p / 2 ≤ S ω})`. -/
theorem measureReal_inter_ge_half_mul_ge {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {S : Ω → ℝ} (hS : Measurable S)
    {M p : ℝ} (hM : 0 < M) (hp : 0 ≤ p) (hbound : ∀ ω ∈ A, 0 ≤ S ω ∧ S ω ≤ M)
    (hint : M * p * μ.real A ≤ ∫ ω in A, S ω ∂μ) :
    (p / 2) * μ.real A ≤ μ.real (A ∩ {ω | M * p / 2 ≤ S ω}) := by
  have hsub := measureReal_inter_ge_sub_mul_ge hA hS (θ := p / 2) hM hbound hint
  have hBnonneg : 0 ≤ μ.real (A ∩ {ω | M * (p / 2) ≤ S ω}) := measureReal_nonneg
  have hhalf : (p / 2) * μ.real A ≤ μ.real (A ∩ {ω | M * (p / 2) ≤ S ω}) := by nlinarith
  simpa [mul_div_assoc] using hhalf

/-- **Reverse Markov inequality (quarter-factor form)**: under the hypotheses of
`measureReal_inter_ge_half_mul_ge`, `(p / 4) * μ.real A ≤ μ.real (A ∩ {ω | M * p / 2 ≤ S ω})`. -/
theorem measureReal_inter_ge_quarter_mul_ge {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {S : Ω → ℝ} (hS : Measurable S)
    {M p : ℝ} (hM : 0 < M) (hp : 0 ≤ p) (hbound : ∀ ω ∈ A, 0 ≤ S ω ∧ S ω ≤ M)
    (hint : M * p * μ.real A ≤ ∫ ω in A, S ω ∂μ) :
    (p / 4) * μ.real A ≤ μ.real (A ∩ {ω | M * p / 2 ≤ S ω}) := by
  have hhalf := measureReal_inter_ge_half_mul_ge hA hS hM hp hbound hint
  have hAnonneg : 0 ≤ μ.real A := measureReal_nonneg
  nlinarith

/-- **Reverse Markov inequality on a probability space**: for `0 ≤ S ≤ M` with `M > 0`, `p ≥ 0`,
and `M * p ≤ ∫ ω, S ω ∂μ`, `p / 2 ≤ μ.real {ω | M * p / 2 ≤ S ω}`. -/
theorem measureReal_ge_half_mul_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} (hS : Measurable S) {M p : ℝ} (hM : 0 < M) (hp : 0 ≤ p)
    (hbound : ∀ ω, 0 ≤ S ω ∧ S ω ≤ M) (hint : M * p ≤ ∫ ω, S ω ∂μ) :
    p / 2 ≤ μ.real {ω | M * p / 2 ≤ S ω} := by
  have h := measureReal_inter_ge_half_mul_ge (μ := μ) (A := Set.univ) MeasurableSet.univ hS hM hp
    (fun ω _ ↦ hbound ω) (by rw [probReal_univ, mul_one, Measure.restrict_univ]; exact hint)
  simpa [probReal_univ] using h

end ReverseMarkov

end ProbabilityTheory

/-! ### 7. Concrete nontrivial witnesses -/

namespace AbstractSimplicialComplex

/-- Explicit evaluation on `Fin 3` with $p_i = 1/2$: the full 2-simplex `⊤` has probability
`1 / 16`. -/
theorem costaFarberMeasure_real_top_fin_three_half :
    (costaFarberMeasure 3 (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)).real
      {(⊤ : AbstractSimplicialComplex (Fin 3))} = 1 / 16 := by
  let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  have hskel : (⊤ : AbstractSimplicialComplex (Fin 3)).skeleton 2 = ⊤ :=
    skeleton_eq_self_iff.mpr fun σ _ ↦ by simpa using Finset.card_le_univ σ
  rw [show ({(⊤ : AbstractSimplicialComplex (Fin 3))} : Set (AbstractSimplicialComplex (Fin 3))) =
        {K | (⊤ : AbstractSimplicialComplex (Fin 3)).skeleton 2 ≤ K} by
      ext K; simp [hskel, top_le_iff],
    costaFarberMeasure_real_completeSkeleton_le,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.prod_pair (by decide : 1 ≠ 2)]
  norm_num [p]

/-- Joint concrete nontrivial witness on `Fin 3` with constant parameter $1/2$:
full-simplex probability `1 / 16`, strict $2$-simplex stochastic domination `1 / 16 < 1 / 2`, and
exact free-edge probability `7 / 16`. -/
theorem exists_nontrivial_costaFarber_fin_three_witness :
    ∃ p : ℕ → unitInterval,
      (costaFarberMeasure 3 p).real {(⊤ : AbstractSimplicialComplex (Fin 3))} = 1 / 16 ∧
      (costaFarberMeasure 3 p).real {K | (1 : ℝ) ≤ (K.faceCount 2 : ℝ)} = 1 / 16 ∧
      (ProbabilityTheory.binomial (Nat.choose 3 3) (p 2)).real {j : ℕ | (1 : ℝ) ≤ (j : ℝ)} =
        1 / 2 ∧
      (costaFarberMeasure 3 p).real
        {K | ({(0 : Fin 3), 1} : Finset (Fin 3)) ∈ K ∧
          ∀ w : Fin 3, w ∉ ({(0 : Fin 3), 1} : Finset (Fin 3)) →
            insert w ({(0 : Fin 3), 1} : Finset (Fin 3)) ∉ K} = 7 / 16 := by
  let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨p, costaFarberMeasure_real_top_fin_three_half, ?_, ?_, ?_⟩
  · rw [show {K : AbstractSimplicialComplex (Fin 3) | (1 : ℝ) ≤ (K.faceCount 2 : ℝ)} =
        {(⊤ : AbstractSimplicialComplex (Fin 3))} from Set.ext fun K ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hge ↦ ?_, fun hK ↦ ?_⟩
      · have hpos : 0 < K.faceCount 2 := by
          have : (1 : ℕ) ≤ K.faceCount 2 := by exact_mod_cast hge
          omega
        rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
          at hpos
        obtain ⟨σ, hσK, hσc⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
        exact le_antisymm le_top fun τ hτ ↦ (K.isRelLowerSet_faces
          ((Finset.eq_univ_of_card σ (by simpa using hσc)) ▸ hσK)).2 (Finset.subset_univ τ) hτ
      · subst hK
        rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
          show {σ : Finset (Fin 3) |
            σ ∈ (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex ∧
              σ.card = 3} = {Finset.univ} from Set.ext fun σ ↦ by
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_toPreAbstractSimplicialComplex]
            exact ⟨fun h ↦ Finset.eq_univ_of_card σ (by simpa using h.2),
              fun h ↦ h ▸ ⟨Finset.univ_nonempty, by decide⟩⟩, Set.ncard_singleton]; norm_num]
    exact costaFarberMeasure_real_top_fin_three_half
  · rw [show Nat.choose 3 3 = 1 by decide, ProbabilityTheory.binomial_one_eq_bernoulliMeasure,
      show ({j : ℕ | (1 : ℝ) ≤ (j : ℝ)} : Set ℕ) = {j : ℕ | 1 ≤ j} by ext j; simp,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
        (s := {j : ℕ | 1 ≤ j}) (p 2) MeasurableSet.of_discrete (by simp) (by simp)]
  · let B : Fin 1 → Finset (Fin 3) := fun _ ↦ ({0, 1} : Finset (Fin 3))
    let σ : Finset (Fin 3) := ({0, 1} : Finset (Fin 3))
    have hB_disj : Pairwise (Disjoint on B) := fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim
    have hB_card : ∀ r : Fin 1, (B r).card = 2 := fun _ ↦ by decide
    have hhp : ∀ i ∈ Finset.Ico 1 1, p i = 1 := fun _ hi ↦ by simp at hi
    have hblocks := costaFarberMeasure_real_disjointBlocks 3 1 1 2 le_rfl p hhp B hB_disj hB_card
    have hfree := costaFarberMeasure_real_disjointBlocks_inter_free 3 1 1 1 2 le_rfl p hhp
      B hB_disj hB_card 0 σ Finset.Subset.rfl (by decide)
    have hA_eq : ({K : AbstractSimplicialComplex (Fin 3) |
        ∀ r' : Fin 1, ∀ τ : Finset (Fin 3), τ ⊆ B r' → τ.card = 1 + 1 → τ ∈ K}) =
        {K | σ ∈ K} := Set.ext fun K ↦ ⟨fun h ↦ h 0 σ Finset.Subset.rfl (by decide),
      fun hσK _ τ hsub hc ↦
        (Finset.eq_of_subset_of_card_le hsub (by rw [hc]; decide) : τ = σ) ▸ hσK⟩
    rw [show ({K : AbstractSimplicialComplex (Fin 3) |
        ∀ r' : Fin 1, ∀ τ : Finset (Fin 3), τ ⊆ B r' → τ.card = 1 + 1 → τ ∈ K} ∩
        {K | σ ∈ K ∧ ∀ w : Fin 3, w ∉ σ → insert w σ ∉ K}) =
        {K | σ ∈ K ∧ ∀ w : Fin 3, w ∉ σ → insert w σ ∉ K} by
      rw [hA_eq]; ext K; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto] at hfree
    rw [hfree, hblocks, show Finset.Icc 2 1 = ∅ by decide,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.prod_pair (by decide : 1 ≠ 2)]
    norm_num [p]

end AbstractSimplicialComplex

namespace ProbabilityTheory

/-- Concrete nontrivial witness for the reverse Markov inequality on `Bool` with fair Bernoulli
measure $\mathrm{Ber}(1/2)$ and $S(\mathrm{true}) = 1$, $S(\mathrm{false}) = 0$. -/
theorem exists_nontrivial_reverseMarkov_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (S : Bool → ℝ),
      Measurable S ∧ (∀ b, 0 ≤ S b ∧ S b ≤ 1) ∧
      (1 : ℝ) * (1 / 2) ≤ ∫ b, S b ∂μ ∧
      (1 / 2 : ℝ) / 2 ≤ μ.real {b | (1 : ℝ) * (1 / 2) / 2 ≤ S b} := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let S : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hS : Measurable S := measurable_of_finite S
  have hbound : ∀ b, 0 ≤ S b ∧ S b ≤ 1 := fun b ↦ by cases b <;> norm_num [S]
  have hint : (1 : ℝ) * (1 / 2) ≤ ∫ b, S b ∂μ := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num [S, p]
  exact ⟨μ, inferInstance, S, hS, hbound, hint,
    measureReal_ge_half_mul_ge hS zero_lt_one (by norm_num) hbound hint⟩

end ProbabilityTheory
