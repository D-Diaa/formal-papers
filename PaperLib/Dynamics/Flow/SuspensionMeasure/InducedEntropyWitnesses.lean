module

public import PaperLib.Dynamics.Flow.SuspensionMeasure.InducedEntropy

import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Positive-Entropy and Sharpness Witnesses for Abramov's Induced-Map Formula

Provides positive-entropy and hypothesis-sharpness witnesses under standard Lean axioms
complementing `PaperLib.Dynamics.Flow.SuspensionMeasure.InducedEntropy`:

- **Positive-entropy two-sided Bernoulli induced-map witness**: defines the fair-coin product
  measure `twoSidedBoolUniformMeasure` on `ℤ → Bool` and the two-sided left shift
  `intShiftBoolEquiv : (ℤ → Bool) ≃ᵐ (ℤ → Bool)`, proves ergodicity via cylinder-set
  approximation and evaluates `kolmogorovSinaiEntropy intShiftBoolEquiv twoSidedBoolUniformMeasure
  = ENNReal.ofReal (Real.log 2)`, and verifies that inducing on `{ω | ω 0 = true}` of mass `1 / 2`
  gives conditional expected return time `2` and entropy `2 * log 2`.
- **Null-set sharpness (`μ A = 0`)**: on `(ℤ → Bool)`, the nonempty measurable null singleton
  `{fun _ ↦ true}` violates both Kac's `ENNReal` identity and Abramov's formula (`0 ≠ ⊤`).
- **Non-ergodicity sharpness (`¬ Ergodic e μ`)**: on `Unit ⊕ (ℤ → Bool)` with a balanced mixture
  between a fixed Dirac point and the fair two-sided Bernoulli shift, `e` preserves `μ`,
  `A = {Sum.inl ()}` has `μ A = 2⁻¹ ≠ 0`, yet both Kac's formula (`1 ≠ 2`) and Abramov's entropy
  formula (`0 ≠ 2 * log 2`) fail.

## Main declarations

- `MeasureTheory.twoSidedBoolUniformMeasure`, `MeasureTheory.intShiftBoolEquiv`,
  `MeasureTheory.measurePreserving_intShiftBoolEquiv`, `MeasureTheory.ergodic_intShiftBoolEquiv`,
  `MeasureTheory.kolmogorovSinaiEntropy_intShiftBoolEquiv`.
- `MeasureTheory.intShiftBoolEquiv_induced_witness`,
  `MeasureTheory.inducedMap_sharpness_measure_zero`,
  `MeasureTheory.inducedMap_sharpness_nonergodic`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal ProbabilityTheory Topology symmDiff

namespace MeasureTheory

/-! ### 1. Fair Two-Sided Bernoulli Shift on `ℤ → Bool` -/

/-- Uniform fair-coin two-sided Bernoulli measure on `ℤ → Bool`. -/
noncomputable def twoSidedBoolUniformMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ (2⁻¹ : ℝ≥0∞) • Measure.count

/-- Definitional formula for `MeasureTheory.twoSidedBoolUniformMeasure`. -/
lemma twoSidedBoolUniformMeasure_def :
    twoSidedBoolUniformMeasure = Measure.infinitePi fun _ : ℤ ↦ (2⁻¹ : ℝ≥0∞) • Measure.count := rfl

private lemma isProbabilityMeasure_boolUniformLocal :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.count : Measure Bool) := by
  constructor
  rw [smul_apply, smul_eq_mul, Measure.count_univ, show (ENat.card Bool : ℝ≥0∞) = 2 by simp,
    ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- `twoSidedBoolUniformMeasure` is a probability measure on `ℤ → Bool`. -/
lemma isProbabilityMeasure_twoSidedBoolUniformMeasure :
    IsProbabilityMeasure twoSidedBoolUniformMeasure := by
  have := isProbabilityMeasure_boolUniformLocal
  rw [twoSidedBoolUniformMeasure_def]
  infer_instance

/-- Two-sided left shift `ω ↦ (t ↦ ω (t + 1))` on `ℤ → Bool` bundled as a `MeasurableEquiv`. -/
def intShiftBoolEquiv : (ℤ → Bool) ≃ᵐ (ℤ → Bool) where
  toFun ω t := ω (t + 1)
  invFun ω t := ω (t - 1)
  left_inv ω := funext fun t ↦ by simp
  right_inv ω := funext fun t ↦ by simp
  measurable_toFun := Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1)
  measurable_invFun := Measurable.of_eval fun t ↦ measurable_pi_apply (t - 1)

/-- Definitional formula for `MeasureTheory.intShiftBoolEquiv`. -/
lemma intShiftBoolEquiv_def :
    (intShiftBoolEquiv : (ℤ → Bool) → (ℤ → Bool)) = fun ω t ↦ ω (t + 1) := rfl

/-- Evaluation of `MeasureTheory.intShiftBoolEquiv`. -/
@[simp, grind =] lemma intShiftBoolEquiv_apply (ω : ℤ → Bool) (t : ℤ) :
    intShiftBoolEquiv ω t = ω (t + 1) := rfl

/-- Inverse evaluation of `MeasureTheory.intShiftBoolEquiv`. -/
@[simp, grind =] lemma intShiftBoolEquiv_symm_apply (ω : ℤ → Bool) (t : ℤ) :
    intShiftBoolEquiv.symm ω t = ω (t - 1) := rfl

private lemma intShiftBoolEquiv_iterate_apply (n : ℕ) (ω : ℤ → Bool) (t : ℤ) :
    (intShiftBoolEquiv : (ℤ → Bool) → (ℤ → Bool))^[n] ω t = ω (t + (n : ℤ)) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, intShiftBoolEquiv_apply]
    push_cast
    ring_nf

/-- `intShiftBoolEquiv` preserves `twoSidedBoolUniformMeasure`. -/
theorem measurePreserving_intShiftBoolEquiv :
    MeasurePreserving intShiftBoolEquiv twoSidedBoolUniformMeasure twoSidedBoolUniformMeasure := by
  have := isProbabilityMeasure_boolUniformLocal
  let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
  have heq : (intShiftBoolEquiv : (ℤ → Bool) → (ℤ → Bool)) =
      MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) e := by
    ext ω t
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  refine ⟨intShiftBoolEquiv.measurable, ?_⟩
  rw [twoSidedBoolUniformMeasure_def, heq]
  exact @Measure.infinitePi_map_piCongrLeft _ _ _
    (fun _ : ℤ ↦ (2⁻¹ : ℝ≥0∞) • Measure.count) (fun _ ↦ inferInstance) _ e

/-! ### 2. Cylinder Algebra, Ergodicity, and Kolmogorov–Sinai Entropy `log 2` -/

private lemma ofFibers_eq_of_iff {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {f : X → κ₁} {g : X → κ₂} (h : ∀ x y, f x = f y ↔ g x = g y) :
    Finpartition.ofFibers f = Finpartition.ofFibers g := by
  ext C
  simp only [Finpartition.mem_ofFibers_parts]
  refine exists_congr fun x ↦ ?_
  simp only [Set.ext_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact forall_congr' fun y ↦ iff_congr (h y x) Iff.rfl

private lemma ofFibers_preimage_eq {X κ : Type*} [Finite κ] (f : X → κ) (T : X → X) :
    (Finpartition.ofFibers f).preimage T = Finpartition.ofFibers (fun x ↦ f (T x)) := by
  classical
  ext C
  simp only [Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts]
  constructor
  · rintro ⟨hC, _, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hC
    refine ⟨y, by ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢; rw [hy]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Set.nonempty_iff_ne_empty.mp ⟨x, by simp⟩, _, ⟨T x, rfl⟩, rfl⟩

private lemma ofFibers_inf_eq {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    (f : X → κ₁) (g : X → κ₂) :
    Finpartition.ofFibers f ⊓ Finpartition.ofFibers g =
      Finpartition.ofFibers (fun x ↦ (f x, g x)) := by
  classical
  ext C
  simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
    Finset.mem_product, Prod.exists, Finpartition.mem_ofFibers_parts]
  constructor
  · rintro ⟨hC, _, _, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
    change f ⁻¹' {f x₁} ∩ g ⁻¹' {g x₂} ≠ ∅ at hC
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hC
    refine ⟨x₀, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₀ ⊢
    rw [hx₀.1, hx₀.2]
  · rintro ⟨x, rfl⟩
    exact ⟨Set.nonempty_iff_ne_empty.mp ⟨x, by simp⟩, _, _, ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩,
      by ext y; simp⟩

private def cylProj (S : Finset ℤ) (ω : ℤ → Bool) : S → Bool := fun i ↦ ω i.1

private def cylSets (S : Finset ℤ) : Set (Set (ℤ → Bool)) :=
  {E : Set (ℤ → Bool) | ∃ U : Set (S → Bool), E = cylProj S ⁻¹' U}

private lemma cylSets_mono {S₁ S₂ : Finset ℤ} (h : S₁ ⊆ S₂) : cylSets S₁ ⊆ cylSets S₂ := by
  rintro _ ⟨U, rfl⟩
  exact ⟨(fun w i ↦ w ⟨i.1, h i.2⟩) ⁻¹' U, by ext ω; rfl⟩

private lemma measurableSet_cylProj_preimage (S : Finset ℤ) (U : Set (S → Bool)) :
    MeasurableSet (cylProj S ⁻¹' U) :=
  (Measurable.of_eval (f := cylProj S) fun i ↦ measurable_pi_apply i.1) .of_discrete

private lemma cylProj_preimage_singleton_measure (S : Finset ℤ) (w : S → Bool) :
    twoSidedBoolUniformMeasure (cylProj S ⁻¹' {w}) = (2⁻¹ : ℝ≥0∞) ^ S.card := by
  have := isProbabilityMeasure_boolUniformLocal
  have hpre : cylProj S ⁻¹' {w} =
      (S : Set ℤ).pi fun i ↦ if hi : i ∈ S then {w ⟨i, hi⟩} else Set.univ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
    refine ⟨fun hw i hi ↦ by
        simp only [hi, ↓reduceDIte, Set.mem_singleton_iff]
        exact congrFun hw ⟨i, hi⟩,
      fun hw ↦ funext fun i ↦ ?_⟩
    dsimp [cylProj]
    simpa only [i.2, ↓reduceDIte, Set.mem_singleton_iff] using hw i.1 i.2
  rw [twoSidedBoolUniformMeasure_def, hpre,
    Measure.infinitePi_pi (fun _ : ℤ ↦ (2⁻¹ : ℝ≥0∞) • Measure.count)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.prod_eq_pow_card fun i hi ↦ ?_
  simp only [hi, ↓reduceDIte, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

private lemma twoSidedBoolUniformMeasure_inter_disjoint_cylSets {S₁ S₂ : Finset ℤ}
    (hdisj : Disjoint S₁ S₂) {E₁ E₂ : Set (ℤ → Bool)}
    (hE₁ : E₁ ∈ cylSets S₁) (hE₂ : E₂ ∈ cylSets S₂) :
    twoSidedBoolUniformMeasure (E₁ ∩ E₂) =
      twoSidedBoolUniformMeasure E₁ * twoSidedBoolUniformMeasure E₂ := by
  classical
  rcases hE₁ with ⟨U₁, rfl⟩
  rcases hE₂ with ⟨U₂, rfl⟩
  let F₁ : Finset (S₁ → Bool) := U₁.toFinite.toFinset
  let F₂ : Finset (S₂ → Bool) := U₂.toFinite.toFinset
  have hU₁ : cylProj S₁ ⁻¹' U₁ = ⋃ w ∈ F₁, cylProj S₁ ⁻¹' {w} := by ext ω; simp [F₁]
  have hU₂ : cylProj S₂ ⁻¹' U₂ = ⋃ w ∈ F₂, cylProj S₂ ⁻¹' {w} := by ext ω; simp [F₂]
  have hinter_pt (w₁ : S₁ → Bool) (w₂ : S₂ → Bool) :
      twoSidedBoolUniformMeasure (cylProj S₁ ⁻¹' {w₁} ∩ cylProj S₂ ⁻¹' {w₂}) =
        twoSidedBoolUniformMeasure (cylProj S₁ ⁻¹' {w₁}) *
          twoSidedBoolUniformMeasure (cylProj S₂ ⁻¹' {w₂}) := by
    let w₁₂ : (S₁ ∪ S₂ : Finset ℤ) → Bool := fun i ↦
      if hi : i.1 ∈ S₁ then w₁ ⟨i.1, hi⟩
      else w₂ ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩
    have heq : cylProj S₁ ⁻¹' {w₁} ∩ cylProj S₂ ⁻¹' {w₂} = cylProj (S₁ ∪ S₂) ⁻¹' {w₁₂} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, cylProj]
      refine ⟨fun ⟨h1, h2⟩ ⟨i, hi⟩ ↦ by
        dsimp only [w₁₂]; split_ifs with hi1; exacts [h1 ⟨i, hi1⟩, h2 ⟨i, _⟩],
        fun h12 ↦ ⟨fun ⟨i, hi1⟩ ↦ by simpa [w₁₂, hi1] using h12 ⟨i, Finset.mem_union_left S₂ hi1⟩,
          fun ⟨i, hi2⟩ ↦ by
            have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi2
            simpa [w₁₂, hi1] using h12 ⟨i, Finset.mem_union_right S₁ hi2⟩⟩⟩
    rw [heq, cylProj_preimage_singleton_measure, cylProj_preimage_singleton_measure,
      cylProj_preimage_singleton_measure, Finset.card_union_of_disjoint hdisj, pow_add]
  have hdisj12 : ((F₁ ×ˢ F₂ : Finset ((S₁ → Bool) × (S₂ → Bool))) :
      Set ((S₁ → Bool) × (S₂ → Bool))).PairwiseDisjoint
      fun p ↦ cylProj S₁ ⁻¹' {p.1} ∩ cylProj S₂ ⁻¹' {p.2} := by
    rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ hne
    rcases ne_or_eq a₁ b₁ with h1 | rfl
    · exact ((Set.disjoint_singleton.mpr h1).preimage (cylProj S₁)).mono
        Set.inter_subset_left Set.inter_subset_left
    · exact ((Set.disjoint_singleton.mpr fun h ↦ hne (Prod.ext rfl h)).preimage (cylProj S₂)).mono
        Set.inter_subset_right Set.inter_subset_right
  rw [show cylProj S₁ ⁻¹' U₁ ∩ cylProj S₂ ⁻¹' U₂ =
      ⋃ p ∈ F₁ ×ˢ F₂, (cylProj S₁ ⁻¹' {p.1} ∩ cylProj S₂ ⁻¹' {p.2}) by ext ω; simp [F₁, F₂],
    measure_biUnion_finset hdisj12 fun p _ ↦
      (measurableSet_cylProj_preimage S₁ {p.1}).inter (measurableSet_cylProj_preimage S₂ {p.2})]
  conv_rhs =>
    rw [hU₁, hU₂,
      measure_biUnion_finset (fun _ _ _ _ h ↦ (Set.disjoint_singleton.mpr h).preimage _)
        (fun w _ ↦ measurableSet_cylProj_preimage S₁ {w}),
      measure_biUnion_finset (fun _ _ _ _ h ↦ (Set.disjoint_singleton.mpr h).preimage _)
        (fun w _ ↦ measurableSet_cylProj_preimage S₂ {w}),
      Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p _ ↦ hinter_pt p.1 p.2

private lemma exists_cylSet_symmDiff_lt {s : Set (ℤ → Bool)} (hs : MeasurableSet s)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (A : Set (ℤ → Bool)), A ∈ cylSets (Finset.Icc (-(N : ℤ)) N) ∧
      twoSidedBoolUniformMeasure (s ∆ A) < ε := by
  have := isProbabilityMeasure_twoSidedBoolUniformMeasure
  let C : Set (Set (ℤ → Bool)) := ⋃ N : ℕ, cylSets (Finset.Icc (-(N : ℤ)) N)
  have hmono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
      cylSets (Finset.Icc (-(N₁ : ℤ)) N₁) ⊆ cylSets (Finset.Icc (-(N₂ : ℤ)) N₂) :=
    cylSets_mono (Finset.Icc_subset_Icc (by omega) (by omega))
  have hC_ring : IsSetRing C :=
    { empty_mem := Set.mem_iUnion.mpr ⟨0, ∅, by ext; simp⟩
      union_mem := fun {A B} hA hB ↦ by
        obtain ⟨N₁, U₁, rfl⟩ := Set.mem_iUnion.mp hA
        obtain ⟨N₂, U₂, rfl⟩ := Set.mem_iUnion.mp hB
        obtain ⟨V₁, hV₁⟩ := hmono (le_max_left N₁ N₂) ⟨U₁, rfl⟩
        obtain ⟨V₂, hV₂⟩ := hmono (le_max_right N₁ N₂) ⟨U₂, rfl⟩
        exact Set.mem_iUnion.mpr ⟨max N₁ N₂, V₁ ∪ V₂, by rw [Set.preimage_union, hV₁, hV₂]⟩
      sdiff_mem := fun {A B} hA hB ↦ by
        obtain ⟨N₁, U₁, rfl⟩ := Set.mem_iUnion.mp hA
        obtain ⟨N₂, U₂, rfl⟩ := Set.mem_iUnion.mp hB
        obtain ⟨V₁, hV₁⟩ := hmono (le_max_left N₁ N₂) ⟨U₁, rfl⟩
        obtain ⟨V₂, hV₂⟩ := hmono (le_max_right N₁ N₂) ⟨U₂, rfl⟩
        exact Set.mem_iUnion.mpr ⟨max N₁ N₂, V₁ \ V₂, by rw [Set.preimage_sdiff, hV₁, hV₂]⟩ }
  have hC_cov : ∃ D : Set (Set (ℤ → Bool)), D.Countable ∧ D ⊆ C ∧
      twoSidedBoolUniformMeasure (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨0, Set.univ, rfl⟩), by simp⟩
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ℤ → Bool)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun k _ ⟨S, _, hS⟩ ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [← hS]
      refine MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨k.natAbs, ?_⟩)
      have hk : k ∈ Finset.Icc (-(k.natAbs : ℤ)) k.natAbs := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact ⟨{w | w ⟨k, hk⟩ ∈ S}, by ext ω; simp [cylProj]⟩
    · intro E hE
      obtain ⟨N, U, rfl⟩ := Set.mem_iUnion.mp hE
      exact measurableSet_cylProj_preimage _ U
  obtain ⟨A, hAC, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hC_cov hgen
    hs hε
  obtain ⟨N, hAN⟩ := Set.mem_iUnion.mp hAC
  exact ⟨N, A, hAN, by rwa [symmDiff_comm]⟩

/-- `intShiftBoolEquiv` is ergodic with respect to `twoSidedBoolUniformMeasure`. -/
theorem ergodic_intShiftBoolEquiv :
    Ergodic intShiftBoolEquiv twoSidedBoolUniformMeasure := by
  classical
  have := isProbabilityMeasure_twoSidedBoolUniformMeasure
  have hmp := measurePreserving_intShiftBoolEquiv
  let μ := twoSidedBoolUniformMeasure
  refine Ergodic.of_preimage_eq hmp fun s hs hs_inv ↦ ?_
  have hs_iter (k : ℕ) : (intShiftBoolEquiv : (ℤ → Bool) → (ℤ → Bool))^[k] ⁻¹' s = s := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hs_inv]
  have h_diff (E₁ E₂ : Set (ℤ → Bool)) : |μ.real E₁ - μ.real E₂| ≤ μ.real (E₁ ∆ E₂) := by
    have h12 : μ.real E₁ ≤ μ.real E₂ + μ.real (E₁ ∆ E₂) :=
      (measureReal_mono (μ := μ) fun x hx ↦
        if hx2 : x ∈ E₂ then Or.inl hx2 else Or.inr (Or.inl ⟨hx, hx2⟩)).trans
        (measureReal_union_le _ _)
    have h21 : μ.real E₂ ≤ μ.real E₁ + μ.real (E₁ ∆ E₂) :=
      (measureReal_mono (μ := μ) fun x hx ↦
        if hx1 : x ∈ E₁ then Or.inl hx1 else Or.inr (Or.inr ⟨hx, hx1⟩)).trans
        (measureReal_union_le _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hclose : ∀ ε > 0, |μ.real s - (μ.real s) ^ 2| ≤ ε := fun ε hε ↦ by
    obtain ⟨N, A, hAN, hlt⟩ :=
      exists_cylSet_symmDiff_lt hs (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 5))
    have hA_meas : MeasurableSet A := by
      obtain ⟨U, rfl⟩ := hAN; exact measurableSet_cylProj_preimage _ U
    let k := 2 * N + 1
    let B := (intShiftBoolEquiv : (ℤ → Bool) → (ℤ → Bool))^[k] ⁻¹' A
    have hBN : B ∈ cylSets (Finset.Icc ((N : ℤ) + 1) (3 * N + 1)) := by
      obtain ⟨U, rfl⟩ := hAN
      have hk : (k : ℤ) = 2 * (N : ℤ) + 1 := by push_cast [k]; ring
      refine ⟨(fun w i ↦ w ⟨i.1 + (k : ℤ), by
        have hi := Finset.mem_Icc.mp i.2
        exact Finset.mem_Icc.mpr ⟨by linarith [hi.1, hk], by linarith [hi.2, hk]⟩⟩) ⁻¹' U, ?_⟩
      ext ω
      simp only [B, Set.mem_preimage]
      refine iff_of_eq (congrArg (· ∈ U) ?_)
      ext i
      simp only [cylProj, intShiftBoolEquiv_iterate_apply]
    have hAB_mul := twoSidedBoolUniformMeasure_inter_disjoint_cylSets
      (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by rw [Finset.mem_Icc] at hz1 hz2; omega) hAN hBN
    have hsA : μ.real (s ∆ A) ≤ ε / 5 := (ENNReal.toReal_lt_of_lt_ofReal hlt).le
    have hsB : μ.real (s ∆ B) ≤ ε / 5 := by
      have heq : s ∆ B = (intShiftBoolEquiv : (ℤ → Bool) → (ℤ → Bool))^[k] ⁻¹' (s ∆ A) := by
        ext ω; simp [B, Set.mem_symmDiff, hs_iter k]
      rwa [Measure.real, heq,
        (hmp.iterate k).measure_preimage (hs.symmDiff hA_meas).nullMeasurableSet]
    have hsAB : μ.real (s ∆ (A ∩ B)) ≤ 2 * (ε / 5) := by
      have hsub : s ∆ (A ∩ B) ⊆ (s ∆ A) ∪ (s ∆ B) := fun x hx ↦ by
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
        tauto
      exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)
    have h1 : |μ.real s - (μ.real A) ^ 2| ≤ 2 * (ε / 5) := by
      have hsqA : (μ.real A) ^ 2 = μ.real (A ∩ B) := by
        change (twoSidedBoolUniformMeasure.real A) ^ 2 = twoSidedBoolUniformMeasure.real (A ∩ B)
        rw [Measure.real, Measure.real, hAB_mul, ENNReal.toReal_mul,
          (hmp.iterate k).measure_preimage hA_meas.nullMeasurableSet, sq]
      rw [hsqA]
      exact (h_diff s (A ∩ B)).trans hsAB
    have h2 : |(μ.real A) ^ 2 - (μ.real s) ^ 2| ≤ 2 * (ε / 5) := by
      have hsum : |μ.real A + μ.real s| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
        linarith [measureReal_mono (μ := μ) (Set.subset_univ A),
          measureReal_mono (μ := μ) (Set.subset_univ s),
          show μ.real Set.univ = 1 by simp [Measure.real]]
      have hdiffA : |μ.real A - μ.real s| ≤ ε / 5 := by
        rw [abs_sub_comm]
        exact (h_diff s A).trans hsA
      rw [sq_sub_sq, abs_mul]
      exact mul_le_mul hsum hdiffA (abs_nonneg _) (by positivity)
    exact (abs_sub_le (μ.real s) ((μ.real A) ^ 2) ((μ.real s) ^ 2)).trans (by linarith)
  have hsq : μ.real s = (μ.real s) ^ 2 := by
    by_contra hne
    linarith [hclose _ (half_pos (abs_sub_pos.mpr hne)), abs_sub_pos.mpr hne]
  rw [eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp (show μ.real s * (μ.real s - 1) = 0 by linarith) with h0 | h1
  · refine Or.inl (ae_eq_empty.mpr ?_)
    by_contra hs0
    have hpos : 0 < μ.real s := ENNReal.toReal_pos hs0 (measure_ne_top μ s)
    linarith [h0]
  · refine Or.inr (ae_eq_univ.mpr ?_)
    have hμs : μ s = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ s), ← Measure.real,
        show μ.real s = 1 by linarith, ENNReal.ofReal_one]
    have hsp := measure_add_measure_compl (μ := μ) hs
    rw [hμs, measure_univ, add_comm] at hsp
    simpa using ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hsp

private lemma partitionEntropy_ofFibers_local {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (g : X → κ) :
    partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ w : κ, Real.negMulLog (μ.real (g ⁻¹' {w})) := by
  classical
  have hparts : (Finpartition.ofFibers g).parts =
      (Finset.univ.image fun w : κ ↦ g ⁻¹' {w}).erase ∅ := by
    ext B
    simp only [Finpartition.mem_ofFibers_parts, Finset.mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, h⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, h ▸ rfl⟩, g x, h⟩, ?_⟩
    rintro ⟨hB, w, rfl⟩
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB
    exact ⟨x, by simpa using hx ▸ rfl⟩
  rw [partitionEntropy_def, hparts]
  have hdisj : (↑(Finset.univ : Finset κ) : Set κ).PairwiseDisjoint fun w : κ ↦ g ⁻¹' {w} :=
    fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g
  have heq : ((Finset.univ : Finset κ).image fun w ↦ g ⁻¹' {w}).erase ∅ =
      ((Finset.univ : Finset κ).filter fun w ↦ g ⁻¹' {w} ≠ ∅).image fun w ↦ g ⁻¹' {w} := by
    ext B
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hB, w, h⟩ ↦ ⟨w, h ▸ hB, h⟩, fun ⟨w, hne, h⟩ ↦ ⟨h ▸ hne, w, h⟩⟩
  have hinj : Set.InjOn (fun w : κ ↦ g ⁻¹' {w})
      ↑((Finset.univ : Finset κ).filter fun w ↦ g ⁻¹' {w} ≠ ∅) := by
    intro w₁ hw₁ w₂ hw₂ h12
    simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
    by_contra hne
    have hd : Disjoint (g ⁻¹' {w₁}) (g ⁻¹' {w₂}) := hdisj hw₁.1 hw₂.1 hne
    dsimp only at h12
    rw [h12, disjoint_self, Set.bot_eq_empty] at hd
    exact hw₂.2 hd
  rw [heq, Finset.sum_image hinj,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w ↦ g ⁻¹' {w} ≠ ∅),
    Finset.sum_eq_zero (s := Finset.univ.filter fun w ↦ ¬g ⁻¹' {w} ≠ ∅)
      fun w hw ↦ by rw [Classical.not_not.mp (Finset.mem_filter.mp hw).2, measureReal_empty,
        Real.negMulLog_zero],
    add_zero]

private lemma sum_parts_inf_local {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  have hdisj : (↑(P.parts ×ˢ Q.parts) : Set (Set X × Set X)).PairwiseDisjoint
      (fun bc ↦ bc.1 ∩ bc.2) := fun bc₁ h₁ bc₂ h₂ hne ↦ by
    rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
    · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
        Set.inter_subset_left Set.inter_subset_left
    · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
        fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
  have heq : (P ⊓ Q).parts =
      ((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅).image (fun bc ↦ bc.1 ∩ bc.2) := by
    rw [Finpartition.parts_inf, Set.bot_eq_empty]
    ext C
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hC, p, hp, h⟩ ↦ ⟨p, ⟨hp, h ▸ hC⟩, h⟩,
      fun ⟨p, ⟨hp, hne⟩, h⟩ ↦ ⟨h ▸ hne, p, hp, h⟩⟩
  have hinj : Set.InjOn (fun bc : Set X × Set X ↦ bc.1 ∩ bc.2)
      ↑((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅) := fun bc₁ h₁ bc₂ h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hd := hdisj h₁.1 h₂.1 hne
    dsimp only [Function.onFun] at hd
    dsimp only at h12
    rw [h12, disjoint_self, Set.bot_eq_empty] at hd
    exact h₂.2 hd
  have hzero : ∑ bc ∈ (P.parts ×ˢ Q.parts).filter (fun bc ↦ ¬bc.1 ∩ bc.2 ≠ ∅),
      g (bc.1 ∩ bc.2) = 0 :=
    Finset.sum_eq_zero fun bc hbc ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp hbc).2, hg]
  rw [heq, Finset.sum_image hinj]
  calc ∑ x ∈ (P.parts ×ˢ Q.parts).filter (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅), g (x.1 ∩ x.2)
      = ∑ x ∈ (P.parts ×ˢ Q.parts).filter (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅), g (x.1 ∩ x.2) +
          ∑ bc ∈ (P.parts ×ˢ Q.parts).filter (fun bc ↦ ¬bc.1 ∩ bc.2 ≠ ∅),
            g (bc.1 ∩ bc.2) := by rw [hzero, add_zero]
    _ = ∑ bc ∈ P.parts ×ˢ Q.parts, g (bc.1 ∩ bc.2) :=
        Finset.sum_filter_add_sum_filter_not _ _ _
    _ = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by rw [Finset.sum_product]

private lemma condPartitionEntropy_bipartition_le_of_symmDiff
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {B A : Set X} (hB : MeasurableSet B) {ε δ : ℝ}
    (hδ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x - y| < δ → |Real.negMulLog x - Real.negMulLog y| < ε / 4)
    (hBA : μ.real (B ∆ A) < δ) :
    condPartitionEntropy μ (Finpartition.bipartition B) (Finpartition.bipartition A) < ε := by
  classical
  have hne_univ : (Set.univ : Set X) ≠ ∅ := fun h ↦ by
    have h1 := measure_univ (μ := μ)
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  let g : Set X → ℝ := fun E ↦ Real.negMulLog (μ.real E)
  have hsum_pair (S : Set X) (f : Set X → ℝ) (hf0 : f ∅ = 0) :
      ∑ E ∈ (Finpartition.bipartition S).parts, f E = f S + f Sᶜ := by
    rw [Finpartition.parts_bipartition, Set.bot_eq_empty]
    rcases eq_or_ne S ∅ with rfl | hS
    · have hnot : (∅ : Set X) ∉ ({(∅ : Set X)ᶜ} : Finset (Set X)) := by
        rw [Finset.mem_singleton, Set.compl_empty]
        exact hne_univ.symm
      rw [Finset.erase_insert hnot, Finset.sum_singleton, hf0, zero_add]
    · rcases eq_or_ne Sᶜ ∅ with hSc | hSc
      · have hnot : (∅ : Set X) ∉ ({S} : Finset (Set X)) := by simp [hS.symm]
        rw [hSc, Finset.pair_comm S (∅ : Set X), Finset.erase_insert hnot, Finset.sum_singleton,
          hf0, add_zero]
      · have hne : S ≠ Sᶜ := fun h ↦ by
          obtain ⟨x₀, _⟩ := Set.nonempty_iff_ne_empty.mpr hne_univ
          by_cases hx : x₀ ∈ S
          · have hx' : x₀ ∈ Sᶜ := h ▸ hx; exact hx' hx
          · have hx' : x₀ ∈ S := h.symm ▸ hx; exact hx hx'
        have hnot : (∅ : Set X) ∉ ({S, Sᶜ} : Finset (Set X)) := by
          simp [hS.symm, hSc.symm]
        rw [Finset.erase_eq_of_notMem hnot, Finset.sum_pair hne]
  have hinf : partitionEntropy μ (Finpartition.bipartition B ⊓ Finpartition.bipartition A) =
      g (B ∩ A) + g (B ∩ Aᶜ) + g (Bᶜ ∩ A) + g (Bᶜ ∩ Aᶜ) := by
    rw [partitionEntropy_def, sum_parts_inf_local _ _ g (by simp [g])]
    have hinner : ∑ X₀ ∈ (Finpartition.bipartition B).parts,
        ∑ Y₀ ∈ (Finpartition.bipartition A).parts, g (X₀ ∩ Y₀) =
        ∑ X₀ ∈ (Finpartition.bipartition B).parts, (g (X₀ ∩ A) + g (X₀ ∩ Aᶜ)) :=
      Finset.sum_congr rfl fun X₀ _ ↦ hsum_pair A (fun Y₀ ↦ g (X₀ ∩ Y₀)) (by simp [g])
    rw [hinner, hsum_pair B (fun X₀ ↦ g (X₀ ∩ A) + g (X₀ ∩ Aᶜ)) (by simp [g])]
    ring
  have hpartA : partitionEntropy μ (Finpartition.bipartition A) = g A + g Aᶜ := by
    rw [partitionEntropy_def]; exact hsum_pair A g (by simp [g])
  have hm0 (E : Set X) : μ.real E ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans_eq (by simp [Measure.real])⟩
  have hBA_sdiff (S : Set X) (hS : S ⊆ B ∆ A) : μ.real S < δ :=
    (measureReal_mono hS).trans_lt hBA
  have hd1 : |μ.real (B ∩ A) - μ.real A| < δ := by
    rw [← measureReal_inter_add_sdiff hB (s := A), Set.inter_comm A B, sub_add_cancel_left,
      abs_neg, abs_of_nonneg measureReal_nonneg]
    exact hBA_sdiff _ fun _ hx ↦ Or.inr hx
  have hd2 : |μ.real (Bᶜ ∩ Aᶜ) - μ.real Aᶜ| < δ := by
    rw [show Bᶜ ∩ Aᶜ = Aᶜ \ B by ext x; simp [and_comm],
      ← measureReal_inter_add_sdiff hB (s := Aᶜ),
      show Aᶜ ∩ B = B \ A by ext x; simp [and_comm],
      sub_add_cancel_right, abs_neg, abs_of_nonneg measureReal_nonneg]
    exact hBA_sdiff _ fun _ hx ↦ Or.inl hx
  have hd3 : |μ.real (B ∩ Aᶜ) - 0| < δ := by
    rw [sub_zero, abs_of_nonneg measureReal_nonneg]; exact hBA_sdiff _ fun _ hx ↦ Or.inl hx
  have hd4 : |μ.real (Bᶜ ∩ A) - 0| < δ := by
    rw [sub_zero, abs_of_nonneg measureReal_nonneg, show Bᶜ ∩ A = A \ B by ext x; simp [and_comm]]
    exact hBA_sdiff _ fun _ hx ↦ Or.inr hx
  have t1 := (abs_lt.mp (hδ _ (hm0 (B ∩ A)) _ (hm0 A) hd1)).2
  have t2 := (abs_lt.mp (hδ _ (hm0 (Bᶜ ∩ Aᶜ)) _ (hm0 Aᶜ) hd2)).2
  have t3 := (abs_lt.mp (hδ _ (hm0 (B ∩ Aᶜ)) 0 ⟨le_rfl, zero_le_one⟩ hd3)).2
  have t4 := (abs_lt.mp (hδ _ (hm0 (Bᶜ ∩ A)) 0 ⟨le_rfl, zero_le_one⟩ hd4)).2
  simp only [Real.negMulLog_zero, sub_zero] at t3 t4
  rw [condPartitionEntropy_def, hinf, hpartA]
  dsimp only [g] at *
  linarith

private lemma condPartitionEntropy_le_sum_bipartition {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Q R : Finpartition (Set.univ : Set X)}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (hR : ∀ C ∈ R.parts, MeasurableSet C) :
    condPartitionEntropy μ Q R ≤
      ∑ B ∈ Q.parts, condPartitionEntropy μ (Finpartition.bipartition B) R := by
  classical
  have hQ_inf : Q.parts.inf Finpartition.bipartition ≤ Q := by
    intro C hC
    obtain ⟨x₀, hx₀⟩ :=
      Set.nonempty_iff_ne_empty.mpr ((Q.parts.inf Finpartition.bipartition).ne_bot hC)
    have hsupQ : (⋃ B ∈ Q.parts, B) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
    obtain ⟨B, hB, hx₀B⟩ := Set.mem_iUnion₂.mp (hsupQ.symm ▸ Set.mem_univ x₀)
    obtain ⟨W, hW, hCW⟩ := (Finset.inf_le hB : Q.parts.inf Finpartition.bipartition ≤
      Finpartition.bipartition B) hC
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase (Finpartition.parts_bipartition B ▸ hW))
      with hWB | hWc
    · exact ⟨B, hB, hWB ▸ hCW⟩
    · have hW_eq : W = Bᶜ := Finset.mem_singleton.mp hWc
      rw [hW_eq] at hCW
      exact absurd hx₀B (hCW hx₀)
  have hinf_meas : ∀ s : Finset (Set X), (∀ B ∈ s, MeasurableSet B) →
      ∀ E ∈ (s.inf Finpartition.bipartition).parts, MeasurableSet E := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
      intro E hE
      rw [Finset.inf_empty] at hE
      exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hE)) ▸ .univ
    | insert B s _ ih =>
      intro E hE
      rw [Finset.inf_insert] at hE
      exact Finpartition.measurableSet_of_mem_inf
        (fun _ hC ↦ Finpartition.measurableSet_of_mem_bipartition
          (hs B (Finset.mem_insert_self _ _)) hC)
        (ih fun _ hC ↦ hs _ (Finset.mem_insert_of_mem hC)) hE
  have hcond_sum : ∀ s : Finset (Set X), (∀ B ∈ s, MeasurableSet B) →
      condPartitionEntropy μ (s.inf Finpartition.bipartition) R ≤
        ∑ B ∈ s, condPartitionEntropy μ (Finpartition.bipartition B) R := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp [condPartitionEntropy_eq_zero_of_le]
    | insert B s hBs ih =>
      rw [Finset.inf_insert, Finset.sum_insert hBs]
      exact (condPartitionEntropy_inf_le_add
        (fun _ hC ↦ Finpartition.measurableSet_of_mem_bipartition
          (hs B (Finset.mem_insert_self _ _)) hC)
        (hinf_meas s fun _ hC ↦ hs _ (Finset.mem_insert_of_mem hC)) hR).trans
        (add_le_add le_rfl (ih fun _ hC ↦ hs _ (Finset.mem_insert_of_mem hC)))
  have hle1 : condPartitionEntropy μ Q R ≤
      condPartitionEntropy μ (Q.parts.inf Finpartition.bipartition) R := by
    simp only [condPartitionEntropy_def]
    linarith [partitionEntropy_anti (μ := μ)
      (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf (hinf_meas Q.parts hQ) hR hC)
      (inf_le_inf_right R hQ_inf)]
  exact hle1.trans (hcond_sum Q.parts hQ)

/-- The two-sided uniform Bernoulli shift `intShiftBoolEquiv` has Kolmogorov–Sinai entropy
`ENNReal.ofReal (Real.log 2)`. -/
theorem kolmogorovSinaiEntropy_intShiftBoolEquiv :
    kolmogorovSinaiEntropy intShiftBoolEquiv twoSidedBoolUniformMeasure =
      ENNReal.ofReal (Real.log 2) := by
  classical
  have := isProbabilityMeasure_twoSidedBoolUniformMeasure
  have hmp := measurePreserving_intShiftBoolEquiv
  let cylPart : ℕ → Finpartition (Set.univ : Set (ℤ → Bool)) :=
    fun N ↦ Finpartition.ofFibers (cylProj (Finset.Icc (-(N : ℤ)) N))
  have hcyl_meas (N : ℕ) : ∀ E ∈ (cylPart N).parts, MeasurableSet E := fun _ hE ↦ by
    obtain ⟨_, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hE
    exact measurableSet_cylProj_preimage _ _
  have hcyl_dynRef (N n : ℕ) (hn : 1 ≤ n) :
      (cylPart N).dynamicalRefinement (intShiftBoolEquiv : (ℤ → Bool) → (ℤ → Bool)) n =
        Finpartition.ofFibers (cylProj (Finset.Icc (-(N : ℤ)) ((N : ℤ) + (n : ℤ) - 1))) := by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hn with h1 | hlt
      · have hk0 : k = 0 := by omega
        subst hk0
        have hIcc : Finset.Icc (-(N : ℤ)) ((N : ℤ) + ((0 + 1 : ℕ) : ℤ) - 1) =
            Finset.Icc (-(N : ℤ)) N := by
          congr 1
          push_cast
          ring
        rw [Finpartition.dynamicalRefinement_one, hIcc]
      · rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one,
          ih (by omega), ofFibers_preimage_eq, ofFibers_inf_eq]
        refine ofFibers_eq_of_iff fun ω₁ ω₂ ↦ ?_
        simp only [Prod.mk.injEq, funext_iff, cylProj, intShiftBoolEquiv_iterate_apply]
        constructor
        · rintro ⟨hL, hR⟩ ⟨i, hi⟩
          rw [Finset.mem_Icc] at hi
          rcases le_or_gt i ((N : ℤ) + (k : ℤ) - 1) with hiL | hiR
          · exact hL ⟨i, Finset.mem_Icc.mpr ⟨hi.1, hiL⟩⟩
          · have hi' : i - (k : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by
              rw [Finset.mem_Icc]; push_cast at hi; omega
            simpa [sub_add_cancel] using hR ⟨i - k, hi'⟩
        · intro h
          refine ⟨fun ⟨i, hi⟩ ↦ by
              rw [Finset.mem_Icc] at hi
              exact h ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
            fun ⟨i, hi⟩ ↦ by
              rw [Finset.mem_Icc] at hi
              exact h ⟨i + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have hcyl_dynEnt (N : ℕ) :
      dynamicalPartitionEntropy intShiftBoolEquiv twoSidedBoolUniformMeasure (cylPart N) =
        Real.log 2 := by
    have ht : Tendsto (fun n : ℕ ↦ ((2 * N + n : ℕ) : ℝ) / (n : ℝ) * Real.log 2)
        atTop (𝓝 (Real.log 2)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (2 * N : ℝ) / (n : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      rw [zero_add] at h0
      have h1 : Tendsto (fun n : ℕ ↦ ((2 * N + n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        refine h0.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp [hn0]
        push_cast
        ring
      simpa using h1.mul_const (Real.log 2)
    refine tendsto_nhds_unique (hmp.tendsto_partitionEntropy_div (hcyl_meas N))
      (ht.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
    dsimp only
    symm
    let S := Finset.Icc (-(N : ℤ)) ((N : ℤ) + (n : ℤ) - 1)
    rw [hcyl_dynRef N n hn, partitionEntropy_ofFibers_local]
    change (∑ w : S → Bool, Real.negMulLog (twoSidedBoolUniformMeasure.real (cylProj S ⁻¹' {w}))) /
        (n : ℝ) = ((2 * N + n : ℕ) : ℝ) / (n : ℝ) * Real.log 2
    have hterm (w : S → Bool) :
        Real.negMulLog (twoSidedBoolUniformMeasure.real (cylProj S ⁻¹' {w})) =
          ((2 : ℝ) ^ S.card)⁻¹ * ((S.card : ℝ) * Real.log 2) := by
      rw [Measure.real, cylProj_preimage_singleton_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, Real.negMulLog, Real.log_pow, Real.log_inv, ← inv_pow]
      ring
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc,
      Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)),
      one_mul]
    have hcard : (S.card : ℝ) = ((2 * N + n : ℕ) : ℝ) := by
      rw [Int.card_Icc]
      have hnat : ((N : ℤ) + (n : ℤ) - 1 + 1 - -(N : ℤ)).toNat = 2 * N + n := by omega
      rw [hnat]
    rw [hcard, mul_div_right_comm]
  refine le_antisymm ?_ ?_
  · rw [kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun Q hQ ↦ ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    have huniv_ne : (Set.univ : Set (ℤ → Bool)) ≠ ⊥ := by simp [Set.bot_eq_empty]
    have hcard_pos : 0 < (Q.parts.card : ℝ) :=
      Nat.cast_pos.mpr (Q.parts_nonempty huniv_ne).card_pos
    let ε' : ℝ := ε / (Q.parts.card : ℝ)
    have hε' : 0 < ε' := div_pos hε hcard_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn)
      (ε' / 4) (by positivity)
    choose NB AB hAB_mem hAB_lt using fun B : Q.parts ↦
      exists_cylSet_symmDiff_lt (hQ B.1 B.2) (ENNReal.ofReal_pos.mpr hδ_pos)
    let N₀ : ℕ := Finset.univ.sup NB
    have hle_bipart (B : Q.parts) : cylPart N₀ ≤ Finpartition.bipartition (AB B) := by
      have hNB : (NB B : ℤ) ≤ N₀ := Int.ofNat_le.mpr (Finset.le_sup (Finset.mem_univ B))
      obtain ⟨U, hU⟩ := cylSets_mono (Finset.Icc_subset_Icc (neg_le_neg hNB) hNB) (hAB_mem B)
      intro C hC
      obtain ⟨ω₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
      by_cases hmem : ω₀ ∈ AB B
      · refine ⟨AB B, Finpartition.mem_bipartition_of_ne_bot
          (Set.nonempty_iff_ne_empty.mp ⟨ω₀, hmem⟩), fun ω hω ↦ ?_⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
        rw [hU, Set.mem_preimage, hω]
        rw [hU, Set.mem_preimage] at hmem
        exact hmem
      · refine ⟨(AB B)ᶜ, Finpartition.parts_bipartition (AB B) ▸ Finset.mem_erase.mpr
          ⟨Set.nonempty_iff_ne_empty.mp ⟨ω₀, hmem⟩,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, fun ω hω hABω ↦ ?_⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
        rw [hU, Set.mem_preimage, hω] at hABω
        exact hmem (hU ▸ Set.mem_preimage.mpr hABω)
    have hcond_B (B : Q.parts) :
        condPartitionEntropy twoSidedBoolUniformMeasure (Finpartition.bipartition B.1)
          (cylPart N₀) < ε' :=
      (condPartitionEntropy_mono_right
        (fun _ hC ↦ Finpartition.measurableSet_of_mem_bipartition (hQ B.1 B.2) hC)
        (hcyl_meas N₀) (hle_bipart B)).trans_lt <|
        condPartitionEntropy_bipartition_le_of_symmDiff (hQ B.1 B.2)
          (fun x hx y hy hxy ↦ hδ x hx y hy (by simpa [Real.dist_eq] using hxy))
          (ENNReal.toReal_lt_of_lt_ofReal (hAB_lt B))
    have hcond_Q : condPartitionEntropy twoSidedBoolUniformMeasure Q (cylPart N₀) < ε := by
      refine (condPartitionEntropy_le_sum_bipartition hQ (hcyl_meas N₀)).trans_lt ?_
      rw [← Finset.sum_coe_sort Q.parts]
      let _ : Nonempty Q.parts := Finset.Nonempty.coe_sort (Q.parts_nonempty huniv_ne)
      refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun B _ ↦ hcond_B B).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne']
    have hstep := hmp.dynamicalPartitionEntropy_le_add (hcyl_meas N₀) hQ
    rw [hcyl_dynEnt N₀] at hstep
    linarith
  · rw [kolmogorovSinaiEntropy_def, ← hcyl_dynEnt 0]
    exact le_iSup₂_of_le (cylPart 0) (hcyl_meas 0) le_rfl

/-! ### 3. Positive-Entropy and Sharpness Witnesses for `kolmogorovSinaiEntropy_inducedMap_cond` -/

/-- **Positive-entropy two-sided Bernoulli induced-map witness**: inducing `intShiftBoolEquiv`
on the cylinder `A = {ω | ω 0 = true}` of measure `1 / 2` yields conditional expected return
time `2` and doubles Kolmogorov–Sinai entropy from `log 2` to `2 * log 2`. -/
theorem intShiftBoolEquiv_induced_witness :
    let A : Set (ℤ → Bool) := {ω | ω 0 = true}
    MeasurableSet A ∧
    twoSidedBoolUniformMeasure A = 2⁻¹ ∧
    ∫ ω, ((firstReturnTime intShiftBoolEquiv A ω).toNat : ℝ)
      ∂(twoSidedBoolUniformMeasure[|A]) = 2 ∧
    kolmogorovSinaiEntropy (inducedMap intShiftBoolEquiv A)
      (twoSidedBoolUniformMeasure[|A]) = ENNReal.ofReal (2 * Real.log 2) := by
  have := isProbabilityMeasure_twoSidedBoolUniformMeasure
  let A : Set (ℤ → Bool) := {ω | ω 0 = true}
  have hA_eq : A = cylProj {0} ⁻¹' {fun _ ↦ true} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      cylProj]
    exact ⟨fun h ⟨i, hi⟩ ↦ (Finset.mem_singleton.mp hi) ▸ h,
      fun h ↦ h ⟨0, Finset.mem_singleton_self 0⟩⟩
  have hA_meas : MeasurableSet A := hA_eq ▸ measurableSet_cylProj_preimage {0} _
  have hμA : twoSidedBoolUniformMeasure A = 2⁻¹ := by
    rw [hA_eq, cylProj_preimage_singleton_measure, Finset.card_singleton, pow_one]
  have hμA_ne : twoSidedBoolUniformMeasure A ≠ 0 := by rw [hμA]; simp
  have hint : ∫ ω, ((firstReturnTime intShiftBoolEquiv A ω).toNat : ℝ)
      ∂(twoSidedBoolUniformMeasure[|A]) = 2 := by
    rw [integral_firstReturnTime_toNat_cond ergodic_intShiftBoolEquiv hA_meas hμA_ne,
      Measure.real, hμA, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_inv]
  have hent : kolmogorovSinaiEntropy (inducedMap intShiftBoolEquiv A)
      (twoSidedBoolUniformMeasure[|A]) = ENNReal.ofReal (2 * Real.log 2) := by
    rw [kolmogorovSinaiEntropy_inducedMap_cond ergodic_intShiftBoolEquiv hA_meas hμA_ne,
      kolmogorovSinaiEntropy_intShiftBoolEquiv, hμA, ENNReal.div_eq_inv_mul, inv_inv,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hA_meas, hμA, hint, hent⟩

/-- **Hypothesis-sharpness witness (`μ A = 0`)**: on `(ℤ → Bool)` with `twoSidedBoolUniformMeasure`
and `intShiftBoolEquiv`, the nonempty measurable null singleton `A = {fun _ ↦ true}` satisfies
`μ A = 0`, while both Kac's `ENNReal` identity and Abramov's entropy formula fail (`0 ≠ ⊤`). -/
theorem inducedMap_sharpness_measure_zero :
    let A : Set (ℤ → Bool) := {fun _ : ℤ ↦ true}
    A.Nonempty ∧
    MeasurableSet A ∧
    twoSidedBoolUniformMeasure A = 0 ∧
    ENNReal.ofReal (∫ ω, ((firstReturnTime intShiftBoolEquiv A ω).toNat : ℝ)
      ∂(twoSidedBoolUniformMeasure[|A])) ≠ (twoSidedBoolUniformMeasure A)⁻¹ ∧
    kolmogorovSinaiEntropy (inducedMap intShiftBoolEquiv A)
      (twoSidedBoolUniformMeasure[|A]) ≠
      kolmogorovSinaiEntropy intShiftBoolEquiv twoSidedBoolUniformMeasure /
        twoSidedBoolUniformMeasure A := by
  have := isProbabilityMeasure_twoSidedBoolUniformMeasure
  let A : Set (ℤ → Bool) := {fun _ : ℤ ↦ true}
  have hA_meas : MeasurableSet A := by
    have hEq : A = ⋂ N : ℕ, cylProj (Finset.Icc (-(N : ℤ)) N) ⁻¹' {fun _ ↦ true} := by
      ext ω
      simp only [A, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage, funext_iff, cylProj]
      exact ⟨fun h N ⟨i, _⟩ ↦ h i,
        fun h i ↦ h i.natAbs ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    rw [hEq]
    exact MeasurableSet.iInter fun N ↦ measurableSet_cylProj_preimage _ _
  have hμA0 : twoSidedBoolUniformMeasure A = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (by simp)
    rw [zero_add]
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    have hlim : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ (2 * N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_atTop_mono (fun N : ℕ ↦ by change N ≤ 2 * N + 1; omega) tendsto_id)
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.toReal_pos hε.ne' hε_top))).exists
    refine (measure_mono (μ := twoSidedBoolUniformMeasure)
      (show A ⊆ cylProj (Finset.Icc (-(N : ℤ)) N) ⁻¹' {fun _ ↦ true} by
        rintro ω rfl; ext ⟨i, _⟩; rfl)).trans ?_
    rw [cylProj_preimage_singleton_measure, Int.card_Icc,
      show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]
    calc
      (2⁻¹ : ℝ≥0∞) ^ (2 * N + 1)
        = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (2 * N + 1)) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hN.le
      _ = ε := ENNReal.ofReal_toReal hε_top
  have hcond0 : twoSidedBoolUniformMeasure[|A] = 0 := by simp [hμA0]
  have hkac_ne : ENNReal.ofReal (∫ ω, ((firstReturnTime intShiftBoolEquiv A ω).toNat : ℝ)
      ∂(twoSidedBoolUniformMeasure[|A])) ≠ (twoSidedBoolUniformMeasure A)⁻¹ := by
    rw [hcond0, hμA0, integral_zero_measure, ENNReal.ofReal_zero, ENNReal.inv_zero]
    exact ENNReal.zero_ne_top
  have hent0 : kolmogorovSinaiEntropy (inducedMap intShiftBoolEquiv A)
      (twoSidedBoolUniformMeasure[|A]) = 0 := by
    rw [hcond0, kolmogorovSinaiEntropy_def]
    simp [partitionEntropy_def, dynamicalPartitionEntropy_def]
  have h_rhs_top : kolmogorovSinaiEntropy intShiftBoolEquiv twoSidedBoolUniformMeasure /
      twoSidedBoolUniformMeasure A = ⊤ := by
    rw [kolmogorovSinaiEntropy_intShiftBoolEquiv, hμA0,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne']
  exact ⟨⟨fun _ ↦ true, rfl⟩, hA_meas, hμA0, hkac_ne,
    by rw [hent0, h_rhs_top]; exact ENNReal.zero_ne_top⟩

private noncomputable def nonergodicMixMeasure : Measure (Unit ⊕ (ℤ → Bool)) :=
  (2⁻¹ : ℝ≥0∞) • Measure.map Sum.inl (Measure.dirac ()) +
    (2⁻¹ : ℝ≥0∞) • Measure.map Sum.inr twoSidedBoolUniformMeasure

private lemma nonergodicMixMeasure_def :
    nonergodicMixMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.map Sum.inl (Measure.dirac ()) +
        (2⁻¹ : ℝ≥0∞) • Measure.map Sum.inr twoSidedBoolUniformMeasure := rfl

private def nonergodicMixEquiv : Unit ⊕ (ℤ → Bool) ≃ᵐ Unit ⊕ (ℤ → Bool) :=
  MeasurableEquiv.sumCongr (MeasurableEquiv.refl Unit) intShiftBoolEquiv

private lemma measurePreserving_nonergodicMixture :
    IsProbabilityMeasure nonergodicMixMeasure ∧
      MeasurePreserving (nonergodicMixEquiv : Unit ⊕ (ℤ → Bool) → Unit ⊕ (ℤ → Bool))
        nonergodicMixMeasure nonergodicMixMeasure := by
  have := isProbabilityMeasure_twoSidedBoolUniformMeasure
  let X := Unit ⊕ (ℤ → Bool)
  let μ := nonergodicMixMeasure
  let e := nonergodicMixEquiv
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [nonergodicMixMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply measurable_inl MeasurableSet.univ,
      Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
      measure_univ, measure_univ, mul_one, ENNReal.inv_two_add_inv_two]
  have hmp : MeasurePreserving (e : X → X) μ μ := by
    refine ⟨e.measurable, ?_⟩
    ext S hS
    dsimp only [μ]
    rw [Measure.map_apply e.measurable hS, nonergodicMixMeasure_def, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, Measure.map_apply measurable_inl (e.measurable hS),
      Measure.map_apply measurable_inr (e.measurable hS),
      Measure.map_apply measurable_inl hS, Measure.map_apply measurable_inr hS,
      Set.preimage_preimage, Set.preimage_preimage,
      show (fun u ↦ (e : X → X) (Sum.inl u)) = Sum.inl from rfl,
      show (fun ω ↦ (e : X → X) (Sum.inr ω)) = Sum.inr ∘ intShiftBoolEquiv from rfl,
      Set.preimage_comp, ← Measure.map_apply intShiftBoolEquiv.measurable
        (measurable_inr hS),
      measurePreserving_intShiftBoolEquiv.map_eq]
  exact ⟨hμ_prob, hmp⟩

private lemma nonergodicSum_dynamicalPartitionEntropy_pos :
    0 < kolmogorovSinaiEntropy
      (nonergodicMixEquiv : Unit ⊕ (ℤ → Bool) → Unit ⊕ (ℤ → Bool)) nonergodicMixMeasure := by
  have := isProbabilityMeasure_twoSidedBoolUniformMeasure
  let X := Unit ⊕ (ℤ → Bool)
  let μ := nonergodicMixMeasure
  let e := nonergodicMixEquiv
  obtain ⟨hμ_prob, hmp⟩ := measurePreserving_nonergodicMixture
  let f₀ : X → Unit ⊕ Bool := Sum.elim Sum.inl (fun ω ↦ Sum.inr (ω 0))
  let P := Finpartition.ofFibers f₀
  have hP_meas : ∀ B ∈ P.parts, MeasurableSet B := fun B hB ↦ by
    obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
    cases f₀ x with
    | inl u =>
      have hpre : f₀ ⁻¹' {Sum.inl u} = Set.range Sum.inl := by
        ext y; cases y with
        | inl v => simp [f₀, Subsingleton.elim u v]
        | inr _ => simp [f₀]
      exact hpre ▸ measurableSet_range_inl
    | inr b =>
      have hpre : f₀ ⁻¹' {Sum.inr b} = Sum.inr '' ((fun ω : ℤ → Bool ↦ ω 0) ⁻¹' {b}) := by
        ext y; cases y with
        | inl _ => simp [f₀]
        | inr ω =>
          simp only [f₀, Set.mem_preimage, Sum.elim_inr, Set.mem_singleton_iff, Sum.inr.injEq,
            Set.mem_image]
          exact ⟨fun h ↦ ⟨ω, h, rfl⟩, fun ⟨_, hω', heq⟩ ↦ by cases heq; exact hω'⟩
      exact hpre ▸ ((measurable_pi_apply 0) (measurableSet_singleton b)).inr_image
  have he_iter (k : ℕ) (x : X) : (e : X → X)^[k] x = match x with
      | Sum.inl u => Sum.inl u
      | Sum.inr ω => Sum.inr ((intShiftBoolEquiv : (ℤ → Bool) → (ℤ → Bool))^[k] ω) := by
    induction k generalizing x with
    | zero => cases x <;> rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, ih]
      cases x with
      | inl _ => rfl
      | inr _ => rfl
  have hdyn_eq (n : ℕ) (hn : 1 ≤ n) :
      P.dynamicalRefinement (e : X → X) n =
        Finpartition.ofFibers (Sum.elim (fun u : Unit ↦
          (Sum.inl u : Unit ⊕ (Finset.Icc (0 : ℤ) ((n : ℤ) - 1) → Bool)))
          (fun ω : ℤ → Bool ↦ Sum.inr (cylProj (Finset.Icc (0 : ℤ) ((n : ℤ) - 1)) ω))) := by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hn with h1 | hlt
      · have hk0 : k = 0 := by omega
        subst hk0; rw [Finpartition.dynamicalRefinement_one]
        refine ofFibers_eq_of_iff fun x y ↦ ?_
        rcases x with u | ωx <;> rcases y with v | ωy <;> simp [f₀, cylProj, funext_iff]
      · rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one,
          ih (by omega), ofFibers_preimage_eq, ofFibers_inf_eq]
        refine ofFibers_eq_of_iff fun x y ↦ ?_
        rcases x with u | ωx <;> rcases y with v | ωy
        · simp
        · simp [f₀, he_iter]
        · simp [f₀, he_iter]
        · simp only [Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, he_iter, f₀, funext_iff,
            cylProj, intShiftBoolEquiv_iterate_apply]
          constructor
          · rintro ⟨hL, hR⟩ ⟨i, hi⟩
            have hi' := Finset.mem_Icc.mp hi
            rcases eq_or_lt_of_le hi'.2 with heq_hi | hlt'
            · have hi_eq : i = 0 + (k : ℤ) := by push_cast at heq_hi; omega
              simpa [hi_eq] using hR
            · exact hL ⟨i, Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩⟩
          · intro h
            refine ⟨fun ⟨i, hi⟩ ↦ by
                have hi' := Finset.mem_Icc.mp hi
                exact h ⟨i, Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩⟩,
              by simpa using h ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have hpart_ge (n : ℕ) (hn : 1 ≤ n) :
      (2⁻¹ : ℝ) * (n : ℝ) * Real.log 2 ≤
        partitionEntropy μ (P.dynamicalRefinement (e : X → X) n) := by
    let S := Finset.Icc (0 : ℤ) ((n : ℤ) - 1)
    let f_n : X → Unit ⊕ (S → Bool) := Sum.elim Sum.inl (fun ω ↦ Sum.inr (cylProj S ω))
    have hcard_S : S.card = n := by rw [Int.card_Icc]; omega
    have hmeas_w (w : S → Bool) : μ (f_n ⁻¹' {Sum.inr w}) = 2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ n := by
      have hpre_eq : f_n ⁻¹' {Sum.inr w} = Sum.inr '' (cylProj S ⁻¹' {w}) := by
        ext x; cases x
        · simp [f_n]
        · simp only [f_n, Set.mem_preimage, Sum.elim_inr, Set.mem_singleton_iff, Sum.inr.injEq,
            Set.mem_image]
          exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ by cases heq; exact h⟩
      have hS_meas : MeasurableSet (f_n ⁻¹' {Sum.inr w}) :=
        hpre_eq ▸ (measurableSet_cylProj_preimage S {w}).inr_image
      dsimp only [μ]
      rw [nonergodicMixMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.map_apply measurable_inl hS_meas, Measure.map_apply measurable_inr hS_meas,
        show Sum.inl ⁻¹' (f_n ⁻¹' {Sum.inr w}) = ∅ by ext; simp [f_n],
        show Sum.inr ⁻¹' (f_n ⁻¹' {Sum.inr w}) = cylProj S ⁻¹' {w} by ext ω; simp [f_n],
        measure_empty, mul_zero, zero_add, cylProj_preimage_singleton_measure, hcard_S]
    rw [hdyn_eq n hn, partitionEntropy_ofFibers_local, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton]
    have hnn0 : 0 ≤ Real.negMulLog (μ.real (f_n ⁻¹' {Sum.inl ()})) :=
      Real.negMulLog_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real]))
    have hterm (w : S → Bool) :
        Real.negMulLog (μ.real (f_n ⁻¹' {Sum.inr w})) =
          ((2 : ℝ) ^ n)⁻¹ * ((2⁻¹ : ℝ) * ((n : ℝ) + 1) * Real.log 2) := by
      rw [Measure.real, hmeas_w w, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, Real.negMulLog, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_inv, ← inv_pow]
      ring
    have hsum_w : ∑ w : S → Bool, Real.negMulLog (μ.real (f_n ⁻¹' {Sum.inr w})) =
        (2⁻¹ : ℝ) * ((n : ℝ) + 1) * Real.log 2 := by
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, hcard_S, nsmul_eq_mul, ← mul_assoc]
      push_cast
      rw [mul_inv_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
    have hlog : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    nlinarith
  have hdyn_pos : 0 < dynamicalPartitionEntropy (e : X → X) μ P := by
    have hle : (2⁻¹ : ℝ) * Real.log 2 ≤ dynamicalPartitionEntropy (e : X → X) μ P := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (hmp.tendsto_partitionEntropy_div hP_meas) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [show (2⁻¹ : ℝ) * Real.log 2 = ((2⁻¹ : ℝ) * (n : ℝ) * Real.log 2) / (n : ℝ) by
        field_simp [hn_pos.ne']]
      exact div_le_div_of_nonneg_right (hpart_ge n hn) hn_pos.le
    exact lt_of_lt_of_le (by positivity [Real.log_pos one_lt_two]) hle
  rw [kolmogorovSinaiEntropy_def]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hdyn_pos) (le_iSup₂_of_le P hP_meas le_rfl)

/-- **Hypothesis-sharpness witness (`¬ Ergodic e μ`)**: on `Unit ⊕ (ℤ → Bool)` with the balanced
mixture `μ = 2⁻¹ • inl_* δ + 2⁻¹ • inr_* twoSidedBoolUniformMeasure` and `e` fixing `Sum.inl ()`
while acting as `intShiftBoolEquiv` on `Sum.inr`, `e` preserves `μ`, `A = {Sum.inl ()}` has
`μ A = 2⁻¹ ≠ 0`, yet both Kac's formula (`1 ≠ 2`) and Abramov's entropy formula (`0 ≠ 2 * log 2`)
fail because `e` is not ergodic. -/
theorem inducedMap_sharpness_nonergodic :
    let X := Unit ⊕ (ℤ → Bool)
    let μ : Measure X :=
      (2⁻¹ : ℝ≥0∞) • Measure.map Sum.inl (Measure.dirac ()) +
        (2⁻¹ : ℝ≥0∞) • Measure.map Sum.inr twoSidedBoolUniformMeasure
    let e : X ≃ᵐ X := MeasurableEquiv.sumCongr (MeasurableEquiv.refl Unit) intShiftBoolEquiv
    let A : Set X := {Sum.inl ()}
    IsProbabilityMeasure μ ∧
    MeasurePreserving e μ μ ∧
    ¬ Ergodic e μ ∧
    μ A = 2⁻¹ ∧
    ∫ x, ((firstReturnTime e A x).toNat : ℝ) ∂(μ[|A]) = 1 ∧
    (μ.real A)⁻¹ = 2 ∧
    kolmogorovSinaiEntropy (inducedMap e A) (μ[|A]) = 0 ∧
    0 < kolmogorovSinaiEntropy e μ / μ A := by
  have := isProbabilityMeasure_twoSidedBoolUniformMeasure
  let X := Unit ⊕ (ℤ → Bool)
  let μ := nonergodicMixMeasure
  let e := nonergodicMixEquiv
  let A : Set X := {Sum.inl ()}
  obtain ⟨hμ_prob, hmp⟩ := measurePreserving_nonergodicMixture
  have hA_meas : MeasurableSet A := by
    rw [show A = Sum.inl '' Set.univ by ext x; cases x <;> simp [A]]
    exact MeasurableSet.univ.inl_image
  have hμA : μ A = 2⁻¹ := by
    dsimp only [μ]
    rw [nonergodicMixMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply measurable_inl hA_meas, Measure.map_apply measurable_inr hA_meas,
      show Sum.inl ⁻¹' A = Set.univ by ext u; cases u; simp [A],
      show Sum.inr ⁻¹' A = ∅ by ext ω; simp [A],
      measure_univ, measure_empty, mul_one, mul_zero, add_zero]
  have hnot_erg : ¬ Ergodic e μ := fun herg ↦ by
    have he_eq : (e : X → X) = Sum.map id intShiftBoolEquiv := rfl
    have hinv : (e : X → X) ⁻¹' A =ᵐ[μ] A := by
      rw [show (e : X → X) ⁻¹' A = A by ext x; cases x <;> simp [A, he_eq]]
    rcases herg.ae_empty_or_univ hA_meas.nullMeasurableSet hinv with h0 | h1
    · have h := measure_congr h0; rw [measure_empty, hμA] at h; simp at h
    · have h := measure_congr h1; rw [measure_univ, hμA] at h; norm_num at h
  have hcond_eq : μ[|A] = Measure.dirac (Sum.inl ()) := by
    ext S hS
    rw [ProbabilityTheory.cond_apply hA_meas, hμA, Measure.dirac_apply' _ hS]
    by_cases hmem : Sum.inl () ∈ S
    · rw [Set.indicator_of_mem hmem, Pi.one_apply,
        show A ∩ S = A from Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hmem), hμA,
        ENNReal.inv_mul_cancel (by simp) (by simp)]
    · rw [Set.indicator_of_notMem hmem,
        show A ∩ S = ∅ from Set.singleton_inter_eq_empty.mpr hmem, measure_empty, mul_zero]
  have hret_int : ∫ x, ((firstReturnTime e A x).toNat : ℝ) ∂(μ[|A]) = 1 := by
    have hstep : (e : X → X) (Sum.inl ()) = Sum.inl () := rfl
    have hret_pt : ∀ x ∈ A, ((firstReturnTime e A x).toNat : ℝ) = 1 := by
      rintro x hx; rw [Set.mem_singleton_iff.mp hx]
      have h1 : firstReturnTime (e : X → X) A (Sum.inl ()) = 1 :=
        firstReturnTime_eq_nat_iff.mpr
          ⟨le_rfl, by simp [A, hstep], fun _ hk1 hk2 ↦ by omega⟩
      simp [h1]
    have hae : (fun x ↦ ((firstReturnTime e A x).toNat : ℝ)) =ᵐ[μ[|A]] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ProbabilityTheory.ae_cond_mem hA_meas] with x hx
      exact hret_pt x hx
    rw [integral_congr_ae hae, integral_const, hcond_eq, Measure.real,
      Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  have hind_ent : kolmogorovSinaiEntropy (inducedMap e A) (μ[|A]) = 0 := by
    have hpart_dirac (Q : Finpartition (Set.univ : Set X))
        (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
        partitionEntropy (Measure.dirac (Sum.inl ())) Q = 0 := by
      rw [partitionEntropy_def]
      refine Finset.sum_eq_zero fun B hB ↦ ?_
      rw [Measure.real, Measure.dirac_apply' (Sum.inl ()) (hQ B hB)]
      by_cases hmem : Sum.inl () ∈ B <;> simp [hmem]
    have hdyn_dirac (Q : Finpartition (Set.univ : Set X))
        (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
        dynamicalPartitionEntropy (inducedMap e A) (Measure.dirac (Sum.inl ())) Q = 0 := by
      rw [dynamicalPartitionEntropy_def]
      have hmeas_ref (n : ℕ) (B : Set X)
          (hB : B ∈ (Q.dynamicalRefinement (inducedMap e A) n).parts) : MeasurableSet B :=
        Finpartition.measurableSet_of_mem_dynamicalRefinement hQ
          (measurable_inducedMap e.measurable hA_meas) n hB
      have himg : (fun n : ℕ ↦
          partitionEntropy (Measure.dirac (Sum.inl ()))
            (Q.dynamicalRefinement (inducedMap e A) n) / (n : ℝ)) '' Set.Ici 1 = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
        exact ⟨fun ⟨n, _, hr⟩ ↦ by rw [← hr, hpart_dirac _ (hmeas_ref n), zero_div],
          fun hr ↦ ⟨1, le_rfl, by rw [hpart_dirac _ (hmeas_ref 1), zero_div, hr]⟩⟩
      simp [himg]
    rw [hcond_eq, kolmogorovSinaiEntropy_def]
    refine le_antisymm (iSup₂_le fun Q hQ ↦ ?_) (by simp)
    rw [hdyn_dirac Q hQ, ENNReal.ofReal_zero]
  have hent_pos : 0 < kolmogorovSinaiEntropy e μ / μ A := by
    rw [hμA, ENNReal.div_eq_inv_mul, inv_inv]
    exact ENNReal.mul_pos (by simp) nonergodicSum_dynamicalPartitionEntropy_pos.ne'
  have hμA_real : (μ.real A)⁻¹ = 2 := by
    rw [Measure.real, hμA, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_inv]
  exact ⟨hμ_prob, hmp, hnot_erg, hμA, hret_int, hμA_real, hind_ent, hent_pos⟩

end MeasureTheory
