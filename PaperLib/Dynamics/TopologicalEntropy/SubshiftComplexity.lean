module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ActionEntropyJoin
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.TopologicalEntropy.GroupAction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Group-Action Topological Entropy, Conjugacy Invariance, and Subshift Word Complexity

This module defines base-2 open-cover topological entropy, measures of maximal entropy, intrinsic
ergodicity, and finite-window empirical measures for additive group actions; proves their
invariance under group-equivariant Borel homeomorphisms; and establishes for subshifts over
countable discrete abelian groups the clopen cylinder join identity, Borel generation by the
time-zero partition, the pattern-complexity formula for topological entropy, Goodwyn's upper bound,
and explicit complexity witnesses on full and singleton shifts under standard Lean axioms.

## Main declarations

- **Base-2 action topological entropy & intrinsic ergodicity**:
  `Dynamics.actionCoverEntropyBase2`, `Dynamics.IsMeasureOfMaximalEntropyAction`,
  `Dynamics.IsIntrinsicallyErgodicAction`, `Dynamics.folnerEmpiricalMeasure`.
- **Topological conjugacy invariance**:
  `Dynamics.actionCoverEntropyBase2_map_equiv`,
  `MeasureTheory.dynamicalEntropyBase2_map_homeomorph`,
  `Dynamics.isMeasureOfMaximalEntropyAction_map_iff`,
  `Dynamics.isIntrinsicallyErgodicAction_of_equiv`,
  `Dynamics.isIntrinsicallyErgodicAction_iff_of_equiv`.
- **Subshift cylinder joins, complexity formula & Goodwyn bound**:
  `Dynamics.isClopen_of_mem_finpartitionVAddJoin_subshift`,
  `Dynamics.card_parts_finpartitionVAddJoin_subshift`,
  `Dynamics.iSup_comap_generateFrom_subshift_eq`,
  `Dynamics.actionCoverEntropyBase2_subshift_eq`,
  `Dynamics.dynamicalEntropyBase2_subshift_le_liminf`,
  `Dynamics.dynamicalEntropyBase2_subshift_le_actionCoverEntropyBase2`.
- **Complexity witnesses**:
  `Dynamics.actionCoverEntropyBase2_fullShift_int_fin_two`,
  `Dynamics.actionCoverEntropyBase2_constZeroSubshift_int_fin_two`.
-/

public section

open ENNReal EReal Filter Function MeasureTheory Set
open scoped Finset NNReal Topology

namespace Dynamics

/-! ### Base-2 topological entropy and intrinsic ergodicity for additive group actions -/

section ActionEntropyDefs

/-- Base-2 open-cover topological entropy of an additive group action `(X, G)` along a sequence
`F : ℕ → Finset G` of finite windows, defined via `Dynamics.actionCoverEntropy` against the
counting measure on `(Multiplicative G, ⊤)` divided by `log 2`. -/
noncomputable def actionCoverEntropyBase2 {G X : Type*} [AddGroup G] [TopologicalSpace X]
    [AddAction G X] (F : ℕ → Finset G) : EReal :=
  @actionCoverEntropy (Multiplicative G) X ⊤ _ ⟨fun g x ↦ g.toAdd +ᵥ x⟩
    (@Measure.count (Multiplicative G) ⊤)
    (fun n ↦ Multiplicative.ofAdd '' (F n : Set G)) (Set.univ : Set X) /
    ((Real.log 2 : ℝ) : EReal)

/-- Definitional unfolding of `Dynamics.actionCoverEntropyBase2`. -/
theorem actionCoverEntropyBase2_def {G X : Type*} [AddGroup G] [TopologicalSpace X]
    [AddAction G X] (F : ℕ → Finset G) :
    actionCoverEntropyBase2 (G := G) (X := X) F =
      @actionCoverEntropy (Multiplicative G) X ⊤ _ ⟨fun g x ↦ g.toAdd +ᵥ x⟩
        (@Measure.count (Multiplicative G) ⊤)
        (fun n ↦ Multiplicative.ofAdd '' (F n : Set G)) (Set.univ : Set X) /
        ((Real.log 2 : ℝ) : EReal) := by rfl

/-- A measure `ν` on `X` is a measure of maximal entropy for the additive `G`-action along `F` if
`ν` is a `G`-invariant probability measure whose base-2 Kolmogorov–Sinai dynamical entropy equals
`actionCoverEntropyBase2 F`. -/
def IsMeasureOfMaximalEntropyAction {G X : Type*} [AddGroup G] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction G X] (F : ℕ → Finset G) (ν : Measure X) : Prop :=
  IsProbabilityMeasure ν ∧ VAddInvariantMeasure G X ν ∧
    ((MeasureTheory.dynamicalEntropyBase2 ν (fun a x ↦ a +ᵥ x) F : ℝ) : EReal) =
      actionCoverEntropyBase2 (G := G) (X := X) F

/-- Definitional unfolding of `Dynamics.IsMeasureOfMaximalEntropyAction`. -/
theorem isMeasureOfMaximalEntropyAction_def {G X : Type*} [AddGroup G] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction G X] (F : ℕ → Finset G) (ν : Measure X) :
    IsMeasureOfMaximalEntropyAction (G := G) (X := X) F ν =
      (IsProbabilityMeasure ν ∧ VAddInvariantMeasure G X ν ∧
        ((MeasureTheory.dynamicalEntropyBase2 ν (fun a x ↦ a +ᵥ x) F : ℝ) : EReal) =
          actionCoverEntropyBase2 (G := G) (X := X) F) := by rfl

@[simp, grind =]
theorem isMeasureOfMaximalEntropyAction_iff {G X : Type*} [AddGroup G] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction G X] {F : ℕ → Finset G} {ν : Measure X} :
    IsMeasureOfMaximalEntropyAction (G := G) (X := X) F ν ↔
      IsProbabilityMeasure ν ∧ VAddInvariantMeasure G X ν ∧
        ((MeasureTheory.dynamicalEntropyBase2 ν (fun a x ↦ a +ᵥ x) F : ℝ) : EReal) =
          actionCoverEntropyBase2 (G := G) (X := X) F := by rfl

/-- An additive group action `(X, G)` is intrinsically ergodic along `F : ℕ → Finset G` if it
admits a unique measure of maximal entropy. -/
def IsIntrinsicallyErgodicAction (G X : Type*) [AddGroup G] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction G X] (F : ℕ → Finset G) : Prop :=
  ∃! ν : Measure X, IsMeasureOfMaximalEntropyAction (G := G) (X := X) F ν

/-- Definitional unfolding of `Dynamics.IsIntrinsicallyErgodicAction`. -/
theorem isIntrinsicallyErgodicAction_def (G X : Type*) [AddGroup G] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction G X] (F : ℕ → Finset G) :
    IsIntrinsicallyErgodicAction G X F =
      (∃! ν : Measure X, IsMeasureOfMaximalEntropyAction (G := G) (X := X) F ν) := by rfl

@[simp, grind =]
theorem isIntrinsicallyErgodicAction_iff {G X : Type*} [AddGroup G] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction G X] {F : ℕ → Finset G} :
    IsIntrinsicallyErgodicAction G X F ↔
      ∃! ν : Measure X, IsMeasureOfMaximalEntropyAction (G := G) (X := X) F ν := by rfl

/-- Empirical average `|E|⁻¹ • ∑ a ∈ E, (μ : Measure X).map (a +ᵥ ·)` of a probability measure `μ`
over a nonempty finite window `E : Finset G`. -/
noncomputable def folnerEmpiricalMeasure {G X : Type*} [MeasurableSpace X] [VAdd G X]
    {E : Finset G} (hE : E.Nonempty) (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨(E.card : ℝ≥0∞)⁻¹ • ∑ a ∈ E, (μ : Measure X).map (fun x : X ↦ a +ᵥ x), ⟨by
    simp only [smul_apply, sum_apply, measure_univ, Finset.sum_const, nsmul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hE.card_pos.ne')
      (ENNReal.natCast_ne_top E.card)⟩⟩

/-- Definitional unfolding of `Dynamics.folnerEmpiricalMeasure`. -/
theorem folnerEmpiricalMeasure_def {G X : Type*} [MeasurableSpace X] [VAdd G X]
    {E : Finset G} (hE : E.Nonempty) (μ : ProbabilityMeasure X) :
    (folnerEmpiricalMeasure hE μ : Measure X) =
      (E.card : ℝ≥0∞)⁻¹ • ∑ a ∈ E, (μ : Measure X).map (fun x : X ↦ a +ᵥ x) := by rfl

@[simp, grind =]
theorem toMeasure_folnerEmpiricalMeasure {G X : Type*} [MeasurableSpace X] [VAdd G X]
    {E : Finset G} (hE : E.Nonempty) (μ : ProbabilityMeasure X) :
    (folnerEmpiricalMeasure hE μ : Measure X) =
      (E.card : ℝ≥0∞)⁻¹ • ∑ a ∈ E, (μ : Measure X).map (fun x : X ↦ a +ᵥ x) := by rfl

end ActionEntropyDefs

end Dynamics

namespace MeasureTheory

section DynamicalEntropyConjugacy

private lemma finpartitionVAddJoin_map_preimage {G₁ G₂ X₁ X₂ : Type*}
    (ι : G₁ ↪ G₂) {T₁ : G₁ → X₁ → X₁} {T₂ : G₂ → X₂ → X₂} {φ : X₁ → X₂}
    (hconj : ∀ (g : G₁) (x : X₁), φ (T₁ g x) = T₂ (ι g) (φ x))
    (E : Finset G₁) (Q : Finpartition (Set.univ : Set X₂)) :
    (finpartitionVAddJoin T₂ (E.map ι) Q).preimage φ =
      finpartitionVAddJoin T₁ E (Q.preimage φ) := by
  induction E using Finset.cons_induction with
  | empty =>
    rw [Finset.map_empty, finpartitionVAddJoin_empty, finpartitionVAddJoin_empty,
      Finpartition.preimage_top]
  | cons a E ha ih =>
    have h1 : finpartitionVAddJoin T₂ ((E.cons a ha).map ι) Q =
        Q.preimage (T₂ (ι a)) ⊓ finpartitionVAddJoin T₂ (E.map ι) Q := by
      rw [Finset.map_cons, finpartitionVAddJoin_def, Finset.inf_cons, ← finpartitionVAddJoin_def]
    have h2 : finpartitionVAddJoin T₁ (E.cons a ha) (Q.preimage φ) =
        (Q.preimage φ).preimage (T₁ a) ⊓ finpartitionVAddJoin T₁ E (Q.preimage φ) := by
      rw [finpartitionVAddJoin_def, Finset.inf_cons, ← finpartitionVAddJoin_def]
    have hcomp : (Q.preimage (T₂ (ι a))).preimage φ = (Q.preimage φ).preimage (T₁ a) := by
      rw [← Finpartition.preimage_comp,
        show T₂ (ι a) ∘ φ = φ ∘ T₁ a from funext fun x ↦ (hconj a x).symm,
        Finpartition.preimage_comp]
    rw [h1, Finpartition.preimage_inf, ih, hcomp, h2]

private lemma condPartitionEntropySigmaBase2_bot_map_homeomorph {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    (ν : Measure X₁) (φ : X₁ ≃ₜ X₂) (J : Finpartition (Set.univ : Set X₂)) :
    condPartitionEntropySigmaBase2 (ν.map φ) J ⊥ =
      condPartitionEntropySigmaBase2 ν (J.preimage φ) ⊥ := by
  let e : X₁ ≃ᵐ X₂ := φ.toMeasurableEquiv
  have hcoe : (φ : X₁ → X₂) = (e : X₁ → X₂) := rfl
  rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def]
  congr 1
  rw [condPartitionEntropySigma_def, condPartitionEntropySigma_def, Finpartition.parts_preimage]
  have herase : (J.parts.image fun B ↦ (φ : X₁ → X₂) ⁻¹' B).erase ∅ =
      J.parts.image fun B ↦ (φ : X₁ → X₂) ⁻¹' B := by
    refine Finset.erase_eq_of_notMem ?_
    simp only [Finset.mem_image, not_exists, not_and]
    intro B hB hemp
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr (J.ne_bot hB)
    obtain ⟨x, rfl⟩ := φ.surjective y
    exact Set.notMem_empty x (hemp ▸ hy)
  rw [herase, Finset.sum_image (fun B₁ _ B₂ _ h12 ↦ φ.surjective.preimage_injective h12)]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hind : ((φ : X₁ → X₂) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) =
      fun x₁ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (e x₁) := by
    ext x₁
    by_cases hx : φ x₁ ∈ B <;> simp [e, hx]
  have hint_eq : ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y ∂(ν.map e) =
      ∫ x, ((φ : X₁ → X₂) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
    rw [integral_map_equiv e, hind]
  have huniv_eq : (ν.map e).real Set.univ = ν.real Set.univ := by
    simp [Measure.real, MeasurableEquiv.map_apply]
  have hae₂ : (fun y ↦ Real.negMulLog ((ν.map e)[B.indicator (fun _ ↦ (1 : ℝ)) | ⊥] y)) =ᵐ[ν.map e]
      fun _ ↦ Real.negMulLog (((ν.map e).real Set.univ)⁻¹ *
        ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y ∂(ν.map e)) :=
    (condExp_bot_ae_eq (μ := ν.map e) (B.indicator fun _ ↦ (1 : ℝ))).mono fun _ hy ↦ by
      simpa [smul_eq_mul] using congrArg Real.negMulLog hy
  have hae₁ : (fun x ↦ Real.negMulLog (ν[((e : X₁ → X₂) ⁻¹' B).indicator
        (fun _ ↦ (1 : ℝ)) | ⊥] x)) =ᵐ[ν]
      fun _ ↦ Real.negMulLog ((ν.real Set.univ)⁻¹ *
        ∫ x, ((φ : X₁ → X₂) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x ∂ν) :=
    (condExp_bot_ae_eq (μ := ν) (((e : X₁ → X₂) ⁻¹' B).indicator fun _ ↦ (1 : ℝ))).mono
      fun _ hx ↦ by simpa [e, smul_eq_mul] using congrArg Real.negMulLog hx
  rw [hcoe, integral_congr_ae hae₂, integral_congr_ae hae₁, integral_const, integral_const,
    huniv_eq, hint_eq]

/-- Group-equivariant Borel homeomorphisms preserve `MeasureTheory.dynamicalEntropyBase2`. -/
theorem dynamicalEntropyBase2_map_homeomorph {G₁ G₂ X₁ X₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (ι : G₁ ≃+ G₂) [TopologicalSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [AddAction G₁ X₁] [AddAction G₂ X₂] (ν : Measure X₁) (φ : X₁ ≃ₜ X₂)
    (hconj : ∀ (g : G₁) (x : X₁), φ (g +ᵥ x) = ι g +ᵥ φ x) (F : ℕ → Finset G₁) :
    dynamicalEntropyBase2 (ν.map φ) (fun a₂ x₂ ↦ a₂ +ᵥ x₂) (fun n ↦ (F n).map ι.toEmbedding) =
      dynamicalEntropyBase2 ν (fun a₁ x₁ ↦ a₁ +ᵥ x₁) F := by
  have hpart : ∀ Q : Finpartition (Set.univ : Set X₂),
      condDynamicalPartitionEntropyBase2 (ν.map φ) (fun a₂ x₂ ↦ a₂ +ᵥ x₂)
        (fun n ↦ (F n).map ι.toEmbedding) Q ⊥ =
      condDynamicalPartitionEntropyBase2 ν (fun a₁ x₁ ↦ a₁ +ᵥ x₁) F (Q.preimage φ) ⊥ := by
    intro Q
    rw [condDynamicalPartitionEntropyBase2_def, condDynamicalPartitionEntropyBase2_def]
    congr 1; ext n
    rw [Finset.card_map, condPartitionEntropySigmaBase2_bot_map_homeomorph ν φ,
      finpartitionVAddJoin_map_preimage ι.toEmbedding hconj (F n) Q]
  rw [dynamicalEntropyBase2_def, dynamicalEntropyBase2_def,
    condDynamicalEntropyBase2_def, condDynamicalEntropyBase2_def]
  congr 1
  ext h
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q.preimage φ,
      fun _ hA ↦ Finpartition.measurableSet_of_mem_preimage hQ φ.measurable hA, hpart Q⟩
  · rintro ⟨P, hP, rfl⟩
    have hPsym : (P.preimage φ.symm).preimage φ = P := by
      rw [← Finpartition.preimage_comp, φ.symm_comp_self, Finpartition.preimage_id]
    refine ⟨P.preimage φ.symm,
      fun _ hB ↦ Finpartition.measurableSet_of_mem_preimage hP φ.symm.measurable hB, ?_⟩
    rw [hpart (P.preimage φ.symm), hPsym]

end DynamicalEntropyConjugacy

end MeasureTheory

namespace Dynamics

section ConjugacyInvariance

private lemma count_top_image_ofAdd {G : Type*} (K : Finset G) :
    (@Measure.count (Multiplicative G) ⊤) (Multiplicative.ofAdd '' (K : Set G)) = K.card := by
  let _ : MeasurableSpace (Multiplicative G) := ⊤
  have _ : MeasurableSingletonClass (Multiplicative G) := ⟨fun _ ↦ trivial⟩
  have heq : (Multiplicative.ofAdd '' (K : Set G)) =
      ((K.map Multiplicative.ofAdd.toEmbedding : Finset (Multiplicative G)) :
        Set (Multiplicative G)) := by
    ext g
    simp
  rw [heq, Measure.count_apply_finset, Finset.card_map]

private lemma actionDynSetCover_map_equiv {G₁ G₂ X₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (ι : G₁ ≃+ G₂) [AddAction G₂ X₂] (K : Finset G₁) (V : Set (Set X₂)) :
    @actionDynSetCover (Multiplicative G₂) X₂ ⟨fun g y ↦ g.toAdd +ᵥ y⟩
      (Multiplicative.ofAdd '' (((K.map ι.toEmbedding : Finset G₂) : Set G₂))) V =
    @actionDynSetCover (Multiplicative G₁) X₂ ⟨fun g y ↦ ι g.toAdd +ᵥ y⟩
      (Multiplicative.ofAdd '' (K : Set G₁)) V := by
  let smul₂ : SMul (Multiplicative G₂) X₂ := ⟨fun g y ↦ g.toAdd +ᵥ y⟩
  let smul₁₂ : SMul (Multiplicative G₁) X₂ := ⟨fun g y ↦ ι g.toAdd +ᵥ y⟩
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [actionDynSetCover_empty]
  · have hK₁ : (Multiplicative.ofAdd '' (K : Set G₁)).Nonempty :=
      (Finset.coe_nonempty.mpr hK).image _
    have hK₂ : (Multiplicative.ofAdd '' (((K.map ι.toEmbedding : Finset G₂) : Set G₂))).Nonempty :=
      (Finset.coe_nonempty.mpr hK.map).image _
    ext E
    rw [@mem_actionDynSetCover_of_nonempty _ _ smul₂ _ hK₂,
      @mem_actionDynSetCover_of_nonempty _ _ smul₁₂ _ hK₁]
    let e : ↥(Multiplicative.ofAdd '' (K : Set G₁)) ≃
        ↥(Multiplicative.ofAdd '' (((K.map ι.toEmbedding : Finset G₂) : Set G₂))) :=
      { toFun := fun g ↦ ⟨Multiplicative.ofAdd (ι g.1.toAdd), by
          rcases g with ⟨_, k, hk, rfl⟩
          exact ⟨ι k, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hk), rfl⟩⟩
        invFun := fun h ↦ ⟨Multiplicative.ofAdd (ι.symm h.1.toAdd), by
          rcases h with ⟨_, k₂, hk₂, rfl⟩
          rcases Finset.mem_map.mp (Finset.mem_coe.mp hk₂) with ⟨k₁, hk₁, rfl⟩
          exact ⟨k₁, hk₁, by simp⟩⟩
        left_inv := fun g ↦ by ext; simp
        right_inv := fun h ↦ by ext; simp }
    refine ⟨fun ⟨A₂, hA₂, hE⟩ ↦ ⟨fun g ↦ A₂ (e g), fun g ↦ hA₂ (e g), ?_⟩,
      fun ⟨A₁, hA₁, hE⟩ ↦ ⟨fun h ↦ A₁ (e.symm h), fun h ↦ hA₁ (e.symm h), ?_⟩⟩
    · subst hE
      ext y
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun hy g ↦ hy (e g), fun hy h ↦ ?_⟩
      have hh := hy (e.symm h)
      change ι (e.symm h).1.toAdd +ᵥ y ∈ A₂ (e (e.symm h)) at hh
      have heq : ι (e.symm h).1.toAdd = h.1.toAdd := ι.apply_symm_apply h.1.toAdd
      rwa [e.apply_symm_apply, heq] at hh
    · subst hE
      ext y
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun hy h ↦ ?_, fun hy g ↦ ?_⟩
      · have hh := hy (e.symm h)
        change h.1.toAdd +ᵥ y ∈ A₁ (e.symm h)
        have heq : ι (e.symm h).1.toAdd = h.1.toAdd := ι.apply_symm_apply h.1.toAdd
        rwa [← heq]
      · have hg := hy (e g)
        change (e g).1.toAdd +ᵥ y ∈ A₁ (e.symm (e g)) at hg
        rwa [e.symm_apply_apply] at hg

/-- Group-equivariant homeomorphisms preserve `Dynamics.actionCoverEntropyBase2`. -/
theorem actionCoverEntropyBase2_map_equiv {G₁ G₂ X₁ X₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (ι : G₁ ≃+ G₂) [TopologicalSpace X₁] [TopologicalSpace X₂]
    [AddAction G₁ X₁] [AddAction G₂ X₂] (φ : X₁ ≃ₜ X₂)
    (hconj : ∀ (g : G₁) (x : X₁), φ (g +ᵥ x) = ι g +ᵥ φ x) (F : ℕ → Finset G₁) :
    actionCoverEntropyBase2 (G := G₂) (X := X₂) (fun n ↦ (F n).map ι.toEmbedding) =
      actionCoverEntropyBase2 (G := G₁) (X := X₁) F := by
  rw [actionCoverEntropyBase2_def, actionCoverEntropyBase2_def]
  congr 1
  let smul₁ : SMul (Multiplicative G₁) X₁ := ⟨fun g x ↦ g.toAdd +ᵥ x⟩
  let smul₁₂ : SMul (Multiplicative G₁) X₂ := ⟨fun g y ↦ ι g.toAdd +ᵥ y⟩
  let smul₂ : SMul (Multiplicative G₂) X₂ := ⟨fun g y ↦ g.toAdd +ᵥ y⟩
  have hstep1 : @actionCoverEntropy (Multiplicative G₂) X₂ ⊤ _ smul₂
      (@Measure.count (Multiplicative G₂) ⊤)
      (fun n ↦ Multiplicative.ofAdd '' (((F n).map ι.toEmbedding : Finset G₂) : Set G₂))
      (Set.univ : Set X₂) =
    @actionCoverEntropy (Multiplicative G₁) X₂ ⊤ _ smul₁₂
      (@Measure.count (Multiplicative G₁) ⊤)
      (fun n ↦ Multiplicative.ofAdd '' (F n : Set G₁)) (Set.univ : Set X₂) := by
    simp only [actionCoverEntropy_def, actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
    refine iSup_congr fun V ↦ iSup_congr fun _ ↦ ?_
    congr 1; ext n
    rw [count_top_image_ofAdd, count_top_image_ofAdd, Finset.card_map,
      actionDynSetCover_map_equiv ι (F n) V]
  rw [hstep1]
  exact @actionCoverEntropy_univ_homeomorph (Multiplicative G₁) X₁ X₂ ⊤ _ _ smul₁ smul₁₂
    (@Measure.count (Multiplicative G₁) ⊤) (fun n ↦ Multiplicative.ofAdd '' (F n : Set G₁)) φ
    (fun g x ↦ hconj g.toAdd x)

private lemma vaddInvariantMeasure_map_of_equiv {G₁ G₂ X₁ X₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (ι : G₁ ≃+ G₂) [TopologicalSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [AddAction G₁ X₁] [AddAction G₂ X₂] {ν : Measure X₁} (hν : VAddInvariantMeasure G₁ X₁ ν)
    (φ : X₁ ≃ₜ X₂) (hconj : ∀ (g : G₁) (x : X₁), φ (g +ᵥ x) = ι g +ᵥ φ x) :
    VAddInvariantMeasure G₂ X₂ (ν.map φ) := by
  let e : X₁ ≃ᵐ X₂ := φ.toMeasurableEquiv
  have hcoe : (φ : X₁ → X₂) = (e : X₁ → X₂) := rfl
  refine ⟨fun g₂ s hs ↦ ?_⟩
  rw [hcoe, MeasurableEquiv.map_apply, MeasurableEquiv.map_apply]
  have hpre : (e : X₁ → X₂) ⁻¹' ((fun y : X₂ ↦ g₂ +ᵥ y) ⁻¹' s) =
      (fun x : X₁ ↦ ι.symm g₂ +ᵥ x) ⁻¹' ((e : X₁ → X₂) ⁻¹' s) := by
    ext x
    change g₂ +ᵥ φ x ∈ s ↔ φ (ι.symm g₂ +ᵥ x) ∈ s
    rw [hconj, ι.apply_symm_apply]
  rw [hpre]
  exact hν.measure_preimage_vadd (ι.symm g₂) (e.measurable hs)

/-- Topological conjugacy along `(ι, φ)` preserves measures of maximal entropy. -/
theorem isMeasureOfMaximalEntropyAction_map_iff {G₁ G₂ X₁ X₂ : Type*}
    [AddGroup G₁] [AddGroup G₂] (ι : G₁ ≃+ G₂)
    [TopologicalSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [AddAction G₁ X₁] [AddAction G₂ X₂] (ν : Measure X₁) (φ : X₁ ≃ₜ X₂)
    (hconj : ∀ (g : G₁) (x : X₁), φ (g +ᵥ x) = ι g +ᵥ φ x) (F : ℕ → Finset G₁) :
    IsMeasureOfMaximalEntropyAction (G := G₂) (X := X₂)
      (fun n ↦ (F n).map ι.toEmbedding) (ν.map φ) ↔
      IsMeasureOfMaximalEntropyAction (G := G₁) (X := X₁) F ν := by
  have hprob : IsProbabilityMeasure (ν.map φ) ↔ IsProbabilityMeasure ν := by
    simp only [isProbabilityMeasure_iff, Measure.map_apply φ.measurable MeasurableSet.univ,
      Set.preimage_univ]
  have hconj_symm : ∀ (g₂ : G₂) (y : X₂), φ.symm (g₂ +ᵥ y) = ι.symm g₂ +ᵥ φ.symm y := fun g₂ y ↦
    φ.injective (by rw [φ.apply_symm_apply, hconj, ι.apply_symm_apply, φ.apply_symm_apply])
  have hmap_symm : (ν.map φ).map φ.symm = ν := by
    rw [Measure.map_map φ.symm.measurable φ.measurable, φ.symm_comp_self, Measure.map_id]
  have hinv : VAddInvariantMeasure G₂ X₂ (ν.map φ) ↔ VAddInvariantMeasure G₁ X₁ ν :=
    ⟨fun h ↦ hmap_symm ▸ vaddInvariantMeasure_map_of_equiv ι.symm h φ.symm hconj_symm,
     fun h ↦ vaddInvariantMeasure_map_of_equiv ι h φ hconj⟩
  rw [isMeasureOfMaximalEntropyAction_iff, isMeasureOfMaximalEntropyAction_iff, hprob, hinv,
    MeasureTheory.dynamicalEntropyBase2_map_homeomorph ι ν φ hconj F,
    actionCoverEntropyBase2_map_equiv ι φ hconj F]

/-- Forward transfer of `Dynamics.IsIntrinsicallyErgodicAction` along a group-equivariant Borel
homeomorphism. -/
theorem isIntrinsicallyErgodicAction_of_equiv {G₁ G₂ X₁ X₂ : Type*}
    [AddGroup G₁] [AddGroup G₂] (ι : G₁ ≃+ G₂)
    [TopologicalSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [AddAction G₁ X₁] [AddAction G₂ X₂] (φ : X₁ ≃ₜ X₂)
    (hconj : ∀ (g : G₁) (x : X₁), φ (g +ᵥ x) = ι g +ᵥ φ x) {F : ℕ → Finset G₁}
    (hIE : IsIntrinsicallyErgodicAction G₁ X₁ F) :
    IsIntrinsicallyErgodicAction G₂ X₂ (fun n ↦ (F n).map ι.toEmbedding) := by
  rw [isIntrinsicallyErgodicAction_iff] at hIE ⊢
  obtain ⟨ν₁, hν₁, huniq⟩ := hIE
  refine ⟨ν₁.map φ, (isMeasureOfMaximalEntropyAction_map_iff ι ν₁ φ hconj F).mpr hν₁, ?_⟩
  intro ν₂ hν₂
  have hmap : (ν₂.map φ.symm).map φ = ν₂ := by
    rw [Measure.map_map φ.measurable φ.symm.measurable, φ.self_comp_symm, Measure.map_id]
  have hν₂' : IsMeasureOfMaximalEntropyAction (G := G₁) (X := X₁) F (ν₂.map φ.symm) := by
    rw [← isMeasureOfMaximalEntropyAction_map_iff ι (ν₂.map φ.symm) φ hconj F, hmap]
    exact hν₂
  rw [← hmap, huniq (ν₂.map φ.symm) hν₂']

/-- Equivalence of `Dynamics.IsIntrinsicallyErgodicAction` across a group-equivariant Borel
homeomorphism. -/
theorem isIntrinsicallyErgodicAction_iff_of_equiv {G₁ G₂ X₁ X₂ : Type*}
    [AddGroup G₁] [AddGroup G₂] (ι : G₁ ≃+ G₂)
    [TopologicalSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [AddAction G₁ X₁] [AddAction G₂ X₂] (φ : X₁ ≃ₜ X₂)
    (hconj : ∀ (g : G₁) (x : X₁), φ (g +ᵥ x) = ι g +ᵥ φ x) (F : ℕ → Finset G₁) :
    IsIntrinsicallyErgodicAction G₂ X₂ (fun n ↦ (F n).map ι.toEmbedding) ↔
      IsIntrinsicallyErgodicAction G₁ X₁ F := by
  refine ⟨fun hIE₂ ↦ ?_, isIntrinsicallyErgodicAction_of_equiv ι φ hconj⟩
  have hconj_symm : ∀ (g₂ : G₂) (y : X₂), φ.symm (g₂ +ᵥ y) = ι.symm g₂ +ᵥ φ.symm y := fun g₂ y ↦
    φ.injective (by rw [φ.apply_symm_apply, hconj, ι.apply_symm_apply, φ.apply_symm_apply])
  have hF : (fun n ↦ ((F n).map ι.toEmbedding).map ι.symm.toEmbedding) = F := by
    ext n g; simp
  exact hF ▸ isIntrinsicallyErgodicAction_of_equiv ι.symm φ.symm hconj_symm hIE₂

end ConjugacyInvariance

/-! ### Subshift cylinder joins, pattern complexity formula, and Goodwyn's bound -/

section SubshiftComplexity

private lemma vadd_subshift_apply {G A : Type*} [AddMonoid G] [TopologicalSpace A]
    {S : SymbolicDynamics.FullShift.Subshift A G} [VAdd G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    (g : G) (x : S) (h : G) : ((g +ᵥ x : S) : G → A) h = x.1 (g + h) := by
  rw [congrFun (hshift g x) h, SymbolicDynamics.FullShift.shift_apply]

private lemma vadd_subshift_eq_restrictShift {G A : Type*} [AddMonoid G] [TopologicalSpace A]
    {S : SymbolicDynamics.FullShift.Subshift A G} [VAdd G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    (g : G) : (fun x : S ↦ g +ᵥ x) = S.restrictShift g :=
  funext fun x ↦ Subtype.ext ((hshift g x).trans (S.coe_restrictShift g x).symm)

private lemma finpartitionVAddJoin_subshift_eq_ofFibers {G A : Type*} [AddMonoid G]
    [TopologicalSpace A] [Finite A] {S : SymbolicDynamics.FullShift.Subshift A G} [VAdd G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    (E : Finset G) :
    MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) E
      (Finpartition.ofFibers fun x : S ↦ x.1 0) =
      Finpartition.ofFibers (fun (x : S) (g : E) ↦ x.1 g.1) := by
  let P₀ : Finpartition (Set.univ : Set S) := Finpartition.ofFibers fun x : S ↦ x.1 0
  let res : S → (E → A) := fun x g ↦ x.1 g.1
  refine le_antisymm ?_ ?_
  · intro D hD
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr ((MeasureTheory.finpartitionVAddJoin
      (fun a x ↦ a +ᵥ x) E P₀).ne_bot hD)
    refine ⟨res ⁻¹' {res x₀}, Finpartition.mem_ofFibers_parts.mpr ⟨x₀, rfl⟩, fun x hx ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    funext ⟨a, ha⟩
    obtain ⟨B', hB', hDB'⟩ :=
      MeasureTheory.finpartitionVAddJoin_le_preimage P₀ ha hD
    obtain ⟨_, B, hBP₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB'
    have heq := Finpartition.apply_eq_of_mem_ofFibers_parts hBP₀ (hDB' hx) (hDB' hx₀)
    simpa [res, vadd_subshift_apply hshift] using heq
  · rw [MeasureTheory.finpartitionVAddJoin_def]
    refine Finset.le_inf fun a ha C hC ↦ ?_
    obtain ⟨x₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
    let B : Set S := (fun y : S ↦ y.1 0) ⁻¹' {((a +ᵥ x₀ : S) : G → A) 0}
    have hBP₀ : B ∈ P₀.parts := Finpartition.mem_ofFibers_parts.mpr ⟨a +ᵥ x₀, rfl⟩
    have hpre_ne : ((fun x : S ↦ a +ᵥ x) ⁻¹' B) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨x₀, rfl⟩
    refine ⟨(fun x : S ↦ a +ᵥ x) ⁻¹' B,
      Finpartition.mem_parts_preimage_iff.mpr ⟨hpre_ne, B, hBP₀, rfl⟩, fun x hx ↦ ?_⟩
    have hx_eq : res x ⟨a, ha⟩ = res x₀ ⟨a, ha⟩ := congrFun hx ⟨a, ha⟩
    simpa [B, res, vadd_subshift_apply hshift] using hx_eq

/-- Every atom of the finite-window join of the time-zero partition on a subshift over a finite
discrete alphabet is clopen. -/
theorem isClopen_of_mem_finpartitionVAddJoin_subshift {G A : Type*} [AddMonoid G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {S : SymbolicDynamics.FullShift.Subshift A G} [VAdd G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    (E : Finset G) {C : Set S}
    (hC : C ∈ (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) E
      (Finpartition.ofFibers fun x : S ↦ x.1 0)).parts) :
    IsClopen C := by
  rw [finpartitionVAddJoin_subshift_eq_ofFibers hshift E] at hC
  obtain ⟨x₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  have hcont : Continuous (fun (x : S) (g : E) ↦ x.1 g.1) :=
    continuous_pi fun g ↦ (continuous_apply g.1).comp continuous_subtype_val
  exact (isClopen_discrete _).preimage hcont

/-- The number of atoms in the `E`-join of the time-zero partition on a subshift `S` equals the
pattern count `(LanguageOn S E).ncard`. -/
theorem card_parts_finpartitionVAddJoin_subshift {G A : Type*} [AddMonoid G]
    [TopologicalSpace A] [Finite A] [Inhabited A]
    {S : SymbolicDynamics.FullShift.Subshift A G} [VAdd G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    (E : Finset G) :
    ((MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) E
      (Finpartition.ofFibers fun x : S ↦ x.1 0)).parts).card =
      (SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) E).ncard := by
  rw [finpartitionVAddJoin_subshift_eq_ofFibers hshift E]
  let res : S → (E → A) := fun x g ↦ x.1 g.1
  let partsSet : Set (Set S) := ((Finpartition.ofFibers res).parts : Set (Set S))
  have hncard_parts : partsSet.ncard = ((Finpartition.ofFibers res).parts).card :=
    Set.ncard_coe_finset _
  rw [← hncard_parts]
  symm
  refine Set.ncard_congr (fun p _ ↦ {x : S | ∀ g ∈ E, x.1 g = p.config g}) ?_ ?_ ?_
  · rintro p ⟨x₀, hx₀S, rfl⟩
    let s₀ : S := ⟨x₀, hx₀S⟩
    have heq : {x : S |
        ∀ g ∈ E, x.1 g = (SymbolicDynamics.FullShift.Pattern.fromConfig x₀ E).config g} =
        res ⁻¹' {res s₀} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Subtype.forall, res, s₀]
      exact forall₂_congr fun g hg ↦ by
        rw [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem x₀ E hg]
    rw [heq]
    exact Finpartition.mem_ofFibers_parts.mpr ⟨s₀, rfl⟩
  · rintro p₁ p₂ ⟨x₁, hx₁S, rfl⟩ ⟨x₂, _, rfl⟩ hset
    refine SymbolicDynamics.FullShift.Pattern.ext_of_support
      (by simp [SymbolicDynamics.FullShift.Pattern.fromConfig_support]) fun g hg ↦ ?_
    have hmem : (⟨x₁, hx₁S⟩ : S) ∈
        {x : S | ∀ k ∈ E, x.1 k = (SymbolicDynamics.FullShift.Pattern.fromConfig x₁ E).config k} :=
      fun k hk ↦ (SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem x₁ E hk).symm
    rw [hset] at hmem
    rw [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem x₁ E hg]
    exact hmem g hg
  · intro C hC
    obtain ⟨s₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
    refine ⟨SymbolicDynamics.FullShift.Pattern.fromConfig s₀.1 E, ⟨s₀.1, s₀.2, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Subtype.forall, res]
    exact forall₂_congr fun g hg ↦ by
      rw [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem s₀.1 E hg]

/-- On a subshift `S` over a countable additive monoid and finite discrete alphabet, the translates
of the time-zero partition generate the Borel σ-algebra of `S`. -/
theorem iSup_comap_generateFrom_subshift_eq {G A : Type*} [AddMonoid G] [Countable G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [mS : MeasurableSpace S] [BorelSpace S]
    [VAdd G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1) :
    ⨆ a : G, MeasurableSpace.comap (fun x : S ↦ a +ᵥ x)
      (MeasurableSpace.generateFrom
        ((Finpartition.ofFibers fun x : S ↦ x.1 0).parts : Set (Set S))) = mS := by
  classical
  cases nonempty_fintype A
  let P₀ : Finpartition (Set.univ : Set S) := Finpartition.ofFibers fun x : S ↦ x.1 0
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a ↦ ?_
    have hcont_a : Continuous (fun x : S ↦ a +ᵥ x) := by
      rw [vadd_subshift_eq_restrictShift hshift a]
      exact S.continuous_restrictShift a
    have hmP₀ : MeasurableSpace.generateFrom (P₀.parts : Set (Set S)) ≤ mS := by
      refine MeasurableSpace.generateFrom_le fun B hB ↦ ?_
      obtain ⟨x₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
      exact ((isOpen_discrete _).preimage
        ((continuous_apply (0 : G)).comp continuous_subtype_val)).measurableSet
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    exact hcont_a.measurable (hmP₀ t ht)
  · let _ : MeasurableSpace A := borel A
    have _ : BorelSpace A := ⟨rfl⟩
    have hpi_borel : BorelSpace (G → A) := Pi.borelSpace
    have hmS_eq : mS = MeasurableSpace.comap (Subtype.val : S → (G → A)) MeasurableSpace.pi := by
      rw [BorelSpace.measurable_eq (α := S), borel_comap, ← hpi_borel.measurable_eq]
    rw [hmS_eq]
    let mGen : MeasurableSpace S :=
      ⨆ a : G, MeasurableSpace.comap (fun x : S ↦ a +ᵥ x)
        (MeasurableSpace.generateFrom (P₀.parts : Set (Set S)))
    have hval_meas : Measurable[mGen, MeasurableSpace.pi] (Subtype.val : S → (G → A)) := by
      rw [measurable_pi_iff]
      intro g t _
      have hpre_t : (fun x : S ↦ x.1 g) ⁻¹' t =
          ⋃ a ∈ t.toFinset, (fun x : S ↦ x.1 g) ⁻¹' ({a} : Set A) := by
        ext x; simp
      rw [hpre_t]
      refine @Finset.measurableSet_biUnion S A mGen
        (fun a ↦ (fun x : S ↦ x.1 g) ⁻¹' ({a} : Set A)) t.toFinset fun a _ ↦ ?_
      have hpre_a : (fun x : S ↦ x.1 g) ⁻¹' ({a} : Set A) =
          (fun x : S ↦ g +ᵥ x) ⁻¹' ((fun y : S ↦ y.1 0) ⁻¹' ({a} : Set A)) := by
        ext x; simp [vadd_subshift_apply hshift]
      rw [hpre_a]
      let fa : Set S := (fun y : S ↦ y.1 0) ⁻¹' ({a} : Set A)
      have hfa : MeasurableSet[MeasurableSpace.generateFrom (P₀.parts : Set (Set S))] fa := by
        rcases fa.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
        · rw [hemp]
          exact @MeasurableSet.empty S (MeasurableSpace.generateFrom (P₀.parts : Set (Set S)))
        · have hy₀_eq : y₀.1 0 = a := hy₀
          have hmem : fa ∈ P₀.parts := by
            dsimp only [fa]
            rw [← hy₀_eq]
            exact Finpartition.mem_ofFibers_parts.mpr ⟨y₀, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom hmem
      exact (le_iSup (fun b : G ↦ MeasurableSpace.comap (fun x : S ↦ b +ᵥ x)
        (MeasurableSpace.generateFrom (P₀.parts : Set (Set S)))) g) _ ⟨fa, hfa, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hval_meas hu

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma limsup_coe_ereal_of_bdd {u : ℕ → ℝ} {M : ℝ}
    (h0 : ∀ n, 0 ≤ u n) (hM : ∀ n, u n ≤ M) :
    Filter.limsup (fun n ↦ ((u n : ℝ) : EReal)) atTop =
      ((Filter.limsup u atTop : ℝ) : EReal) := by
  let L : ℝ := Filter.limsup u atTop
  have hub : atTop.IsBoundedUnder (· ≤ ·) u := isBoundedUnder_of ⟨M, hM⟩
  have hlb : atTop.IsBoundedUnder (· ≥ ·) u := isBoundedUnder_of ⟨0, h0⟩
  refine le_antisymm ?_ ?_
  · have heps : ∀ ε : ℝ, 0 < ε →
        Filter.limsup (fun n ↦ ((u n : ℝ) : EReal)) atTop ≤ ((L + ε : ℝ) : EReal) := fun ε hε ↦ by
      have hlt : L < L + ε := by linarith
      refine Filter.limsup_le_of_le ?_ ?_
      · exact (isBoundedUnder_of (r := (· ≥ ·)) ⟨(0 : EReal), fun n ↦
          EReal.coe_le_coe_iff.mpr (h0 n)⟩).isCoboundedUnder_le
      · filter_upwards [Filter.eventually_lt_of_limsup_lt hlt hub] with n hn
        exact EReal.coe_le_coe_iff.mpr hn.le
    have hlim : Tendsto (fun ε : ℝ ↦ ((L + ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (L : EReal)) := by
      have hc : Continuous (fun ε : ℝ ↦ ((L + ε : ℝ) : EReal)) :=
        EReal.continuous_coe_iff.mpr (continuous_const.add continuous_id)
      simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall heps))
  · have heps : ∀ ε : ℝ, 0 < ε →
        ((L - ε : ℝ) : EReal) ≤ Filter.limsup (fun n ↦ ((u n : ℝ) : EReal)) atTop := fun ε hε ↦ by
      have hlt : L - ε < L := by linarith
      have hfreq := (Filter.frequently_lt_of_lt_limsup hlb.isCoboundedUnder_le hlt).mono
        fun n hn ↦ EReal.coe_le_coe_iff.mpr hn.le
      exact Filter.le_limsup_of_frequently_le hfreq
        (isBoundedUnder_of (r := (· ≤ ·)) ⟨(M : EReal), fun n ↦ EReal.coe_le_coe_iff.mpr (hM n)⟩)
    have hlim : Tendsto (fun ε : ℝ ↦ ((L - ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (L : EReal)) := by
      have hc : Continuous (fun ε : ℝ ↦ ((L - ε : ℝ) : EReal)) :=
        EReal.continuous_coe_iff.mpr (continuous_const.sub continuous_id)
      simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall heps))

private lemma languageOn_ncard_pos_and_le {G A : Type*} [Finite A] [Inhabited A]
    {X : Set (G → A)} (hX : X.Nonempty) (E : Finset G) :
    1 ≤ (SymbolicDynamics.FullShift.LanguageOn X E).ncard ∧
      (SymbolicDynamics.FullShift.LanguageOn X E).ncard ≤ (Nat.card A) ^ E.card := by
  classical
  cases nonempty_fintype A
  obtain ⟨x₀, hx₀⟩ := hX
  have hfin : (SymbolicDynamics.FullShift.LanguageOn X E).Finite :=
    (SymbolicDynamics.FullShift.finite_setOfPred_pattern_support_eq E).subset
      fun p ⟨x, _, hp⟩ ↦ hp ▸ SymbolicDynamics.FullShift.Pattern.fromConfig_support x E
  have hpos : 1 ≤ (SymbolicDynamics.FullShift.LanguageOn X E).ncard :=
    (Set.ncard_pos hfin).mpr ⟨SymbolicDynamics.FullShift.Pattern.fromConfig x₀ E, x₀, hx₀, rfl⟩
  have hle : (SymbolicDynamics.FullShift.LanguageOn X E).ncard ≤ (Fintype.card A) ^ E.card := by
    rw [← Fintype.card_coe E, ← Fintype.card_fun]
    have hinj : Set.InjOn (fun (p : SymbolicDynamics.FullShift.Pattern A G) (g : E) ↦ p.config g.1)
        (SymbolicDynamics.FullShift.LanguageOn X E) := by
      rintro p₁ ⟨x₁, _, rfl⟩ p₂ ⟨x₂, _, rfl⟩ hfg
      exact SymbolicDynamics.FullShift.Pattern.ext_of_support
        (by simp [SymbolicDynamics.FullShift.Pattern.fromConfig_support])
        fun g hg ↦ congrFun hfg ⟨g, hg⟩
    rw [← hinj.ncard_image]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Nat.card_eq_fintype_card])
  simpa [Nat.card_eq_fintype_card] using ⟨hpos, hle⟩

private lemma languageOn_ncard_subset_le {G A : Type*} [DecidableEq G] [Finite A] [Inhabited A]
    (X : Set (G → A)) {E₁ E₂ : Finset G} (hE : E₁ ⊆ E₂) :
    (SymbolicDynamics.FullShift.LanguageOn X E₂).ncard ≤
      (SymbolicDynamics.FullShift.LanguageOn X E₁).ncard * (Nat.card A) ^ (E₂ \ E₁).card := by
  classical
  cases nonempty_fintype A
  have hfin₁ : (SymbolicDynamics.FullShift.LanguageOn X E₁).Finite :=
    (SymbolicDynamics.FullShift.finite_setOfPred_pattern_support_eq E₁).subset
      fun p ⟨x, _, hp⟩ ↦ hp ▸ SymbolicDynamics.FullShift.Pattern.fromConfig_support x E₁
  let f : SymbolicDynamics.FullShift.Pattern A G →
      SymbolicDynamics.FullShift.Pattern A G × (↥(E₂ \ E₁) → A) :=
    fun p ↦ (SymbolicDynamics.FullShift.Pattern.fromConfig p.config E₁, fun g ↦ p.config g.1)
  have hmaps : Set.MapsTo f (SymbolicDynamics.FullShift.LanguageOn X E₂)
      (SymbolicDynamics.FullShift.LanguageOn X E₁ ×ˢ (Set.univ : Set (↥(E₂ \ E₁) → A))) := by
    rintro p ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx, ?_⟩, Set.mem_univ _⟩
    dsimp only [f]
    refine SymbolicDynamics.FullShift.Pattern.ext_of_support
      (by simp [SymbolicDynamics.FullShift.Pattern.fromConfig_support]) fun g hg ↦ ?_
    rw [SymbolicDynamics.FullShift.Pattern.fromConfig_support] at hg
    rw [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem x E₁ hg,
      SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem _ E₁ hg,
      SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem x E₂ (hE hg)]
  have hinj : Set.InjOn f (SymbolicDynamics.FullShift.LanguageOn X E₂) := by
    rintro p₁ ⟨x₁, _, rfl⟩ p₂ ⟨x₂, _, rfl⟩ h12
    have hfst := congrArg Prod.fst h12
    have hsnd := congrArg Prod.snd h12
    dsimp only [f] at hfst hsnd
    refine SymbolicDynamics.FullShift.Pattern.ext_of_support
      (by simp [SymbolicDynamics.FullShift.Pattern.fromConfig_support]) fun g hg ↦ ?_
    rw [SymbolicDynamics.FullShift.Pattern.fromConfig_support] at hg
    by_cases hg₁ : g ∈ E₁
    · have hc := congrArg (fun q ↦ q.config g) hfst
      simpa [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem _ E₁ hg₁] using hc
    · exact congrFun hsnd ⟨g, Finset.mem_sdiff.mpr ⟨hg, hg₁⟩⟩
  have hfin_prod : (SymbolicDynamics.FullShift.LanguageOn X E₁ ×ˢ
      (Set.univ : Set (↥(E₂ \ E₁) → A))).Finite := hfin₁.prod Set.finite_univ
  calc (SymbolicDynamics.FullShift.LanguageOn X E₂).ncard
      = (f '' SymbolicDynamics.FullShift.LanguageOn X E₂).ncard := hinj.ncard_image.symm
    _ ≤ (SymbolicDynamics.FullShift.LanguageOn X E₁ ×ˢ
          (Set.univ : Set (↥(E₂ \ E₁) → A))).ncard :=
        Set.ncard_le_ncard (hmaps.image_subset) hfin_prod
    _ = (SymbolicDynamics.FullShift.LanguageOn X E₁).ncard *
          (Set.univ : Set (↥(E₂ \ E₁) → A)).ncard := Set.ncard_prod
    _ = (SymbolicDynamics.FullShift.LanguageOn X E₁).ncard * (Nat.card A) ^ (E₂ \ E₁).card := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_fun, Fintype.card_coe]

private lemma subcoverMincard_timeZeroCover_subshift {G A : Type*} [AddGroup G]
    [TopologicalSpace A] [Finite A] [Inhabited A]
    {S : SymbolicDynamics.FullShift.Subshift A G} [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {E : Finset G} (hE : E.Nonempty) :
    subcoverMincard (Set.univ : Set S)
      (@actionDynSetCover (Multiplicative G) S ⟨fun g x ↦ g.toAdd +ᵥ x⟩
        (Multiplicative.ofAdd '' (E : Set G))
        (Set.range fun a : A ↦ {x : S | x.1 0 = a})) =
      ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) E).ncard : ℕ∞) := by
  classical
  let smulG : SMul (Multiplicative G) S := ⟨fun g x ↦ g.toAdd +ᵥ x⟩
  let U₀ : Set (Set S) := Set.range fun a : A ↦ {x : S | x.1 0 = a}
  let K : Set (Multiplicative G) := Multiplicative.ofAdd '' (E : Set G)
  have hK : K.Nonempty := (Finset.coe_nonempty.mpr hE).image _
  let L : Set (SymbolicDynamics.FullShift.Pattern A G) :=
    SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) E
  have hL_fin : L.Finite :=
    (SymbolicDynamics.FullShift.finite_setOfPred_pattern_support_eq E).subset
      fun p ⟨x, _, hp⟩ ↦ hp ▸ SymbolicDynamics.FullShift.Pattern.fromConfig_support x E
  let cyl (p : SymbolicDynamics.FullShift.Pattern A G) : Set S :=
    ⋂ g : K, (fun x : S ↦ g.1.toAdd +ᵥ x) ⁻¹' {y : S | y.1 0 = p.config g.1.toAdd}
  have hcyl_mem : ∀ p, cyl p ∈ @actionDynSetCover (Multiplicative G) S smulG K U₀ := fun p ↦
    (@mem_actionDynSetCover_of_nonempty _ _ smulG _ hK _ _).mpr
      ⟨fun g ↦ {y : S | y.1 0 = p.config g.1.toAdd}, fun g ↦ ⟨p.config g.1.toAdd, rfl⟩, rfl⟩
  have hcyl_eq : ∀ p : SymbolicDynamics.FullShift.Pattern A G,
      cyl p = {x : S | ∀ g ∈ E, x.1 g = p.config g} := fun p ↦ by
    ext x
    simp only [cyl, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall, K,
      Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp]
    refine ⟨fun hx g hg ↦ ?_, fun hx _ g hg hEq ↦ ?_⟩
    · simpa [vadd_subshift_apply hshift] using hx (Multiplicative.ofAdd g) g hg rfl
    · subst hEq
      simpa [vadd_subshift_apply hshift] using hx g hg
  refine le_antisymm ?_ ?_
  · let Gsub : Finset (Set S) := hL_fin.toFinset.image cyl
    refine (subcoverMincard_le_card (G := Gsub)
      (fun D hD ↦ by rcases Finset.mem_image.mp hD with ⟨p, _, rfl⟩; exact hcyl_mem p)
      (fun x _ ↦ ?_)).trans ?_
    · refine Set.mem_iUnion₂.mpr ⟨cyl (SymbolicDynamics.FullShift.Pattern.fromConfig x.1 E),
        Finset.mem_image_of_mem _ (hL_fin.mem_toFinset.mpr ⟨x.1, x.2, rfl⟩), ?_⟩
      rw [hcyl_eq]
      exact fun g hg ↦ (SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem x.1 E hg).symm
    · rw [Set.ncard_eq_toFinset_card L hL_fin]
      exact WithTop.coe_le_coe.mpr Finset.card_image_le
  · refine le_iInf fun Gsub ↦ le_iInf fun hGsub ↦ le_iInf fun hcov ↦ ?_
    choose rep hrepS hrep_eq using fun p : L ↦ p.2
    choose D_of hD_mem hx_D using fun p : L ↦
      Set.mem_iUnion₂.mp (hcov (Set.mem_univ (⟨rep p, hrepS p⟩ : S)))
    have hinj : Function.Injective (fun p : L ↦ (⟨D_of p, hD_mem p⟩ : Gsub)) := by
      intro p₁ p₂ h12
      have hD_eq : D_of p₁ = D_of p₂ := congrArg Subtype.val h12
      obtain ⟨A_fn, hA_U₀, hD_inter⟩ :=
        (@mem_actionDynSetCover_of_nonempty _ _ smulG _ hK _ _).mp (hGsub (hD_mem p₁))
      choose a_of ha_eq using fun g : K ↦ hA_U₀ g
      have hx₁ : (⟨rep p₁, hrepS p₁⟩ : S) ∈ D_of p₁ := hx_D p₁
      have hx₂ : (⟨rep p₂, hrepS p₂⟩ : S) ∈ D_of p₁ := hD_eq ▸ hx_D p₂
      rw [hD_inter] at hx₁ hx₂
      apply Subtype.ext
      rw [← hrep_eq p₁, ← hrep_eq p₂]
      refine SymbolicDynamics.FullShift.Pattern.ext_of_support
        (by simp [SymbolicDynamics.FullShift.Pattern.fromConfig_support]) fun g hg ↦ ?_
      let gk : K := ⟨Multiplicative.ofAdd g, g, hg, rfl⟩
      have h1g := Set.mem_iInter.mp hx₁ gk
      have h2g := Set.mem_iInter.mp hx₂ gk
      rw [← ha_eq gk] at h1g h2g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h1g h2g
      have hval1 : rep p₁ g = a_of gk := by
        simpa [gk, vadd_subshift_apply hshift] using h1g
      have hval2 : rep p₂ g = a_of gk := by
        simpa [gk, vadd_subshift_apply hshift] using h2g
      rw [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem _ E hg,
        SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem _ E hg, hval1, hval2]
    have _ : Fintype L := hL_fin.fintype
    have hcard_le : Fintype.card L ≤ Gsub.card := by
      simpa using Fintype.card_le_of_injective _ hinj
    have hncard_eq : L.ncard = Fintype.card L := Set.ncard_eq_toFinset_card' L |>.trans (by simp)
    exact WithTop.coe_le_coe.mpr (hncard_eq ▸ hcard_le)

private lemma exists_finset_cylinder_refines_openCover_subshift {G A : Type*} [AddMonoid G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {S : SymbolicDynamics.FullShift.Subshift A G}
    {V : Set (Set S)} (hV : IsOpenCover (Set.univ : Set S) V) :
    ∃ K : Finset G, ∀ z : S, ∃ W ∈ V, {y : S | ∀ b ∈ K, y.1 b = z.1 b} ⊆ W := by
  classical
  have hpt : ∀ x : S, ∃ (Kx : Finset G) (Wx : Set S),
      Wx ∈ V ∧ {y : S | ∀ b ∈ Kx, y.1 b = x.1 b} ⊆ Wx := fun x ↦ by
    obtain ⟨Wx, hWxV, hxWx⟩ := Set.mem_sUnion.mp (hV.2 (Set.mem_univ x))
    obtain ⟨Ox, hOx_open, rfl⟩ := isOpen_induced_iff.mp (hV.1 Wx hWxV)
    obtain ⟨Kx, u, hu, hpi_sub⟩ := isOpen_pi_iff.mp hOx_open x.1 hxWx
    refine ⟨Kx, Subtype.val ⁻¹' Ox, hWxV, fun y hy ↦ hpi_sub fun b hb ↦ ?_⟩
    rw [Set.mem_ofPred_eq.mp hy b hb]
    exact (hu b hb).2
  choose Kx Wx hWxV hKx_sub using hpt
  let cylx (x : S) : Set S := {y : S | ∀ b ∈ Kx x, y.1 b = x.1 b}
  have hcylx_open : ∀ x : S, IsOpen (cylx x) := fun x ↦
    (SymbolicDynamics.FullShift.isOpen_cylinder (Kx x) x.1).preimage continuous_subtype_val
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover cylx hcylx_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun _ _ ↦ rfl⟩
  refine ⟨t.biUnion Kx, fun z ↦ ?_⟩
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ z))
  refine ⟨Wx x, hWxV x, fun y hy ↦ hKx_sub x fun b hb ↦ ?_⟩
  have hb_union : b ∈ t.biUnion Kx := Finset.mem_biUnion.mpr ⟨x, hxt, hb⟩
  exact (Set.mem_ofPred_eq.mp hy b hb_union).trans (Set.mem_ofPred_eq.mp hzx b hb)

/-- **Pattern-complexity formula for subshift topological entropy**: on a nonempty subshift `S` over
an abelian group `G` and finite discrete alphabet `A`, the base-2 open-cover topological entropy
along a Følner sequence `F` equals the exponential base-2 growth rate of
`(LanguageOn S (F n)).ncard`. -/
theorem actionCoverEntropyBase2_subshift_eq {G A : Type*} [AddCommGroup G] [DecidableEq G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [Nonempty S] [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto
      (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) atTop (𝓝 0)) :
    actionCoverEntropyBase2 (G := G) (X := S) F =
      ((Filter.limsup (fun n ↦
        Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) /
          (F n).card) atTop : ℝ) : EReal) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let _ : MeasurableSpace (Multiplicative G) := ⊤
  let smulG : SMul (Multiplicative G) S := ⟨fun g x ↦ g.toAdd +ᵥ x⟩
  let μG : Measure (Multiplicative G) := @Measure.count (Multiplicative G) ⊤
  let FK : ℕ → Set (Multiplicative G) := fun n ↦ Multiplicative.ofAdd '' (F n : Set G)
  let u : ℕ → ℝ := fun n ↦
    Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) /
      (F n).card
  let L : ℝ := Filter.limsup u atTop
  have hSne : (S : Set (G → A)).Nonempty :=
    let ⟨x₀⟩ := ‹Nonempty S›; ⟨x₀.1, x₀.2⟩
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ by
    have h1 := (languageOn_ncard_pos_and_le hSne (F n)).1
    exact div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast h1)) (Nat.cast_nonneg _)
  have hu_le : ∀ n, u n ≤ Real.logb 2 (Nat.card A) := fun n ↦ by
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
    obtain ⟨h1, hpow⟩ := languageOn_ncard_pos_and_le hSne (F n)
    have hlog_le : Real.logb 2
        ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) ≤
        Real.logb 2 (Nat.card A) * ((F n).card : ℝ) := by
      have hcast : ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) ≤
          ((Nat.card A : ℝ) ^ (F n).card) := by exact_mod_cast hpow
      calc Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ)
          ≤ Real.logb 2 ((Nat.card A : ℝ) ^ (F n).card) :=
            Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h1) hcast
        _ = Real.logb 2 (Nat.card A) * ((F n).card : ℝ) := by
            rw [Real.logb_pow, mul_comm]
    exact (div_le_iff₀ hFn_pos).mpr hlog_le
  suffices hcov_eq : @actionCoverEntropy (Multiplicative G) S ⊤ _ smulG μG FK (Set.univ : Set S) =
      ((L * Real.log 2 : ℝ) : EReal) by
    rw [actionCoverEntropyBase2_def, hcov_eq, ← EReal.coe_div,
      mul_div_cancel_right₀ L hlog2.ne']
  refine le_antisymm ?_ ?_
  · rw [@actionCoverEntropy_def (Multiplicative G) S ⊤ _ smulG]
    refine iSup₂_le fun V hV ↦ ?_
    obtain ⟨K, hK_ref⟩ := exists_finset_cylinder_refines_openCover_subshift hV
    let w : ℕ → ℝ := fun n ↦ u n * Real.log 2 +
      (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) * Real.log (Nat.card A)
    have hle_n : ∀ n, (let cnt := μG (FK n)
        if cnt = 0 ∨ cnt = ⊤ then (⊥ : EReal)
        else ENNReal.log (subcoverMincard (Set.univ : Set S)
          (@actionDynSetCover (Multiplicative G) S smulG (FK n) V)).toENNReal /
          (cnt.toReal : EReal)) ≤ ((w n : ℝ) : EReal) := fun n ↦ by
      have hcnt : μG (FK n) = (F n).card := count_top_image_ofAdd (F n)
      have hFn_ne : (F n).card ≠ 0 := (hF_ne n).card_pos.ne'
      have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h
        (by rw [hcnt]; simp [hFn_ne, ENNReal.natCast_ne_top]), hcnt, ENNReal.toReal_natCast]
      let FnK : Finset G := F n ∪ ((F n ×ˢ K).image fun q ↦ q.1 + q.2)
      have hsub_FnK : subcoverMincard (Set.univ : Set S)
          (@actionDynSetCover (Multiplicative G) S smulG (FK n) V) ≤
          ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) FnK).ncard : ℕ∞) := by
        let LFnK := SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) FnK
        have hLFnK_fin : LFnK.Finite :=
          (SymbolicDynamics.FullShift.finite_setOfPred_pattern_support_eq FnK).subset
            fun p ⟨x, _, hp⟩ ↦ hp ▸ SymbolicDynamics.FullShift.Pattern.fromConfig_support x FnK
        have hFK_ne : (FK n).Nonempty := (Finset.coe_nonempty.mpr (hF_ne n)).image _
        have hex_E : ∀ p ∈ hLFnK_fin.toFinset,
            ∃ Ep ∈ @actionDynSetCover (Multiplicative G) S smulG (FK n) V,
              {y : S | ∀ g ∈ FnK, y.1 g = p.config g} ⊆ Ep := fun p hp ↦ by
          obtain ⟨zp, hzpS, rfl⟩ := hLFnK_fin.mem_toFinset.mp hp
          choose Wa hWaV hWa_sub using fun a : FK n ↦ hK_ref (a.1.toAdd +ᵥ ⟨zp, hzpS⟩)
          refine ⟨⋂ a : FK n, (fun y : S ↦ a.1.toAdd +ᵥ y) ⁻¹' Wa a,
            (@mem_actionDynSetCover_of_nonempty _ _ smulG _ hFK_ne _ _).mpr ⟨Wa, hWaV, rfl⟩,
            fun y hy ↦ Set.mem_iInter.mpr fun a ↦ hWa_sub a fun b hb ↦ ?_⟩
          rcases a with ⟨_, a₀, ha₀, rfl⟩
          have hab : a₀ + b ∈ FnK := Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(a₀, b), Finset.mem_product.mpr ⟨ha₀, hb⟩, rfl⟩)
          have hy_ab := Set.mem_ofPred_eq.mp hy (a₀ + b) hab
          rw [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem zp FnK hab] at hy_ab
          simpa [vadd_subshift_apply hshift] using hy_ab
        choose! Ep hEp_mem hEp_sub using hex_E
        refine (subcoverMincard_le_card (G := hLFnK_fin.toFinset.image Ep)
          (fun D hD ↦ by
            rcases Finset.mem_image.mp hD with ⟨p, hp, rfl⟩; exact hEp_mem p hp)
          (fun y _ ↦ ?_)).trans ?_
        · let py := SymbolicDynamics.FullShift.Pattern.fromConfig y.1 FnK
          have hpy : py ∈ hLFnK_fin.toFinset := hLFnK_fin.mem_toFinset.mpr ⟨y.1, y.2, rfl⟩
          exact Set.mem_iUnion₂.mpr ⟨Ep py, Finset.mem_image_of_mem Ep hpy,
            hEp_sub py hpy fun g hg ↦
              (SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem y.1 FnK hg).symm⟩
        · rw [Set.ncard_eq_toFinset_card LFnK hLFnK_fin]
          exact WithTop.coe_le_coe.mpr Finset.card_image_le
      have hmin_pos : 1 ≤ subcoverMincard (Set.univ : Set S)
          (@actionDynSetCover (Multiplicative G) S smulG (FK n) V) :=
        one_le_subcoverMincard_iff.mpr Set.univ_nonempty
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
        (lt_of_le_of_lt hsub_FnK (WithTop.coe_lt_top _)).ne
      have hm_pos : 1 ≤ m := by rw [← hm] at hmin_pos; exact WithTop.coe_le_coe.mp hmin_pos
      have hm_le : m ≤ (SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) FnK).ncard := by
        rw [← hm] at hsub_FnK; exact WithTop.coe_le_coe.mp hsub_FnK
      have hlog_eq : ENNReal.log (subcoverMincard (Set.univ : Set S)
          (@actionDynSetCover (Multiplicative G) S smulG (FK n) V)).toENNReal =
          ((Real.log (m : ℝ) : ℝ) : EReal) := by
        rw [← hm, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
          ENNReal.log_ofReal_of_pos (by exact_mod_cast hm_pos)]
      rw [hlog_eq, ← EReal.coe_div]
      refine EReal.coe_le_coe_iff.mpr ?_
      have hncard_FnK : (m : ℝ) ≤
          ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) *
            ((Nat.card A : ℝ) ^ (FnK \ F n).card) := by
        exact_mod_cast hm_le.trans
          (languageOn_ncard_subset_le (S : Set (G → A)) Finset.subset_union_left)
      have hsdiff_sub : FnK \ F n ⊆ K.biUnion fun b ↦ (F n).image (· + b) \ F n := by
        intro g hg
        obtain ⟨hgFnK, hgFn⟩ := Finset.mem_sdiff.mp hg
        rcases Finset.mem_union.mp hgFnK with hgFn' | hgImg
        · exact absurd hgFn' hgFn
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hgImg
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
          exact Finset.mem_biUnion.mpr ⟨q.2, hb, Finset.mem_sdiff.mpr
            ⟨Finset.mem_image.mpr ⟨q.1, ha, rfl⟩, hgFn⟩⟩
      have hcard_sdiff : ((FnK \ F n).card : ℝ) ≤
          ∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
      have hA_pos : 1 ≤ Nat.card A := by
        have : Nonempty A := inferInstance
        exact Nat.card_pos
      have hlog_m : Real.log (m : ℝ) ≤
          Real.log ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) +
            (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ)) * Real.log (Nat.card A) := by
        have h1 := (languageOn_ncard_pos_and_le hSne (F n)).1
        let cS : ℝ := (SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard
        have hcS_pos : 0 < cS := Nat.cast_pos.mpr (by omega)
        have hlogA_nn : 0 ≤ Real.log (Nat.card A) :=
          Real.log_nonneg (by exact_mod_cast hA_pos)
        calc Real.log (m : ℝ)
            ≤ Real.log (cS * ((Nat.card A : ℝ) ^ (FnK \ F n).card)) :=
              Real.log_le_log (by exact_mod_cast hm_pos) hncard_FnK
          _ = Real.log cS + ((FnK \ F n).card : ℝ) * Real.log (Nat.card A) := by
              rw [Real.log_mul hcS_pos.ne' (by positivity), Real.log_pow]
          _ ≤ Real.log cS +
                (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ)) * Real.log (Nat.card A) := by
              linarith [mul_le_mul_of_nonneg_right hcard_sdiff hlogA_nn]
      calc Real.log (m : ℝ) / (F n).card
          ≤ (Real.log ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) +
              (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ)) * Real.log (Nat.card A)) /
              (F n).card := div_le_div_of_nonneg_right hlog_m hFn_pos.le
        _ = w n := by
            dsimp only [w, u, Real.logb]
            rw [add_div, mul_div_right_comm, Finset.sum_div, div_mul_eq_mul_div,
              div_mul_cancel₀ _ hlog2.ne']
    have hlim_err : Tendsto (fun n ↦
        (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) *
          Real.log (Nat.card A)) atTop (𝓝 0) := by
      simpa using (tendsto_finset_sum_zero K fun b _ ↦ hF_folner b).mul_const
        (Real.log (Nat.card A))
    have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ add_nonneg (mul_nonneg (hu_nn n) hlog2.le)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := A)))))
    obtain ⟨Merr, hMerr⟩ := hlim_err.isBoundedUnder_le
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp hMerr)
    let Mw : ℝ := Real.logb 2 (Nat.card A) * Real.log 2 +
      max Merr (∑ k ∈ Finset.range (N₀ + 1), w k)
    have hw_bdd : ∀ n, w n ≤ Mw := fun n ↦ by
      by_cases hn : N₀ ≤ n
      · have herr_n : (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) *
            Real.log (Nat.card A) ≤ Merr := hN₀ n hn
        have hu_n := mul_le_mul_of_nonneg_right (hu_le n) hlog2.le
        exact add_le_add hu_n (herr_n.trans (le_max_left _ _))
      · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
        have hle_sum : w n ≤ ∑ k ∈ Finset.range (N₀ + 1), w k :=
          Finset.single_le_sum (fun k _ ↦ hw_nn k) hmem
        have h0_prod : 0 ≤ Real.logb 2 (Nat.card A) * Real.log 2 :=
          mul_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.card_pos (α := A)))
            hlog2.le
        linarith [le_max_right Merr (∑ k ∈ Finset.range (N₀ + 1), w k)]
    have hlimsup_w : Filter.limsup w atTop ≤ L * Real.log 2 := by
      have h1 := MeasureTheory.limsup_le_limsup_add_of_tendsto_zero
        (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, hw_nn⟩)
        (isBoundedUnder_of (r := (· ≤ ·)) ⟨Real.logb 2 (Nat.card A) * Real.log 2,
          fun n ↦ mul_le_mul_of_nonneg_right (hu_le n) hlog2.le⟩)
        (Eventually.of_forall fun _ ↦ le_rfl) hlim_err
      have h2 := MeasureTheory.limsup_const_mul_of_nonneg hlog2.le
        (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, hu_nn⟩)
        (isBoundedUnder_of (r := (· ≤ ·)) ⟨Real.logb 2 (Nat.card A), hu_le⟩)
      simp_rw [mul_comm (Real.log 2)] at h2
      exact h1.trans_eq h2
    calc @actionCoverEntropyOf (Multiplicative G) S ⊤ smulG μG FK (Set.univ : Set S) V
        ≤ Filter.limsup (fun n ↦ ((w n : ℝ) : EReal)) atTop := by
          rw [@actionCoverEntropyOf_def (Multiplicative G) S ⊤ smulG, foelnerExpGrowthSup_def]
          exact Filter.limsup_le_limsup (Eventually.of_forall hle_n)
      _ = ((Filter.limsup w atTop : ℝ) : EReal) := limsup_coe_ereal_of_bdd hw_nn hw_bdd
      _ ≤ ((L * Real.log 2 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hlimsup_w
  · let U₀ : Set (Set S) := Set.range fun a : A ↦ {x : S | x.1 0 = a}
    have hU₀ : IsOpenCover (Set.univ : Set S) U₀ :=
      ⟨by rintro _ ⟨a, rfl⟩
          exact (isOpen_discrete ({a} : Set A)).preimage
            ((@continuous_apply G (fun _ ↦ A) _ 0).comp continuous_subtype_val),
       fun x _ ↦ Set.mem_sUnion.mpr ⟨{y : S | y.1 0 = x.1 0}, ⟨x.1 0, rfl⟩, rfl⟩⟩
    have hU₀_eq : @actionCoverEntropyOf (Multiplicative G) S ⊤ smulG μG FK (Set.univ : Set S) U₀ =
        ((L * Real.log 2 : ℝ) : EReal) := by
      rw [@actionCoverEntropyOf_def (Multiplicative G) S ⊤ smulG, foelnerExpGrowthSup_def]
      have hterm_eq : (fun n : ℕ ↦ if μG (FK n) = 0 ∨ μG (FK n) = ⊤ then (⊥ : EReal)
          else ENNReal.log (subcoverMincard (Set.univ : Set S)
            (@actionDynSetCover (Multiplicative G) S smulG (FK n) U₀)).toENNReal /
            ((μG (FK n)).toReal : EReal)) = fun n ↦ ((u n * Real.log 2 : ℝ) : EReal) := by
        ext n
        have hcnt : μG (FK n) = (F n).card := count_top_image_ofAdd (F n)
        have hFn_ne : (F n).card ≠ 0 := (hF_ne n).card_pos.ne'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h
          (by rw [hcnt]; simp [hFn_ne, ENNReal.natCast_ne_top]), hcnt,
          ENNReal.toReal_natCast, subcoverMincard_timeZeroCover_subshift hshift (hF_ne n),
          ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
          ENNReal.log_ofReal_of_pos (by
            exact_mod_cast (languageOn_ncard_pos_and_le hSne (F n)).1),
          ← EReal.coe_div]
        congr 1
        dsimp only [u, Real.logb]
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hlog2.ne']
      rw [hterm_eq, limsup_coe_ereal_of_bdd (fun n ↦ mul_nonneg (hu_nn n) hlog2.le)
        (fun n ↦ mul_le_mul_of_nonneg_right (hu_le n) hlog2.le)]
      congr 1
      have hmul := MeasureTheory.limsup_const_mul_of_nonneg hlog2.le
        (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, hu_nn⟩)
        (isBoundedUnder_of (r := (· ≤ ·)) ⟨Real.logb 2 (Nat.card A), hu_le⟩)
      simpa [L, mul_comm] using hmul
    rw [← hU₀_eq, @actionCoverEntropy_def (Multiplicative G) S ⊤ _ smulG]
    exact le_iSup₂ (f := fun (U : Set (Set S)) (_ : IsOpenCover Set.univ U) ↦
      @actionCoverEntropyOf (Multiplicative G) S ⊤ smulG μG FK Set.univ U) U₀ hU₀

/-- **Goodwyn's upper bound on subshifts (liminf form)**: for every `G`-invariant Borel probability
measure `ν` on a subshift `S` over a countable discrete abelian group `G`, the base-2 dynamical
entropy along a Følner sequence `F` is bounded above by the `liminf` of normalized log-pattern
counts. -/
theorem dynamicalEntropyBase2_subshift_le_liminf {G A : Type*} [AddCommGroup G] [Countable G]
    [DecidableEq G] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [MeasurableSpace S] [BorelSpace S]
    [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto
      (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) atTop (𝓝 0))
    (ν : Measure S) [IsProbabilityMeasure ν] [VAddInvariantMeasure G S ν] :
    MeasureTheory.dynamicalEntropyBase2 ν (fun a x ↦ a +ᵥ x) F ≤
      Filter.liminf (fun n ↦
        Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) /
          (F n).card) atTop := by
  have _ : Nonempty S := nonempty_of_isProbabilityMeasure ν
  have hSne : (S : Set (G → A)).Nonempty := let ⟨x₀⟩ := ‹Nonempty S›; ⟨x₀.1, x₀.2⟩
  let P₀ : Finpartition (Set.univ : Set S) := Finpartition.ofFibers fun x : S ↦ x.1 0
  have hP₀_meas : ∀ B ∈ P₀.parts, MeasurableSet B := fun B hB ↦ by
    obtain ⟨x₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
    exact ((isOpen_discrete _).preimage
      ((@continuous_apply G (fun _ ↦ A) _ 0).comp continuous_subtype_val)).measurableSet
  have hP₀_gen := iSup_comap_generateFrom_subshift_eq S hshift
  have hT_meas : ∀ a : G, Measurable (fun x : S ↦ a +ᵥ x) := fun a ↦ by
    rw [vadd_subshift_eq_restrictShift hshift a]
    exact (S.continuous_restrictShift a).measurable
  rw [MeasureTheory.dynamicalEntropyBase2_eq_of_generates hF_ne hF_folner hP₀_meas hP₀_gen,
    MeasureTheory.dynamicalPartitionEntropyBase2_def]
  have htend := MeasureTheory.tendsto_condPartitionEntropySigmaBase2_div_of_folner
    (μ := ν) bot_le (fun _ ↦ MeasurableSpace.comap_bot) hT_meas hP₀_meas hF_ne hF_folner
  rw [MeasureTheory.condDynamicalPartitionEntropyBase2_eq_sInf_of_folner
    (μ := ν) bot_le (fun _ ↦ MeasurableSpace.comap_bot) hT_meas hP₀_meas hF_ne hF_folner,
    ← htend.liminf_eq]
  have hlo : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦
      MeasureTheory.condPartitionEntropySigmaBase2 ν
        (MeasureTheory.finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n) P₀) ⊥ / (F n).card) :=
    isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun n ↦ div_nonneg
      (MeasureTheory.condPartitionEntropySigmaBase2_nonneg _ _ _) (Nat.cast_nonneg _)⟩
  have hhi : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦
      Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) /
        (F n).card) :=
    isBoundedUnder_of (r := (· ≤ ·)) ⟨Real.logb 2 (Nat.card A), fun n ↦ by
      have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
      obtain ⟨h1, hpow⟩ := languageOn_ncard_pos_and_le hSne (F n)
      refine (div_le_iff₀ hFn_pos).mpr ?_
      have hcast : ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) ≤
          ((Nat.card A : ℝ) ^ (F n).card) := by exact_mod_cast hpow
      exact (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h1) hcast).trans_eq
        ((Real.logb_pow _ _ _).trans (mul_comm _ _))⟩
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) hlo hhi.isCoboundedUnder_ge
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hle_card := MeasureTheory.condPartitionEntropySigmaBase2_le_logb_card (μ := ν) bot_le
    (MeasureTheory.measurableSet_of_mem_finpartitionVAddJoin hT_meas hP₀_meas (F := F n))
  rwa [card_parts_finpartitionVAddJoin_subshift hshift (F n)] at hle_card

/-- **Goodwyn's upper bound on subshifts (`EReal` form)**: for every `G`-invariant Borel probability
measure `ν` on a subshift `S` over a countable discrete abelian group `G`,
`dynamicalEntropyBase2 ν (· +ᵥ ·) F ≤ actionCoverEntropyBase2 F`. -/
theorem dynamicalEntropyBase2_subshift_le_actionCoverEntropyBase2 {G A : Type*}
    [AddCommGroup G] [Countable G] [DecidableEq G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : SymbolicDynamics.FullShift.Subshift A G) [MeasurableSpace S] [BorelSpace S]
    [AddAction G S]
    (hshift : ∀ (g : G) (x : S), ((g +ᵥ x : S) : G → A) = SymbolicDynamics.FullShift.shift g x.1)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto
      (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) atTop (𝓝 0))
    (ν : Measure S) [IsProbabilityMeasure ν] [VAddInvariantMeasure G S ν] :
    ((MeasureTheory.dynamicalEntropyBase2 ν (fun a x ↦ a +ᵥ x) F : ℝ) : EReal) ≤
      actionCoverEntropyBase2 (G := G) (X := S) F := by
  have _ : Nonempty S := nonempty_of_isProbabilityMeasure ν
  let x₀ : S := Classical.arbitrary S
  let _ : Inhabited A := ⟨x₀.1 0⟩
  have hSne : (S : Set (G → A)).Nonempty := ⟨x₀.1, x₀.2⟩
  rw [actionCoverEntropyBase2_subshift_eq S hshift hF_ne hF_folner]
  refine EReal.coe_le_coe_iff.mpr ((dynamicalEntropyBase2_subshift_le_liminf
    S hshift hF_ne hF_folner ν).trans (Filter.liminf_le_limsup ?_ ?_))
  · refine isBoundedUnder_of (r := (· ≤ ·)) ⟨Real.logb 2 (Nat.card A), fun n ↦ ?_⟩
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
    obtain ⟨h1, hpow⟩ := languageOn_ncard_pos_and_le hSne (F n)
    refine (div_le_iff₀ hFn_pos).mpr ?_
    have hcast : ((SymbolicDynamics.FullShift.LanguageOn (S : Set (G → A)) (F n)).ncard : ℝ) ≤
        ((Nat.card A : ℝ) ^ (F n).card) := by exact_mod_cast hpow
    exact (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h1) hcast).trans_eq
      ((Real.logb_pow _ _ _).trans (mul_comm _ _))
  · exact isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun n ↦ div_nonneg
      (Real.logb_nonneg one_lt_two (by
        exact_mod_cast (languageOn_ncard_pos_and_le hSne (F n)).1)) (Nat.cast_nonneg _)⟩

end SubshiftComplexity

/-! ### Complexity witnesses on full and singleton shifts -/

section ComplexityWitnesses

private lemma folner_Icc_int (b : ℤ) :
    Tendsto (fun n : ℕ ↦
      ((((Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + b) \
        Finset.Icc (-(n : ℤ)) (n : ℤ)).card : ℝ) /
        (Finset.Icc (-(n : ℤ)) (n : ℤ)).card)) atTop (𝓝 0) := by
  have hcard : ∀ n : ℕ, (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := fun n ↦ by
    rw [Int.card_Icc]; omega
  have hsdiff_le : ∀ n : ℕ,
      ((Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + b) \
        Finset.Icc (-(n : ℤ)) (n : ℤ)).card ≤ b.natAbs := fun n ↦ by
    by_cases hb : 0 ≤ b
    · have hsub : (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + b) \
          Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆ Finset.Ioc (n : ℤ) ((n : ℤ) + b) := by
        intro x hx
        obtain ⟨hx_img, hx_not⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_img
        rw [Finset.mem_Icc] at hy hx_not
        rw [Finset.mem_Ioc]
        omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Int.card_Ioc]; omega
    · have hsub : (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + b) \
          Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆ Finset.Ico (-(n : ℤ) + b) (-(n : ℤ)) := by
        intro x hx
        obtain ⟨hx_img, hx_not⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_img
        rw [Finset.mem_Icc] at hy hx_not
        rw [Finset.mem_Ico]
        omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Int.card_Ico]; omega
  refine squeeze_zero (g := fun n : ℕ ↦ (b.natAbs : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ ?_) ?_
  · rw [hcard n]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsdiff_le n) (by positivity)
  · have hinv : Tendsto (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2 * n + 1 by omega) tendsto_id))
    simpa [div_eq_mul_inv] using hinv.const_mul (b.natAbs : ℝ)

/-- The full shift `fullShift (Fin 2) ℤ` along `[-n, n]` has base-2 open-cover topological
entropy `1`. -/
theorem actionCoverEntropyBase2_fullShift_int_fin_two :
    let S := SymbolicDynamics.FullShift.fullShift (Fin 2) ℤ
    let _ : AddAction ℤ S :=
      { vadd := fun g x ↦ S.restrictShift g x
        zero_vadd := S.restrictShift_zero
        add_vadd := fun g₁ g₂ x ↦ add_comm g₁ g₂ ▸ S.restrictShift_add g₂ g₁ x }
    actionCoverEntropyBase2 (G := ℤ) (X := S)
      (fun n : ℕ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)) = 1 := by
  intro S _
  have _ : Nonempty S := ⟨⟨fun _ ↦ 0, trivial⟩⟩
  let F : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [actionCoverEntropyBase2_subshift_eq S (fun g x ↦ rfl) hF_ne folner_Icc_int]
  have hlang : ∀ n : ℕ,
      (SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n)).ncard =
        2 ^ (F n).card := fun n ↦ by
    have hcoe : (S : Set (ℤ → Fin 2)) = Set.univ := rfl
    rw [hcoe]
    refine le_antisymm ?_ ?_
    · simpa using (languageOn_ncard_pos_and_le (Set.univ_nonempty (α := ℤ → Fin 2)) (F n)).2
    · have hinj : Function.Injective (fun w : (F n → Fin 2) ↦
          SymbolicDynamics.FullShift.Pattern.fromConfig
            (fun g : ℤ ↦ if hg : g ∈ F n then w ⟨g, hg⟩ else 0) (F n)) := by
        intro w₁ w₂ hw
        funext ⟨g, hg⟩
        have hc := congrArg (fun p ↦ p.config g) hw
        simpa [SymbolicDynamics.FullShift.Pattern.fromConfig_config_of_mem _ (F n) hg, hg] using hc
      have hfin : (SymbolicDynamics.FullShift.LanguageOn
          (Set.univ : Set (ℤ → Fin 2)) (F n)).Finite :=
        (SymbolicDynamics.FullShift.finite_setOfPred_pattern_support_eq (F n)).subset
          fun p ⟨x, _, hp⟩ ↦ hp ▸ SymbolicDynamics.FullShift.Pattern.fromConfig_support x (F n)
      calc 2 ^ (F n).card
          = (Set.univ : Set (F n → Fin 2)).ncard := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe]
        _ = ((fun w : (F n → Fin 2) ↦ SymbolicDynamics.FullShift.Pattern.fromConfig
              (fun g : ℤ ↦ if hg : g ∈ F n then w ⟨g, hg⟩ else 0) (F n)) '' Set.univ).ncard :=
            (Set.ncard_image_of_injective Set.univ hinj).symm
        _ ≤ (SymbolicDynamics.FullShift.LanguageOn
              (Set.univ : Set (ℤ → Fin 2)) (F n)).ncard :=
            Set.ncard_le_ncard (by rintro _ ⟨w, _, rfl⟩; exact ⟨_, trivial, rfl⟩) hfin
  have hseq : (fun n : ℕ ↦
      Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n)).ncard : ℝ) /
        (F n).card) = fun _ ↦ (1 : ℝ) := by
    ext n
    have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
    rw [hlang n, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one, div_self hpos.ne']
  rw [hseq, Filter.limsup_const]
  rfl

/-- The singleton constant-`0` subshift `Subshift.hull {fun _ : ℤ ↦ (0 : Fin 2)}` along `[-n, n]`
has base-2 open-cover topological entropy `0`. -/
theorem actionCoverEntropyBase2_constZeroSubshift_int_fin_two :
    let S := SymbolicDynamics.FullShift.Subshift.hull ({fun _ : ℤ ↦ (0 : Fin 2)} : Set (ℤ → Fin 2))
    let _ : AddAction ℤ S :=
      { vadd := fun g x ↦ S.restrictShift g x
        zero_vadd := S.restrictShift_zero
        add_vadd := fun g₁ g₂ x ↦ add_comm g₁ g₂ ▸ S.restrictShift_add g₂ g₁ x }
    actionCoverEntropyBase2 (G := ℤ) (X := S)
      (fun n : ℕ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)) = 0 := by
  intro S _
  let z0 : ℤ → Fin 2 := fun _ ↦ 0
  have hz0_mem : z0 ∈ S :=
    SymbolicDynamics.FullShift.Subshift.subset_hull ({z0} : Set (ℤ → Fin 2)) rfl
  have _ : Nonempty S := ⟨⟨z0, hz0_mem⟩⟩
  have hS_eq : (S : Set (ℤ → Fin 2)) = {z0} := by
    rw [SymbolicDynamics.FullShift.Subshift.coe_hull]
    have horb : (⋃ g : ℤ, SymbolicDynamics.FullShift.shift g '' ({z0} : Set (ℤ → Fin 2))) =
        {z0} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
      exact ⟨fun ⟨g, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    rw [horb, IsClosed.closure_eq isClosed_singleton]
  let F : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [actionCoverEntropyBase2_subshift_eq S (fun g x ↦ rfl) hF_ne folner_Icc_int]
  have hseq : (fun n : ℕ ↦
      Real.logb 2 ((SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n)).ncard : ℝ) /
        (F n).card) = fun _ ↦ (0 : ℝ) := by
    ext n
    have hlang1 : (SymbolicDynamics.FullShift.LanguageOn (S : Set (ℤ → Fin 2)) (F n)) =
        {SymbolicDynamics.FullShift.Pattern.fromConfig z0 (F n)} := by
      ext p
      rw [hS_eq]
      simp [SymbolicDynamics.FullShift.LanguageOn]
    rw [hlang1, Set.ncard_singleton, Nat.cast_one, Real.logb_one, _root_.zero_div]
  rw [hseq, Filter.limsup_const]
  rfl

end ComplexityWitnesses

end Dynamics
