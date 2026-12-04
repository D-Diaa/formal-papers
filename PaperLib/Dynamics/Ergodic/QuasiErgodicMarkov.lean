module

public import PaperLib.MeasureTheory.Group.QuasiInvariant
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Kernel.Condexp

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.MeasureTheory.Group.CountableAction

/-!
# Quasi-Ergodic Group Actions and the Metropolis--Hastings Markov Operator

This module develops, under standard Lean axioms, the quasi-ergodic action predicate, the strictly
invariant $\sigma$-algebra, and the $L^2$ Metropolis--Hastings Markov operator underlying the
Greschonig--Schmidt ergodic decomposition for countable group actions on standard Borel spaces:

1. **Action-invariant $\sigma$-algebra**: `MeasurableSpace.smulInvariants G X`, the
   $\sigma$-algebra of measurable sets strictly fixed by every `(g • ·)`, together with
   `comp_smul_eq_of_measurable_smulInvariants`.
2. **Quasi-ergodic actions**: `MeasureTheory.IsQuasiErgodicSMul G X μ` (quasi-invariant actions
   with zero-one law on almost-invariant measurable sets), density permanence (`withDensity`),
   equivalence with `ErgodicSMul` for invariant measures, almost-invariant function constancy,
   and nontrivial positive and negative separation witnesses on `Multiplicative ℤ` and `Bool`.
3. **Metropolis--Hastings Markov operator**: `MeasureTheory.mhStep`, `MeasureTheory.mhOp`, and
   `MeasureTheory.mhCesaro` for a countable group `G` acting measurably and quasi-invariantly on a
   probability space `(X, ν)`, together with $L^2$ contraction, fixed-point identification
   (`eqLocus (mhOp ν) 1 = lpMeas (smulInvariants G X)`), mean ergodic convergence in measure to
   `condExpKernel ν (smulInvariants G X)`, and iterated self-adjointness identities.

## Main declarations

- `MeasurableSpace.smulInvariants`, `MeasurableSpace.smulInvariants_def`,
  `MeasurableSpace.measurableSet_smulInvariants_iff`, `MeasurableSpace.smulInvariants_le`,
  `MeasurableSpace.comp_smul_eq_of_measurable_smulInvariants`.
- `MeasureTheory.IsQuasiErgodicSMul`, `MeasureTheory.isQuasiErgodicSMul_def`,
  `MeasureTheory.isQuasiErgodicSMul_iff`, `MeasureTheory.instIsQuasiErgodicSMulOfErgodicSMul`,
  `MeasureTheory.ergodicSMul_iff_smulInvariantMeasure_and_isQuasiErgodicSMul`,
  `MeasureTheory.IsQuasiErgodicSMul.of_absolutelyContinuous`,
  `MeasureTheory.IsQuasiErgodicSMul.withDensity₀`, `MeasureTheory.IsQuasiErgodicSMul.withDensity`,
  `MeasureTheory.IsQuasiErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq_nullMeasurable`,
  `MeasureTheory.IsQuasiErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀`,
  `MeasureTheory.isQuasiErgodicSMul_iff_forall_smul_invariant`.
- `MeasureTheory.exists_isQuasiErgodicSMul_and_not_ergodicSMul`,
  `MeasureTheory.exists_isSMulQuasiInvariant_and_not_isQuasiErgodicSMul`.
- `MeasureTheory.hasCocycle_isQuasiInvariant`, `MeasureTheory.mhStep`,
  `MeasureTheory.abs_mhStep_le`, `MeasureTheory.mhStep_iterate_abs_le`,
  `MeasureTheory.mhCesaro`, `MeasureTheory.mhCesaro_def`, `MeasureTheory.mhCesaro_apply`,
  `MeasureTheory.abs_mhCesaro_le_one`, `MeasureTheory.measurable_mhStep`,
  `MeasureTheory.measurable_mhStep_iterate`, `MeasureTheory.measurable_mhCesaro`,
  `MeasureTheory.hasCocycle_integral_mhStep_mul`,
  `MeasureTheory.hasCocycle_integral_mhStep_iterate_mul_invariant`,
  `MeasureTheory.mhOp`, `MeasureTheory.mhOp_norm_le_one`,
  `MeasureTheory.mhOp_eqLocus_eq_lpMeas`, `MeasureTheory.tendstoInMeasure_mhCesaro`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace MeasurableSpace

section SMulInvariants

variable (G X : Type*) [SMul G X] [m : MeasurableSpace X]

/-- The $\sigma$-algebra of measurable subsets of `X` strictly invariant under `(g • ·)` for every
`g : G`. -/
@[expose, instance_reducible]
def smulInvariants : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet[m] s ∧ ∀ g : G, (g • ·) ⁻¹' s = s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ ↦ preimage_empty⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun g ↦ by rw [preimage_compl, hs.2 g]⟩
  measurableSet_iUnion f hf :=
    ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun g ↦ by
      rw [preimage_iUnion]; exact iUnion_congr fun i ↦ (hf i).2 g⟩

/-- Definitional characterization of `MeasurableSpace.smulInvariants`. -/
theorem smulInvariants_def {s : Set X} :
    MeasurableSet[smulInvariants G X] s ↔ MeasurableSet s ∧ ∀ g : G, (g • ·) ⁻¹' s = s :=
  Iff.rfl

/-- A set is measurable for `smulInvariants G X` iff it is measurable in `X` and strictly fixed by
every `(g • ·)`. -/
@[simp]
theorem measurableSet_smulInvariants_iff {s : Set X} :
    MeasurableSet[smulInvariants G X] s ↔ MeasurableSet s ∧ ∀ g : G, (g • ·) ⁻¹' s = s :=
  Iff.rfl

/-- `smulInvariants G X` is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra on `X`. -/
theorem smulInvariants_le : smulInvariants G X ≤ m := fun _ hs ↦ hs.1

end SMulInvariants

/-- Any function measurable for `smulInvariants G X` into a space with measurable singletons is
strictly constant on `G`-orbits. -/
theorem comp_smul_eq_of_measurable_smulInvariants {G X β : Type*} [SMul G X]
    [MeasurableSpace X] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : X → β} (hf : Measurable[smulInvariants G X] f) (g : G) (x : X) :
    f (g • x) = f x := by
  have hmem : x ∈ (g • ·) ⁻¹' (f ⁻¹' {f x}) := by
    rw [(hf (measurableSet_singleton (f x))).2 g]; exact rfl
  simpa only [mem_preimage, mem_singleton_iff] using hmem

end MeasurableSpace

namespace MeasureTheory

/-! ### Quasi-ergodic group actions -/

section IsQuasiErgodicSMul

/-- A measure `μ` on `X` is **quasi-ergodic** under a multiplicative action of `G` if `μ` is
`G`-quasi-invariant and every measurable set almost-invariant under every `(g • ·)` is either
`μ`-null or `μ`-conull. -/
class IsQuasiErgodicSMul (G X : Type*) [SMul G X] [MeasurableSpace X] (μ : Measure X) : Prop
    extends IsSMulQuasiInvariant G X μ where
  /-- Every measurable almost-invariant set is null or conull. -/
  aeconst_of_forall_preimage_smul_ae_eq {s : Set X} : MeasurableSet s →
    (∀ g : G, (g • ·) ⁻¹' s =ᵐ[μ] s) → EventuallyEmptyOrUniv s (ae μ)

/-- Definitional characterization of `MeasureTheory.IsQuasiErgodicSMul`. -/
theorem isQuasiErgodicSMul_def (G X : Type*) [SMul G X] [MeasurableSpace X] (μ : Measure X) :
    IsQuasiErgodicSMul G X μ ↔
      IsSMulQuasiInvariant G X μ ∧
        ∀ ⦃s : Set X⦄, MeasurableSet s → (∀ g : G, (g • ·) ⁻¹' s =ᵐ[μ] s) →
          EventuallyEmptyOrUniv s (ae μ) :=
  ⟨fun h ↦ ⟨h.toIsSMulQuasiInvariant, fun _ ↦ h.aeconst_of_forall_preimage_smul_ae_eq⟩,
    fun ⟨_, h2⟩ ↦ ⟨fun hs hinv ↦ h2 hs hinv⟩⟩

/-- Characterization of `MeasureTheory.IsQuasiErgodicSMul`. -/
@[simp, grind =]
theorem isQuasiErgodicSMul_iff (G X : Type*) [SMul G X] [MeasurableSpace X] (μ : Measure X) :
    IsQuasiErgodicSMul G X μ ↔
      IsSMulQuasiInvariant G X μ ∧
        ∀ ⦃s : Set X⦄, MeasurableSet s → (∀ g : G, (g • ·) ⁻¹' s =ᵐ[μ] s) →
          EventuallyEmptyOrUniv s (ae μ) :=
  isQuasiErgodicSMul_def G X μ

/-- Every `ErgodicSMul` action is `IsQuasiErgodicSMul`. -/
instance instIsQuasiErgodicSMulOfErgodicSMul {G X : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) [ErgodicSMul G X μ] : IsQuasiErgodicSMul G X μ where
  aeconst_of_forall_preimage_smul_ae_eq hs hinv :=
    ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hs hinv

/-- `ErgodicSMul G X μ` holds if and only if `μ` is `G`-invariant and `G`-quasi-ergodic. -/
theorem ergodicSMul_iff_smulInvariantMeasure_and_isQuasiErgodicSMul {G X : Type*} [SMul G X]
    [MeasurableSpace X] (μ : Measure X) :
    ErgodicSMul G X μ ↔ SMulInvariantMeasure G X μ ∧ IsQuasiErgodicSMul G X μ :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, hq⟩ ↦ ⟨fun hs hinv ↦ hq.aeconst_of_forall_preimage_smul_ae_eq hs hinv⟩⟩

/-- Transfer of `IsQuasiErgodicSMul` across mutually absolutely continuous measures. -/
theorem IsQuasiErgodicSMul.of_absolutelyContinuous {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ ν : Measure X} [IsQuasiErgodicSMul G X μ] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    IsQuasiErgodicSMul G X ν := by
  have : IsSMulQuasiInvariant G X ν := IsSMulQuasiInvariant.of_absolutelyContinuous hμν hνμ
  refine ⟨fun {s} hs hinv ↦ ?_⟩
  have hae := IsQuasiErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (μ := μ) hs
    fun g ↦ (hinv g).filter_mono hμν.ae_le
  rw [eventuallyEmptyOrUniv_iff] at hae ⊢
  exact hae.imp (fun h ↦ hνμ.ae_le h) (fun h ↦ hνμ.ae_le h)

/-- Weighting a `G`-quasi-ergodic measure by an `AEMeasurable` a.e.-nonzero density preserves
`IsQuasiErgodicSMul`. -/
theorem IsQuasiErgodicSMul.withDensity₀ {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : Measure X} [IsQuasiErgodicSMul G X μ] {w : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) :
    IsQuasiErgodicSMul G X (μ.withDensity w) :=
  IsQuasiErgodicSMul.of_absolutelyContinuous (withDensity_absolutelyContinuous' hw hw0)
    (withDensity_absolutelyContinuous μ w)

/-- Weighting a `G`-quasi-ergodic measure by a measurable a.e.-nonzero density preserves
`IsQuasiErgodicSMul`. -/
theorem IsQuasiErgodicSMul.withDensity {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : Measure X} [IsQuasiErgodicSMul G X μ] {w : X → ℝ≥0∞}
    (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) :
    IsQuasiErgodicSMul G X (μ.withDensity w) :=
  IsQuasiErgodicSMul.withDensity₀ hw.aemeasurable hw0

/-- Null-measurable almost-invariant sets are null or conull under a `G`-quasi-ergodic action. -/
theorem IsQuasiErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq_nullMeasurable {G X : Type*}
    [SMul G X] [MeasurableSpace X] {μ : Measure X} [IsQuasiErgodicSMul G X μ] {s : Set X}
    (hs : NullMeasurableSet s μ) (hinv : ∀ g : G, (g • ·) ⁻¹' s =ᵐ[μ] s) :
    EventuallyEmptyOrUniv s (ae μ) := by
  rcases hs with ⟨t, htm, hst⟩
  refine (IsQuasiErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (μ := μ) htm
    fun g ↦ ?_).congr hst.symm
  have hpre : (g • ·) ⁻¹' t =ᵐ[μ] (g • ·) ⁻¹' s :=
    IsSMulQuasiInvariant.tendsto_smul_ae g hst.symm
  exact (hpre.trans (hinv g)).trans hst

/-- **An almost invariant function under a quasi-ergodic action is almost everywhere constant.** -/
theorem IsQuasiErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ {G X β : Type*} [SMul G X]
    [MeasurableSpace X] {μ : Measure X} [IsQuasiErgodicSMul G X μ] [Nonempty β]
    [MeasurableSpace β] [MeasurableSpace.CountablySeparated β] {f : X → β}
    (hf : NullMeasurable f μ) (hinv : ∀ g : G, f ∘ (g • ·) =ᵐ[μ] f) :
    ∃ b : β, f =ᵐ[μ] Function.const X b :=
  exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦
    eventuallyEmptyOrUniv_iff.mp <|
      IsQuasiErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq_nullMeasurable (G := G) (μ := μ)
        (hf hU) fun g ↦ by rw [← preimage_comp]; exact (hinv g).preimage U

/-- For a countable group acting measurably on `X`, a `G`-quasi-invariant measure is quasi-ergodic
iff every strictly `G`-invariant measurable set is null or conull. -/
theorem isQuasiErgodicSMul_iff_forall_smul_invariant {G X : Type*} [Group G] [Countable G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X}
    [IsSMulQuasiInvariant G X μ] :
    IsQuasiErgodicSMul G X μ ↔
      ∀ t : Set X, MeasurableSet[MeasurableSpace.smulInvariants G X] t →
        EventuallyEmptyOrUniv t (ae μ) := by
  refine ⟨fun h t ht ↦ h.aeconst_of_forall_preimage_smul_ae_eq ht.1
    fun g ↦ (ht.2 g).eventuallyEqSet, fun h ↦ ⟨fun {s} hs hinv ↦ ?_⟩⟩
  obtain ⟨t, ht, ht_inv, hts⟩ := TauCeti.MeasureTheory.exists_smul_invariant_ae_eq hs hinv
  exact (h t ⟨ht, ht_inv⟩).congr hts

end IsQuasiErgodicSMul

/-! ### Separation witnesses for `IsQuasiErgodicSMul` -/

section QuasiErgodicWitnesses

/-- The nontrivial geometric weighted measure on `Multiplicative ℤ` pushed from `intGeomMeasure`
via `Multiplicative.ofAdd` is quasi-ergodic and not invariant. -/
theorem exists_isQuasiErgodicSMul_and_not_ergodicSMul :
    ∃ μ : Measure (Multiplicative ℤ),
      IsFiniteMeasure μ ∧ IsQuasiErgodicSMul (Multiplicative ℤ) (Multiplicative ℤ) μ ∧
        ¬ ErgodicSMul (Multiplicative ℤ) (Multiplicative ℤ) μ := by
  have : Countable (Multiplicative ℤ) := Function.Injective.countable Multiplicative.toAdd.injective
  let e : ℤ ≃ᵐ Multiplicative ℤ :=
    { toFun := Multiplicative.ofAdd, invFun := Multiplicative.toAdd
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_of_countable _,
      measurable_invFun := measurable_of_countable _ }
  let w : Multiplicative ℤ → ℝ≥0∞ := fun x ↦ intGeomWeight (Multiplicative.toAdd x)
  let μ : Measure (Multiplicative ℤ) := (Measure.count : Measure (Multiplicative ℤ)).withDensity w
  have hcount_inv : SMulInvariantMeasure (Multiplicative ℤ) (Multiplicative ℤ) Measure.count :=
    ⟨fun g s hs ↦ by
      rw [← lintegral_indicator_one (hs.preimage (measurable_of_countable _)),
        ← lintegral_indicator_one hs, lintegral_count, lintegral_count]
      exact (Equiv.mulLeft g).tsum_eq (s.indicator 1)⟩
  have hcount_erg : ErgodicSMul (Multiplicative ℤ) (Multiplicative ℤ) Measure.count := by
    refine ⟨fun {s} _ hinv ↦ ?_⟩
    by_cases hne : s.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr ?_))
      refine measure_mono_null (fun y hy ↦ ?_) (measure_empty (μ := Measure.count))
      exfalso
      have hnull : (Measure.count : Measure (Multiplicative ℤ))
          {z | ¬ ((z ∈ ((x₀ * y⁻¹) • ·) ⁻¹' s) ↔ (z ∈ s))} = 0 := ae_iff.mp (hinv (x₀ * y⁻¹))
      have hmem : y ∈ {z | ¬ ((z ∈ ((x₀ * y⁻¹) • ·) ⁻¹' s) ↔ (z ∈ s))} := by
        have h2 : y ∉ s := hy; simpa [smul_eq_mul, mul_assoc, h2] using hx₀
      have hge : (1 : ℝ≥0∞) ≤ (Measure.count : Measure (Multiplicative ℤ))
          {z | ¬ ((z ∈ ((x₀ * y⁻¹) • ·) ⁻¹' s) ↔ (z ∈ s))} :=
        (by simp : (1 : ℝ≥0∞) = Measure.count ({y} : Set (Multiplicative ℤ))).trans_le
          (measure_mono (singleton_subset_iff.mpr hmem))
      rw [hnull] at hge; exact one_ne_zero (le_zero_iff.mp hge)
    · rw [not_nonempty_iff_eq_empty] at hne; subst hne
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (by simp))
  have hqe : IsQuasiErgodicSMul (Multiplicative ℤ) (Multiplicative ℤ) μ :=
    IsQuasiErgodicSMul.withDensity (measurable_of_countable w)
      (ae_of_all _ fun x ↦ intGeomWeight_ne_zero (Multiplicative.toAdd x))
  have hmap_eq : μ = Measure.map e intGeomMeasure := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, intGeomMeasure_def,
      withDensity_apply _ (hs.preimage e.measurable), withDensity_apply _ hs,
      ← lintegral_indicator (hs.preimage e.measurable), ← lintegral_indicator hs,
      lintegral_count, lintegral_count]
    refine (Equiv.tsum_eq e.toEquiv (s.indicator w)).symm.trans (tsum_congr fun n ↦ ?_)
    by_cases hn : Multiplicative.ofAdd n ∈ s <;> simp [w, e, hn]
  have hfin : IsFiniteMeasure μ := by rw [hmap_eq]; infer_instance
  have hnot_inv : ¬ SMulInvariantMeasure (Multiplicative ℤ) (Multiplicative ℤ) μ := by
    intro hinv; apply not_vaddInvariantMeasure_intGeomMeasure
    refine ⟨fun c s hs ↦ ?_⟩
    have hpre := SMulInvariantMeasure.measure_preimage_smul (μ := μ)
      (Multiplicative.ofAdd c) (e.measurableSet_image.mpr hs)
    rw [hmap_eq, Measure.map_apply e.measurable (e.measurableSet_image.mpr hs),
      Measure.map_apply e.measurable
        ((e.measurableSet_image.mpr hs).preimage (measurable_of_countable _))] at hpre
    have h2 : e ⁻¹' ((Multiplicative.ofAdd c • ·) ⁻¹' (e '' s)) = (c +ᵥ ·) ⁻¹' s := by
      ext n; simp [e, smul_eq_mul, vadd_eq_add, ← ofAdd_add]
    rwa [e.preimage_image s, h2] at hpre
  exact ⟨μ, hfin, hqe, fun herg ↦ hnot_inv herg.toSMulInvariantMeasure⟩

/-- On the nontrivial carrier `Bool` with trivial `ℤ`-action (represented via `Multiplicative ℤ`),
the uniform probability measure is quasi-invariant but not quasi-ergodic. -/
theorem exists_isSMulQuasiInvariant_and_not_isQuasiErgodicSMul :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X) (_ : MulAction (Multiplicative ℤ) X)
      (_ : MeasurableConstSMul (Multiplicative ℤ) X) (μ : Measure X),
      IsProbabilityMeasure μ ∧ IsSMulQuasiInvariant (Multiplicative ℤ) X μ ∧
        ¬ IsQuasiErgodicSMul (Multiplicative ℤ) X μ := by
  let _ : MulAction (Multiplicative ℤ) Bool :=
    { smul := fun _ b ↦ b, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : MeasurableConstSMul (Multiplicative ℤ) Bool := ⟨fun _ ↦ measurable_id⟩
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  have hinv : SMulInvariantMeasure (Multiplicative ℤ) Bool μ := ⟨fun _ _ _ ↦ rfl⟩
  have hnot_qe : ¬ IsQuasiErgodicSMul (Multiplicative ℤ) Bool μ := by
    intro hqe
    rcases eventuallyEmptyOrUniv_iff.mp
      (hqe.aeconst_of_forall_preimage_smul_ae_eq (measurableSet_singleton true)
        (fun _ ↦ Filter.EventuallyEqSet.rfl)) with h1 | h2
    · have h0 : μ ({true}ᶜ : Set Bool) = 0 := ae_iff.mp h1
      rw [show μ ({true}ᶜ : Set Bool) = 2⁻¹ by simp [μ]] at h0
      exact ENNReal.inv_ne_zero.mpr (by norm_num) h0
    · have h0 : μ ({true} : Set Bool) = 0 := by simpa [ae_iff] using h2
      rw [show μ ({true} : Set Bool) = 2⁻¹ by simp [μ]] at h0
      exact ENNReal.inv_ne_zero.mpr (by norm_num) h0
  exact ⟨Bool, inferInstance, inferInstance, ‹_›, ‹_›, μ, hprob, inferInstance, hnot_qe⟩

end QuasiErgodicWitnesses

/-! ### Metropolis--Hastings Markov operator -/

section MarkovOperator

section Weights

private noncomputable def symmGroupWeightRaw (G : Type*) [Group G] [Countable G] (g : G) : ℝ :=
  let _ : Encodable G := Encodable.ofCountable G
  (2 : ℝ)⁻¹ ^ (Encodable.encode g + 1) + (2 : ℝ)⁻¹ ^ (Encodable.encode g⁻¹ + 1)

private noncomputable def symmGroupWeight (G : Type*) [Group G] [Countable G] (g : G) : ℝ :=
  (∑' h : G, symmGroupWeightRaw G h)⁻¹ * symmGroupWeightRaw G g

section WeightsLemmas

variable {G : Type*} [Group G] [Countable G]

private lemma symmGroupWeightRaw_pos (g : G) : 0 < symmGroupWeightRaw G g := by
  dsimp only [symmGroupWeightRaw]; positivity

private lemma symmGroupWeightRaw_inv (g : G) :
    symmGroupWeightRaw G g⁻¹ = symmGroupWeightRaw G g := by
  dsimp only [symmGroupWeightRaw]; rw [inv_inv, add_comm]

private lemma summable_symmGroupWeightRaw : Summable (symmGroupWeightRaw G) := by
  let _ : Encodable G := Encodable.ofCountable G
  have h0 : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) := by
    have hgeom : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) = fun n : ℕ ↦ (2 : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ n := by
      ext n; rw [pow_succ']
    rw [hgeom]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h1 : Summable (fun g : G ↦ (2 : ℝ)⁻¹ ^ (Encodable.encode g + 1)) :=
    h0.comp_injective Encodable.encode_injective
  exact h1.add (h1.comp_injective inv_injective)

private lemma tsum_symmGroupWeightRaw_pos : 0 < ∑' g : G, symmGroupWeightRaw G g :=
  summable_symmGroupWeightRaw.tsum_pos (fun g ↦ (symmGroupWeightRaw_pos g).le) 1
    (symmGroupWeightRaw_pos 1)

private lemma symmGroupWeight_pos (g : G) : 0 < symmGroupWeight G g :=
  mul_pos (inv_pos.mpr tsum_symmGroupWeightRaw_pos) (symmGroupWeightRaw_pos g)

private lemma symmGroupWeight_inv (g : G) : symmGroupWeight G g⁻¹ = symmGroupWeight G g := by
  dsimp only [symmGroupWeight]; rw [symmGroupWeightRaw_inv]

private lemma summable_symmGroupWeight : Summable (symmGroupWeight G) :=
  summable_symmGroupWeightRaw.mul_left _

private lemma tsum_symmGroupWeight : ∑' g : G, symmGroupWeight G g = 1 := by
  dsimp only [symmGroupWeight]
  rw [tsum_mul_left, inv_mul_cancel₀ tsum_symmGroupWeightRaw_pos.ne']

end WeightsLemmas

end Weights

section Accept

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

private noncomputable def mhAccept (ν : Measure X) (g : G) (x : X) : ℝ :=
  min 1 (smulRNCocycle ν g x).toReal

private lemma measurable_mhAccept (ν : Measure X) (g : G) : Measurable (mhAccept (G := G) ν g) :=
  measurable_const.min (measurable_smulRNCocycle ν g).ennreal_toReal

private lemma mhAccept_nonneg (ν : Measure X) (g : G) (x : X) : 0 ≤ mhAccept (G := G) ν g x :=
  le_min zero_le_one ENNReal.toReal_nonneg

private lemma mhAccept_le_one (ν : Measure X) (g : G) (x : X) : mhAccept (G := G) ν g x ≤ 1 :=
  min_le_left _ _

private lemma hasCocycle_rnCocycle_ae_eq {ν η : Measure X} [IsProbabilityMeasure η]
    (hcoc : ∀ g : G, Measure.map (g⁻¹ • ·) η = η.withDensity (smulRNCocycle ν g)) (g : G) :
    smulRNCocycle η g =ᵐ[η] smulRNCocycle ν g := by
  rw [smulRNCocycle_def, hcoc g]
  exact Measure.rnDeriv_withDensity η (measurable_smulRNCocycle ν g)

/-- Any probability measure `η` whose pushforwards under `(g⁻¹ • ·)` are given by `withDensity`
against `smulRNCocycle ν g` is `G`-quasi-invariant. -/
lemma hasCocycle_isQuasiInvariant [MeasurableConstSMul G X] {ν η : Measure X}
    (hcoc : ∀ g : G, Measure.map (g⁻¹ • ·) η = η.withDensity (smulRNCocycle ν g)) :
    IsSMulQuasiInvariant G X η := by
  rw [isSMulQuasiInvariant_iff_forall_map_smul_absolutelyContinuous]
  intro g; have h := hcoc g⁻¹; rw [inv_inv] at h; rw [h]
  exact withDensity_absolutelyContinuous η (smulRNCocycle ν g⁻¹)

private lemma hasCocycle_mhAccept_detailedBalance [MeasurableConstSMul G X] {ν η : Measure X}
    [IsProbabilityMeasure η]
    (hcoc : ∀ g : G, Measure.map (g⁻¹ • ·) η = η.withDensity (smulRNCocycle ν g)) (g : G) :
    (fun y ↦ (smulRNCocycle ν g⁻¹ y).toReal * mhAccept (G := G) ν g (g⁻¹ • y)) =ᵐ[η]
      mhAccept (G := G) ν g⁻¹ := by
  have : IsSMulQuasiInvariant G X η := hasCocycle_isQuasiInvariant hcoc
  have h1_shift := IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹ (hasCocycle_rnCocycle_ae_eq hcoc g)
  have hinv := smulRNCocycle_inv_mul_ae (G := G) η g⁻¹; rw [inv_inv] at hinv
  filter_upwards [hasCocycle_rnCocycle_ae_eq hcoc g⁻¹, h1_shift, hinv] with y hy2 hy1 hyinv
  have hmul : smulRNCocycle ν g (g⁻¹ • y) * smulRNCocycle ν g⁻¹ y = 1 := by
    rw [← hy1, ← hy2]; exact hyinv
  have hreal_mul : (smulRNCocycle ν g (g⁻¹ • y)).toReal * (smulRNCocycle ν g⁻¹ y).toReal = 1 := by
    rw [← ENNReal.toReal_mul, hmul, ENNReal.toReal_one]
  dsimp only [mhAccept]
  rw [mul_min_of_nonneg _ _ ENNReal.toReal_nonneg, mul_one, mul_comm, hreal_mul, min_comm]

private lemma hasCocycle_integral_mhAccept_mul_smul [MeasurableConstSMul G X] {ν η : Measure X}
    [IsProbabilityMeasure η]
    (hcoc : ∀ g : G, Measure.map (g⁻¹ • ·) η = η.withDensity (smulRNCocycle ν g))
    (f₁ f₂ : X → ℝ) (g : G) :
    ∫ x, mhAccept (G := G) ν g x * f₁ (g • x) * f₂ x ∂η =
      ∫ y, mhAccept (G := G) ν g⁻¹ y * f₁ y * f₂ (g⁻¹ • y) ∂η := by
  have : IsSMulQuasiInvariant G X η := hasCocycle_isQuasiInvariant hcoc
  let ψ : X → ℝ := fun y ↦ mhAccept (G := G) ν g (g⁻¹ • y) * f₁ y * f₂ (g⁻¹ • y)
  rw [show (fun x ↦ mhAccept (G := G) ν g x * f₁ (g • x) * f₂ x) = fun x ↦ ψ (g • x) by
    ext x; simp [ψ, inv_smul_smul], integral_comp_smul_eq_nnreal_smul η ψ g]
  refine integral_congr_ae ?_
  filter_upwards [hasCocycle_mhAccept_detailedBalance hcoc g,
    hasCocycle_rnCocycle_ae_eq hcoc g⁻¹] with y hydb hycoc
  simp only [ψ, smul_eq_mul, smulNNRNCocycle_apply, hycoc, ENNReal.coe_toNNReal_eq_toReal]
  calc (smulRNCocycle ν g⁻¹ y).toReal * (mhAccept (G := G) ν g (g⁻¹ • y) * f₁ y * f₂ (g⁻¹ • y))
      = ((smulRNCocycle ν g⁻¹ y).toReal * mhAccept (G := G) ν g (g⁻¹ • y)) *
          f₁ y * f₂ (g⁻¹ • y) := by ring
    _ = mhAccept (G := G) ν g⁻¹ y * f₁ y * f₂ (g⁻¹ • y) := by rw [hydb]

private lemma hasCocycle_lintegral_mhAccept_sq [MeasurableConstSMul G X] {ν : Measure X}
    [IsProbabilityMeasure ν] [IsSMulQuasiInvariant G X ν] {f : X → ℝ} (hf : MemLp f 2 ν) (g : G) :
    ∫⁻ x, ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 ∂ν =
      ∫⁻ y, ENNReal.ofReal (mhAccept (G := G) ν g⁻¹ y) * ‖f y‖ₑ ^ 2 ∂ν := by
  let ψ : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (mhAccept (G := G) ν g (g⁻¹ • y)) * ‖f y‖ₑ ^ 2
  have hψm : AEMeasurable ψ ν :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_mhAccept (G := G) ν g).comp (measurable_const_smul g⁻¹))).aemeasurable.mul
      (hf.aestronglyMeasurable.eNorm.pow_const 2)
  rw [show (fun x ↦ ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2) =
      fun x ↦ ψ (g • x) by ext x; simp [ψ, inv_smul_smul], lintegral_comp_smul₀ ν hψm g]
  refine lintegral_congr_ae ?_
  filter_upwards [hasCocycle_mhAccept_detailedBalance (fun h ↦ (withDensity_smulRNCocycle ν h).symm)
    g, smulRNCocycle_lt_top_ae (G := G) ν g⁻¹] with y hydb hlt
  dsimp only [ψ]
  rw [← mul_assoc, ← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hydb]

end Accept

section Step

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]

/-- Pointwise Metropolis--Hastings Markov operator on functions `X → ℝ`. -/
noncomputable def mhStep (ν : Measure X) (f : X → ℝ) (x : X) : ℝ :=
  ∑' g : G, symmGroupWeight G g *
    (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)

private lemma mhStep_term_abs_le (ν : Measure X) {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (g : G) (x : X) :
    |symmGroupWeight G g *
      (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)| ≤
      symmGroupWeight G g * C := by
  have hp := (symmGroupWeight_pos g).le
  have ha0 := mhAccept_nonneg (G := G) ν g x
  have ha1 : 0 ≤ 1 - mhAccept (G := G) ν g x := sub_nonneg.mpr (mhAccept_le_one ν g x)
  rw [abs_mul, abs_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ?_ hp
  calc _ ≤ |mhAccept (G := G) ν g x * f (g • x)| + |(1 - mhAccept (G := G) ν g x) * f x| :=
        abs_add_le _ _
    _ = mhAccept (G := G) ν g x * |f (g • x)| + (1 - mhAccept (G := G) ν g x) * |f x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg ha1]
    _ ≤ mhAccept (G := G) ν g x * C + (1 - mhAccept (G := G) ν g x) * C :=
        add_le_add (mul_le_mul_of_nonneg_left (hf _) ha0) (mul_le_mul_of_nonneg_left (hf _) ha1)
    _ = C := by ring

/-- Uniform supremum bound for a single step of `mhStep`. -/
lemma abs_mhStep_le (ν : Measure X) {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (x : X) : |mhStep (G := G) ν f x| ≤ C := by
  have hsum_bound := summable_symmGroupWeight (G := G).mul_right C
  have hterm : ∀ g : G, ‖symmGroupWeight G g *
      (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)‖ ≤
      symmGroupWeight G g * C := fun g ↦ by
    simpa only [Real.norm_eq_abs] using mhStep_term_abs_le ν hf g x
  have hs := hsum_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hle := (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hterm hs hsum_bound)
  rw [tsum_mul_right, tsum_symmGroupWeight, one_mul, Real.norm_eq_abs] at hle; exact hle

/-- Uniform supremum bound for iterates of `mhStep`. -/
lemma mhStep_iterate_abs_le (ν : Measure X) {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : ∀ (k : ℕ) (x : X), |(mhStep (G := G) ν)^[k] f x| ≤ C
  | 0, x => hf x
  | k + 1, x => by
      rw [Function.iterate_succ_apply']
      exact abs_mhStep_le ν (mhStep_iterate_abs_le ν hf k) x

private lemma mhStep_of_smul_invariant (ν : Measure X) {f : X → ℝ}
    (hinv : ∀ (g : G) (x : X), f (g • x) = f x) (x : X) :
    mhStep (G := G) ν f x = f x := by
  dsimp only [mhStep]
  have hpt : (fun g : G ↦ symmGroupWeight G g *
      (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)) =
      fun g : G ↦ symmGroupWeight G g * f x := by funext g; rw [hinv g x]; ring
  rw [hpt, tsum_mul_right, tsum_symmGroupWeight, one_mul]

private lemma mhStep_ae_congr {ν : Measure X} [IsSMulQuasiInvariant G X ν]
    {f₁ f₂ : X → ℝ} (h : f₁ =ᵐ[ν] f₂) :
    mhStep (G := G) ν f₁ =ᵐ[ν] mhStep (G := G) ν f₂ := by
  filter_upwards [h, ae_all_iff.mpr fun g : G ↦ IsSMulQuasiInvariant.tendsto_smul_ae g h] with
    x hx hgx
  dsimp only [mhStep]; exact tsum_congr fun g ↦ by rw [hx, hgx g]

/-- Cesàro average of iterates of the Metropolis--Hastings operator applied to the indicator of
`A`. -/
noncomputable def mhCesaro (ν : Measure X) (A : Set X) (n : ℕ) (x : X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (mhStep (G := G) ν)^[k] (A.indicator fun _ ↦ (1 : ℝ)) x

/-- Definitional expansion of `mhCesaro`. -/
theorem mhCesaro_def (ν : Measure X) (A : Set X) (n : ℕ) (x : X) :
    mhCesaro (G := G) ν A n x =
      (n : ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, (mhStep (G := G) ν)^[k] (A.indicator fun _ ↦ (1 : ℝ)) x := by
  rw [mhCesaro]

@[simp, grind =]
theorem mhCesaro_apply (ν : Measure X) (A : Set X) (n : ℕ) (x : X) :
    mhCesaro (G := G) ν A n x =
      (n : ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, (mhStep (G := G) ν)^[k] (A.indicator fun _ ↦ (1 : ℝ)) x := by
  rw [mhCesaro]

/-- Pointwise bound `|mhCesaro ν A n x| ≤ 1` for the Metropolis--Hastings Cesàro averages of an
indicator. -/
lemma abs_mhCesaro_le_one (ν : Measure X) (A : Set X) (n : ℕ) (x : X) :
    |mhCesaro (G := G) ν A n x| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mhCesaro]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hind : ∀ y, |A.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := fun y ↦ by
      by_cases hy : y ∈ A <;> simp [hy]
    rw [mhCesaro, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          |(mhStep (G := G) ν)^[k] (A.indicator fun _ ↦ (1 : ℝ)) x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ mhStep_iterate_abs_le ν hind k x)
            (inv_nonneg.mpr hn_pos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hn_pos.ne']

variable [MeasurableConstSMul G X]

/-- Measurability of `mhStep ν f` for a measurable function `f`. -/
lemma measurable_mhStep (ν : Measure X) {f : X → ℝ} (hf : Measurable f) :
    Measurable (mhStep (G := G) ν f) := by
  refine Measurable.tsum fun g ↦ measurable_const.mul ?_
  have ha := measurable_mhAccept (G := G) ν g
  exact (ha.mul (hf.comp (measurable_const_smul g))).add ((measurable_const.sub ha).mul hf)

/-- Measurability of iterates `(mhStep ν)^[k] f` for a measurable function `f`. -/
lemma measurable_mhStep_iterate (ν : Measure X) {f : X → ℝ} (hf : Measurable f) :
    ∀ k : ℕ, Measurable ((mhStep (G := G) ν)^[k] f)
  | 0 => hf
  | k + 1 => by
      rw [Function.iterate_succ']
      exact measurable_mhStep ν (measurable_mhStep_iterate ν hf k)

/-- Measurability of `mhCesaro ν A n` for a measurable set `A`. -/
lemma measurable_mhCesaro (ν : Measure X) {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (mhCesaro (G := G) ν A n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun k _ ↦
    measurable_mhStep_iterate ν (measurable_const.indicator hA) k)

private lemma integrable_bounded {α : Type*} [MeasurableSpace α] {η : Measure α}
    [IsProbabilityMeasure η] {u : α → ℝ} (hu : Measurable u) {C : ℝ} (hC : ∀ x, |u x| ≤ C) :
    Integrable u η :=
  Integrable.of_bound hu.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-- Self-adjointness of `mhStep` on bounded measurable functions under any probability measure `η`
with cocycle `smulRNCocycle ν`. -/
lemma hasCocycle_integral_mhStep_mul {ν η : Measure X} [IsProbabilityMeasure η]
    (hcoc : ∀ g : G, Measure.map (g⁻¹ • ·) η = η.withDensity (smulRNCocycle ν g))
    {f₁ f₂ : X → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ x, |f₁ x| ≤ C₁) (hC₂ : ∀ x, |f₂ x| ≤ C₂) :
    ∫ x, mhStep (G := G) ν f₁ x * f₂ x ∂η = ∫ x, f₁ x * mhStep (G := G) ν f₂ x ∂η := by
  have hsplit : ∀ {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
      {Cu Cv : ℝ} (hCu0 : 0 ≤ Cu) (hCu : ∀ x, |u x| ≤ Cu) (hCv : ∀ x, |v x| ≤ Cv),
      ∫ x, mhStep (G := G) ν u x * v x ∂η =
        (∑' g : G, symmGroupWeight G g * ∫ x, mhAccept (G := G) ν g x * u (g • x) * v x ∂η) +
        (∑' g : G, symmGroupWeight G g * ∫ x, (1 - mhAccept (G := G) ν g x) * u x * v x ∂η) := by
    intro u v hu hv Cu Cv hCu0 hCu hCv
    let F : G → X → ℝ := fun g x ↦ symmGroupWeight G g *
      (mhAccept (G := G) ν g x * u (g • x) + (1 - mhAccept (G := G) ν g x) * u x) * v x
    have hFb : ∀ g x, |F g x| ≤ symmGroupWeight G g * (Cu * Cv) := fun g x ↦ by
      rw [abs_mul]
      exact (mul_le_mul (mhStep_term_abs_le ν hCu g x) (hCv x) (abs_nonneg _)
        (mul_nonneg (symmGroupWeight_pos g).le hCu0)).trans_eq (by ring)
    have hF_int : ∀ g, Integrable (F g) η := fun g ↦
      integrable_bounded ((measurable_const.mul (((measurable_mhAccept (G := G) ν g).mul
        (hu.comp (measurable_const_smul g))).add
        ((measurable_const.sub (measurable_mhAccept (G := G) ν g)).mul hu))).mul hv) (hFb g)
    have hF_sum : Summable (fun g : G ↦ ∫ x, ‖F g x‖ ∂η) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun g ↦ (integral_mono (hF_int g).norm (integrable_const _) (fun x ↦ hFb g x)).trans_eq
          (by simp))
        (summable_symmGroupWeight.mul_right (Cu * Cv))
    rw [show (fun x ↦ mhStep (G := G) ν u x * v x) = fun x ↦ ∑' g : G, F g x by
      ext x; simp only [mhStep, F, tsum_mul_right],
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have h1b : ∀ g x, |mhAccept (G := G) ν g x * u (g • x) * v x| ≤ Cu * Cv := fun g x ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (mhAccept_nonneg ν g x)]
      exact (mul_le_mul (mul_le_mul (mhAccept_le_one ν g x) (hCu _) (abs_nonneg _) zero_le_one)
        (hCv _) (abs_nonneg _) (mul_nonneg zero_le_one hCu0)).trans_eq (by ring)
    have h2b : ∀ g x, |(1 - mhAccept (G := G) ν g x) * u x * v x| ≤ Cu * Cv := fun g x ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (mhAccept_le_one ν g x))]
      exact (mul_le_mul (mul_le_mul (by linarith [mhAccept_nonneg ν g x]) (hCu _) (abs_nonneg _)
        zero_le_one) (hCv _) (abs_nonneg _) (mul_nonneg zero_le_one hCu0)).trans_eq (by ring)
    have h1i : ∀ g, Integrable (fun x ↦ mhAccept (G := G) ν g x * u (g • x) * v x) η := fun g ↦
      integrable_bounded (((measurable_mhAccept (G := G) ν g).mul
        (hu.comp (measurable_const_smul g))).mul hv) (h1b g)
    have h2i : ∀ g, Integrable (fun x ↦ (1 - mhAccept (G := G) ν g x) * u x * v x) η := fun g ↦
      integrable_bounded (((measurable_const.sub (measurable_mhAccept (G := G) ν g)).mul
        hu).mul hv) (h2b g)
    have hterm : ∀ g, ∫ x, F g x ∂η =
        symmGroupWeight G g * (∫ x, mhAccept (G := G) ν g x * u (g • x) * v x ∂η) +
        symmGroupWeight G g * (∫ x, (1 - mhAccept (G := G) ν g x) * u x * v x ∂η) := fun g ↦ by
      rw [show F g = fun x ↦ symmGroupWeight G g * (mhAccept (G := G) ν g x * u (g • x) * v x +
          (1 - mhAccept (G := G) ν g x) * u x * v x) by ext x; dsimp [F]; ring,
        integral_const_mul, integral_add (h1i g) (h2i g), mul_add]
    simp_rw [hterm]
    refine Summable.tsum_add
      (Summable.of_norm_bounded (summable_symmGroupWeight.mul_right (Cu * Cv)) fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symmGroupWeight_pos g).le]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
            ((integral_mono (h1i g).norm (integrable_const _) (h1b g)).trans_eq (by simp)))
          (symmGroupWeight_pos g).le)
      (Summable.of_norm_bounded (summable_symmGroupWeight.mul_right (Cu * Cv)) fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symmGroupWeight_pos g).le]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
            ((integral_mono (h2i g).norm (integrable_const _) (h2b g)).trans_eq (by simp)))
          (symmGroupWeight_pos g).le)
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (f₁ x) _),
    hsplit hf₁ hf₂ hC₁0 hC₁ hC₂, hsplit hf₂ hf₁ hC₂0 hC₂ hC₁]
  congr 1
  · refine ((Equiv.inv G).tsum_eq _).symm.trans (tsum_congr fun g ↦ ?_)
    change symmGroupWeight G g⁻¹ * ∫ x, mhAccept (G := G) ν g⁻¹ x * f₁ (g⁻¹ • x) * f₂ x ∂η = _
    rw [symmGroupWeight_inv, hasCocycle_integral_mhAccept_mul_smul hcoc f₁ f₂ g⁻¹, inv_inv]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  · exact tsum_congr fun g ↦ congrArg _ (integral_congr_ae (Eventually.of_forall fun x ↦ by ring))

/-- Iterated self-adjointness of `mhStep` against strictly `G`-invariant indicators. -/
lemma hasCocycle_integral_mhStep_iterate_mul_invariant {ν η : Measure X}
    [IsProbabilityMeasure η]
    (hcoc : ∀ g : G, Measure.map (g⁻¹ • ·) η = η.withDensity (smulRNCocycle ν g))
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |f x| ≤ C)
    {B : Set X} (hB : MeasurableSet[MeasurableSpace.smulInvariants G X] B) :
    ∀ k : ℕ, ∫ x, (mhStep (G := G) ν)^[k] f x * B.indicator (fun _ ↦ (1 : ℝ)) x ∂η =
      ∫ x, f x * B.indicator (fun _ ↦ (1 : ℝ)) x ∂η
  | 0 => rfl
  | k + 1 => by
      let χB : X → ℝ := B.indicator fun _ ↦ (1 : ℝ)
      have hχB_inv : ∀ (g : G) (x : X), χB (g • x) = χB x := fun g x ↦ by
        have hiff : g • x ∈ B ↔ x ∈ B := by
          change x ∈ (g • ·) ⁻¹' B ↔ x ∈ B; rw [hB.2 g]
        by_cases hx : x ∈ B <;> simp [χB, hiff, hx]
      rw [Function.iterate_succ_apply']
      calc ∫ x, mhStep (G := G) ν ((mhStep (G := G) ν)^[k] f) x * χB x ∂η
          = ∫ x, (mhStep (G := G) ν)^[k] f x * mhStep (G := G) ν χB x ∂η :=
            hasCocycle_integral_mhStep_mul hcoc (measurable_mhStep_iterate ν hf k)
              (measurable_const.indicator hB.1) hC0 zero_le_one (mhStep_iterate_abs_le ν hC k)
              (fun x ↦ by by_cases hx : x ∈ B <;> simp [χB, hx])
        _ = ∫ x, (mhStep (G := G) ν)^[k] f x * χB x ∂η := by
            rw [show mhStep (G := G) ν χB = χB from funext (mhStep_of_smul_invariant ν hχB_inv)]
        _ = ∫ x, f x * χB x ∂η :=
            hasCocycle_integral_mhStep_iterate_mul_invariant hcoc hf hC0 hC hB k

private lemma hasCocycle_lintegral_tsum_majorant {ν : Measure X} [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∫⁻ x, ∑' g : G, ENNReal.ofReal (symmGroupWeight G g) *
        (ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 +
          ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2) ∂ν =
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have hf2m : AEMeasurable (fun x ↦ ‖f x‖ₑ ^ 2) ν := hf.aestronglyMeasurable.eNorm.pow_const 2
  have h1m : ∀ g : G,
      AEMeasurable (fun x ↦ ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2) ν :=
    fun g ↦ (ENNReal.measurable_ofReal.comp (measurable_mhAccept (G := G) ν g)).aemeasurable.mul
      ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (IsSMulQuasiInvariant.quasiMeasurePreserving_smul ν g)).eNorm.pow_const 2)
  have h2m : ∀ g : G,
      AEMeasurable (fun x ↦ ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2) ν :=
    fun g ↦ (ENNReal.measurable_ofReal.comp
      (measurable_const.sub (measurable_mhAccept (G := G) ν g))).aemeasurable.mul hf2m
  have hsum_m : ∀ g : G, AEMeasurable (fun x ↦ ENNReal.ofReal (symmGroupWeight G g) *
      (ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 +
        ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2)) ν := fun g ↦
    aemeasurable_const.mul ((h1m g).add (h2m g))
  rw [lintegral_tsum hsum_m]
  have hterm : ∀ g : G,
      ∫⁻ x, ENNReal.ofReal (symmGroupWeight G g) *
          (ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 +
            ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2) ∂ν =
        ENNReal.ofReal (symmGroupWeight G g) *
          (∫⁻ x, ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 ∂ν) +
        ENNReal.ofReal (symmGroupWeight G g) *
          (∫⁻ x, ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2 ∂ν) := fun g ↦ by
    have h12m : AEMeasurable (fun x ↦ ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 +
        ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2) ν := (h1m g).add (h2m g)
    rw [lintegral_const_mul'' _ h12m, lintegral_add_left' (h1m g), mul_add]
  simp_rw [hterm, tsum_add]
  have hinv_sum :
      (∑' g : G, ENNReal.ofReal (symmGroupWeight G g) *
          ∫⁻ x, ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 ∂ν) =
      ∑' g : G, ENNReal.ofReal (symmGroupWeight G g) *
          ∫⁻ y, ENNReal.ofReal (mhAccept (G := G) ν g y) * ‖f y‖ₑ ^ 2 ∂ν := by
    refine ((Equiv.inv G).tsum_eq _).symm.trans (tsum_congr fun g ↦ ?_)
    change ENNReal.ofReal (symmGroupWeight G g⁻¹) *
        ∫⁻ x, ENNReal.ofReal (mhAccept (G := G) ν g⁻¹ x) * ‖f (g⁻¹ • x)‖ₑ ^ 2 ∂ν = _
    rw [symmGroupWeight_inv, hasCocycle_lintegral_mhAccept_sq hf g⁻¹, inv_inv]
  rw [hinv_sum, ← tsum_add]
  have hmerge : ∀ g : G,
      ENNReal.ofReal (symmGroupWeight G g) *
          (∫⁻ y, ENNReal.ofReal (mhAccept (G := G) ν g y) * ‖f y‖ₑ ^ 2 ∂ν) +
      ENNReal.ofReal (symmGroupWeight G g) *
          (∫⁻ x, ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2 ∂ν) =
      ENNReal.ofReal (symmGroupWeight G g) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := fun g ↦ by
    have hma : AEMeasurable (fun x ↦ ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2) ν :=
      (ENNReal.measurable_ofReal.comp (measurable_mhAccept (G := G) ν g)).aemeasurable.mul hf2m
    rw [← mul_add, ← lintegral_add_left' hma]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [← add_mul, ← ENNReal.ofReal_add (mhAccept_nonneg ν g x)
      (sub_nonneg.mpr (mhAccept_le_one ν g x)), add_sub_cancel, ENNReal.ofReal_one, one_mul]
  simp_rw [hmerge, ENNReal.tsum_mul_right,
    ← ENNReal.ofReal_tsum_of_nonneg (fun g ↦ (symmGroupWeight_pos g).le)
      summable_symmGroupWeight, tsum_symmGroupWeight, ENNReal.ofReal_one, one_mul]

private lemma hasCocycle_lintegral_mhStep_sq_le {ν : Measure X} [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∫⁻ x, ‖mhStep (G := G) ν f x‖ₑ ^ 2 ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  refine (lintegral_mono fun x ↦ ?_).trans_eq (hasCocycle_lintegral_tsum_majorant (G := G) hf)
  let u : G → ℝ := fun g ↦
    mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x
  by_cases hsu : Summable (fun g : G ↦ symmGroupWeight G g * u g)
  · have hconv_g : ∀ g : G, ‖u g‖ₑ ^ 2 ≤
        ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 +
          ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2 := fun g ↦ by
      have ha0 := mhAccept_nonneg (G := G) ν g x
      have ha1 : 0 ≤ 1 - mhAccept (G := G) ν g x := sub_nonneg.mpr (mhAccept_le_one ν g x)
      have hof := ENNReal.ofReal_le_ofReal (show (u g) ^ 2 ≤
          mhAccept (G := G) ν g x * (f (g • x)) ^ 2 + (1 - mhAccept (G := G) ν g x) * (f x) ^ 2
          by dsimp only [u]; nlinarith [sq_nonneg (f (g • x) - f x), mul_nonneg ha0 ha1])
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul ha1] at hof
      simpa only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using hof
    refine le_trans ?_ (tsum_le_tsum (fun g ↦ mul_le_mul_right (hconv_g g) _))
    rcases eq_top_or_lt_top (∑' g : G, ENNReal.ofReal (symmGroupWeight G g) * ‖u g‖ₑ ^ 2) with
      htop | hlt
    · rw [htop]; exact le_top
    · have hsum_u2 : Summable (fun g : G ↦ symmGroupWeight G g * (u g) ^ 2) := by
        have hnn : ∀ g, ENNReal.ofReal (symmGroupWeight G g * (u g) ^ 2) =
            ENNReal.ofReal (symmGroupWeight G g) * ‖u g‖ₑ ^ 2 := fun g ↦ by
          rw [ENNReal.ofReal_mul (symmGroupWeight_pos g).le, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        exact (ENNReal.summable_toReal (by simp_rw [hnn]; exact hlt.ne)).congr fun g ↦
          ENNReal.toReal_ofReal (mul_nonneg (symmGroupWeight_pos g).le (sq_nonneg _))
      let t : ℝ := mhStep (G := G) ν f x
      have hnn : 0 ≤ ∑' g : G, symmGroupWeight G g * (u g - t) ^ 2 :=
        tsum_nonneg fun g ↦ mul_nonneg (symmGroupWeight_pos g).le (sq_nonneg _)
      have htsum_eq : ∑' g : G, symmGroupWeight G g * (u g - t) ^ 2 =
          (∑' g : G, symmGroupWeight G g * (u g) ^ 2) - t ^ 2 := by
        rw [show (fun g : G ↦ symmGroupWeight G g * (u g - t) ^ 2) =
            fun g ↦ (symmGroupWeight G g * (u g) ^ 2 - 2 * t * (symmGroupWeight G g * u g)) +
              symmGroupWeight G g * t ^ 2 by funext g; ring,
          Summable.tsum_add (hsum_u2.sub (hsu.mul_left (2 * t)))
            (summable_symmGroupWeight.mul_right (t ^ 2)),
          Summable.tsum_sub hsum_u2 (hsu.mul_left (2 * t)),
          tsum_mul_left, tsum_mul_right, tsum_symmGroupWeight, one_mul]
        change (∑' g, symmGroupWeight G g * (u g) ^ 2) - 2 * t * t + t ^ 2 = _; ring
      have hof := ENNReal.ofReal_le_ofReal (show t ^ 2 ≤ ∑' g : G, symmGroupWeight G g * (u g) ^ 2
        by linarith)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun g ↦ mul_nonneg (symmGroupWeight_pos g).le
        (sq_nonneg _)) hsum_u2] at hof
      simpa only [t, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
        ENNReal.ofReal_mul (symmGroupWeight_pos _).le] using hof
  · have h0 : mhStep (G := G) ν f x = 0 := tsum_eq_zero_of_not_summable hsu
    simp [h0]

private lemma mhStep_memLp {ν : Measure X} [IsProbabilityMeasure ν] [IsSMulQuasiInvariant G X ν]
    {f : X → ℝ} (hf : MemLp f 2 ν) : MemLp (mhStep (G := G) ν f) 2 ν := by
  have hmeas : AEStronglyMeasurable (mhStep (G := G) ν f) ν :=
    (AEMeasurable.tsum fun g ↦ (aestronglyMeasurable_const.mul
      (((measurable_mhAccept (G := G) ν g).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (IsSMulQuasiInvariant.quasiMeasurePreserving_smul ν g))).add
        ((measurable_const.sub (measurable_mhAccept (G := G) ν g)).aestronglyMeasurable.mul
          hf.aestronglyMeasurable))).aemeasurable).aestronglyMeasurable
  have hlt : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν < ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hf.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h
  have hlt' : ∫⁻ x, ‖mhStep (G := G) ν f x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
    simpa only [ENNReal.rpow_two] using
      (hasCocycle_lintegral_mhStep_sq_le (G := G) hf).trans_lt hlt
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt'.ne

private lemma mhStep_eLpNorm_le {ν : Measure X} [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] {f : X → ℝ} (hf : MemLp f 2 ν) :
    eLpNorm (mhStep (G := G) ν f) 2 ν ≤ eLpNorm f 2 ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (mhStep_memLp (G := G) hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow
    (by simpa only [ENNReal.rpow_two] using hasCocycle_lintegral_mhStep_sq_le (G := G) hf)
    (by positivity)

private lemma mhStep_ae_summable {ν : Measure X} [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∀ᵐ x ∂ν, Summable (fun g : G ↦ symmGroupWeight G g *
      (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)) := by
  have hterm_le : ∀ g x, ‖symmGroupWeight G g *
      (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)‖ₑ ≤
      ENNReal.ofReal (symmGroupWeight G g) + ENNReal.ofReal (symmGroupWeight G g) *
        (ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 +
          ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2) := fun g x ↦ by
    have hp := (symmGroupWeight_pos g).le
    have ha0 := mhAccept_nonneg (G := G) ν g x
    have ha1 : 0 ≤ 1 - mhAccept (G := G) ν g x := sub_nonneg.mpr (mhAccept_le_one ν g x)
    set u := mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x
    have h1 : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have h2 : u ^ 2 ≤ mhAccept (G := G) ν g x * (f (g • x)) ^ 2 +
        (1 - mhAccept (G := G) ν g x) * (f x) ^ 2 := by
      dsimp only [u]; nlinarith [sq_nonneg (f (g • x) - f x), mul_nonneg ha0 ha1]
    have hof := ENNReal.ofReal_le_ofReal (show |symmGroupWeight G g * u| ≤ symmGroupWeight G g +
        symmGroupWeight G g * (mhAccept (G := G) ν g x * (f (g • x)) ^ 2 +
          (1 - mhAccept (G := G) ν g x) * (f x) ^ 2) by
      rw [abs_mul, abs_of_nonneg hp]
      nlinarith [mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 1)) hp])
    rw [ENNReal.ofReal_add hp (by positivity), ENNReal.ofReal_mul hp,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul ha1] at hof
    simpa only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using hof
  have hf2_lt : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν < ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hf.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h
  have htsum_lt : ∫⁻ x, ∑' g : G, ‖symmGroupWeight G g *
      (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)‖ₑ ∂ν < ⊤ := by
    have hc1 : ∑' g : G, ENNReal.ofReal (symmGroupWeight G g) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun g ↦ (symmGroupWeight_pos g).le)
        summable_symmGroupWeight, tsum_symmGroupWeight, ENNReal.ofReal_one]
    calc _ ≤ ∫⁻ x, (1 + ∑' g : G, ENNReal.ofReal (symmGroupWeight G g) *
          (ENNReal.ofReal (mhAccept (G := G) ν g x) * ‖f (g • x)‖ₑ ^ 2 +
            ENNReal.ofReal (1 - mhAccept (G := G) ν g x) * ‖f x‖ₑ ^ 2)) ∂ν :=
          lintegral_mono fun x ↦
            (tsum_le_tsum fun g ↦ hterm_le g x).trans_eq (by rw [tsum_add, hc1])
      _ = 1 + ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
          rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one,
            hasCocycle_lintegral_tsum_majorant (G := G) hf]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hf2_lt⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun g ↦ (aestronglyMeasurable_const.mul
    (((measurable_mhAccept (G := G) ν g).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (IsSMulQuasiInvariant.quasiMeasurePreserving_smul ν g))).add
      ((measurable_const.sub (measurable_mhAccept (G := G) ν g)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable))).aemeasurable.eNorm) htsum_lt.ne] with x hx
  refine ((ENNReal.summable_toReal hx.ne).congr fun g ↦ ?_).of_norm
  change (‖symmGroupWeight G g *
    (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)‖ₑ).toReal = _
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]

/-- Continuous linear contraction `mhOp ν : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν` induced by `mhStep`. -/
noncomputable def mhOp (ν : Measure X) [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (mhStep_memLp (G := G) (Lp.memLp f)).toLp (mhStep (G := G) ν f)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        have hadd := Lp.coeFn_add f₁ f₂
        filter_upwards [(mhStep_memLp (G := G) (Lp.memLp (f₁ + f₂))).coeFn_toLp,
          Lp.coeFn_add ((mhStep_memLp (G := G) (Lp.memLp f₁)).toLp _)
            ((mhStep_memLp (G := G) (Lp.memLp f₂)).toLp _),
          (mhStep_memLp (G := G) (Lp.memLp f₁)).coeFn_toLp,
          (mhStep_memLp (G := G) (Lp.memLp f₂)).coeFn_toLp,
          hadd, ae_all_iff.mpr fun g : G ↦ IsSMulQuasiInvariant.tendsto_smul_ae g hadd,
          mhStep_ae_summable (G := G) (Lp.memLp f₁),
          mhStep_ae_summable (G := G) (Lp.memLp f₂)] with x h0 h1 h2 h3 hx hgx hs1 hs2
        rw [h0, h1, Pi.add_apply, h2, h3]; dsimp only [mhStep]; rw [← hs1.tsum_add hs2]
        refine tsum_congr fun g ↦ ?_
        have hgx' : (⇑(f₁ + f₂)) (g • x) = f₁ (g • x) + f₂ (g • x) := hgx g
        have hx' : (⇑(f₁ + f₂)) x = f₁ x + f₂ x := hx
        rw [hx', hgx']; ring
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hsmul := Lp.coeFn_smul c f
        filter_upwards [(mhStep_memLp (G := G) (Lp.memLp (c • f))).coeFn_toLp,
          Lp.coeFn_smul c ((mhStep_memLp (G := G) (Lp.memLp f)).toLp _),
          (mhStep_memLp (G := G) (Lp.memLp f)).coeFn_toLp, hsmul,
          ae_all_iff.mpr fun g : G ↦ IsSMulQuasiInvariant.tendsto_smul_ae g hsmul] with
          x h0 h1 h2 hx hgx
        simp only [RingHom.id_apply] at h1 ⊢
        rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2]; dsimp only [mhStep]; rw [← tsum_mul_left]
        refine tsum_congr fun g ↦ ?_
        have hgx' : (⇑(c • f)) (g • x) = c * f (g • x) := hgx g
        have hx' : (⇑(c • f)) x = c * f x := hx
        rw [hx', hgx']; ring }
    1
    (fun f ↦ by
      rw [one_mul]
      change ‖(mhStep_memLp (G := G) (Lp.memLp f)).toLp (mhStep (G := G) ν f)‖ ≤ ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        ((eLpNorm_congr_ae (mhStep_memLp (G := G) (Lp.memLp f)).coeFn_toLp).le.trans
          (mhStep_eLpNorm_le (G := G) (Lp.memLp f))))

/-- The $L^2$ Metropolis--Hastings operator `mhOp ν` has operator norm at most `1`. -/
lemma mhOp_norm_le_one (ν : Measure X) [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] : ‖mhOp (G := G) ν‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma mhOp_coeFn (ν : Measure X) [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] (f : Lp ℝ 2 ν) :
    (mhOp (G := G) ν f : X → ℝ) =ᵐ[ν] mhStep (G := G) ν f :=
  (mhStep_memLp (G := G) (Lp.memLp f)).coeFn_toLp

private lemma mhOp_iterate_toLp_ae (ν : Measure X) [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∀ k : ℕ, (((mhOp (G := G) ν)^[k] (hf.toLp f) : Lp ℝ 2 ν) : X → ℝ) =ᵐ[ν]
      (mhStep (G := G) ν)^[k] f
  | 0 => hf.coeFn_toLp
  | k + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (mhOp_coeFn ν _).trans (mhStep_ae_congr (G := G) (mhOp_iterate_toLp_ae ν hf k))

private lemma hasCocycle_dirichletForm {ν : Measure X} [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |f x| ≤ C) :
    ∫ x, (f x - mhStep (G := G) ν f x) * f x ∂ν =
      (2 : ℝ)⁻¹ * ∑' g : G, symmGroupWeight G g *
        ∫ x, mhAccept (G := G) ν g x * (f (g • x) - f x) ^ 2 ∂ν := by
  have hcoc : ∀ g : G, Measure.map (g⁻¹ • ·) ν = ν.withDensity (smulRNCocycle ν g) := fun g ↦
    (withDensity_smulRNCocycle ν g).symm
  have hf2b : ∀ x, |(f x) ^ 2| ≤ C ^ 2 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [(abs_le.mp (hC x)).1]) (abs_le.mp (hC x)).2
  let H : G → X → ℝ := fun g x ↦
    symmGroupWeight G g * (mhAccept (G := G) ν g x * (f x - f (g • x)) * f x)
  have hHb : ∀ g x, |H g x| ≤ symmGroupWeight G g * (2 * C * C) := fun g x ↦ by
    rw [abs_mul, abs_of_nonneg (symmGroupWeight_pos g).le, abs_mul, abs_mul,
      abs_of_nonneg (mhAccept_nonneg ν g x)]
    have hd : |f x - f (g • x)| ≤ 2 * C := by linarith [abs_sub (f x) (f (g • x)), hC x, hC (g • x)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (mul_le_mul (mhAccept_le_one ν g x) hd (abs_nonneg _) zero_le_one)
        (hC x) (abs_nonneg _) (by positivity)).trans_eq (by ring))
      (symmGroupWeight_pos g).le
  have hHi : ∀ g, Integrable (H g) ν := fun g ↦
    integrable_bounded (measurable_const.mul (((measurable_mhAccept (G := G) ν g).mul
      (hf.sub (hf.comp (measurable_const_smul g)))).mul hf)) (hHb g)
  have hHs : Summable (fun g : G ↦ ∫ x, ‖H g x‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun g ↦ (integral_mono (hHi g).norm (integrable_const _)
        (fun x ↦ hHb g x)).trans_eq (by simp))
      (summable_symmGroupWeight.mul_right (2 * C * C))
  have hL : ∫ x, (f x - mhStep (G := G) ν f x) * f x ∂ν = ∑' g : G, ∫ x, H g x ∂ν := by
    have hpt : (fun x ↦ (f x - mhStep (G := G) ν f x) * f x) = fun x ↦ ∑' g : G, H g x := by
      ext x
      have hs1 := summable_symmGroupWeight (G := G).mul_right (f x * f x)
      have hs2 : Summable (fun g : G ↦ symmGroupWeight G g *
          (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x) * f x) :=
        Summable.of_norm_bounded (summable_symmGroupWeight.mul_right (C * C)) fun g ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (mhStep_term_abs_le ν hC g x) (hC x) (abs_nonneg _)
            (mul_nonneg (symmGroupWeight_pos g).le hC0)).trans_eq (by ring)
      rw [sub_mul, show f x * f x = ∑' g : G, symmGroupWeight G g * (f x * f x) by
        rw [tsum_mul_right, tsum_symmGroupWeight, one_mul],
        show mhStep (G := G) ν f x * f x = ∑' g : G, symmGroupWeight G g *
          (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x) * f x by
          simp only [mhStep, tsum_mul_right], ← hs1.tsum_sub hs2]
      exact tsum_congr fun g ↦ by dsimp [H]; ring
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ congrFun hpt x),
      ← integral_tsum_of_summable_integral_norm hHi hHs]
  have hH_sum : Summable (fun g : G ↦ ∫ x, H g x ∂ν) :=
    hHs.of_norm_bounded fun g ↦ norm_integral_le_integral_norm _
  have hL2 : ∑' g : G, ∫ x, H g x ∂ν = ∑' g : G, ∫ x, H g⁻¹ x ∂ν :=
    ((Equiv.inv G).tsum_eq (fun g ↦ ∫ x, H g x ∂ν)).symm
  have hrev : ∀ g : G, ∫ x, H g x ∂ν + ∫ x, H g⁻¹ x ∂ν =
      symmGroupWeight G g * ∫ x, mhAccept (G := G) ν g x * (f (g • x) - f x) ^ 2 ∂ν := by
    intro g
    have h1 : ∫ x, H g x ∂ν =
        symmGroupWeight G g * ∫ x, mhAccept (G := G) ν g x * (f x - f (g • x)) * f x ∂ν :=
      integral_const_mul _ _
    have h2 : ∫ x, H g⁻¹ x ∂ν =
        symmGroupWeight G g * ∫ x, mhAccept (G := G) ν g x * (f (g • x) - f x) * f (g • x) ∂ν := by
      rw [show H g⁻¹ = fun x ↦ symmGroupWeight G g *
          (mhAccept (G := G) ν g⁻¹ x * (f x - f (g⁻¹ • x)) * f x) by
        ext x; dsimp [H]; rw [symmGroupWeight_inv], integral_const_mul]
      congr 1
      have ha1 := hasCocycle_integral_mhAccept_mul_smul hcoc (fun x ↦ (f x) ^ 2) (fun _ ↦ 1) g
      have ha2 := hasCocycle_integral_mhAccept_mul_smul hcoc f f g
      have hi1 : Integrable (fun x ↦ mhAccept (G := G) ν g⁻¹ x * (f x) ^ 2) ν :=
        integrable_bounded ((measurable_mhAccept (G := G) ν g⁻¹).mul (hf.pow_const 2))
          fun x ↦ by
            rw [abs_mul, abs_of_nonneg (mhAccept_nonneg ν g⁻¹ x)]
            exact (mul_le_mul (mhAccept_le_one ν g⁻¹ x) (hf2b x) (abs_nonneg _)
              zero_le_one).trans_eq (one_mul (C ^ 2))
      have hi2 : Integrable (fun x ↦ mhAccept (G := G) ν g⁻¹ x * f (g⁻¹ • x) * f x) ν :=
        integrable_bounded (C := C * C) (((measurable_mhAccept (G := G) ν g⁻¹).mul
          (hf.comp (measurable_const_smul g⁻¹))).mul hf) fun x ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (mhAccept_nonneg ν g⁻¹ x)]
            exact (mul_le_mul (mul_le_mul (mhAccept_le_one ν g⁻¹ x) (hC _) (abs_nonneg _)
              zero_le_one) (hC x) (abs_nonneg _) (mul_nonneg zero_le_one hC0)).trans_eq
              (by ring)
      have hi3 : Integrable (fun x ↦ mhAccept (G := G) ν g x * (f (g • x)) ^ 2) ν :=
        integrable_bounded (C := C ^ 2) ((measurable_mhAccept (G := G) ν g).mul
          ((hf.comp (measurable_const_smul g)).pow_const 2)) fun x ↦ by
            rw [abs_mul, abs_of_nonneg (mhAccept_nonneg ν g x)]
            exact (mul_le_mul (mhAccept_le_one ν g x) (hf2b _) (abs_nonneg _)
              zero_le_one).trans_eq (one_mul (C ^ 2))
      have hi4 : Integrable (fun x ↦ mhAccept (G := G) ν g x * f (g • x) * f x) ν :=
        integrable_bounded (C := C * C) (((measurable_mhAccept (G := G) ν g).mul
          (hf.comp (measurable_const_smul g))).mul hf) fun x ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (mhAccept_nonneg ν g x)]
            exact (mul_le_mul (mul_le_mul (mhAccept_le_one ν g x) (hC _) (abs_nonneg _)
              zero_le_one) (hC x) (abs_nonneg _) (mul_nonneg zero_le_one hC0)).trans_eq
              (by ring)
      rw [show (fun x ↦ mhAccept (G := G) ν g⁻¹ x * (f x - f (g⁻¹ • x)) * f x) =
            fun x ↦ mhAccept (G := G) ν g⁻¹ x * (f x) ^ 2 -
              mhAccept (G := G) ν g⁻¹ x * f (g⁻¹ • x) * f x by ext x; ring,
        show (fun x ↦ mhAccept (G := G) ν g x * (f (g • x) - f x) * f (g • x)) =
            fun x ↦ mhAccept (G := G) ν g x * (f (g • x)) ^ 2 -
              mhAccept (G := G) ν g x * f (g • x) * f x by ext x; ring,
        integral_sub hi1 hi2, integral_sub hi3 hi4,
        show ∫ x, mhAccept (G := G) ν g x * (f (g • x)) ^ 2 ∂ν =
            ∫ y, mhAccept (G := G) ν g⁻¹ y * (f y) ^ 2 ∂ν by simpa only [mul_one] using ha1,
        show ∫ x, mhAccept (G := G) ν g x * f (g • x) * f x ∂ν =
            ∫ y, mhAccept (G := G) ν g⁻¹ y * f (g⁻¹ • y) * f y ∂ν by
          rw [ha2]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)]
    rw [h1, h2, ← mul_add]; congr 1
    have hiL : Integrable (fun x ↦ mhAccept (G := G) ν g x * (f x - f (g • x)) * f x) ν :=
      integrable_bounded (C := 2 * C * C) (((measurable_mhAccept (G := G) ν g).mul
        (hf.sub (hf.comp (measurable_const_smul g)))).mul hf) fun x ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (mhAccept_nonneg ν g x)]
          have hd : |f x - f (g • x)| ≤ 2 * C := by
            linarith [abs_sub (f x) (f (g • x)), hC x, hC (g • x)]
          exact (mul_le_mul (mul_le_mul (mhAccept_le_one ν g x) hd (abs_nonneg _) zero_le_one)
            (hC x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hiR : Integrable (fun x ↦ mhAccept (G := G) ν g x * (f (g • x) - f x) * f (g • x)) ν :=
      integrable_bounded (C := 2 * C * C) (((measurable_mhAccept (G := G) ν g).mul
        ((hf.comp (measurable_const_smul g)).sub hf)).mul (hf.comp (measurable_const_smul g)))
        fun x ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (mhAccept_nonneg ν g x)]
          have hd : |f (g • x) - f x| ≤ 2 * C := by
            linarith [abs_sub (f (g • x)) (f x), hC x, hC (g • x)]
          exact (mul_le_mul (mul_le_mul (mhAccept_le_one ν g x) hd (abs_nonneg _) zero_le_one)
            (hC (g • x)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [← integral_add hiL hiR]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hsum : ∑' g : G, ∫ x, H g x ∂ν + ∑' g : G, ∫ x, H g⁻¹ x ∂ν =
      ∑' g : G, symmGroupWeight G g *
        ∫ x, mhAccept (G := G) ν g x * (f (g • x) - f x) ^ 2 ∂ν := by
    have h2 : ∑' g : G, ∫ x, H g x ∂ν + ∑' g : G, ∫ x, H g⁻¹ x ∂ν =
        ∑' g : G, (∫ x, H g x ∂ν + ∫ x, H g⁻¹ x ∂ν) :=
      (hH_sum.tsum_add (hH_sum.comp_injective inv_injective)).symm
    rw [h2]; exact tsum_congr hrev
  rw [hL]; linarith [hL2, hsum]

private lemma integral_mhStep_eq_self {ν : Measure X} [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] {u : X → ℝ} (hu : MemLp u 2 ν) :
    ∫ x, mhStep (G := G) ν u x ∂ν = ∫ x, u x ∂ν := by
  have h1_mem : MemLp (fun _ : X ↦ (1 : ℝ)) 2 ν := memLp_const 1
  have hinner : ∀ v : Lp ℝ 2 ν,
      inner ℝ (mhOp (G := G) ν v) (h1_mem.toLp _) = inner ℝ v (h1_mem.toLp _) := fun v ↦ by
    refine (Lp.simpleFunc.denseRange (p := 2) (by norm_num)).induction_on v
      (isClosed_eq (continuous_inner.comp ((mhOp (G := G) ν).continuous.prodMk continuous_const))
        (continuous_inner.comp (continuous_id.prodMk continuous_const))) fun s ↦ ?_
    let sf : SimpleFunc X ℝ := Lp.simpleFunc.toSimpleFunc s
    have hcoe_s : ((s : Lp ℝ 2 ν) : X → ℝ) =ᵐ[ν] sf := (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
    obtain ⟨C, hC0, hC⟩ : ∃ C ≥ 0, ∀ x, |sf x| ≤ C := by
      refine ⟨∑ r ∈ sf.range, |r|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
      exact Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (sf.mem_range_self x)
    change inner ℝ (mhOp (G := G) ν (s : Lp ℝ 2 ν)) (h1_mem.toLp _) =
      inner ℝ (s : Lp ℝ 2 ν) (h1_mem.toLp _)
    rw [L2.inner_def, L2.inner_def]
    have hL : ∫ x, inner ℝ ((mhOp (G := G) ν (s : Lp ℝ 2 ν) : X → ℝ) x)
        ((h1_mem.toLp _ : X → ℝ) x) ∂ν = ∫ x, mhStep (G := G) ν sf x * 1 ∂ν :=
      integral_congr_ae (by
        filter_upwards [(mhOp_coeFn (G := G) ν _).trans (mhStep_ae_congr (G := G) hcoe_s),
          h1_mem.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm])
    have hR : ∫ x, inner ℝ (((s : Lp ℝ 2 ν) : X → ℝ) x) ((h1_mem.toLp _ : X → ℝ) x) ∂ν =
        ∫ x, sf x * 1 ∂ν :=
      integral_congr_ae (by
        filter_upwards [hcoe_s, h1_mem.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hL, hR, hasCocycle_integral_mhStep_mul (fun g ↦ (withDensity_smulRNCocycle ν g).symm)
      sf.measurable measurable_const hC0 zero_le_one hC (fun _ ↦ by norm_num)]
    have h1step : mhStep (G := G) ν (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) :=
      funext (mhStep_of_smul_invariant (G := G) ν (fun _ _ ↦ rfl))
    simp [h1step]
  have hspec := hinner (hu.toLp u)
  rw [L2.inner_def, L2.inner_def] at hspec
  have hL : ∫ x, inner ℝ ((mhOp (G := G) ν (hu.toLp u) : X → ℝ) x)
      ((h1_mem.toLp _ : X → ℝ) x) ∂ν = ∫ x, mhStep (G := G) ν u x ∂ν :=
    integral_congr_ae (by
      filter_upwards [(mhOp_coeFn (G := G) ν _).trans (mhStep_ae_congr (G := G) hu.coeFn_toLp),
        h1_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul])
  have hR : ∫ x, inner ℝ ((hu.toLp u : X → ℝ) x) ((h1_mem.toLp _ : X → ℝ) x) ∂ν =
      ∫ x, u x ∂ν :=
    integral_congr_ae (by
      filter_upwards [hu.coeFn_toLp, h1_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul])
  rw [← hL, ← hR, hspec]

/-- The fixed-point subspace of `mhOp ν` in `Lp ℝ 2 ν` is `lpMeas` over `smulInvariants G X`. -/
lemma mhOp_eqLocus_eq_lpMeas (ν : Measure X) [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] :
    ((mhOp (G := G) ν : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).eqLocus
        (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) =
      lpMeas ℝ ℝ (MeasurableSpace.smulInvariants G X) 2 ν := by
  ext f
  rw [LinearMap.mem_eqLocus, mem_lpMeas_iff_aestronglyMeasurable]
  change mhOp (G := G) ν f = f ↔ AEStronglyMeasurable[MeasurableSpace.smulInvariants G X] f ν
  constructor
  · intro hfix
    have hfix_ae : mhStep (G := G) ν f =ᵐ[ν] f := (mhOp_coeFn ν f).symm.trans (by rw [hfix])
    have hpos_mem : ∀ a b : ℝ, MemLp (fun x ↦ max (a * f x + b) 0) 2 ν := fun a b ↦ by
      have h1 : MemLp (fun x ↦ a * f x + b) 2 ν := ((Lp.memLp f).const_mul a).add (memLp_const b)
      exact h1.norm.mono' (h1.aestronglyMeasurable.sup aestronglyMeasurable_const)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self _) (abs_nonneg _))
    have hfix_pos : ∀ a b : ℝ,
        mhStep (G := G) ν (fun x ↦ max (a * f x + b) 0) =ᵐ[ν] (fun x ↦ max (a * f x + b) 0) := by
      intro a b
      let u : X → ℝ := fun x ↦ max (a * f x + b) 0
      have hu := hpos_mem a b
      have hge : ∀ᵐ x ∂ν, u x ≤ mhStep (G := G) ν u x := by
        filter_upwards [hfix_ae, mhStep_ae_summable (G := G) (Lp.memLp f),
          mhStep_ae_summable (G := G) hu] with x hfx hs_f hs_u
        refine max_le ?_ (tsum_nonneg fun g ↦ mul_nonneg (symmGroupWeight_pos g).le
          (add_nonneg (mul_nonneg (mhAccept_nonneg ν g x) (le_max_right _ _))
            (mul_nonneg (sub_nonneg.mpr (mhAccept_le_one ν g x)) (le_max_right _ _))))
        have hpt : (fun g : G ↦ symmGroupWeight G g *
            (mhAccept (G := G) ν g x * (a * f (g • x) + b) +
              (1 - mhAccept (G := G) ν g x) * (a * f x + b))) =
            fun g : G ↦ a * (symmGroupWeight G g *
              (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x)) +
              symmGroupWeight G g * b := by funext g; ring
        have hlin : a * f x + b = ∑' g : G, symmGroupWeight G g *
            (mhAccept (G := G) ν g x * (a * f (g • x) + b) +
              (1 - mhAccept (G := G) ν g x) * (a * f x + b)) := by
          rw [hpt, Summable.tsum_add (hs_f.mul_left a) (summable_symmGroupWeight.mul_right b),
            tsum_mul_left, tsum_mul_right, tsum_symmGroupWeight, one_mul]
          change a * f x + b = a * mhStep (G := G) ν f x + b; rw [hfx]
        rw [hlin]
        exact Summable.tsum_le_tsum (fun g ↦ mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (mhAccept_nonneg ν g x))
            (mul_le_mul_of_nonneg_left (le_max_left _ _)
              (sub_nonneg.mpr (mhAccept_le_one ν g x))))
          (symmGroupWeight_pos g).le)
          (by rw [hpt]; exact (hs_f.mul_left a).add (summable_symmGroupWeight.mul_right b)) hs_u
      have hae0 : (fun x ↦ mhStep (G := G) ν u x - u x) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hge.mono fun _ hx ↦ sub_nonneg.mpr hx)
          (((mhStep_memLp (G := G) hu).integrable one_le_two).sub (hu.integrable one_le_two))).mp
          (by rw [integral_sub ((mhStep_memLp (G := G) hu).integrable one_le_two)
            (hu.integrable one_le_two), integral_mhStep_eq_self (G := G) hu, sub_self])
      filter_upwards [hae0] with x hx using sub_eq_zero.mp hx
    let f₀ : X → ℝ := (Lp.aestronglyMeasurable f).mk f
    have hf₀_m : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hf₀_ae : (f : X → ℝ) =ᵐ[ν] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hall_inv : ∀ g : G, ∀ᵐ x ∂ν, f₀ (g • x) = f₀ x := by
      have htrunc : ∀ (n : ℕ) (g : G), ∀ᵐ x ∂ν,
          max (-(n : ℝ)) (min (n : ℝ) (f₀ (g • x))) = max (-(n : ℝ)) (min (n : ℝ) (f₀ x)) := by
        intro n g
        let tn : X → ℝ := fun x ↦ max (-(n : ℝ)) (min (n : ℝ) (f₀ x))
        have htn_m : Measurable tn := measurable_const.max (measurable_const.min hf₀_m)
        have htn_b : ∀ x, |tn x| ≤ (n : ℝ) := fun x ↦ abs_le.mpr
          ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
        have htn_eq : tn =ᵐ[ν]
            fun x ↦ f x - max (1 * f x + -(n : ℝ)) 0 + max (-1 * f x + -(n : ℝ)) 0 := by
          filter_upwards [hf₀_ae] with x hx; dsimp only [tn]; rw [← hx]
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          rcases le_total (f x) (n : ℝ) with h1 | h1 <;>
            rcases le_total (-(n : ℝ)) (f x) with h2 | h2
          · rw [min_eq_right h1, max_eq_right h2, max_eq_right (by linarith),
              max_eq_right (by linarith)]; ring
          · rw [min_eq_right h1, max_eq_left h2, max_eq_right (by linarith),
              max_eq_left (by linarith)]; ring
          · rw [min_eq_left h1, max_eq_right (by linarith), max_eq_left (by linarith),
              max_eq_right (by linarith)]; ring
          · have hfx0 : f x = 0 := by linarith
            have hn_eq : (n : ℝ) = 0 := by linarith
            simp [hfx0, hn_eq]
        have htn_fix : mhStep (G := G) ν tn =ᵐ[ν] tn := by
          refine (mhStep_ae_congr (G := G) htn_eq).trans ?_
          filter_upwards [hfix_ae, hfix_pos 1 (-(n : ℝ)), hfix_pos (-1) (-(n : ℝ)),
            mhStep_ae_summable (G := G) (Lp.memLp f),
            mhStep_ae_summable (G := G) (hpos_mem 1 (-(n : ℝ))),
            mhStep_ae_summable (G := G) (hpos_mem (-1) (-(n : ℝ))), htn_eq] with
            x hx0 hx1 hx2 hsf hsu1 hsu2 htnx
          rw [htnx]
          have hlin : mhStep (G := G) ν
              (fun y ↦ f y - max (1 * f y + -(n : ℝ)) 0 + max (-1 * f y + -(n : ℝ)) 0) x =
              mhStep (G := G) ν f x - mhStep (G := G) ν (fun y ↦ max (1 * f y + -(n : ℝ)) 0) x +
                mhStep (G := G) ν (fun y ↦ max (-1 * f y + -(n : ℝ)) 0) x := by
            dsimp only [mhStep]
            have hstep12 := hsf.sub hsu1
            rw [show (fun g : G ↦ symmGroupWeight G g *
                (mhAccept (G := G) ν g x *
                    (f (g • x) - max (1 * f (g • x) + -(n : ℝ)) 0 +
                      max (-1 * f (g • x) + -(n : ℝ)) 0) +
                  (1 - mhAccept (G := G) ν g x) *
                    (f x - max (1 * f x + -(n : ℝ)) 0 + max (-1 * f x + -(n : ℝ)) 0))) =
                fun g ↦ (symmGroupWeight G g *
                  (mhAccept (G := G) ν g x * f (g • x) + (1 - mhAccept (G := G) ν g x) * f x) -
                  symmGroupWeight G g *
                    (mhAccept (G := G) ν g x * max (1 * f (g • x) + -(n : ℝ)) 0 +
                      (1 - mhAccept (G := G) ν g x) * max (1 * f x + -(n : ℝ)) 0)) +
                  symmGroupWeight G g *
                    (mhAccept (G := G) ν g x * max (-1 * f (g • x) + -(n : ℝ)) 0 +
                      (1 - mhAccept (G := G) ν g x) * max (-1 * f x + -(n : ℝ)) 0) by
              funext g; ring, hstep12.tsum_add hsu2, hsf.tsum_sub hsu1]
          rw [hlin, hx0, hx1, hx2]
        have hdir0 : ∫ x, (tn x - mhStep (G := G) ν tn x) * tn x ∂ν = 0 := by
          rw [integral_congr_ae (htn_fix.mono fun x hx ↦ by rw [hx, sub_self, zero_mul])]; simp
        have htsum0 : ∑' h : G, symmGroupWeight G h *
            ∫ x, mhAccept (G := G) ν h x * (tn (h • x) - tn x) ^ 2 ∂ν = 0 := by
          linarith [hasCocycle_dirichletForm (G := G) (ν := ν) htn_m (Nat.cast_nonneg n) htn_b,
            hdir0]
        have hsq_b : ∀ h x, |mhAccept (G := G) ν h x * (tn (h • x) - tn x) ^ 2| ≤
            (2 * (n : ℝ)) ^ 2 := fun h x ↦ by
          rw [abs_mul, abs_of_nonneg (mhAccept_nonneg ν h x), abs_of_nonneg (sq_nonneg _)]
          have hd : |tn (h • x) - tn x| ≤ 2 * (n : ℝ) := by
            linarith [abs_sub (tn (h • x)) (tn x), htn_b (h • x), htn_b x]
          exact (mul_le_mul (mhAccept_le_one ν h x)
            (sq_le_sq' (by linarith [(abs_le.mp hd).1]) (abs_le.mp hd).2)
            (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hsq_i : ∀ h : G,
            Integrable (fun x ↦ mhAccept (G := G) ν h x * (tn (h • x) - tn x) ^ 2) ν := fun h ↦
          integrable_bounded ((measurable_mhAccept (G := G) ν h).mul
            (((htn_m.comp (measurable_const_smul h)).sub htn_m).pow_const 2)) (hsq_b h)
        have hsumm : Summable (fun h : G ↦ symmGroupWeight G h *
            ∫ x, mhAccept (G := G) ν h x * (tn (h • x) - tn x) ^ 2 ∂ν) :=
          Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (symmGroupWeight_pos h).le
            (integral_nonneg fun x ↦ mul_nonneg (mhAccept_nonneg ν h x) (sq_nonneg _)))
            (fun h ↦ mul_le_mul_of_nonneg_left ((integral_mono (hsq_i h) (integrable_const _)
              fun x ↦ (le_abs_self _).trans (hsq_b h x)).trans_eq (by simp))
              (symmGroupWeight_pos h).le)
            (summable_symmGroupWeight.mul_right ((2 * (n : ℝ)) ^ 2))
        have hint0 : ∫ x, mhAccept (G := G) ν g x * (tn (g • x) - tn x) ^ 2 ∂ν = 0 := by
          have hterm_nn : ∀ h : G, 0 ≤ symmGroupWeight G h *
              ∫ x, mhAccept (G := G) ν h x * (tn (h • x) - tn x) ^ 2 ∂ν := fun h ↦
            mul_nonneg (symmGroupWeight_pos h).le
              (integral_nonneg fun x ↦ mul_nonneg (mhAccept_nonneg ν h x) (sq_nonneg _))
          have hle0 : symmGroupWeight G g *
              ∫ x, mhAccept (G := G) ν g x * (tn (g • x) - tn x) ^ 2 ∂ν ≤ 0 :=
            (hsumm.le_tsum g fun h _ ↦ hterm_nn h).trans_eq htsum0
          exact (mul_eq_zero.mp (le_antisymm hle0 (hterm_nn g))).resolve_left
            (symmGroupWeight_pos g).ne'
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x ↦ mul_nonneg (mhAccept_nonneg ν g x) (sq_nonneg _))
          (hsq_i g)).mp hint0, smulRNCocycle_pos_and_lt_top_ae (G := G) ν g] with x hx hpos
        have ha_pos : 0 < mhAccept (G := G) ν g x :=
          lt_min zero_lt_one (ENNReal.toReal_pos hpos.1.ne' hpos.2.ne)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left ha_pos.ne'))
      intro g
      filter_upwards [ae_all_iff.mpr fun n ↦ htrunc n g] with x hx
      obtain ⟨N, hN⟩ := exists_nat_gt (max |f₀ (g • x)| |f₀ x|)
      have h1 : |f₀ (g • x)| ≤ (N : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hN).le
      have h2 : |f₀ x| ≤ (N : ℝ) := (lt_of_le_of_lt (le_max_right _ _) hN).le
      have hspec := hx N
      rw [min_eq_right (abs_le.mp h1).2, max_eq_right (abs_le.mp h1).1,
        min_eq_right (abs_le.mp h2).2, max_eq_right (abs_le.mp h2).1] at hspec
      exact hspec
    let f_inv : X → ℝ := fun x ↦ (⨆ g : G, (f₀ (g • x) : EReal)).toReal
    have hf_inv_m : Measurable[MeasurableSpace.smulInvariants G X] f_inv := by
      have hm_amb : Measurable f_inv := measurable_ereal_toReal.comp
        (Measurable.iSup fun g ↦ measurable_coe_real_ereal.comp
          (hf₀_m.comp (measurable_const_smul g)))
      refine fun s hs ↦ ⟨hm_amb hs, fun h ↦ ?_⟩
      ext x; simp only [mem_preimage]
      have heq : f_inv (h • x) = f_inv x := by
        dsimp only [f_inv]; congr 1; simp_rw [smul_smul]
        exact (Equiv.mulRight h).surjective.iSup_comp (fun k : G ↦ (f₀ (k • x) : EReal))
      rw [heq]
    exact ⟨f_inv, hf_inv_m.stronglyMeasurable, by
      filter_upwards [hf₀_ae, ae_all_iff.mpr hall_inv] with x hx hgx
      rw [hx]; dsimp only [f_inv]; simp_rw [hgx, iSup_const, EReal.toReal_coe]⟩
  · rintro ⟨g₀, hg₀_sm, hg₀_ae⟩
    have hg₀_inv : ∀ (g : G) (x : X), g₀ (g • x) = g₀ x := fun g x ↦
      MeasurableSpace.comp_smul_eq_of_measurable_smulInvariants hg₀_sm.measurable g x
    apply Lp.ext
    refine (mhOp_coeFn (G := G) ν f).trans ((mhStep_ae_congr (G := G) hg₀_ae).trans ?_)
    filter_upwards [hg₀_ae] with x hx
    rw [mhStep_of_smul_invariant ν hg₀_inv x, hx]

/-- Mean ergodic convergence of `mhCesaro ν A n` in measure to the conditional expectation. -/
lemma tendstoInMeasure_mhCesaro [StandardBorelSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] [IsSMulQuasiInvariant G X ν] {A : Set X} (hA : MeasurableSet A) :
    TendstoInMeasure ν (mhCesaro (G := G) ν A) atTop
      (fun x ↦ (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).real A) := by
  have hm := MeasurableSpace.smulInvariants_le G X
  let f : X → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hf_mem : MemLp f 2 ν :=
    MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [f, hx])
  have hmet := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
    (mhOp (G := G) ν) (mhOp_norm_le_one (G := G) ν) (hf_mem.toLp f)
  have heq_sub := mhOp_eqLocus_eq_lpMeas (G := G) ν
  let limLp : Lp ℝ 2 ν := ((condExpL2 ℝ ℝ hm (hf_mem.toLp f)) : Lp ℝ 2 ν)
  have hlim_eq : ((((mhOp (G := G) ν : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) :
        Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).eqLocus
      (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)).orthogonalProjectionOnto (hf_mem.toLp f) : Lp ℝ 2 ν) =
      limLp := by
    have : Fact (MeasurableSpace.smulInvariants G X ≤ ‹MeasurableSpace X›) := ⟨hm⟩
    have hdiff_mem :
        ((((mhOp (G := G) ν : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).eqLocus
            (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)).orthogonalProjectionOnto
          (hf_mem.toLp f) : Lp ℝ 2 ν) - limLp ∈
          lpMeas ℝ ℝ (MeasurableSpace.smulInvariants G X) 2 ν :=
      Submodule.sub_mem _ (heq_sub ▸ Submodule.coe_mem _) (Submodule.coe_mem _)
    have h1' : hf_mem.toLp f -
        ((((mhOp (G := G) ν : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).eqLocus
            (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)).orthogonalProjectionOnto
          (hf_mem.toLp f) : Lp ℝ 2 ν) ∈
        (lpMeas ℝ ℝ (MeasurableSpace.smulInvariants G X) 2 ν)ᗮ := by
      have h := Submodule.sub_starProjection_mem_orthogonal
        (K := ((mhOp (G := G) ν : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).eqLocus
          (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)) (hf_mem.toLp f)
      rw [Submodule.starProjection_apply] at h
      exact heq_sub ▸ h
    have h2' : hf_mem.toLp f - limLp ∈ (lpMeas ℝ ℝ (MeasurableSpace.smulInvariants G X) 2 ν)ᗮ := by
      have h := Submodule.sub_starProjection_mem_orthogonal
        (K := lpMeas ℝ ℝ (MeasurableSpace.smulInvariants G X) 2 ν) (hf_mem.toLp f)
      simpa only [limLp, condExpL2, Submodule.starProjection_apply] using h
    have hdiff_orth :
        ((((mhOp (G := G) ν : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).eqLocus
            (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)).orthogonalProjectionOnto
          (hf_mem.toLp f) : Lp ℝ 2 ν) - limLp ∈
          (lpMeas ℝ ℝ (MeasurableSpace.smulInvariants G X) 2 ν)ᗮ := by
      simpa only [sub_sub_sub_cancel_left] using Submodule.sub_mem _ h2' h1'
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      (Submodule.inner_right_of_mem_orthogonal hdiff_mem hdiff_orth))
  rw [hlim_eq] at hmet
  refine (tendstoInMeasure_of_tendsto_Lp hmet).congr' (Eventually.of_forall fun n ↦ ?_)
    ((hf_mem.condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) hm).trans
      (condExpKernel_ae_eq_condExp (μ := ν) hm hA).symm)
  have hsum_ae : (⇑(∑ k ∈ Finset.range n, (mhOp (G := G) ν)^[k] (hf_mem.toLp f)) : X → ℝ) =ᵐ[ν]
      fun x ↦ ∑ k ∈ Finset.range n, (mhStep (G := G) ν)^[k] f x := by
    refine (Lp.coeFn_fun_finsetSum (Finset.range n) _).trans ?_
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      mhOp_iterate_toLp_ae (G := G) ν hf_mem k] with x hx using Finset.sum_congr rfl hx
  filter_upwards [Lp.coeFn_smul ((n : ℝ)⁻¹)
    (∑ k ∈ Finset.range n, (mhOp (G := G) ν)^[k] (hf_mem.toLp f)), hsum_ae] with x hx1 hx2
  change (⇑((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (mhOp (G := G) ν)^[k] (hf_mem.toLp f))) x = _
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]; rfl

end Step

end MarkovOperator

end MeasureTheory
