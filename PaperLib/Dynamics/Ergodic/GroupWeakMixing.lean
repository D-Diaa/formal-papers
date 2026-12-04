module

public import PaperLib.Dynamics.Ergodic.GroupUniqueErgodicity
public import PaperLib.Dynamics.Ergodic.ProductErgodicity
public import Mathlib.Dynamics.Ergodic.Action.Basic

import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Dynamics.Ergodic.Action.Map

/-!
# Group Weak Mixing and Cartesian Power Ergodicity

This module develops Glasner–Weiss group weak mixing for continuous group actions on compact
metric Borel spaces, together with its finite Cartesian power ergodicity properties, single-map
bridge, and sharpness witnesses separating strict ergodicity from group weak mixing:

1. **Glasner–Weiss group weak mixing (`MeasureTheory.IsGroupWeaklyMixing`)**: an invariant
   Borel probability measure `μ` such that `(μ.prod ν)` is ergodic for every ergodic continuous
   `G`-action `(Y, ν)` on a compact metric Borel space, with accessor API
   (`isGroupWeaklyMixing_def`, `isGroupWeaklyMixing_iff`, `isProbabilityMeasure`,
   `smulInvariantMeasure`, `ergodicSMul_prod`).
2. **Ergodicity of finite Cartesian powers**: ergodicity of `(X, μ)` (`ergodicSMul`), of the
   diagonal square `(X × X, μ.prod μ)` (`ergodicSMul_self`), and of all finite Cartesian powers
   `(Fin m → X, Measure.pi (fun _ ↦ μ))` (`ergodicSMul_pi`), together with the
   `Multiplicative ℤ` bridge `IsWeaklyMixing.isGroupWeaklyMixing_multiplicative_int`.
3. **`[Nontrivial]` non-vacuity and sharpness witnesses**:
   - `exists_nontrivial_isGroupStrictlyErgodic_not_isGroupWeaklyMixing`: irrational rotation on
     `AddCircle (1 : ℝ)` is strictly ergodic yet not group weakly mixing.
   - `exists_nontrivial_isGroupWeaklyMixing_not_isGroupUniquelyErgodic`: the fair two-sided
     Bernoulli shift on `ℤ → Bool` is group weakly mixing yet not uniquely ergodic.

## Main declarations

- `MeasureTheory.IsGroupWeaklyMixing`, `MeasureTheory.isGroupWeaklyMixing_def`,
  `MeasureTheory.isGroupWeaklyMixing_iff`, `MeasureTheory.IsGroupWeaklyMixing.isProbabilityMeasure`,
  `MeasureTheory.IsGroupWeaklyMixing.smulInvariantMeasure`,
  `MeasureTheory.IsGroupWeaklyMixing.ergodicSMul_prod`.
- `MeasureTheory.IsGroupWeaklyMixing.ergodicSMul`,
  `MeasureTheory.IsGroupWeaklyMixing.ergodicSMul_self`,
  `MeasureTheory.IsGroupWeaklyMixing.ergodicSMul_pi`,
  `MeasureTheory.IsWeaklyMixing.isGroupWeaklyMixing_multiplicative_int`.
- `MeasureTheory.exists_nontrivial_isGroupStrictlyErgodic_not_isGroupWeaklyMixing`,
  `MeasureTheory.exists_nontrivial_isGroupWeaklyMixing_not_isGroupUniquelyErgodic`.
-/

@[expose] public section

universe u

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### 1. Group weak mixing and finite Cartesian power ergodicity -/

section GroupWeakMixing

/-- Glasner–Weiss **group weak mixing**: a `G`-invariant Borel probability measure `μ` on `X` is
group weakly mixing if for every ergodic continuous `G`-action on a compact metric Borel space
`(Y, ν)`, the diagonal product action on `(X × Y, μ.prod ν)` is ergodic. -/
def IsGroupWeaklyMixing (G : Type*) {X : Type u} [Group G] [TopologicalSpace G]
    [MeasurableSpace X] [MulAction G X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧
    ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      [MulAction G Y] [ContinuousSMul G Y] (ν : Measure Y),
      IsProbabilityMeasure ν → ErgodicSMul G Y ν → ErgodicSMul G (X × Y) (μ.prod ν)

/-- Definitional equality unfolding `MeasureTheory.IsGroupWeaklyMixing`. -/
lemma isGroupWeaklyMixing_def (G : Type*) {X : Type u} [Group G] [TopologicalSpace G]
    [MeasurableSpace X] [MulAction G X] (μ : Measure X) :
    IsGroupWeaklyMixing G μ =
      (IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧
        ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
          [MulAction G Y] [ContinuousSMul G Y] (ν : Measure Y),
          IsProbabilityMeasure ν → ErgodicSMul G Y ν → ErgodicSMul G (X × Y) (μ.prod ν)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsGroupWeaklyMixing`. -/
@[simp, grind =]
lemma isGroupWeaklyMixing_iff (G : Type*) {X : Type u} [Group G] [TopologicalSpace G]
    [MeasurableSpace X] [MulAction G X] (μ : Measure X) :
    IsGroupWeaklyMixing G μ ↔
      IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧
        ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
          [MulAction G Y] [ContinuousSMul G Y] (ν : Measure Y),
          IsProbabilityMeasure ν → ErgodicSMul G Y ν → ErgodicSMul G (X × Y) (μ.prod ν) :=
  Iff.rfl

/-- Every group weakly mixing measure is a probability measure. -/
theorem IsGroupWeaklyMixing.isProbabilityMeasure {G : Type*} {X : Type u} [Group G]
    [TopologicalSpace G] [MeasurableSpace X] [MulAction G X]
    {μ : Measure X} (h : IsGroupWeaklyMixing G μ) : IsProbabilityMeasure μ :=
  h.1

/-- Every group weakly mixing measure is `G`-invariant. -/
theorem IsGroupWeaklyMixing.smulInvariantMeasure {G : Type*} {X : Type u} [Group G]
    [TopologicalSpace G] [MeasurableSpace X] [MulAction G X]
    {μ : Measure X} (h : IsGroupWeaklyMixing G μ) : SMulInvariantMeasure G X μ :=
  h.2.1

/-- Product ergodicity accessor for `MeasureTheory.IsGroupWeaklyMixing`. -/
theorem IsGroupWeaklyMixing.ergodicSMul_prod {G : Type*} {X Y : Type u} [Group G]
    [TopologicalSpace G] [MeasurableSpace X] [MulAction G X]
    {μ : Measure X} (h : IsGroupWeaklyMixing G μ)
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {ν : Measure Y}
    (hνp : IsProbabilityMeasure ν) (hνe : ErgodicSMul G Y ν) :
    ErgodicSMul G (X × Y) (μ.prod ν) :=
  h.2.2 ν hνp hνe

private lemma ergodicSMul_subsingleton {G Y : Type*} [SMul G Y] [MeasurableSpace Y]
    [Subsingleton Y] (ν : Measure Y) (hsm : ∀ (g : G) (y : Y), g • y = y) :
    ErgodicSMul G Y ν where
  measure_preimage_smul g s _ := by
    have hpre : (g • ·) ⁻¹' s = s := by ext y; simp [hsm]
    rw [hpre]
  aeconst_of_forall_preimage_smul_ae_eq {s} _ _ := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (Eventually.of_forall notMem_empty))
    · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun b ↦ Subsingleton.elim b a ▸ ha
      exact hs ▸ eventuallyEmptyOrUniv_iff.mpr (Or.inl (Eventually.of_forall mem_univ))

/-- Every group weakly mixing action is ergodic (`ErgodicSMul G X μ`), assuming `ContinuousSMul`
and `BorelSpace`. -/
theorem IsGroupWeaklyMixing.ergodicSMul {G : Type*} {X : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    {μ : Measure X} (h : IsGroupWeaklyMixing G μ) : ErgodicSMul G X μ := by
  let _ : MulAction G PUnit.{u + 1} :=
    { smul := fun _ y ↦ y, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousSMul G PUnit.{u + 1} := ⟨continuous_const⟩
  let ν : Measure PUnit.{u + 1} := Measure.dirac PUnit.unit
  have hprod : ErgodicSMul G (X × PUnit.{u + 1}) (μ.prod ν) :=
    h.ergodicSMul_prod inferInstance (ergodicSMul_subsingleton ν fun _ _ ↦ rfl)
  have hmap : (μ.prod ν).map (Prod.fst : X × PUnit.{u + 1} → X) = μ := by
    simp [Measure.map_fst_prod, ν]
  rw [← hmap]
  exact ErgodicSMul.map measurable_fst fun _ _ ↦ rfl

/-- The diagonal square of a group weakly mixing continuous action on a compact metric Borel space
is ergodic (`ErgodicSMul G (X × X) (μ.prod μ)`). -/
theorem IsGroupWeaklyMixing.ergodicSMul_self {G : Type*} {X : Type u} [Group G]
    [TopologicalSpace G] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure X} (h : IsGroupWeaklyMixing G μ) :
    ErgodicSMul G (X × X) (μ.prod μ) :=
  h.ergodicSMul_prod h.isProbabilityMeasure h.ergodicSMul

/-- Every finite Cartesian power `Fin m → X` of a group weakly mixing continuous action on a
compact metric Borel space is ergodic with respect to `Measure.pi (fun _ : Fin m ↦ μ)`. -/
theorem IsGroupWeaklyMixing.ergodicSMul_pi {G : Type*} {X : Type u} [Group G]
    [TopologicalSpace G] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure X} (h : IsGroupWeaklyMixing G μ)
    (m : ℕ) : ErgodicSMul G (Fin m → X) (Measure.pi fun _ : Fin m ↦ μ) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  induction m with
  | zero => exact ergodicSMul_subsingleton _ fun _ _ ↦ Subsingleton.elim _ _
  | succ m ih =>
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ μ) := inferInstance
    have hprod : ErgodicSMul G (X × (Fin m → X)) (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) :=
      h.ergodicSMul_prod inferInstance ih
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) 0).symm
    have he_map : (μ.prod (Measure.pi fun _ : Fin m ↦ μ)).map e =
        Measure.pi fun _ : Fin (m + 1) ↦ μ :=
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm).map_eq
    have he_eqv : ∀ (g : G) (p : X × (Fin m → X)), e (g • p) = g • e p := fun g p ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
    rw [← he_map]
    exact ErgodicSMul.map e.measurable he_eqv

/-- Single-map to `Multiplicative ℤ`-action bridge: if `Multiplicative ℤ` acts on `X` with unit
generator `T : X ≃ₜ X` (`Multiplicative.ofAdd (1 : ℤ) • x = T x`) and `T` is weakly mixing
for probability measure `μ`, then the `Multiplicative ℤ`-action is group weakly mixing. -/
theorem IsWeaklyMixing.isGroupWeaklyMixing_multiplicative_int {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction (Multiplicative ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ₜ X}
    (hstep : ∀ x : X, Multiplicative.ofAdd (1 : ℤ) • x = T x)
    (hT : IsWeaklyMixing T μ) : IsGroupWeaklyMixing (Multiplicative ℤ) μ := by
  have hstep_inv : ∀ x : X, Multiplicative.ofAdd (-1 : ℤ) • x = T.symm x := fun x ↦ by
    apply T.injective
    rw [← hstep, smul_smul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_smul,
      T.apply_symm_apply]
  have hmp_pos : MeasurePreserving T μ μ := hT.measurePreserving
  have hmp_neg : MeasurePreserving T.symm μ μ := hmp_pos.symm T.toMeasurableEquiv
  have hmp_z : ∀ n : ℤ,
      MeasurePreserving (fun x : X ↦ Multiplicative.ofAdd n • x) μ μ := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa [Function.id_def] using MeasurePreserving.id μ
    | succ k ih =>
      have hcomp : (fun x : X ↦ Multiplicative.ofAdd ((k : ℤ) + 1) • x) =
          T ∘ fun x : X ↦ Multiplicative.ofAdd (k : ℤ) • x := by
        ext x; rw [Function.comp_apply, ← hstep, smul_smul, ← ofAdd_add, add_comm]
      rw [hcomp]; exact hmp_pos.comp ih
    | pred k ih =>
      have hcomp : (fun x : X ↦ Multiplicative.ofAdd (-(k : ℤ) - 1) • x) =
          T.symm ∘ fun x : X ↦ Multiplicative.ofAdd (-(k : ℤ)) • x := by
        ext x; rw [Function.comp_apply, ← hstep_inv, smul_smul, ← ofAdd_add]; congr 2; ring
      rw [hcomp]; exact hmp_neg.comp ih
  have hinv_X : SMulInvariantMeasure (Multiplicative ℤ) X μ := ⟨fun g s hs ↦ by
    simpa [ofAdd_toAdd] using (hmp_z g.toAdd).measure_preimage hs.nullMeasurableSet⟩
  refine ⟨inferInstance, hinv_X, fun {Y} _ _ _ _ _ _ ν hνp hνe ↦ ?_⟩
  have : IsProbabilityMeasure ν := hνp
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let S : Y → Y := fun y ↦ g₁ • y
  have hS_erg : Ergodic S ν := by
    refine .of_preimage_eq (measurePreserving_smul g₁ ν) fun A hA hSA ↦ ?_
    have hSA_inv : (g₁⁻¹ • ·) ⁻¹' A = A := by
      ext y
      simpa [S, smul_smul, Set.mem_preimage] using (Set.ext_iff.mp hSA (g₁⁻¹ • y)).symm
    have hA_z : ∀ n : ℤ, (Multiplicative.ofAdd n • ·) ⁻¹' A = A := fun n ↦ by
      induction n using Int.induction_on with
      | zero => ext y; simp
      | succ k ih =>
        ext y
        have hsm : Multiplicative.ofAdd ((k : ℤ) + 1) • y =
            g₁ • (Multiplicative.ofAdd (k : ℤ) • y) := by
          rw [smul_smul, ← ofAdd_add, add_comm]
        rw [Set.mem_preimage, hsm]
        exact (Set.ext_iff.mp hSA _).trans (Set.ext_iff.mp ih y)
      | pred k ih =>
        ext y
        have hsm : Multiplicative.ofAdd (-(k : ℤ) - 1) • y =
            g₁⁻¹ • (Multiplicative.ofAdd (-(k : ℤ)) • y) := by
          rw [smul_smul, show g₁⁻¹ = Multiplicative.ofAdd (-1 : ℤ) from rfl, ← ofAdd_add]
          congr 2; ring
        rw [Set.mem_preimage, hsm]
        exact (Set.ext_iff.mp hSA_inv _).trans (Set.ext_iff.mp ih y)
    exact hνe.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦ by
      have hg := hA_z g.toAdd
      rw [ofAdd_toAdd] at hg
      rw [hg]
  have hprod_erg : Ergodic (Prod.map T S) (μ.prod ν) := hT.ergodic_prod hS_erg
  have hprod_inv : SMulInvariantMeasure (Multiplicative ℤ) (X × Y) (μ.prod ν) :=
    ⟨fun g E hE ↦ by
      have hmpXY : MeasurePreserving
          (Prod.map (g • · : X → X) (g • · : Y → Y)) (μ.prod ν) (μ.prod ν) := by
        simpa only [ofAdd_toAdd] using (hmp_z g.toAdd).prod (measurePreserving_smul g ν)
      have heq : (g • · : X × Y → X × Y) = Prod.map (g • ·) (g • ·) := by
        ext ⟨x, y⟩ <;> rfl
      rw [heq]
      exact hmpXY.measure_preimage hE.nullMeasurableSet⟩
  refine ⟨fun {E} hE hE_inv ↦ ?_⟩
  have hE1 : (Prod.map T S) ⁻¹' E =ᵐ[μ.prod ν] E := by
    have heq : Prod.map T S = (g₁ • · : X × Y → X × Y) := by
      ext ⟨x, y⟩ <;> [exact (hstep x).symm; rfl]
    rw [heq]; exact hE_inv g₁
  exact hprod_erg.quasiErgodic.aeconst_set hE.nullMeasurableSet hE1

end GroupWeakMixing

/-! ### 2. `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

private lemma nontrivial_addCircle_one' : Nontrivial (AddCircle (1 : ℝ)) := by
  refine ⟨0, ↑((1 : ℝ) / 2), fun h ↦ ?_⟩
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm) (by norm_num)

/-- Positive strict-ergodicity and negative group-weak-mixing witness: the irrational rotation
`Multiplicative ℤ`-action by `α = √2` on `AddCircle (1 : ℝ)` is strictly ergodic (hence
uniquely ergodic), yet its unique invariant probability measure `AddCircle.haarAddCircle` fails to
be group weakly mixing. -/
theorem exists_nontrivial_isGroupStrictlyErgodic_not_isGroupWeaklyMixing :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : TopologicalSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : Nontrivial X)
      (_ : MulAction G X),
      IsGroupStrictlyErgodic G X ∧
        ∀ (h : IsGroupUniquelyErgodic G X),
          ¬ IsGroupWeaklyMixing G h.uniqueInvariantMeasure := by
  let α : AddCircle (1 : ℝ) := ↑(Real.sqrt 2)
  let _ : MulAction (Multiplicative ℤ) (AddCircle (1 : ℝ)) :=
    { smul := fun g x ↦ g.toAdd • α + x
      one_smul := fun x ↦ by change (1 : Multiplicative ℤ).toAdd • α + x = x; simp
      mul_smul := fun g₁ g₂ x ↦ by
        change (g₁ * g₂).toAdd • α + x = g₁.toAdd • α + (g₂.toAdd • α + x)
        rw [toAdd_mul, add_zsmul, add_assoc] }
  have hcont : ContinuousSMul (Multiplicative ℤ) (AddCircle (1 : ℝ)) := ⟨by
    rw [continuous_prod_of_discrete_left]
    intro g
    exact continuous_const_add (g.toAdd • α)⟩
  have hα_ord : addOrderOf α = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact irrational_sqrt_two
  have hmin : MulAction.IsMinimal (Multiplicative ℤ) (AddCircle (1 : ℝ)) := ⟨fun x ↦ by
    have hd : DenseRange (fun n : ℤ ↦ n • α) := AddCircle.denseRange_zsmul_iff.mpr hα_ord
    have hcomp : DenseRange ((fun y ↦ y + x) ∘ (fun n : ℤ ↦ n • α)) :=
      (Homeomorph.addRight x).surjective.denseRange.comp hd (Homeomorph.addRight x).continuous
    refine hcomp.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨Multiplicative.ofAdd n, by
      change (Multiplicative.ofAdd n).toAdd • α + x = n • α + x; rw [toAdd_ofAdd]⟩⟩
  let lam : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 _
  have hlam_inv : SMulInvariantMeasure (Multiplicative ℤ) (AddCircle (1 : ℝ)) lam :=
    ⟨fun g s hs ↦
      (measurePreserving_add_left lam (g.toAdd • α)).measure_preimage hs.nullMeasurableSet⟩
  have hue : IsGroupUniquelyErgodic (Multiplicative ℤ) (AddCircle (1 : ℝ)) := by
    refine ⟨lam, ⟨hlam_inv, inferInstance⟩, fun μ ⟨hμ_inv, hμ_prob⟩ ↦ ?_⟩
    have : IsProbabilityMeasure μ := hμ_prob
    have hmp : MeasurePreserving (α + ·) μ μ := ⟨(continuous_const_add α).measurable, by
      ext s hs
      rw [Measure.map_apply (continuous_const_add α).measurable hs]
      have hpre := hμ_inv.measure_preimage_smul (Multiplicative.ofAdd (1 : ℤ)) hs
      have hpre' : (fun x : AddCircle (1 : ℝ) ↦ α + x) ⁻¹' s =
          (Multiplicative.ofAdd (1 : ℤ) • ·) ⁻¹' s := by
        ext x; change α + x ∈ s ↔ (Multiplicative.ofAdd (1 : ℤ)).toAdd • α + x ∈ s
        rw [toAdd_ofAdd, one_zsmul]
      rw [hpre', hpre]⟩
    have hue1 : IsUniquelyErgodic (α + ·) := AddCircle.isUniquelyErgodic_add_left_iff.mpr hα_ord
    exact (hue1.eq_uniqueErgodicMeasure hmp inferInstance).trans
      (AddCircle.uniqueErgodicMeasure_add_left hue1)
  have hnot_wm : ∀ (h : IsGroupUniquelyErgodic (Multiplicative ℤ) (AddCircle (1 : ℝ))),
      ¬ IsGroupWeaklyMixing (Multiplicative ℤ) h.uniqueInvariantMeasure := fun h hwm ↦ by
    rw [(h.eq_uniqueInvariantMeasure hlam_inv inferInstance).symm] at hwm
    have hself := hwm.ergodicSMul_self
    let φ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
      fun p ↦ p.1 - p.2
    have hφ_cont : Continuous φ := continuous_fst.sub continuous_snd
    let U : Set (AddCircle (1 : ℝ)) := Metric.ball 0 (1 / 4)
    let V : Set (AddCircle (1 : ℝ)) := Metric.ball (↑((1 : ℝ) / 2)) (1 / 4)
    have hUV_disj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro z hzU hzV
      rw [Metric.mem_ball, dist_zero_right] at hzU
      rw [Metric.mem_ball] at hzV
      have hhalf : dist (0 : AddCircle (1 : ℝ)) ↑((1 : ℝ) / 2) = 1 / 2 := by
        rw [dist_zero_left, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
          (by norm_num)]
        norm_num
      have htri := dist_triangle (0 : AddCircle (1 : ℝ)) z ↑((1 : ℝ) / 2)
      rw [dist_zero_left z] at htri
      linarith
    let E : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := φ ⁻¹' U
    let F : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := φ ⁻¹' V
    have hE_meas : MeasurableSet E := (Metric.isOpen_ball.preimage hφ_cont).measurableSet
    have hE_inv : ∀ g : Multiplicative ℤ, (g • ·) ⁻¹' E =ᵐ[lam.prod lam] E := fun g ↦
      EventuallyEqSet.of_eq <| by
        ext ⟨x, y⟩
        change (g.toAdd • α + x) - (g.toAdd • α + y) ∈ U ↔ x - y ∈ U
        rw [add_sub_add_left_eq_sub]
    have hE_pos : (lam.prod lam) E ≠ 0 := (Metric.isOpen_ball.preimage hφ_cont).measure_ne_zero
      (lam.prod lam) ⟨(0, 0), by simp [φ]⟩
    have hF_pos : (lam.prod lam) F ≠ 0 := (Metric.isOpen_ball.preimage hφ_cont).measure_ne_zero
      (lam.prod lam) ⟨(↑((1 : ℝ) / 2), 0), by simp [φ]⟩
    have hE_ae := hself.aeconst_of_forall_preimage_smul_ae_eq hE_meas hE_inv
    rw [eventuallyEmptyOrUniv_iff] at hE_ae
    rcases hE_ae with h1 | h0
    · refine hF_pos (measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp h1))
      exact fun hx ↦ Set.disjoint_left.mp hUV_disj hx hp
    · exact hE_pos (by simpa using ae_iff.mp h0)
  exact ⟨Multiplicative ℤ, AddCircle (1 : ℝ), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, nontrivial_addCircle_one', inferInstance,
    ⟨hcont, hmin, hue⟩, hnot_wm⟩

/-- Positive group-weak-mixing and negative unique-ergodicity witness: the fair two-sided Bernoulli
shift on `ℤ → Bool` with `Measure.infinitePi (fun _ : ℤ ↦ uniformBoolMeasure)` is group
weakly mixing under `Multiplicative ℤ`, yet fails to be uniquely ergodic (witnessed by the fixed
Dirac measures at constant `true` and constant `false`). -/
theorem exists_nontrivial_isGroupWeaklyMixing_not_isGroupUniquelyErgodic :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : TopologicalSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : Nontrivial X)
      (_ : MulAction G X) (μ : Measure X),
      ContinuousSMul G X ∧ IsGroupWeaklyMixing G μ ∧ ¬ IsGroupUniquelyErgodic G X := by
  let _ : MulAction (Multiplicative ℤ) (ℤ → Bool) :=
    { smul := fun g x k ↦ x (k + g.toAdd)
      one_smul := fun x ↦ by ext k; change x (k + (1 : Multiplicative ℤ).toAdd) = x k; simp
      mul_smul := fun g₁ g₂ x ↦ by
        ext k; change x (k + (g₁ * g₂).toAdd) = x (k + g₁.toAdd + g₂.toAdd)
        rw [toAdd_mul, add_assoc] }
  have hcont : ContinuousSMul (Multiplicative ℤ) (ℤ → Bool) := ⟨by
    rw [continuous_prod_of_discrete_left]
    exact fun g ↦ continuous_pi fun k ↦ continuous_apply (k + g.toAdd)⟩
  let T : (ℤ → Bool) ≃ₜ (ℤ → Bool) :=
    { toFun := coordShift (fun k : ℤ ↦ k + 1)
      invFun := coordShift (fun k : ℤ ↦ k + -1)
      left_inv := fun x ↦ by ext k; simp [coordShift_apply]
      right_inv := fun x ↦ by ext k; simp [coordShift_apply]
      continuous_toFun := by
        rw [show coordShift (fun k : ℤ ↦ k + 1) = fun x k ↦ x (k + 1) from by
          ext x k; rw [coordShift_apply]]
        exact continuous_pi fun k ↦ continuous_apply (k + 1)
      continuous_invFun := by
        rw [show coordShift (fun k : ℤ ↦ k + -1) = fun x k ↦ x (k + -1) from by
          ext x k; rw [coordShift_apply]]
        exact continuous_pi fun k ↦ continuous_apply (k + -1) }
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  have : IsProbabilityMeasure μ := inferInstance
  have hsm : IsStronglyMixing T μ :=
    isStronglyMixing_coordShift_add_infinitePi uniformBoolMeasure (a := (1 : ℤ)) (fun n hn ↦ by
      simpa using hn)
  have hwm : IsGroupWeaklyMixing (Multiplicative ℤ) μ :=
    hsm.isWeaklyMixing.isGroupWeaklyMixing_multiplicative_int (fun x ↦ by
      ext k; change x (k + (Multiplicative.ofAdd (1 : ℤ)).toAdd) = T x k
      rw [toAdd_ofAdd]; simp [T, coordShift_apply])
  have hinv_const : ∀ b : Bool,
      SMulInvariantMeasure (Multiplicative ℤ) (ℤ → Bool) (Measure.dirac fun _ : ℤ ↦ b) :=
    fun b ↦ ⟨fun g s hs ↦ by
      rw [Measure.dirac_apply' _ (hs.preimage (continuous_const_smul g).measurable),
        Measure.dirac_apply' _ hs]
      rfl⟩
  have hnot_ue : ¬ IsGroupUniquelyErgodic (Multiplicative ℤ) (ℤ → Bool) := fun hue ↦ by
    have heq := hue.measure_eq (hinv_const true) inferInstance (hinv_const false) inferInstance
    have h1 := congr_arg (fun ρ : Measure (ℤ → Bool) ↦ ρ {fun _ : ℤ ↦ true}) heq
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
    have hne : (fun _ : ℤ ↦ false) ≠ fun _ : ℤ ↦ true := fun h ↦
      Bool.false_ne_true (congr_fun h 0)
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at h1
  exact ⟨Multiplicative ℤ, (ℤ → Bool), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ Bool.false_ne_true (congr_fun h 0).symm⟩⟩,
    inferInstance, μ, hcont, hwm, hnot_ue⟩

end Witnesses

end MeasureTheory
