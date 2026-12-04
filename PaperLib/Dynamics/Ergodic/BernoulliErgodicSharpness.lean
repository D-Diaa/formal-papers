/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift

import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Non-Ergodic Hypothesis Sharpness for Ornstein–Weiss Rigidity

Hypothesis-sharpness counterexample (under standard Lean axioms) establishing the necessity of
`[ErgodicSMul G X μ]` in the Ornstein–Weiss Sinai factor theorem: for any countable infinite group
`G` admitting Følner sets, the convex-combination disjoint union `DisjointBernoulliUnion G` of the
uniform 3-shift and uniform 2-shift is atomless, standard Borel, essentially free,
measure-preserving, and of amenable entropy `≥ (log 3 + log 2) / 2 > log 2`, yet is non-ergodic
and admits no Bernoulli shift of amenable entropy `> log 2` (in particular, any `Fin 3`-shift of
entropy `r` with `log 2 < r ≤ (log 3 + log 2) / 2`) as a mod-zero measurable factor.

## Main definitions

- `PaperLib.Dynamics.Ergodic.DisjointBernoulliUnion`: disjoint union `Ω_G(Fin 3) ⊔ Ω_G(Fin 2)`
  with its canonical standard Borel σ-algebra, left-shift `G`-action, and `1/2`–`1/2`
  convex-combination measure `DisjointBernoulliUnion.measure G`.

## Main results

- `PaperLib.Dynamics.Ergodic.DisjointBernoulliUnion.isEssentiallyFree`,
  `PaperLib.Dynamics.Ergodic.DisjointBernoulliUnion.not_ergodicSMul`,
  `PaperLib.Dynamics.Ergodic.DisjointBernoulliUnion.ofReal_avg_le_amenableKSEntropy`:
  essential freeness, non-ergodicity, and amenable entropy lower bound `(log 3 + log 2) / 2`.
- `PaperLib.Dynamics.Ergodic.DisjointBernoulliUnion.not_isModZeroFactor_of_log_two_lt`,
  `PaperLib.Dynamics.Ergodic.DisjointBernoulliUnion.exists_fin_three_not_isModZeroFactor`:
  refutation of Bernoulli factorhood above `log 2` without ergodicity.

## References

- D. S. Ornstein and B. Weiss (1987), *Entropy and isomorphism theorems for actions of amenable
  groups*, J. Analyse Math. 48, 1–141, doi:10.1007/BF02790325.
- D. Kerr and H. Li (2016), *Ergodic Theory: Independence and Dichotomies*, Springer Monographs
  in Mathematics, doi:10.1007/978-3-319-49847-8, ISBN 978-3-319-49845-4.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise Topology

namespace PaperLib.Dynamics.Ergodic

open _root_.MulAction
open _root_.MulAction.BernoulliShift

section NonErgodicSharpness

private lemma standardBorelSpace_of_equiv_comap {α β : Type*} [mβ : MeasurableSpace β]
    [StandardBorelSpace β] (e : α ≃ β) :
    @StandardBorelSpace α (MeasurableSpace.comap e mβ) := by
  let _ := upgradeStandardBorel β
  let _ : MeasurableSpace α := MeasurableSpace.comap e mβ
  let τ : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have hp : @PolishSpace α τ := e.polishSpace_induced
  have hb : @BorelSpace α τ (MeasurableSpace.comap e mβ) := ⟨by
    rw [eq_borel_upgradeStandardBorel β, borel_comap]⟩
  exact @standardBorel_of_polish α (MeasurableSpace.comap e mβ) τ hb hp

private lemma standardBorelSpace_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] :
    StandardBorelSpace (α ⊕ β) := by
  let _ := upgradeStandardBorel α
  let _ := upgradeStandardBorel β
  have hb : @BorelSpace (α ⊕ β) _ Sum.instMeasurableSpace := ⟨by
    refine le_antisymm ?_ ?_
    · intro s hs
      rw [measurableSet_sum_iff] at hs
      let _ : MeasurableSpace (α ⊕ β) := borel (α ⊕ β)
      have _ : BorelSpace (α ⊕ β) := ⟨rfl⟩
      have h1 : @MeasurableSet (α ⊕ β) (borel (α ⊕ β)) (Sum.inl '' (Sum.inl ⁻¹' s)) :=
        (Topology.IsOpenEmbedding.inl (X := α) (Y := β)).measurableEmbedding.measurableSet_image.mpr
          hs.1
      have h2 : @MeasurableSet (α ⊕ β) (borel (α ⊕ β)) (Sum.inr '' (Sum.inr ⁻¹' s)) :=
        (Topology.IsOpenEmbedding.inr (X := α) (Y := β)).measurableEmbedding.measurableSet_image.mpr
          hs.2
      have heq : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
        ext x; cases x <;> simp
      rw [heq]
      exact @MeasurableSet.union _ (borel (α ⊕ β)) _ _ h1 h2
    · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
      rw [Set.mem_ofPred_eq, isOpen_sum_iff] at hU
      rw [measurableSet_sum_iff]
      exact ⟨hU.1.measurableSet, hU.2.measurableSet⟩⟩
  exact @standardBorel_of_polish (α ⊕ β) Sum.instMeasurableSpace _ hb inferInstance

private lemma uniformOn_fin_zero_pos_lt_one (n : ℕ) (hn : 2 ≤ n) :
    0 < ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) {⟨0, by omega⟩} ∧
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) {⟨0, by omega⟩} < 1 := by
  have _ : NeZero n := ⟨by omega⟩
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  have hn1 : (1 : ℝ≥0∞) < n := by exact_mod_cast (by omega : 1 < n)
  exact ⟨by simp [one_div],
    by simpa [one_div] using ENNReal.inv_lt_one.mpr hn1⟩

/-- Disjoint-union `G`-shift `Ω_G(Fin 3) ⊔ Ω_G(Fin 2)` equipped with the coordinatewise
left-shift action and the `1/2`–`1/2` convex-combination probability measure of the uniform
3-shift and uniform 2-shift. -/
inductive DisjointBernoulliUnion (G : Type*) : Type _
  | /-- Left inclusion of a configuration in the uniform `3`-shift `BernoulliShift G (Fin 3)`. -/
    inl (ω : BernoulliShift G (Fin 3)) : DisjointBernoulliUnion G
  | /-- Right inclusion of a configuration in the uniform `2`-shift `BernoulliShift G (Fin 2)`. -/
    inr (ω : BernoulliShift G (Fin 2)) : DisjointBernoulliUnion G

namespace DisjointBernoulliUnion

/-- Eliminator on `DisjointBernoulliUnion G`. -/
@[expose] def elim {G α : Type*} (f₁ : BernoulliShift G (Fin 3) → α)
    (f₂ : BernoulliShift G (Fin 2) → α) : DisjointBernoulliUnion G → α
  | inl ω => f₁ ω
  | inr ω => f₂ ω

/-- Equivalence identifying `DisjointBernoulliUnion G` with
`BernoulliShift G (Fin 3) ⊕ BernoulliShift G (Fin 2)`. -/
@[expose] def toSumEquiv (G : Type*) :
    DisjointBernoulliUnion G ≃ BernoulliShift G (Fin 3) ⊕ BernoulliShift G (Fin 2) where
  toFun := elim Sum.inl Sum.inr
  invFun := Sum.elim inl inr
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Characterization of `DisjointBernoulliUnion.elim` via `Sum.elim` and `toSumEquiv`. -/
lemma elim_def {G α : Type*} (f₁ : BernoulliShift G (Fin 3) → α)
    (f₂ : BernoulliShift G (Fin 2) → α) (x : DisjointBernoulliUnion G) :
    elim f₁ f₂ x = Sum.elim f₁ f₂ (toSumEquiv G x) := by
  cases x <;> rfl

/-- Evaluation of `DisjointBernoulliUnion.elim` on a left summand element `inl ω`. -/
@[simp, grind =]
lemma elim_inl {G α : Type*} (f₁ : BernoulliShift G (Fin 3) → α)
    (f₂ : BernoulliShift G (Fin 2) → α) (ω : BernoulliShift G (Fin 3)) :
    elim f₁ f₂ (inl ω) = f₁ ω := rfl

/-- Evaluation of `DisjointBernoulliUnion.elim` on a right summand element `inr ω`. -/
@[simp, grind =]
lemma elim_inr {G α : Type*} (f₁ : BernoulliShift G (Fin 3) → α)
    (f₂ : BernoulliShift G (Fin 2) → α) (ω : BernoulliShift G (Fin 2)) :
    elim f₁ f₂ (inr ω) = f₂ ω := rfl

/-- Disjointness of left and right summand elements in `DisjointBernoulliUnion G`. -/
@[simp]
lemma inl_ne_inr {G : Type*} (ω₁ : BernoulliShift G (Fin 3)) (ω₂ : BernoulliShift G (Fin 2)) :
    inl ω₁ ≠ inr ω₂ := fun h ↦ by cases h

/-- Disjointness of right and left summand elements in `DisjointBernoulliUnion G`. -/
@[simp]
lemma inr_ne_inl {G : Type*} (ω₂ : BernoulliShift G (Fin 2)) (ω₁ : BernoulliShift G (Fin 3)) :
    inr ω₂ ≠ inl ω₁ := fun h ↦ by cases h

/-- The left inclusion `DisjointBernoulliUnion.inl` is injective. -/
lemma inl_injective {G : Type*} : Function.Injective (inl : BernoulliShift G (Fin 3) → _) :=
  fun _ _ h ↦ by cases h; rfl

/-- The right inclusion `DisjointBernoulliUnion.inr` is injective. -/
lemma inr_injective {G : Type*} : Function.Injective (inr : BernoulliShift G (Fin 2) → _) :=
  fun _ _ h ↦ by cases h; rfl

/-- `DisjointBernoulliUnion G` is nonempty, witnessed by the constant `0` configuration in `Fin 3`.
-/
instance {G : Type*} : Nonempty (DisjointBernoulliUnion G) :=
  ⟨inl (ofFn fun _ ↦ 0)⟩

/-- Coproduct measurable space on `DisjointBernoulliUnion G` pulled back from
`BernoulliShift G (Fin 3) ⊕ BernoulliShift G (Fin 2)`. -/
instance {G : Type*} : MeasurableSpace (DisjointBernoulliUnion G) :=
  MeasurableSpace.comap (toSumEquiv G) inferInstance

/-- Characterization of measurable sets in `DisjointBernoulliUnion G` via preimages under `inl` and
`inr`. -/
theorem measurableSet_iff {G : Type*} {s : Set (DisjointBernoulliUnion G)} :
    MeasurableSet s ↔ MeasurableSet (inl ⁻¹' s) ∧ MeasurableSet (inr ⁻¹' s) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [measurableSet_sum_iff] at ht
    exact ⟨ht.1, ht.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(toSumEquiv G).symm ⁻¹' s, ?_, ?_⟩
    · rw [measurableSet_sum_iff]
      exact ⟨h1, h2⟩
    · ext x; cases x <;> rfl

/-- For countable `G`, `DisjointBernoulliUnion G` is a standard Borel space. -/
instance {G : Type*} [Countable G] : StandardBorelSpace (DisjointBernoulliUnion G) := by
  have _ : StandardBorelSpace (BernoulliShift G (Fin 3) ⊕ BernoulliShift G (Fin 2)) :=
    standardBorelSpace_sum
  exact standardBorelSpace_of_equiv_comap (toSumEquiv G)

/-- Measurable equivalence identifying `DisjointBernoulliUnion G` with
`BernoulliShift G (Fin 3) ⊕ BernoulliShift G (Fin 2)`. -/
@[expose] def toSumMeasurableEquiv (G : Type*) :
    DisjointBernoulliUnion G ≃ᵐ BernoulliShift G (Fin 3) ⊕ BernoulliShift G (Fin 2) where
  toEquiv := toSumEquiv G
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := fun _ hs ↦ by
    rcases hs with ⟨t, ht, hts⟩
    rw [← hts]
    simpa [Set.preimage_preimage, Function.comp_def] using ht

/-- Underlying equivalence of `toSumMeasurableEquiv G`. -/
theorem toSumMeasurableEquiv_toEquiv (G : Type*) :
    (toSumMeasurableEquiv G).toEquiv = toSumEquiv G := rfl

/-- Evaluation of `toSumMeasurableEquiv G` on `inl ω`. -/
@[simp, grind =]
lemma toSumMeasurableEquiv_inl {G : Type*} (ω : BernoulliShift G (Fin 3)) :
    toSumMeasurableEquiv G (inl ω) = Sum.inl ω := rfl

/-- Evaluation of `toSumMeasurableEquiv G` on `inr ω`. -/
@[simp, grind =]
lemma toSumMeasurableEquiv_inr {G : Type*} (ω : BernoulliShift G (Fin 2)) :
    toSumMeasurableEquiv G (inr ω) = Sum.inr ω := rfl

/-- Evaluation of `(toSumMeasurableEquiv G).symm` on `Sum.inl ω`. -/
@[simp, grind =]
lemma toSumMeasurableEquiv_symm_inl {G : Type*} (ω : BernoulliShift G (Fin 3)) :
    (toSumMeasurableEquiv G).symm (Sum.inl ω) = inl ω := rfl

/-- Evaluation of `(toSumMeasurableEquiv G).symm` on `Sum.inr ω`. -/
@[simp, grind =]
lemma toSumMeasurableEquiv_symm_inr {G : Type*} (ω : BernoulliShift G (Fin 2)) :
    (toSumMeasurableEquiv G).symm (Sum.inr ω) = inr ω := rfl

/-- Left summand inclusion `inl` is measurable. -/
@[fun_prop]
theorem measurable_inl {G : Type*} : Measurable (inl : BernoulliShift G (Fin 3) → _) :=
  fun _ hs ↦ (measurableSet_iff.mp hs).1

/-- Right summand inclusion `inr` is measurable. -/
@[fun_prop]
theorem measurable_inr {G : Type*} : Measurable (inr : BernoulliShift G (Fin 2) → _) :=
  fun _ hs ↦ (measurableSet_iff.mp hs).2

/-- Left summand inclusion `inl` is a measurable embedding. -/
theorem measurableEmbedding_inl {G : Type*} :
    MeasurableEmbedding (inl : BernoulliShift G (Fin 3) → _) where
  injective := inl_injective
  measurable := measurable_inl
  measurableSet_image' s hs := by
    rw [measurableSet_iff]
    refine ⟨?_, ?_⟩
    · simpa [Set.preimage_image_eq _ inl_injective] using hs
    · have : inr ⁻¹' (inl '' s) = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty

/-- Right summand inclusion `inr` is a measurable embedding. -/
theorem measurableEmbedding_inr {G : Type*} :
    MeasurableEmbedding (inr : BernoulliShift G (Fin 2) → _) where
  injective := inr_injective
  measurable := measurable_inr
  measurableSet_image' s hs := by
    rw [measurableSet_iff]
    refine ⟨?_, ?_⟩
    · have : inl ⁻¹' (inr '' s) = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · simpa [Set.preimage_image_eq _ inr_injective] using hs

/-- `DisjointBernoulliUnion.elim f₁ f₂` is measurable whenever `f₁` and `f₂` are measurable. -/
@[fun_prop]
theorem measurable_elim {G α : Type*} [MeasurableSpace α]
    {f₁ : BernoulliShift G (Fin 3) → α} {f₂ : BernoulliShift G (Fin 2) → α}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (elim f₁ f₂) := by
  have hcomp : elim f₁ f₂ = Sum.elim f₁ f₂ ∘ toSumMeasurableEquiv G := funext (elim_def f₁ f₂)
  rw [hcomp]
  exact (hf₁.sumElim hf₂).comp (toSumMeasurableEquiv G).measurable

/-- Summand-preserving left-shift `G`-action on `DisjointBernoulliUnion G`. -/
instance {G : Type*} [Group G] : MulAction G (DisjointBernoulliUnion G) where
  smul g x := match x with | inl ω => inl (g • ω) | inr ω => inr (g • ω)
  one_smul x := by
    rcases x with ω | ω
    · exact congrArg inl (_root_.one_smul G ω)
    · exact congrArg inr (_root_.one_smul G ω)
  mul_smul g₁ g₂ x := by
    rcases x with ω | ω
    · exact congrArg inl (mul_smul g₁ g₂ ω)
    · exact congrArg inr (mul_smul g₁ g₂ ω)

/-- Left shift of a left summand configuration `inl ω`. -/
@[simp, grind =]
lemma smul_inl {G : Type*} [Group G] (g : G) (ω : BernoulliShift G (Fin 3)) :
    g • inl ω = inl (g • ω) := rfl

/-- Left shift of a right summand configuration `inr ω`. -/
@[simp, grind =]
lemma smul_inr {G : Type*} [Group G] (g : G) (ω : BernoulliShift G (Fin 2)) :
    g • inr ω = inr (g • ω) := rfl

/-- Left translation by each `g : G` on `DisjointBernoulliUnion G` is measurable. -/
instance {G : Type*} [Group G] : MeasurableConstSMul G (DisjointBernoulliUnion G) where
  measurable_const_smul g :=
    measurable_elim (measurable_inl.comp (measurable_const_smul g))
      (measurable_inr.comp (measurable_const_smul g))

/-- Convex-combination probability measure `(1/2) μ₁ + (1/2) μ₂` on `DisjointBernoulliUnion G`,
where `μ₁` and `μ₂` are the uniform Bernoulli product laws on `Fin 3` and `Fin 2`. -/
@[expose] noncomputable def measure (G : Type*) : Measure (DisjointBernoulliUnion G) :=
  (1 / 2 : ℝ≥0∞) •
      (BernoulliShift.measure G (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))).map inl +
    (1 / 2 : ℝ≥0∞) •
      (BernoulliShift.measure G (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))).map inr

/-- Definitional formula for `DisjointBernoulliUnion.measure G`. -/
theorem measure_def (G : Type*) :
    DisjointBernoulliUnion.measure G =
      (1 / 2 : ℝ≥0∞) •
          (BernoulliShift.measure G
            (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))).map inl +
        (1 / 2 : ℝ≥0∞) •
          (BernoulliShift.measure G
            (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))).map inr := rfl

private lemma measure_image_inl {G : Type*} {s : Set (BernoulliShift G (Fin 3))}
    (hs : MeasurableSet s) :
    DisjointBernoulliUnion.measure G (inl '' s) =
      (1 / 2 : ℝ≥0∞) *
        BernoulliShift.measure G (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) s := by
  have himg : MeasurableSet (inl '' s) := measurableEmbedding_inl.measurableSet_image.mpr hs
  rw [measure_def, add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.map_apply measurable_inl himg, Measure.map_apply measurable_inr himg,
    Set.preimage_image_eq _ inl_injective, show inr ⁻¹' (inl '' s) = ∅ by ext; simp,
    measure_empty, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma measure_image_inr {G : Type*} {s : Set (BernoulliShift G (Fin 2))}
    (hs : MeasurableSet s) :
    DisjointBernoulliUnion.measure G (inr '' s) =
      (1 / 2 : ℝ≥0∞) *
        BernoulliShift.measure G (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) s := by
  have himg : MeasurableSet (inr '' s) := measurableEmbedding_inr.measurableSet_image.mpr hs
  rw [measure_def, add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.map_apply measurable_inl himg, Measure.map_apply measurable_inr himg,
    show inl ⁻¹' (inr '' s) = ∅ by ext; simp, Set.preimage_image_eq _ inr_injective,
    measure_empty, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]

/-- `DisjointBernoulliUnion.measure G` is a probability measure. -/
instance {G : Type*} : IsProbabilityMeasure (DisjointBernoulliUnion.measure G) := ⟨by
  rw [measure_def, add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.map_apply measurable_inl .univ, Measure.map_apply measurable_inr .univ,
    Set.preimage_univ, Set.preimage_univ, measure_univ, measure_univ, smul_eq_mul]
  simp [ENNReal.inv_two_add_inv_two]⟩

/-- For infinite `G`, `DisjointBernoulliUnion.measure G` is atomless (`NullSingletonClass`). -/
instance {G : Type*} [Infinite G] : NullSingletonClass (DisjointBernoulliUnion.measure G) where
  measure_singleton x := by
    let ν₃ : Measure (Fin 3) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))
    let ν₂ : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
    have hν₃ := uniformOn_fin_zero_pos_lt_one 3 (by omega)
    have hν₂ := uniformOn_fin_zero_pos_lt_one 2 (by omega)
    have _ : NullSingletonClass (BernoulliShift.measure G ν₃) :=
      nullSingletonClass_measure_of_exists_measure_lt_one ν₃ (.singleton 0) hν₃.1 hν₃.2
    have _ : NullSingletonClass (BernoulliShift.measure G ν₂) :=
      nullSingletonClass_measure_of_exists_measure_lt_one ν₂ (.singleton 0) hν₂.1 hν₂.2
    refine le_antisymm ?_ zero_le
    rcases x with ω₁ | ω₂
    · obtain ⟨s, hsub, hs_meas, hs0⟩ :=
        exists_measurable_superset_of_null (measure_singleton (μ := BernoulliShift.measure G ν₃) ω₁)
      refine (measure_mono (Set.singleton_subset_iff.mpr
        (Set.mem_image_of_mem inl (Set.singleton_subset_iff.mp hsub)))).trans_eq ?_
      rw [measure_image_inl hs_meas, show BernoulliShift.measure G (uniformOn Set.univ) s =
        BernoulliShift.measure G ν₃ s from rfl, hs0, mul_zero]
    · obtain ⟨s, hsub, hs_meas, hs0⟩ :=
        exists_measurable_superset_of_null (measure_singleton (μ := BernoulliShift.measure G ν₂) ω₂)
      refine (measure_mono (Set.singleton_subset_iff.mpr
        (Set.mem_image_of_mem inr (Set.singleton_subset_iff.mp hsub)))).trans_eq ?_
      rw [measure_image_inr hs_meas, show BernoulliShift.measure G (uniformOn Set.univ) s =
        BernoulliShift.measure G ν₂ s from rfl, hs0, mul_zero]

/-- `DisjointBernoulliUnion.measure G` is `G`-invariant. -/
instance {G : Type*} [Group G] :
    SMulInvariantMeasure G (DisjointBernoulliUnion G) (DisjointBernoulliUnion.measure G) where
  measure_preimage_smul g s hs := by
    have hs' : MeasurableSet ((g • ·) ⁻¹' s) := hs.preimage (measurable_const_smul g)
    rw [measure_def, add_apply, _root_.smul_apply, _root_.smul_apply,
      Measure.map_apply measurable_inl hs', Measure.map_apply measurable_inr hs',
      add_apply, _root_.smul_apply, _root_.smul_apply,
      Measure.map_apply measurable_inl hs, Measure.map_apply measurable_inr hs]
    have hpre₁ : inl ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (inl ⁻¹' s) := by ext; simp
    have hpre₂ : inr ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (inr ⁻¹' s) := by ext; simp
    rw [hpre₁, hpre₂,
      MeasureTheory.measure_preimage_smul
        (BernoulliShift.measure G (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))) g
        (inl ⁻¹' s),
      MeasureTheory.measure_preimage_smul
        (BernoulliShift.measure G (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))) g
        (inr ⁻¹' s)]

/-- `DisjointBernoulliUnion G` is essentially free for any countable infinite group `G`. -/
theorem isEssentiallyFree {G : Type*} [Group G] [Countable G] [Infinite G] :
    IsEssentiallyFree G (DisjointBernoulliUnion G) (DisjointBernoulliUnion.measure G) := by
  rw [isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]
  intro g hg
  let ν₃ : Measure (Fin 3) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))
  let ν₂ : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
  have hν₃ := uniformOn_fin_zero_pos_lt_one 3 (by omega)
  have hν₂ := uniformOn_fin_zero_pos_lt_one 2 (by omega)
  have hmeas : MeasurableSet (fixedBy (DisjointBernoulliUnion G) g) :=
    measurableSet_eq_fun (measurable_const_smul g) measurable_id
  rw [measure_def, add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.map_apply measurable_inl hmeas, Measure.map_apply measurable_inr hmeas]
  have h1 : inl ⁻¹' fixedBy (DisjointBernoulliUnion G) g =
      fixedBy (BernoulliShift G (Fin 3)) g := by
    ext ω; simp [mem_fixedBy, inl_injective.eq_iff]
  have h2 : inr ⁻¹' fixedBy (DisjointBernoulliUnion G) g =
      fixedBy (BernoulliShift G (Fin 2)) g := by
    ext ω; simp [mem_fixedBy, inr_injective.eq_iff]
  rw [h1, h2, measure_fixedBy_eq_zero_of_exists_measure_lt_one ν₃ (.singleton 0) hν₃.1 hν₃.2 hg,
    measure_fixedBy_eq_zero_of_exists_measure_lt_one ν₂ (.singleton 0) hν₂.1 hν₂.2 hg]
  simp

/-- `DisjointBernoulliUnion G` is not ergodic: the `Fin 3`-summand `Set.range inl` is strictly
`G`-invariant of measure `1/2`. -/
theorem not_ergodicSMul {G : Type*} [Group G] :
    ¬ ErgodicSMul G (DisjointBernoulliUnion G) (DisjointBernoulliUnion.measure G) := by
  intro herg
  let A : Set (DisjointBernoulliUnion G) := Set.range inl
  have hA_meas : MeasurableSet A := by
    rw [measurableSet_iff]
    refine ⟨?_, ?_⟩
    · have : inl ⁻¹' A = Set.univ := by ext ω; simp [A]
      rw [this]; exact MeasurableSet.univ
    · have : inr ⁻¹' A = ∅ := by ext ω; simp [A]
      rw [this]; exact MeasurableSet.empty
  have hA_inv : ∀ g : G, (g • ·) ⁻¹' A = A := fun g ↦ by
    ext x; rcases x with ω₁ | ω₂ <;> simp [A]
  have hA_val : DisjointBernoulliUnion.measure G A = 1 / 2 := by
    rw [measure_def, add_apply, _root_.smul_apply, _root_.smul_apply,
      Measure.map_apply measurable_inl hA_meas, Measure.map_apply measurable_inr hA_meas]
    have h1 : inl ⁻¹' A = Set.univ := by ext ω; simp [A]
    have h2 : inr ⁻¹' A = ∅ := by ext ω; simp [A]
    rw [h1, h2, measure_univ, measure_empty, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
      add_zero]
  have hconst := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) hA_meas
    (fun g ↦ show (g • ·) ⁻¹' A =ᵐ[DisjointBernoulliUnion.measure G] A from by rw [hA_inv g])
  rw [eventuallyEmptyOrUniv_iff'] at hconst
  rcases hconst with h0 | h1
  · have heq := ae_eq_empty.mp h0; rw [hA_val] at heq; norm_num at heq
  · have heq := (prob_compl_eq_zero_iff hA_meas).mp (ae_eq_univ.mp h1)
    rw [hA_val] at heq; norm_num at heq

/-- Strict inequality
`ENNReal.ofReal (Real.log 2) < ENNReal.ofReal ((Real.log 3 + Real.log 2) / 2)`. -/
theorem ofReal_log_two_lt_ofReal_avg :
    ENNReal.ofReal (Real.log 2) < ENNReal.ofReal ((Real.log 3 + Real.log 2) / 2) := by
  refine (ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_
  · linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  · linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]

private lemma measure_bernoulliShift_uniformOn_inv_coord {G : Type*} [Group G] {n : ℕ}
    [NeZero n] (F : Finset G) (a : F → Fin n) :
    BernoulliShift.measure G (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))
        {ω : BernoulliShift G (Fin n) | ∀ i : F, ω i.1⁻¹ = a i} =
      (1 / (n : ℝ≥0∞)) ^ F.card := by
  classical
  let F' : Finset G := F.map ⟨Inv.inv, inv_injective⟩
  let t : G → Set (Fin n) := fun h ↦ if hh : h⁻¹ ∈ F then {a ⟨h⁻¹, hh⟩} else Set.univ
  have hS_cyl : {ω : BernoulliShift G (Fin n) | ∀ i : F, ω i.1⁻¹ = a i} =
      {ω : BernoulliShift G (Fin n) | ∀ h ∈ F', ω h ∈ t h} := by
    ext ω
    simp only [Set.mem_ofPred_eq, F', Finset.mem_map, Function.Embedding.coeFn_mk,
      forall_exists_index, and_imp]
    refine ⟨fun h k g hg hk ↦ ?_, fun h i ↦ ?_⟩
    · subst hk
      simpa only [t, inv_inv, hg, dite_true, Set.mem_singleton_iff] using h ⟨g, hg⟩
    · have hi' := h i.1⁻¹ i.1 i.2 rfl
      simpa only [t, inv_inv, i.2, dite_true, Set.mem_singleton_iff] using hi'
  have ht_meas : ∀ h ∈ F', MeasurableSet (t h) := fun h _ ↦ by
    dsimp only [t]; split_ifs <;> [exact .singleton _; exact .univ]
  rw [hS_cyl, measure_pi _ ht_meas]
  have hprod_eq : ∏ h ∈ F', ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) (t h) =
      ∏ _h ∈ F', (1 / (n : ℝ≥0∞)) := by
    refine Finset.prod_congr rfl fun h hh ↦ ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hh
    simp only [t, Function.Embedding.coeFn_mk, inv_inv, hg, dite_true,
      uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  rw [hprod_eq, Finset.prod_const, Finset.card_map]

private def rootTag (G : Type*) [Group G] : DisjointBernoulliUnion G → Fin 3 ⊕ Fin 2 :=
  elim (fun ω ↦ Sum.inl (ω 1)) (fun ω ↦ Sum.inr (ω 1))

private lemma measureReal_iInter_smul_inl {G : Type*} [Group G] {F : Finset G} (hFne : F.Nonempty)
    (a : F → Fin 3) :
    (DisjointBernoulliUnion.measure G).real
        (⋂ i : F, (i.1 • ·) ⁻¹' (rootTag G ⁻¹' {Sum.inl (a i)})) =
      (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ F.card := by
  let S : Set (BernoulliShift G (Fin 3)) := {ω₁ | ∀ i : F, ω₁ i.1⁻¹ = a i}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋂ i : F, (fun ω₁ : BernoulliShift G (Fin 3) ↦ ω₁ i.1⁻¹) ⁻¹' {a i} := by
      ext ω₁; simp [S]
    rw [hS_eq]
    exact MeasurableSet.iInter fun i ↦ measurable_eval i.1⁻¹ (.singleton _)
  have hset : (⋂ i : F, (i.1 • ·) ⁻¹' (rootTag G ⁻¹' {Sum.inl (a i)})) = inl '' S := by
    ext x
    rcases x with ω₁ | ω₂
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, rootTag,
        smul_inl, elim_inl, Sum.inl.injEq, BernoulliShift.smul_apply, mul_one, Set.mem_image, S]
      exact ⟨fun h ↦ ⟨ω₁, h, rfl⟩, fun ⟨_, hω', heq⟩ ↦ inl_injective heq ▸ hω'⟩
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, rootTag,
        smul_inr, elim_inr, Set.mem_image, inl_ne_inr, and_false, exists_false, iff_false,
        not_forall]
      obtain ⟨i₀, hi₀⟩ := hFne
      exact ⟨⟨i₀, hi₀⟩, Sum.inr_ne_inl⟩
  rw [hset, Measure.real, measure_image_inl hS_meas,
    measure_bernoulliShift_uniformOn_inv_coord F a, ENNReal.toReal_mul, ENNReal.toReal_pow]
  norm_num

private lemma measureReal_iInter_smul_inr {G : Type*} [Group G] {F : Finset G} (hFne : F.Nonempty)
    (b : F → Fin 2) :
    (DisjointBernoulliUnion.measure G).real
        (⋂ i : F, (i.1 • ·) ⁻¹' (rootTag G ⁻¹' {Sum.inr (b i)})) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ F.card := by
  let S : Set (BernoulliShift G (Fin 2)) := {ω₂ | ∀ i : F, ω₂ i.1⁻¹ = b i}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋂ i : F, (fun ω₂ : BernoulliShift G (Fin 2) ↦ ω₂ i.1⁻¹) ⁻¹' {b i} := by
      ext ω₂; simp [S]
    rw [hS_eq]
    exact MeasurableSet.iInter fun i ↦ measurable_eval i.1⁻¹ (.singleton _)
  have hset : (⋂ i : F, (i.1 • ·) ⁻¹' (rootTag G ⁻¹' {Sum.inr (b i)})) = inr '' S := by
    ext x
    rcases x with ω₁ | ω₂
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, rootTag,
        smul_inl, elim_inl, Set.mem_image, inr_ne_inl, and_false, exists_false, iff_false,
        not_forall]
      obtain ⟨i₀, hi₀⟩ := hFne
      exact ⟨⟨i₀, hi₀⟩, Sum.inl_ne_inr⟩
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, rootTag,
        smul_inr, elim_inr, Sum.inr.injEq, BernoulliShift.smul_apply, mul_one, Set.mem_image, S]
      exact ⟨fun h ↦ ⟨ω₂, h, rfl⟩, fun ⟨_, hω', heq⟩ ↦ inr_injective heq ▸ hω'⟩
  rw [hset, Measure.real, measure_image_inr hS_meas,
    measure_bernoulliShift_uniformOn_inv_coord F b, ENNReal.toReal_mul, ENNReal.toReal_pow]
  norm_num

/-- Lower bound `ENNReal.ofReal ((Real.log 3 + Real.log 2) / 2) ≤ amenableKSEntropy ...` for
`DisjointBernoulliUnion.measure G`. -/
theorem ofReal_avg_le_amenableKSEntropy {G : Type*} [Group G] :
    ENNReal.ofReal ((Real.log 3 + Real.log 2) / 2) ≤
      amenableKSEntropy G (DisjointBernoulliUnion.measure G) := by
  classical
  -- Step 1: Build the 5-part measurable fiber partition `P` from `rootTag G`.
  let μ := DisjointBernoulliUnion.measure G
  let tag : DisjointBernoulliUnion G → Fin 3 ⊕ Fin 2 := rootTag G
  have _ : DiscreteMeasurableSpace (Fin 3 ⊕ Fin 2) := ⟨fun s ↦ by
    rw [measurableSet_sum_iff]
    exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩
  have htag_meas : Measurable tag :=
    measurable_elim (_root_.measurable_inl.comp (measurable_eval 1))
      (_root_.measurable_inr.comp (measurable_eval 1))
  let P : Finpartition (Set.univ : Set (DisjointBernoulliUnion G)) := Finpartition.ofFibers tag
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A := fun _ hA ↦ by
    obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
    exact htag_meas MeasurableSet.of_discrete
  refine le_iSup₂_of_le P hP_meas (ENNReal.ofReal_le_ofReal ?_)
  refine le_amenablePartitionEntropy_iff.mpr fun F hFne ↦ ?_
  -- Step 2: Index parts of `P.groupRefinement F` by functions `F → Fin 3 ⊕ Fin 2`.
  have hparts_nonempty (c : Fin 3 ⊕ Fin 2) : tag ⁻¹' {c} ≠ ∅ := by
    rcases c with a | b
    · exact Set.nonempty_iff_ne_empty.mp ⟨inl (ofFn fun _ ↦ a), rfl⟩
    · exact Set.nonempty_iff_ne_empty.mp ⟨inr (ofFn fun _ ↦ b), rfl⟩
  have hinj_parts : Set.InjOn (fun c : Fin 3 ⊕ Fin 2 ↦ tag ⁻¹' {c})
      (Finset.univ : Finset (Fin 3 ⊕ Fin 2)) := fun c₁ _ c₂ _ h ↦ by
    dsimp only at h
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (hparts_nonempty c₁)
    have hx₂ : x ∈ tag ⁻¹' {c₂} := (Set.ext_iff.mp h x).mp hx
    exact hne ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx₂))
  have hmem_parts (c : Fin 3 ⊕ Fin 2) : tag ⁻¹' {c} ∈ P.parts := by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (hparts_nonempty c)
    have hce : tag x = c := Set.mem_singleton_iff.mp hx
    exact Finpartition.mem_ofFibers_parts.mpr ⟨x, by simp [hce]⟩
  let ePart : (Fin 3 ⊕ Fin 2) ≃ P.parts := Equiv.ofBijective
    (fun c ↦ ⟨tag ⁻¹' {c}, hmem_parts c⟩)
    ⟨fun c₁ c₂ h ↦ hinj_parts (Finset.mem_univ c₁) (Finset.mem_univ c₂) (congrArg Subtype.val h),
      fun A ↦ by
        obtain ⟨x, hx⟩ := Finpartition.mem_ofFibers_parts.mp A.2
        exact ⟨tag x, Subtype.ext hx⟩⟩
  have hsum : partitionEntropy μ (P.groupRefinement F) =
      ∑ u : F → (Fin 3 ⊕ Fin 2),
        Real.negMulLog (μ.real (⋂ i : F, (i.1 • ·) ⁻¹' (tag ⁻¹' {u i}))) := by
    rw [partitionEntropy_def, sum_parts_groupRefinement P F _ (by simp), tsum_fintype]
    exact (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl F) ePart) _ _ fun u ↦ rfl).symm
  -- Step 3: Split the sum into pure-left (`Fin 3`) and pure-right (`Fin 2`) configurations.
  let ι₁ : (F → Fin 3) → (F → Fin 3 ⊕ Fin 2) := fun u i ↦ Sum.inl (u i)
  let ι₂ : (F → Fin 2) → (F → Fin 3 ⊕ Fin 2) := fun u i ↦ Sum.inr (u i)
  have hι₁_inj : Function.Injective ι₁ := fun _ _ h ↦ funext fun i ↦ Sum.inl.inj (congrFun h i)
  have hι₂_inj : Function.Injective ι₂ := fun _ _ h ↦ funext fun i ↦ Sum.inr.inj (congrFun h i)
  have hdisj₁₂ : Disjoint (Finset.univ.image ι₁) (Finset.univ.image ι₂) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨_, _, hb⟩ := Finset.mem_image.mp h₂
      obtain ⟨i₀, hi₀⟩ := hFne
      exact Sum.inr_ne_inl (congrFun hb ⟨i₀, hi₀⟩)
  have hzero_rest : ∀ u : F → Fin 3 ⊕ Fin 2,
      u ∉ Finset.univ.image ι₁ ∪ Finset.univ.image ι₂ →
        Real.negMulLog (μ.real (⋂ i : F, (i.1 • ·) ⁻¹' (tag ⁻¹' {u i}))) = 0 := by
    intro u hu
    have hempty : (⋂ i : F, (i.1 • ·) ⁻¹' (tag ⁻¹' {u i})) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Set.mem_iInter] at hx
      rcases x with ω₁ | ω₂
      · apply hu; apply Finset.mem_union_left; rw [Finset.mem_image]
        have hu_inl (i : F) : ∃ a : Fin 3, u i = Sum.inl a := by
          have hi := hx i
          simp only [Set.mem_preimage, Set.mem_singleton_iff, tag, rootTag, smul_inl,
            elim_inl] at hi
          exact ⟨(i.1 • ω₁) 1, hi.symm⟩
        choose a ha using hu_inl
        exact ⟨a, Finset.mem_univ _, funext fun i ↦ (ha i).symm⟩
      · apply hu; apply Finset.mem_union_right; rw [Finset.mem_image]
        have hu_inr (i : F) : ∃ b : Fin 2, u i = Sum.inr b := by
          have hi := hx i
          simp only [Set.mem_preimage, Set.mem_singleton_iff, tag, rootTag, smul_inr,
            elim_inr] at hi
          exact ⟨(i.1 • ω₂) 1, hi.symm⟩
        choose b hb using hu_inr
        exact ⟨b, Finset.mem_univ _, funext fun i ↦ (hb i).symm⟩
    rw [hempty, Measure.real, measure_empty, ENNReal.toReal_zero, Real.negMulLog_zero]
  -- Step 4: Evaluate the Shannon entropy sum and divide by `F.card`.
  have hsum_eq :
      ∑ u : F → (Fin 3 ⊕ Fin 2),
          Real.negMulLog (μ.real (⋂ i : F, (i.1 • ·) ⁻¹' (tag ⁻¹' {u i}))) =
        Real.log 2 + (F.card : ℝ) * ((Real.log 3 + Real.log 2) / 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι₁ ∪ Finset.univ.image ι₂))
      (fun u _ hu ↦ hzero_rest u hu), Finset.sum_union hdisj₁₂,
      Finset.sum_image (fun _ _ _ _ h ↦ hι₁_inj h), Finset.sum_image (fun _ _ _ _ h ↦ hι₂_inj h)]
    have h1 :
        ∑ a : F → Fin 3, Real.negMulLog (μ.real (⋂ i : F, (i.1 • ·) ⁻¹' (tag ⁻¹' {ι₁ a i}))) =
          (3 : ℝ) ^ F.card * Real.negMulLog ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ F.card) := by
      simp_rw [μ, tag, ι₁, measureReal_iInter_smul_inl hFne, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
    have h2 :
        ∑ b : F → Fin 2, Real.negMulLog (μ.real (⋂ i : F, (i.1 • ·) ⁻¹' (tag ⁻¹' {ι₂ b i}))) =
          (2 : ℝ) ^ F.card * Real.negMulLog ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ F.card) := by
      simp_rw [μ, tag, ι₂, measureReal_iInter_smul_inr hFne, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
    rw [h1, h2, Real.negMulLog_mul, Real.negMulLog_mul]
    have h3_neg : Real.negMulLog ((1 / 3 : ℝ) ^ F.card) =
        (F.card : ℝ) * Real.log 3 * (1 / 3 : ℝ) ^ F.card := by
      rw [Real.negMulLog, Real.log_pow, one_div, Real.log_inv]; ring
    have h2_neg : Real.negMulLog ((1 / 2 : ℝ) ^ F.card) =
        (F.card : ℝ) * Real.log 2 * (1 / 2 : ℝ) ^ F.card := by
      rw [Real.negMulLog, Real.log_pow, one_div, Real.log_inv]; ring
    have hhalf_neg : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    rw [h3_neg, h2_neg, hhalf_neg]
    have h3_cancel : (3 : ℝ) ^ F.card * (1 / 3 : ℝ) ^ F.card = 1 := by
      rw [← mul_pow]; norm_num
    have h2_cancel : (2 : ℝ) ^ F.card * (1 / 2 : ℝ) ^ F.card = 1 := by
      rw [← mul_pow]; norm_num
    calc (3 : ℝ) ^ F.card * ((1 / 3 : ℝ) ^ F.card * ((1 / 2 : ℝ) * Real.log 2) +
            (1 / 2 : ℝ) * ((F.card : ℝ) * Real.log 3 * (1 / 3 : ℝ) ^ F.card)) +
          (2 : ℝ) ^ F.card * ((1 / 2 : ℝ) ^ F.card * ((1 / 2 : ℝ) * Real.log 2) +
            (1 / 2 : ℝ) * ((F.card : ℝ) * Real.log 2 * (1 / 2 : ℝ) ^ F.card))
        = ((3 : ℝ) ^ F.card * (1 / 3 : ℝ) ^ F.card) *
            ((1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * ((F.card : ℝ) * Real.log 3)) +
          ((2 : ℝ) ^ F.card * (1 / 2 : ℝ) ^ F.card) *
            ((1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * ((F.card : ℝ) * Real.log 2)) := by ring
      _ = Real.log 2 + (F.card : ℝ) * ((Real.log 3 + Real.log 2) / 2) := by
          rw [h3_cancel, h2_cancel]; ring
  rw [hsum, hsum_eq, le_div_iff₀ (Nat.cast_pos.mpr hFne.card_pos)]
  linarith [Real.log_nonneg one_le_two]

/-- For any infinite group `G` admitting Følner sets and any probability space `(K, ν)` with
`ENNReal.ofReal (Real.log 2) < amenableKSEntropy G (measure G ν)`, the generalized Bernoulli shift
`measure G ν` cannot be a mod-zero measurable factor of `DisjointBernoulliUnion.measure G`. -/
theorem not_isModZeroFactor_of_log_two_lt
    {G : Type*} [Group G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {K : Type*} [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (hlt : ENNReal.ofReal (Real.log 2) < amenableKSEntropy G (BernoulliShift.measure G ν)) :
    ¬ IsModZeroFactor G (BernoulliShift.measure G ν) (DisjointBernoulliUnion.measure G) := by
  rintro ⟨π, hπ⟩
  -- Step 1: Restrict `π` to the uniform 2-shift summand `inr` and push forward `μ₂`.
  let μ₂ := BernoulliShift.measure G (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))
  let π₂ : BernoulliShift G (Fin 2) → BernoulliShift G K := π ∘ inr
  let η : Measure (BernoulliShift G K) := μ₂.map π₂
  have hπ₂_meas : Measurable π₂ := hπ.1.measurable.comp measurable_inr
  have hmap_ac : μ₂.map inr ≪ DisjointBernoulliUnion.measure G :=
    Measure.absolutelyContinuous_of_le_smul (c := 2) (by
      rw [measure_def, smul_add]
      simp_rw [smul_smul,
        show (2 : ℝ≥0∞) * (1 / 2) = 1 by
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)],
        one_smul]
      exact Measure.le_intro fun s _ _ ↦ by
        rw [add_apply]
        exact le_add_of_nonneg_left (zero_le : (0 : ℝ≥0∞) ≤ _))
  -- Step 2: Show `η` is `G`-invariant and `η ≪ ν^{⊗ G}`, hence `η = ν^{⊗ G}` by ergodicity.
  have hπ₂_ae : ∀ g : G, ∀ᵐ ω₂ ∂μ₂, π₂ (g • ω₂) = g • π₂ ω₂ := fun g ↦
    ae_of_ae_map measurable_inr.aemeasurable (hmap_ac.ae_le (hπ.2 g))
  have : SMulInvariantMeasure G (BernoulliShift G K) η := ⟨fun g s hs ↦ by
    rw [Measure.map_apply hπ₂_meas (hs.preimage (measurable_const_smul g)),
      Measure.map_apply hπ₂_meas hs]
    have heq_set : (π₂ ⁻¹' ((g • ·) ⁻¹' s) : Set (BernoulliShift G (Fin 2))) =ᵐ[μ₂]
        (g • ·) ⁻¹' (π₂ ⁻¹' s) := by
      filter_upwards [hπ₂_ae g] with ω₂ hω₂
      simp [Set.mem_preimage, hω₂]
    rw [measure_congr heq_set]
    exact MeasureTheory.measure_preimage_smul μ₂ g (π₂ ⁻¹' s)⟩
  have hη_ac : η ≪ BernoulliShift.measure G ν := fun s hs ↦ by
    obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null hs
    refine measure_mono_null hst ?_
    have ht_pre : DisjointBernoulliUnion.measure G (π ⁻¹' t) = 0 := by
      rw [hπ.1.measure_preimage ht_meas.nullMeasurableSet, ht0]
    have hmap_t : (μ₂.map inr) (π ⁻¹' t) = 0 := hmap_ac ht_pre
    rw [Measure.map_apply measurable_inr (hπ.1.measurable ht_meas)] at hmap_t
    rw [Measure.map_apply hπ₂_meas ht_meas]
    exact hmap_t
  have hη_eq : η = BernoulliShift.measure G ν :=
    ErgodicSMul.eq_of_absolutelyContinuous G hη_ac
  -- Step 3: Conclude `ν^{⊗ G}` is a factor of `μ₂`, contradicting entropy monotonicity.
  have hfac₂ : IsModZeroFactor G (BernoulliShift.measure G ν) μ₂ :=
    ⟨π₂, ⟨hπ₂_meas, hη_eq⟩, hπ₂_ae⟩
  have hle₂ : amenableKSEntropy G (BernoulliShift.measure G ν) ≤ amenableKSEntropy G μ₂ :=
    amenableKSEntropy_le_of_isModZeroFactor hfac₂
  have hμ₂_ent : amenableKSEntropy G μ₂ = ENNReal.ofReal (Real.log 2) := by
    simpa [μ₂] using amenableKSEntropy_uniformOn_eq_log_card hG (K := Fin 2)
  rw [hμ₂_ent] at hle₂
  exact hlt.not_ge hle₂

/-- For any infinite group `G` admitting Følner sets and any `r : ℝ` with
`Real.log 2 < r ≤ (Real.log 3 + Real.log 2) / 2`, there exists a probability measure `ν` on
`Fin 3` whose generalized Bernoulli shift has finite amenable entropy
`ENNReal.ofReal r ≤ amenableKSEntropy G (DisjointBernoulliUnion.measure G)` yet is not a mod-zero
measurable factor of `DisjointBernoulliUnion.measure G`. -/
theorem exists_fin_three_not_isModZeroFactor
    {G : Type*} [Group G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {r : ℝ} (hr2 : Real.log 2 < r) (hr3 : r ≤ (Real.log 3 + Real.log 2) / 2) :
    ∃ (ν : Measure (Fin 3)) (_ : IsProbabilityMeasure ν),
      amenableKSEntropy G (BernoulliShift.measure G ν) = ENNReal.ofReal r ∧
      amenableKSEntropy G (BernoulliShift.measure G ν) ≤
        amenableKSEntropy G (DisjointBernoulliUnion.measure G) ∧
      amenableKSEntropy G (BernoulliShift.measure G ν) ≠ ⊤ ∧
      ¬ IsModZeroFactor G (BernoulliShift.measure G ν) (DisjointBernoulliUnion.measure G) := by
  have hr0 : 0 ≤ r := (Real.log_nonneg one_le_two).trans hr2.le
  have havg_le_3 : (Real.log 3 + Real.log 2) / 2 ≤ Real.log 3 := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)]
  obtain ⟨ν, hprob, hsum, _⟩ :=
    exists_probabilityMeasure_fin_shannonEntropy_eq (n := 3) (by omega) hr0 (hr3.trans havg_le_3)
  have hent : amenableKSEntropy G (BernoulliShift.measure G ν) = ENNReal.ofReal r := by
    rw [amenableKSEntropy_eq_of_hasFoelnerSets hG ν, hsum]
  have hle : amenableKSEntropy G (BernoulliShift.measure G ν) ≤
      amenableKSEntropy G (DisjointBernoulliUnion.measure G) := by
    rw [hent]
    exact (ENNReal.ofReal_le_ofReal hr3).trans ofReal_avg_le_amenableKSEntropy
  have hlt : ENNReal.ofReal (Real.log 2) < amenableKSEntropy G (BernoulliShift.measure G ν) := by
    rw [hent]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Real.log_nonneg one_le_two) hr2)).mpr hr2
  exact ⟨ν, hprob, hent, hle, hent ▸ ENNReal.ofReal_ne_top,
    not_isModZeroFactor_of_log_two_lt hG ν hlt⟩

end DisjointBernoulliUnion

end NonErgodicSharpness

end PaperLib.Dynamics.Ergodic
