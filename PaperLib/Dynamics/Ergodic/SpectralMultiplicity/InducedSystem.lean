module

public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Birecurrent Kakutani Automorphisms, Induced Measures, and Transitivity of Inducing

Given a measurable equivalence `T : X ≃ᵐ X` and a measurable subset `A ⊆ X`, Kakutani's ambient
first-return map `MeasureTheory.inducedMap T A` maps `A` into `A` and acts bijectively mod `0` on
any finite `T`-invariant measure space, yet need not be injective everywhere on `A` when points of
`A` enter `A` at a finite positive time whose targets fail backward recurrence. Restricting the
first-return action to the birecurrent locus `PaperLib.MeasureTheory.biRecurrentSet T A` inside `A`
and fixing its complement produces a genuine measurable equivalence
`PaperLib.MeasureTheory.inducedEquiv T hA : ↥A ≃ᵐ ↥A` in Lean with standard axioms, before
choosing any measure, with exact inversion `(inducedEquiv T hA).symm = inducedEquiv T.symm hA`.

Equipping `↥A` with the normalized induced measure
`PaperLib.MeasureTheory.inducedMeasure μ A = Measure.comap Subtype.val (μ[|A])`, Poincaré
recurrence gives `μ (A \ biRecurrentSet T A) = 0` for every finite `T`-invariant measure `μ`, so
`inducedEquiv T hA` agrees almost everywhere with Kakutani's first-return map and inherits measure
preservation, ergodicity, intrinsic atomlessness, and aperiodicity. Furthermore, inducing is
transitive across nested measurable cross-sections `A' ⊆ A` both at the level of normalized
measures (whenever `μ A ≠ ∞`) and almost everywhere at the level of induced automorphisms.

## Main declarations

- `PaperLib.MeasureTheory.infinitelyRecurrentSet`, `PaperLib.MeasureTheory.biRecurrentSet`: the
  forward infinitely recurrent locus `⋂ m, ⋃ n ≥ m + 1, f^[n] ⁻¹' A` and the symmetric birecurrent
  locus `A ∩ (infinitelyRecurrentSet T A ∩ infinitelyRecurrentSet T.symm A)`.
- `PaperLib.MeasureTheory.inducedMap_mem_biRecurrentSet`,
  `PaperLib.MeasureTheory.inducedMap_symm_inducedMap_of_mem_biRecurrentSet`: invariance of
  `biRecurrentSet T A` under `inducedMap T A` and exact inversion by `inducedMap T.symm A`.
- `PaperLib.MeasureTheory.MeasurePreserving.measure_diff_infinitelyRecurrentSet_eq_zero`,
  `PaperLib.MeasureTheory.MeasurePreserving.measure_diff_biRecurrentSet_eq_zero`: Poincaré
  recurrence fullness of the infinitely recurrent and birecurrent loci on finite measure spaces.
- `PaperLib.MeasureTheory.inducedEquiv`, `PaperLib.MeasureTheory.inducedEquiv_symm`,
  `PaperLib.MeasureTheory.inducedMeasure`,
  `PaperLib.MeasureTheory.map_subtype_coe_inducedMeasure`,
  `PaperLib.MeasureTheory.ae_coe_inducedEquiv_eq_inducedMap`,
  `PaperLib.MeasureTheory.instIsFiniteMeasureInducedMeasure`,
  `PaperLib.MeasureTheory.isProbabilityMeasure_inducedMeasure`: the Kakutani measurable equivalence
  on `↥A`, normalized induced measure, subspace pushforward identity, and almost-everywhere
  agreement.
- `PaperLib.MeasureTheory.MeasurePreserving.inducedEquiv`,
  `PaperLib.MeasureTheory.Ergodic.inducedEquiv`,
  `PaperLib.MeasureTheory.IsAtomless.inducedMeasure`,
  `PaperLib.MeasureTheory.IsAperiodic.inducedEquiv`: inheritance of measure preservation,
  ergodicity, atomlessness, and aperiodicity under inducing.
- `PaperLib.MeasureTheory.nestedSubtypeMeasurableEquiv`,
  `PaperLib.MeasureTheory.map_nestedSubtypeMeasurableEquiv_inducedMeasure`,
  `PaperLib.MeasureTheory.measurePreserving_nestedSubtypeMeasurableEquiv_inducedMeasure`,
  `PaperLib.MeasureTheory.nestedSubtypeMeasurableEquiv_inducedEquiv_of_mem_biRecurrentSet`,
  `PaperLib.MeasureTheory.ae_nestedSubtypeMeasurableEquiv_inducedEquiv`: canonical nested-subtype
  identification and transitivity of induced measures and induced automorphisms for `A' ⊆ A`.

## References

- S. Kakutani, *Induced measure preserving transformations*, Proc. Imp. Acad. Tokyo **19** (1943),
  635–641, DOI `10.3792/pia/1195573248`.
- K. Petersen, *Ergodic Theory*, Cambridge Studies in Advanced Mathematics 2, Cambridge
  University Press (1983), DOI `10.1017/cbo9780511608728`.
- P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer-Verlag (1982), DOI `10.1007/978-1-4612-5775-2`.
-/

public section

open _root_.MeasureTheory Set Filter Function
open scoped ENNReal ProbabilityTheory

namespace PaperLib.MeasureTheory

/-! ### 1. Infinitely Recurrent and Birecurrent Loci -/

section BiRecurrent

section SetDefs

variable {X : Type*}

/-- The forward infinitely recurrent set `⋂ m : ℕ, ⋃ n ≥ m + 1, f^[n] ⁻¹' A` of points whose
forward orbit under `f` visits `A` at arbitrarily large positive times. -/
def infinitelyRecurrentSet (f : X → X) (A : Set X) : Set X :=
  ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : m + 1 ≤ n), f^[n] ⁻¹' A

/-- Definitional unfolding of `PaperLib.MeasureTheory.infinitelyRecurrentSet`. -/
lemma infinitelyRecurrentSet_def (f : X → X) (A : Set X) :
    infinitelyRecurrentSet f A = ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : m + 1 ≤ n), f^[n] ⁻¹' A := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.infinitelyRecurrentSet`: `x` belongs to
`infinitelyRecurrentSet f A` iff for every `m : ℕ` there exists `n ≥ m + 1` with `f^[n] x ∈ A`. -/
@[grind =]
lemma mem_infinitelyRecurrentSet_iff {f : X → X} {A : Set X} {x : X} :
    x ∈ infinitelyRecurrentSet f A ↔ ∀ m : ℕ, ∃ n : ℕ, m + 1 ≤ n ∧ f^[n] x ∈ A := by
  simp [infinitelyRecurrentSet_def]

/-- Monotonicity of `PaperLib.MeasureTheory.infinitelyRecurrentSet` in the target set `A`. -/
lemma infinitelyRecurrentSet_mono {f : X → X} {A B : Set X} (h : A ⊆ B) :
    infinitelyRecurrentSet f A ⊆ infinitelyRecurrentSet f B := fun _ hx ↦ by
  rw [mem_infinitelyRecurrentSet_iff] at hx ⊢
  exact fun m ↦ (hx m).imp fun _ ⟨hmn, hnA⟩ ↦ ⟨hmn, h hnA⟩

/-- Every point of `infinitelyRecurrentSet f A` has finite first return time to `A`. -/
lemma firstReturnTime_ne_top_of_mem_infinitelyRecurrentSet {f : X → X} {A : Set X} {x : X}
    (hx : x ∈ infinitelyRecurrentSet f A) : firstReturnTime f A x ≠ ⊤ := by
  obtain ⟨n, hn1, hnA⟩ := (mem_infinitelyRecurrentSet_iff.mp hx) 0
  exact firstReturnTime_ne_top_iff.mpr ⟨n, hn1, hnA⟩

end SetDefs

section MeasurableEquivDefs

private lemma iterate_symm_iterate_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T : X → X)^[n] ((T.symm : X → X)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm x), T.apply_symm_apply]

private lemma symm_iterate_iterate_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T.symm : X → X)^[n] ((T : X → X)^[n] x) = x :=
  iterate_symm_iterate_apply T.symm n x

private lemma symm_iterate_iterate_of_le {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    {j k : ℕ} (hjk : j ≤ k) (x : X) :
    (T.symm : X → X)^[j] ((T : X → X)^[k] x) = (T : X → X)^[k - j] x := by
  conv_lhs => rw [(Nat.add_sub_of_le hjk).symm, iterate_add_apply]
  exact symm_iterate_iterate_apply T j _

variable {X : Type*} [MeasurableSpace X]

/-- Measurability of `infinitelyRecurrentSet f A` for measurable `f` and `A`. -/
lemma measurableSet_infinitelyRecurrentSet {f : X → X} {A : Set X}
    (hf : Measurable f) (hA : MeasurableSet A) :
    MeasurableSet (infinitelyRecurrentSet f A) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ hf.iterate n hA

/-- The birecurrent subset of `A` under a measurable equivalence `T : X ≃ᵐ X`, consisting of points
of `A` that return to `A` infinitely often under both `T` and `T.symm`. -/
def biRecurrentSet (T : X ≃ᵐ X) (A : Set X) : Set X :=
  A ∩ (infinitelyRecurrentSet T A ∩ infinitelyRecurrentSet T.symm A)

/-- Definitional unfolding of `PaperLib.MeasureTheory.biRecurrentSet`. -/
lemma biRecurrentSet_def (T : X ≃ᵐ X) (A : Set X) :
    biRecurrentSet T A = A ∩ (infinitelyRecurrentSet T A ∩ infinitelyRecurrentSet T.symm A) := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.biRecurrentSet`. -/
@[grind =]
lemma mem_biRecurrentSet_iff {T : X ≃ᵐ X} {A : Set X} {x : X} :
    x ∈ biRecurrentSet T A ↔
      x ∈ A ∧ (∀ m : ℕ, ∃ n : ℕ, m + 1 ≤ n ∧ (T : X → X)^[n] x ∈ A) ∧
        (∀ m : ℕ, ∃ n : ℕ, m + 1 ≤ n ∧ (T.symm : X → X)^[n] x ∈ A) := by
  simp [biRecurrentSet_def, mem_infinitelyRecurrentSet_iff]

/-- The birecurrent set `biRecurrentSet T A` is contained in `A`. -/
lemma biRecurrentSet_subset (T : X ≃ᵐ X) (A : Set X) : biRecurrentSet T A ⊆ A :=
  inter_subset_left

/-- Symmetry of the birecurrent set under replacing `T` by `T.symm`. -/
@[simp]
lemma biRecurrentSet_symm (T : X ≃ᵐ X) (A : Set X) :
    biRecurrentSet T.symm A = biRecurrentSet T A := by
  simp only [biRecurrentSet_def, MeasurableEquiv.symm_symm,
    inter_comm (infinitelyRecurrentSet T.symm A)]

/-- Measurability of `biRecurrentSet T A` whenever `A` is measurable. -/
lemma measurableSet_biRecurrentSet (T : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (biRecurrentSet T A) :=
  hA.inter ((measurableSet_infinitelyRecurrentSet T.measurable hA).inter
    (measurableSet_infinitelyRecurrentSet T.symm.measurable hA))

/-- Every point of `biRecurrentSet T A` has finite first return time to `A` under `T`. -/
lemma firstReturnTime_ne_top_of_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} {x : X}
    (hx : x ∈ biRecurrentSet T A) : firstReturnTime T A x ≠ ⊤ :=
  firstReturnTime_ne_top_of_mem_infinitelyRecurrentSet hx.2.1

/-- Every point `x ∈ biRecurrentSet T A` admits a strictly positive natural number `k ≥ 1` with
`firstReturnTime T A x = (k : ℕ∞)`. -/
lemma exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} {x : X}
    (hx : x ∈ biRecurrentSet T A) :
    ∃ k : ℕ, 1 ≤ k ∧ firstReturnTime T A x = (k : ℕ∞) := by
  have hne := firstReturnTime_ne_top_of_mem_biRecurrentSet hx
  cases h : firstReturnTime T A x using ENat.recTopCoe with
  | top => exact (hne h).elim
  | coe k => exact ⟨k, (firstReturnTime_eq_nat_iff.mp h).1, rfl⟩

/-- Kakutani's ambient first-return map `inducedMap T A` maps `biRecurrentSet T A` into itself. -/
theorem inducedMap_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} {x : X}
    (hx : x ∈ biRecurrentSet T A) : inducedMap T A x ∈ biRecurrentSet T A := by
  obtain ⟨k, _, hret⟩ := exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet hx
  rcases mem_biRecurrentSet_iff.mp hx with ⟨_, hfwd, hbwd⟩
  rw [inducedMap_of_firstReturnTime_eq_nat hret, mem_biRecurrentSet_iff]
  refine ⟨(firstReturnTime_eq_nat_iff.mp hret).2.1, fun m ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨n, hn, hnA⟩ := hfwd (k + m)
    refine ⟨n - k, by omega, ?_⟩
    rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · obtain ⟨n, hn, hnA⟩ := hbwd m
    refine ⟨n + k, by omega, ?_⟩
    rwa [iterate_add_apply, symm_iterate_iterate_apply]

/-- For `x ∈ biRecurrentSet T A`, the backward first return time of `inducedMap T A x` under
`T.symm` equals the forward first return time `firstReturnTime T A x`. -/
theorem firstReturnTime_symm_inducedMap_of_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} {x : X}
    (hx : x ∈ biRecurrentSet T A) :
    firstReturnTime T.symm A (inducedMap T A x) = firstReturnTime T A x := by
  obtain ⟨k, hk1, hret⟩ := exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet hx
  obtain ⟨_, _, hkmin⟩ := firstReturnTime_eq_nat_iff.mp hret
  rw [hret, inducedMap_of_firstReturnTime_eq_nat hret, firstReturnTime_eq_nat_iff]
  refine ⟨hk1, by simpa only [symm_iterate_iterate_apply] using hx.1, fun j hj1 hjk ↦ ?_⟩
  rw [symm_iterate_iterate_of_le T hjk.le]
  exact hkmin (k - j) (by omega) (by omega)

/-- Exact inversion on `biRecurrentSet T A`: applying `inducedMap T.symm A` after `inducedMap T A`
recovers `x`. -/
theorem inducedMap_symm_inducedMap_of_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} {x : X}
    (hx : x ∈ biRecurrentSet T A) :
    inducedMap T.symm A (inducedMap T A x) = x := by
  obtain ⟨k, _, hret⟩ := exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet hx
  have hsymm : firstReturnTime T.symm A (inducedMap T A x) = (k : ℕ∞) :=
    (firstReturnTime_symm_inducedMap_of_mem_biRecurrentSet hx).trans hret
  rw [inducedMap_of_firstReturnTime_eq_nat hsymm, inducedMap_of_firstReturnTime_eq_nat hret,
    symm_iterate_iterate_apply]

/-- Symmetric exact inversion on `biRecurrentSet T A`: applying `inducedMap T A` after
`inducedMap T.symm A` recovers `x`. -/
theorem inducedMap_inducedMap_symm_of_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} {x : X}
    (hx : x ∈ biRecurrentSet T A) :
    inducedMap T A (inducedMap T.symm A x) = x :=
  inducedMap_symm_inducedMap_of_mem_biRecurrentSet (T := T.symm)
    ((biRecurrentSet_symm T A).symm ▸ hx)

end MeasurableEquivDefs

section PoincareFullness

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Poincaré infinite recurrence**: for any map `f : X → X` preserving a finite measure `μ` and
any measurable set `A`, the points of `A` that fail to return infinitely often have measure `0`. -/
theorem MeasurePreserving.measure_diff_infinitelyRecurrentSet_eq_zero [IsFiniteMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) {A : Set X} (hA : MeasurableSet A) :
    μ (A \ infinitelyRecurrentSet f A) = 0 := by
  let N₀ : Set X := A ∩ {x : X | firstReturnTime f A x = ⊤}
  have hN₀m : MeasurableSet N₀ :=
    hA.inter (measurable_firstReturnTime hf.measurable hA (measurableSet_singleton ⊤))
  have hμN₀ : μ N₀ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hf.ae_firstReturnTime_ne_top hA.nullMeasurableSet] with x hx hxN
    exact hx hxN.1 hxN.2
  have hU_null : μ (⋃ k : ℕ, f^[k] ⁻¹' N₀) = 0 := measure_iUnion_null fun k ↦ by
    rw [(hf.iterate k).measure_preimage hN₀m.nullMeasurableSet, hμN₀]
  refine measure_mono_null (fun x ⟨hxA, hxNot⟩ ↦ ?_) hU_null
  rw [mem_infinitelyRecurrentSet_iff] at hxNot
  push Not at hxNot
  obtain ⟨m, hm⟩ := hxNot
  classical
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun k ↦ f^[k] x ∈ A)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), hxA⟩
  let k : ℕ := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hkA : f^[k] x ∈ A := (Finset.mem_filter.mp hkS).2
  refine mem_iUnion.mpr ⟨k, hkA, firstReturnTime_eq_top_iff.mpr fun r hr1 hrA ↦ ?_⟩
  rw [← iterate_add_apply] at hrA
  by_cases hle : r + k ≤ m
  · have hrkS : r + k ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hrA⟩
    have hmax : r + k ≤ k := Finset.le_max' S (r + k) hrkS
    omega
  · exact hm (r + k) (by omega) hrA

/-- For a measurable equivalence `T : X ≃ᵐ X` preserving a finite measure `μ` and any measurable
set `A`, the non-birecurrent complement `A \ biRecurrentSet T A` has `μ`-measure zero. -/
theorem MeasurePreserving.measure_diff_biRecurrentSet_eq_zero [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    μ (A \ biRecurrentSet T A) = 0 := by
  refine measure_mono_null ?_ (measure_union_null
    (MeasurePreserving.measure_diff_infinitelyRecurrentSet_eq_zero hT hA)
    (MeasurePreserving.measure_diff_infinitelyRecurrentSet_eq_zero (hT.symm T) hA))
  rintro x ⟨hxA, hxNot⟩
  by_cases h1 : x ∈ infinitelyRecurrentSet T A
  · exact Or.inr ⟨hxA, fun h2 ↦ hxNot ⟨hxA, h1, h2⟩⟩
  · exact Or.inl ⟨hxA, h1⟩

end PoincareFullness

end BiRecurrent

/-! ### 2. Kakutani Measurable Equivalence `inducedEquiv` and Normalized `inducedMeasure` -/

section InducedEquivAndMeasure

private noncomputable def inducedEquivFun {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (A : Set X) (x : ↥A) : ↥A :=
  let := Classical.propDecidable
  if x.1 ∈ biRecurrentSet T A then ⟨inducedMap T A x.1, mapsTo_inducedMap T A x.2⟩ else x

private lemma inducedEquivFun_of_mem {X : Type*} [MeasurableSpace X]
    {T : X ≃ᵐ X} {A : Set X} {x : ↥A} (hx : x.1 ∈ biRecurrentSet T A) :
    inducedEquivFun T A x = ⟨inducedMap T A x.1, mapsTo_inducedMap T A x.2⟩ := by
  classical
  simp [inducedEquivFun, hx]

private lemma inducedEquivFun_of_notMem {X : Type*} [MeasurableSpace X]
    {T : X ≃ᵐ X} {A : Set X} {x : ↥A} (hx : x.1 ∉ biRecurrentSet T A) :
    inducedEquivFun T A x = x := by
  classical
  simp [inducedEquivFun, hx]

private lemma inducedEquivFun_left_inv {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (A : Set X) : LeftInverse (inducedEquivFun T.symm A) (inducedEquivFun T A) := by
  intro x
  by_cases hx : x.1 ∈ biRecurrentSet T A
  · have hy : inducedMap T A x.1 ∈ biRecurrentSet T.symm A := by
      rw [biRecurrentSet_symm]
      exact inducedMap_mem_biRecurrentSet hx
    rw [inducedEquivFun_of_mem hx, inducedEquivFun_of_mem hy]
    exact Subtype.ext (inducedMap_symm_inducedMap_of_mem_biRecurrentSet hx)
  · have hx' : x.1 ∉ biRecurrentSet T.symm A := by rwa [biRecurrentSet_symm]
    rw [inducedEquivFun_of_notMem hx, inducedEquivFun_of_notMem hx']

private lemma measurable_inducedEquivFun {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) :
    Measurable (inducedEquivFun T A) := by
  let B : Set ↥A := Subtype.val ⁻¹' biRecurrentSet T A
  have hBm : MeasurableSet B := measurable_subtype_coe (measurableSet_biRecurrentSet T hA)
  let g : ↥A → ↥A := fun x ↦ ⟨inducedMap T A x.1, mapsTo_inducedMap T A x.2⟩
  have hgm : Measurable g :=
    ((measurable_inducedMap T.measurable hA).comp measurable_subtype_coe).subtype_mk
  intro S hS
  have hEq : inducedEquivFun T A ⁻¹' S = (B ∩ g ⁻¹' S) ∪ (Bᶜ ∩ S) := by
    ext x
    simp only [mem_preimage, inducedEquivFun, B, g, mem_union, mem_inter_iff, mem_compl_iff]
    split_ifs with hx <;> tauto
  exact hEq ▸ (hBm.inter (hgm hS)).union (hBm.compl.inter hS)

variable {X : Type*} [MeasurableSpace X]

/-- Kakutani's induced measurable equivalence `T_A : ↥A ≃ᵐ ↥A` associated to `T : X ≃ᵐ X` and a
measurable subset `A`, acting as Kakutani's first-return map on `biRecurrentSet T A` and as the
identity on `A \ biRecurrentSet T A`. -/
noncomputable def inducedEquiv (T : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) : ↥A ≃ᵐ ↥A where
  toFun := inducedEquivFun T A
  invFun := inducedEquivFun T.symm A
  left_inv := inducedEquivFun_left_inv T A
  right_inv := inducedEquivFun_left_inv T.symm A
  measurable_toFun := measurable_inducedEquivFun T hA
  measurable_invFun := measurable_inducedEquivFun T.symm hA

/-- Pointwise definitional unfolding of `PaperLib.MeasureTheory.inducedEquiv`. -/
lemma inducedEquiv_def (T : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) (x : ↥A) :
    inducedEquiv T hA x =
      (let := Classical.propDecidable
       if x.1 ∈ biRecurrentSet T A then
         ⟨inducedMap T A x.1, mapsTo_inducedMap T A x.2⟩
       else x) := by
  rfl

/-- Symmetry of Kakutani's induced equivalence: `(inducedEquiv T hA).symm = inducedEquiv T.symm hA`.
-/
@[simp]
theorem inducedEquiv_symm (T : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) :
    (inducedEquiv T hA).symm = inducedEquiv T.symm hA := by
  ext x
  rfl

/-- On `biRecurrentSet T A`, `inducedEquiv T hA` evaluates in `X` to `inducedMap T A x.1`. -/
@[grind =]
lemma coe_inducedEquiv_of_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} (hA : MeasurableSet A)
    {x : ↥A} (hx : x.1 ∈ biRecurrentSet T A) :
    (inducedEquiv T hA x : X) = inducedMap T A x.1 := by
  classical
  rw [inducedEquiv_def]
  simp [hx]

/-- Outside `biRecurrentSet T A`, `inducedEquiv T hA` fixes `x` in `X`. -/
@[grind =]
lemma coe_inducedEquiv_of_notMem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} (hA : MeasurableSet A)
    {x : ↥A} (hx : x.1 ∉ biRecurrentSet T A) :
    (inducedEquiv T hA x : X) = x.1 := by
  classical
  rw [inducedEquiv_def]
  simp [hx]

/-- Outside `biRecurrentSet T A`, `inducedEquiv T hA` fixes `x` in `↥A`. -/
lemma inducedEquiv_of_notMem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} (hA : MeasurableSet A)
    {x : ↥A} (hx : x.1 ∉ biRecurrentSet T A) :
    inducedEquiv T hA x = x :=
  Subtype.ext (coe_inducedEquiv_of_notMem_biRecurrentSet hA hx)

/-- Every forward iterate of `inducedEquiv T hA` preserves membership in `biRecurrentSet T A`. -/
lemma coe_iterate_inducedEquiv_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X} (hA : MeasurableSet A)
    {x : ↥A} (hx : x.1 ∈ biRecurrentSet T A) (m : ℕ) :
    ((inducedEquiv T hA)^[m] x : X) ∈ biRecurrentSet T A := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [iterate_succ_apply', coe_inducedEquiv_of_mem_biRecurrentSet hA ih]
    exact inducedMap_mem_biRecurrentSet ih

/-- Named convenience witness that `↥A` inherits `MeasurableSpace.CountablyGenerated` from `X`. -/
lemma countablyGenerated_subtype [MeasurableSpace.CountablyGenerated X] (A : Set X) :
    MeasurableSpace.CountablyGenerated ↥A :=
  inferInstance

/-- Named convenience witness that `↥A` inherits `MeasurableSpace.CountablySeparated` from `X`. -/
lemma countablySeparated_subtype [MeasurableSpace.CountablySeparated X] (A : Set X) :
    MeasurableSpace.CountablySeparated ↥A :=
  MeasurableSpace.Subtype.countablySeparated

/-- The normalized induced measure on `↥A`, defined as the subspace pullback
`Measure.comap Subtype.val (μ[|A])` of the conditioned measure `μ[|A] = (μ A)⁻¹ • μ.restrict A`. -/
noncomputable def inducedMeasure (μ : Measure X) (A : Set X) : Measure ↥A :=
  Measure.comap Subtype.val (μ[|A])

/-- Definitional unfolding of `PaperLib.MeasureTheory.inducedMeasure`. -/
lemma inducedMeasure_def (μ : Measure X) (A : Set X) :
    inducedMeasure μ A = Measure.comap Subtype.val (μ[|A]) := by
  rfl

/-- Explicit evaluation of `inducedMeasure μ A S` for measurable `A`:
`inducedMeasure μ A S = (μ A)⁻¹ * μ (Subtype.val '' S)`. -/
theorem inducedMeasure_apply {μ : Measure X} {A : Set X} (hA : MeasurableSet A) (S : Set ↥A) :
    inducedMeasure μ A S = (μ A)⁻¹ * μ (Subtype.val '' S) := by
  rw [inducedMeasure_def, comap_subtype_coe_apply hA, ProbabilityTheory.cond_apply hA,
    inter_eq_right.mpr (Subtype.coe_image_subset A S)]

/-- Preimage evaluation of `inducedMeasure μ A` on `Subtype.val ⁻¹' B` for measurable `A`. -/
theorem inducedMeasure_preimage {μ : Measure X} {A : Set X} (hA : MeasurableSet A) (B : Set X) :
    inducedMeasure μ A (Subtype.val ⁻¹' B) = (μ A)⁻¹ * μ (A ∩ B) := by
  rw [inducedMeasure_apply hA, Subtype.image_preimage_coe]

/-- Pushing `inducedMeasure μ A` forward along `Subtype.val : ↥A → X` recovers `μ[|A]`. -/
@[simp]
theorem map_subtype_coe_inducedMeasure {μ : Measure X} {A : Set X} (hA : MeasurableSet A) :
    Measure.map Subtype.val (inducedMeasure μ A) = μ[|A] := by
  rw [inducedMeasure_def, map_comap_subtype_coe hA]
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]

/-- The inclusion `Subtype.val : ↥A → X` is measure-preserving from `inducedMeasure μ A` to `μ[|A]`
whenever `A` is measurable. -/
theorem measurePreserving_subtype_coe_inducedMeasure {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) :
    MeasurePreserving Subtype.val (inducedMeasure μ A) (μ[|A]) :=
  ⟨measurable_subtype_coe, map_subtype_coe_inducedMeasure hA⟩

/-- `inducedMeasure μ A` is always a finite measure. -/
instance instIsFiniteMeasureInducedMeasure (μ : Measure X) (A : Set X) :
    IsFiniteMeasure (inducedMeasure μ A) := by
  rw [inducedMeasure_def]
  exact IsFiniteMeasure_comap Subtype.val

/-- When `A` is measurable with `0 < μ A < ∞` (`μ A ≠ 0` and `μ A ≠ ∞`), `inducedMeasure μ A` is a
probability measure on `↥A`. -/
theorem isProbabilityMeasure_inducedMeasure {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) (hpos : μ A ≠ 0) (hfin : μ A ≠ ∞) :
    IsProbabilityMeasure (inducedMeasure μ A) := by
  refine ⟨?_⟩
  rw [inducedMeasure_apply hA, Subtype.coe_image_univ, ENNReal.inv_mul_cancel hpos hfin]

/-- On a finite measure space, `inducedMeasure μ A` is a probability measure whenever `A` is
measurable and `μ A ≠ 0`. -/
theorem isProbabilityMeasure_inducedMeasure_of_ne_zero {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) (hpos : μ A ≠ 0) :
    IsProbabilityMeasure (inducedMeasure μ A) :=
  isProbabilityMeasure_inducedMeasure hA hpos (measure_ne_top μ A)

/-- Under a finite `T`-invariant measure `μ`, `inducedMeasure μ A`-almost every point of `↥A`
belongs to `biRecurrentSet T A`. -/
theorem MeasurePreserving.ae_coe_mem_biRecurrentSet {μ : Measure X} [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂(inducedMeasure μ A), x.1 ∈ biRecurrentSet T A := by
  rw [ae_iff, inducedMeasure_apply hA]
  have hsub : Subtype.val '' {x : ↥A | x.1 ∉ biRecurrentSet T A} ⊆ A \ biRecurrentSet T A := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  rw [measure_mono_null hsub
    (MeasurePreserving.measure_diff_biRecurrentSet_eq_zero hT hA), mul_zero]

/-- On a finite `T`-invariant measure space, `(inducedEquiv T hA x : X)` agrees
`(inducedMeasure μ A)`-almost everywhere with Kakutani's ambient `inducedMap T A x.1`. -/
theorem ae_coe_inducedEquiv_eq_inducedMap {μ : Measure X} [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂(inducedMeasure μ A), (inducedEquiv T hA x : X) = inducedMap T A x.1 := by
  filter_upwards [MeasurePreserving.ae_coe_mem_biRecurrentSet hT hA] with x hx
  exact coe_inducedEquiv_of_mem_biRecurrentSet hA hx

end InducedEquivAndMeasure

/-! ### 3. Dynamical and Structural Inheritance -/

section Inheritance

variable {X : Type*} [MeasurableSpace X]

/-- Kakutani's induced measurable equivalence `inducedEquiv T hA` preserves `inducedMeasure μ A`
for any `T : X ≃ᵐ X` preserving a finite measure `μ`. -/
theorem MeasurePreserving.inducedEquiv {μ : Measure X} [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    MeasurePreserving (PaperLib.MeasureTheory.inducedEquiv T hA) (inducedMeasure μ A)
      (inducedMeasure μ A) := by
  let g : ↥A → ↥A := fun x ↦ ⟨inducedMap T A x.1, mapsTo_inducedMap T A x.2⟩
  have hgm : Measurable g :=
    ((measurable_inducedMap T.measurable hA).comp measurable_subtype_coe).subtype_mk
  have hae : (PaperLib.MeasureTheory.inducedEquiv T hA : ↥A → ↥A) =ᵐ[inducedMeasure μ A] g := by
    filter_upwards [MeasurePreserving.ae_coe_mem_biRecurrentSet hT hA] with x hx
    exact Subtype.ext (coe_inducedEquiv_of_mem_biRecurrentSet hA hx)
  refine ⟨(PaperLib.MeasureTheory.inducedEquiv T hA).measurable, ?_⟩
  rw [Measure.map_congr hae]
  have hpush : Measure.map Subtype.val (Measure.map g (inducedMeasure μ A)) =
      Measure.map Subtype.val (inducedMeasure μ A) := by
    rw [Measure.map_map measurable_subtype_coe hgm,
      show Subtype.val ∘ g = inducedMap T A ∘ Subtype.val from rfl,
      ← Measure.map_map (measurable_inducedMap T.measurable hA) measurable_subtype_coe,
      map_subtype_coe_inducedMeasure hA]
    unfold ProbabilityTheory.cond
    rw [Measure.map_smul (μ A)⁻¹ (measurable_inducedMap T.measurable hA).aemeasurable,
      (hT.inducedMap_restrict hA).map_eq]
  refine Measure.ext fun S hS ↦ ?_
  have hSm : MeasurableSet (Subtype.val '' S) :=
    (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr hS
  have hpre : Subtype.val ⁻¹' (Subtype.val '' S) = S :=
    preimage_image_eq S Subtype.val_injective
  simpa only [Measure.map_apply measurable_subtype_coe hSm, hpre] using
    congrArg (fun ν : Measure X ↦ ν (Subtype.val '' S)) hpush

/-- Kakutani's induced measurable equivalence `inducedEquiv T hA` inherits ergodicity with respect
to `inducedMeasure μ A` from an ergodic equivalence `T` on a finite measure space. -/
theorem Ergodic.inducedEquiv {μ : Measure X} [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ) {A : Set X} (hA : MeasurableSet A) :
    Ergodic (PaperLib.MeasureTheory.inducedEquiv T hA) (inducedMeasure μ A) := by
  have hmp : MeasurePreserving (PaperLib.MeasureTheory.inducedEquiv T hA) (inducedMeasure μ A)
      (inducedMeasure μ A) :=
    MeasurePreserving.inducedEquiv hT.toMeasurePreserving hA
  refine Ergodic.of_preimage_eq hmp fun S hS hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  let B : Set X := Subtype.val '' S
  have hBm : MeasurableSet B := (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr hS
  have hBA : B ⊆ A := Subtype.coe_image_subset A S
  have hpreB : Subtype.val ⁻¹' B = S := preimage_image_eq S Subtype.val_injective
  have hae_res : ∀ᵐ y ∂(μ.restrict A), y ∈ biRecurrentSet T A := by
    rw [ae_iff, Measure.restrict_apply' hA]
    have hEq : {a : X | a ∉ biRecurrentSet T A} ∩ A = A \ biRecurrentSet T A := by
      ext; simp [and_comm]
    rw [hEq]
    exact MeasurePreserving.measure_diff_biRecurrentSet_eq_zero hT.toMeasurePreserving hA
  have hB_inv : inducedMap T A ⁻¹' B =ᵐ[μ.restrict A] B := by
    filter_upwards [hae_res] with y hy
    simp only [mem_preimage]
    let x : ↥A := ⟨y, hy.1⟩
    have hxEq : inducedMap T A y = (PaperLib.MeasureTheory.inducedEquiv T hA x : X) :=
      (coe_inducedEquiv_of_mem_biRecurrentSet hA (x := x) hy).symm
    rw [hxEq]
    change PaperLib.MeasureTheory.inducedEquiv T hA x ∈ Subtype.val ⁻¹' B ↔ x ∈ Subtype.val ⁻¹' B
    rw [hpreB, ← mem_preimage, hinv]
  rcases (hT.inducedMap_restrict hA).measure_self_or_compl_eq_zero hBm.nullMeasurableSet hB_inv
    with hB0 | hBc0
  · left
    rw [ae_eq_empty, inducedMeasure_apply hA]
    rw [Measure.restrict_apply hBm, inter_eq_left.mpr hBA] at hB0
    simp [B, hB0]
  · right
    rw [ae_eq_univ, inducedMeasure_apply hA]
    rw [Measure.restrict_apply hBm.compl] at hBc0
    have himg : Subtype.val '' Sᶜ = Bᶜ ∩ A := by
      ext y
      refine ⟨?_, fun ⟨hyB, hyA⟩ ↦ ⟨⟨y, hyA⟩, fun hxS ↦ hyB ⟨⟨y, hyA⟩, hxS, rfl⟩, rfl⟩⟩
      rintro ⟨x, hxS, rfl⟩
      exact ⟨fun hxB ↦ hxS (hpreB ▸ hxB), x.2⟩
    rw [himg, hBc0, mul_zero]

/-- If `μ` is intrinsically atomless on `X` and `A` is measurable, then `inducedMeasure μ A` is
intrinsically atomless on `↥A`. -/
theorem IsAtomless.inducedMeasure {μ : Measure X} [IsAtomless μ] {A : Set X}
    (hA : MeasurableSet A) : IsAtomless (PaperLib.MeasureTheory.inducedMeasure μ A) where
  exists_lt_lt S hS hpos := by
    rw [inducedMeasure_apply hA] at hpos
    obtain ⟨hinv_pos, hES_pos⟩ := ENNReal.mul_pos_iff.mp hpos
    have hEm : MeasurableSet (Subtype.val '' S) :=
      (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr hS
    have hμA_pos : 0 < μ A :=
      hES_pos.trans_le (measure_mono (Subtype.coe_image_subset A S))
    have hinv_fin : (μ A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hμA_pos.ne'
    obtain ⟨F, hFm, hFsub, hFpos, hFlt⟩ := IsAtomless.exists_lt_lt hEm hES_pos
    let T_sub : Set ↥A := Subtype.val ⁻¹' F
    have hTsub_S : T_sub ⊆ S := fun x hx ↦ by
      rcases hFsub hx with ⟨y, hyS, hyEq⟩
      exact Subtype.val_injective hyEq ▸ hyS
    have himgF : Subtype.val '' T_sub = F := by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr
        (hFsub.trans (Subtype.coe_image_subset A S))]
    refine ⟨T_sub, measurable_subtype_coe hFm, hTsub_S, ?_, ?_⟩
    · rw [inducedMeasure_apply hA, himgF]
      exact ENNReal.mul_pos hinv_pos.ne' hFpos.ne'
    · rw [inducedMeasure_apply hA, inducedMeasure_apply hA, himgF]
      simpa only [mul_comm (μ A)⁻¹] using ENNReal.mul_lt_mul_right hinv_pos.ne' hinv_fin hFlt

private lemma exists_iterate_eq_of_mem_biRecurrentSet {T : X ≃ᵐ X} {A : Set X}
    (hA : MeasurableSet A) {x : ↥A} (hx : x.1 ∈ biRecurrentSet T A) (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧
      ((PaperLib.MeasureTheory.inducedEquiv T hA)^[m] x : X) = (T : X → X)^[k] x.1 := by
  induction m with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨k, hmk, hkEq⟩ := ih
    have hy_bi : ((PaperLib.MeasureTheory.inducedEquiv T hA)^[m] x : X) ∈ biRecurrentSet T A :=
      coe_iterate_inducedEquiv_mem_biRecurrentSet hA hx m
    obtain ⟨r, hr1, hret⟩ := exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet hy_bi
    refine ⟨r + k, by omega, ?_⟩
    rw [iterate_succ_apply', coe_inducedEquiv_of_mem_biRecurrentSet hA hy_bi,
      inducedMap_of_firstReturnTime_eq_nat hret, hkEq, ← iterate_add_apply]

/-- Kakutani's induced measurable equivalence `inducedEquiv T hA` inherits aperiodicity with
respect to `inducedMeasure μ A` from an aperiodic finite-measure-preserving equivalence `T`. -/
theorem IsAperiodic.inducedEquiv {μ : Measure X} [IsFiniteMeasure μ] {T : X ≃ᵐ X}
    [IsAperiodic T μ] (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    IsAperiodic (PaperLib.MeasureTheory.inducedEquiv T hA) (inducedMeasure μ A) := by
  rw [isAperiodic_iff_measure_periodicPts_eq_zero, inducedMeasure_apply hA]
  have hsub : Subtype.val '' Function.periodicPts (PaperLib.MeasureTheory.inducedEquiv T hA) ⊆
      (A \ biRecurrentSet T A) ∪ Function.periodicPts T := by
    rintro _ ⟨x, hxPer, rfl⟩
    by_cases hx_bi : x.1 ∈ biRecurrentSet T A
    · right
      rcases Function.mem_periodicPts.mp hxPer with ⟨m, hm_pos, hm_fix⟩
      obtain ⟨k, hmk, hkEq⟩ := exists_iterate_eq_of_mem_biRecurrentSet hA hx_bi m
      refine Function.mem_periodicPts.mpr ⟨k, lt_of_lt_of_le hm_pos hmk, ?_⟩
      change (T : X → X)^[k] x.1 = x.1
      rw [← hkEq, hm_fix]
    · exact Or.inl ⟨x.2, hx_bi⟩
  have hnull : μ ((A \ biRecurrentSet T A) ∪ Function.periodicPts T) = 0 :=
    measure_union_null (MeasurePreserving.measure_diff_biRecurrentSet_eq_zero hT hA)
      (IsAperiodic.measure_periodicPts (T := T) (μ := μ))
  rw [measure_mono_null hsub hnull, mul_zero]

end Inheritance

/-! ### 4. Transitivity of Inducing on Nested Cross-Sections -/

section Transitivity

section NestedEquivAndMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The canonical measurable equivalence `↥(Subtype.val ⁻¹' A' : Set ↥A) ≃ᵐ ↥A'` identifying a
nested subspace of `↥A` with `↥A'` when `A' ⊆ A`. -/
def nestedSubtypeMeasurableEquiv {A A' : Set X} (hsub : A' ⊆ A) :
    ↥(Subtype.val ⁻¹' A' : Set ↥A) ≃ᵐ ↥A' where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hsub y.2⟩, y.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  measurable_toFun := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := measurable_subtype_coe.subtype_mk.subtype_mk

/-- Forward application of `PaperLib.MeasureTheory.nestedSubtypeMeasurableEquiv`. -/
@[grind =]
lemma nestedSubtypeMeasurableEquiv_apply {A A' : Set X} (hsub : A' ⊆ A)
    (x : ↥(Subtype.val ⁻¹' A' : Set ↥A)) :
    nestedSubtypeMeasurableEquiv hsub x = ⟨x.1.1, x.2⟩ := by
  rfl

/-- Coercion to `X` of `PaperLib.MeasureTheory.nestedSubtypeMeasurableEquiv`. -/
@[simp]
lemma coe_nestedSubtypeMeasurableEquiv {A A' : Set X} (hsub : A' ⊆ A)
    (x : ↥(Subtype.val ⁻¹' A' : Set ↥A)) :
    (nestedSubtypeMeasurableEquiv hsub x : X) = x.1.1 := by
  rfl

/-- Inverse application of `PaperLib.MeasureTheory.nestedSubtypeMeasurableEquiv`. -/
@[grind =]
lemma nestedSubtypeMeasurableEquiv_symm_apply {A A' : Set X} (hsub : A' ⊆ A) (y : ↥A') :
    (nestedSubtypeMeasurableEquiv hsub).symm y = ⟨⟨y.1, hsub y.2⟩, y.2⟩ := by
  rfl

/-- Coercion to `X` of the inverse of `PaperLib.MeasureTheory.nestedSubtypeMeasurableEquiv`. -/
@[simp]
lemma coe_nestedSubtypeMeasurableEquiv_symm {A A' : Set X} (hsub : A' ⊆ A) (y : ↥A') :
    ((nestedSubtypeMeasurableEquiv hsub).symm y : X) = y.1 := by
  rfl

/-- **Transitivity of induced measures**: for measurable sets `A' ⊆ A` with `μ A ≠ ∞`, pushing the
iterated induced measure `inducedMeasure (inducedMeasure μ A) (Subtype.val ⁻¹' A')` forward along
`nestedSubtypeMeasurableEquiv hsub` yields `inducedMeasure μ A'`. -/
theorem map_nestedSubtypeMeasurableEquiv_inducedMeasure {μ : Measure X} {A A' : Set X}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (hsub : A' ⊆ A) (hfin : μ A ≠ ∞) :
    Measure.map (nestedSubtypeMeasurableEquiv hsub)
      (inducedMeasure (inducedMeasure μ A) (Subtype.val ⁻¹' A')) = inducedMeasure μ A' := by
  let S' : Set ↥A := Subtype.val ⁻¹' A'
  have hS' : MeasurableSet S' := measurable_subtype_coe hA'
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply (nestedSubtypeMeasurableEquiv hsub).measurable hE,
    inducedMeasure_apply hS', inducedMeasure_apply hA, inducedMeasure_apply hA,
    inducedMeasure_apply hA']
  have himgS' : Subtype.val '' S' = A' := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hsub]
  have himgE : Subtype.val '' (Subtype.val '' (nestedSubtypeMeasurableEquiv hsub ⁻¹' E)) =
      Subtype.val '' E := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨w, hwE, rfl⟩, rfl⟩
      exact ⟨nestedSubtypeMeasurableEquiv hsub w, hwE, rfl⟩
    · rintro ⟨u, huE, rfl⟩
      exact ⟨⟨u.1, hsub u.2⟩, ⟨(nestedSubtypeMeasurableEquiv hsub).symm u, by simpa using huE, rfl⟩,
        rfl⟩
  rw [himgS', himgE]
  by_cases hμA' : μ A' = 0
  · have hE0 : μ (Subtype.val '' E) = 0 :=
      measure_mono_null (Subtype.coe_image_subset A' E) hμA'
    simp [hμA', hE0]
  · have hμA0 : μ A ≠ 0 := fun h0 ↦ hμA' (measure_mono_null hsub h0)
    rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hfin))
        (Or.inl (ENNReal.inv_ne_top.mpr hμA0)),
      inv_inv, mul_comm (μ A) (μ A')⁻¹, mul_assoc, ← mul_assoc (μ A) (μ A)⁻¹,
      ENNReal.mul_inv_cancel hμA0 hfin, one_mul]

/-- Measure-preserving packaging of `map_nestedSubtypeMeasurableEquiv_inducedMeasure`. -/
theorem measurePreserving_nestedSubtypeMeasurableEquiv_inducedMeasure {μ : Measure X}
    {A A' : Set X} (hA : MeasurableSet A) (hA' : MeasurableSet A') (hsub : A' ⊆ A)
    (hfin : μ A ≠ ∞) :
    MeasurePreserving (nestedSubtypeMeasurableEquiv hsub)
      (inducedMeasure (inducedMeasure μ A) (Subtype.val ⁻¹' A')) (inducedMeasure μ A') :=
  ⟨(nestedSubtypeMeasurableEquiv hsub).measurable,
    map_nestedSubtypeMeasurableEquiv_inducedMeasure hA hA' hsub hfin⟩

end NestedEquivAndMeasure

section OrbitEnumerationAndEquivTransitivity

private noncomputable def cumulativeReturnTime {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) (y : ↥A) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
      cumulativeReturnTime T hA y m +
        (firstReturnTime T A ((inducedEquiv T hA)^[m] y).1).toNat

private lemma cumulativeReturnTime_strictMono {X : Type*} [MeasurableSpace X]
    {T : X ≃ᵐ X} {A : Set X} (hA : MeasurableSet A) {y : ↥A} (hy : y.1 ∈ biRecurrentSet T A) :
    StrictMono (cumulativeReturnTime T hA y) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hm_bi : ((inducedEquiv T hA)^[m] y : X) ∈ biRecurrentSet T A :=
    coe_iterate_inducedEquiv_mem_biRecurrentSet hA hy m
  obtain ⟨r, hr1, hret⟩ := exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet hm_bi
  have htoNat : (firstReturnTime T A ((inducedEquiv T hA)^[m] y).1).toNat = r := by
    simp [hret]
  change cumulativeReturnTime T hA y m <
    cumulativeReturnTime T hA y m + (firstReturnTime T A ((inducedEquiv T hA)^[m] y).1).toNat
  omega

private lemma coe_iterate_inducedEquiv_eq_cumulativeReturnTime {X : Type*} [MeasurableSpace X]
    {T : X ≃ᵐ X} {A : Set X} (hA : MeasurableSet A) {y : ↥A} (hy : y.1 ∈ biRecurrentSet T A)
    (m : ℕ) :
    ((inducedEquiv T hA)^[m] y : X) = (T : X → X)^[cumulativeReturnTime T hA y m] y.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm_bi : ((inducedEquiv T hA)^[m] y : X) ∈ biRecurrentSet T A :=
      coe_iterate_inducedEquiv_mem_biRecurrentSet hA hy m
    obtain ⟨r, _, hret⟩ := exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet hm_bi
    have htoNat : (firstReturnTime T A ((inducedEquiv T hA)^[m] y).1).toNat = r := by simp [hret]
    rw [iterate_succ_apply', coe_inducedEquiv_of_mem_biRecurrentSet hA hm_bi,
      inducedMap_of_firstReturnTime_eq_nat hret, ih, ← iterate_add_apply, add_comm]
    change (T : X → X)^[cumulativeReturnTime T hA y m + r] y.1 =
      (T : X → X)^[cumulativeReturnTime T hA y m +
        (firstReturnTime T A ((inducedEquiv T hA)^[m] y).1).toNat] y.1
    rw [htoNat]

private lemma mem_iff_exists_cumulativeReturnTime {X : Type*} [MeasurableSpace X]
    {T : X ≃ᵐ X} {A : Set X} (hA : MeasurableSet A) {y : ↥A} (hy : y.1 ∈ biRecurrentSet T A)
    (n : ℕ) :
    (T : X → X)^[n] y.1 ∈ A ↔ ∃ m : ℕ, cumulativeReturnTime T hA y m = n := by
  refine ⟨fun hnA ↦ ?_, ?_⟩
  · have hmono : StrictMono (cumulativeReturnTime T hA y) := cumulativeReturnTime_strictMono hA hy
    classical
    let S : Finset ℕ := (Finset.range (n + 1)).filter (fun m ↦ cumulativeReturnTime T hA y m ≤ n)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), Nat.zero_le n⟩
    let m : ℕ := S.max' ⟨0, h0S⟩
    have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hm_le : cumulativeReturnTime T hA y m ≤ n := (Finset.mem_filter.mp hmS).2
    have hlt_succ : n < cumulativeReturnTime T hA y (m + 1) := by
      by_cases hm1 : m + 1 < n + 1
      · by_contra hnot
        have hm1S : m + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, le_of_not_gt hnot⟩
        have hmax : m + 1 ≤ m := Finset.le_max' S (m + 1) hm1S
        omega
      · exact lt_of_lt_of_le (by omega : n < m + 1) (hmono.id_le (m + 1))
    refine ⟨m, le_antisymm hm_le ?_⟩
    by_contra hlt_n
    have hm_bi : ((inducedEquiv T hA)^[m] y : X) ∈ biRecurrentSet T A :=
      coe_iterate_inducedEquiv_mem_biRecurrentSet hA hy m
    obtain ⟨r, _, hret⟩ := exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet hm_bi
    have htoNat : (firstReturnTime T A ((inducedEquiv T hA)^[m] y).1).toNat = r := by simp [hret]
    change n < cumulativeReturnTime T hA y m +
      (firstReturnTime T A ((inducedEquiv T hA)^[m] y).1).toNat at hlt_succ
    rw [htoNat] at hlt_succ
    obtain ⟨_, _, hr_min⟩ := firstReturnTime_eq_nat_iff.mp hret
    have hs_mem : (T : X → X)^[n - cumulativeReturnTime T hA y m]
        ((inducedEquiv T hA)^[m] y : X) ∈ A := by
      rw [coe_iterate_inducedEquiv_eq_cumulativeReturnTime hA hy m, ← iterate_add_apply,
        Nat.sub_add_cancel hm_le]
      exact hnA
    exact hr_min (n - cumulativeReturnTime T hA y m) (by omega) (by omega) hs_mem
  · rintro ⟨m, rfl⟩
    rw [← coe_iterate_inducedEquiv_eq_cumulativeReturnTime hA hy m]
    exact ((inducedEquiv T hA)^[m] y).2

private lemma mem_infinitelyRecurrentSet_inducedEquiv_of_mem {X : Type*} [MeasurableSpace X]
    {T : X ≃ᵐ X} {A A' : Set X} (hA : MeasurableSet A) (hsub : A' ⊆ A) {y : ↥A}
    (hyA : y.1 ∈ biRecurrentSet T A) (hyA'_fwd : y.1 ∈ infinitelyRecurrentSet T A') :
    y ∈ infinitelyRecurrentSet (inducedEquiv T hA) (Subtype.val ⁻¹' A') := by
  rw [mem_infinitelyRecurrentSet_iff]
  intro M
  have hmono : StrictMono (cumulativeReturnTime T hA y) := cumulativeReturnTime_strictMono hA hyA
  obtain ⟨n, hn, hnA'⟩ :=
    (mem_infinitelyRecurrentSet_iff.mp hyA'_fwd) (cumulativeReturnTime T hA y M)
  obtain ⟨m, rfl⟩ := (mem_iff_exists_cumulativeReturnTime hA hyA n).mp (hsub hnA')
  have hMm : M < m := hmono.lt_iff_lt.mp (by omega)
  refine ⟨m, by omega, ?_⟩
  change ((inducedEquiv T hA)^[m] y : X) ∈ A'
  rwa [coe_iterate_inducedEquiv_eq_cumulativeReturnTime hA hyA m]

variable {X : Type*} [MeasurableSpace X]

/-- If `A' ⊆ A` and `y : ↥A` lies in `biRecurrentSet T A ∩ biRecurrentSet T A'`, then `y` belongs
to `biRecurrentSet (inducedEquiv T hA) (Subtype.val ⁻¹' A')`. -/
theorem mem_biRecurrentSet_inducedEquiv_of_mem_biRecurrentSet {T : X ≃ᵐ X} {A A' : Set X}
    (hA : MeasurableSet A) (hsub : A' ⊆ A) {y : ↥A}
    (hyA : y.1 ∈ biRecurrentSet T A) (hyA' : y.1 ∈ biRecurrentSet T A') :
    y ∈ biRecurrentSet (inducedEquiv T hA) (Subtype.val ⁻¹' A') := by
  refine ⟨hyA'.1, mem_infinitelyRecurrentSet_inducedEquiv_of_mem hA hsub hyA hyA'.2.1, ?_⟩
  rw [inducedEquiv_symm]
  exact mem_infinitelyRecurrentSet_inducedEquiv_of_mem (T := T.symm) hA hsub
    ((biRecurrentSet_symm T A).symm ▸ hyA) hyA'.2.2

/-- **Pointwise transitivity of `inducedEquiv`** on `biRecurrentSet T A ∩ biRecurrentSet T A'`:
for nested measurable sets `A' ⊆ A`, inducing `inducedEquiv T hA` further to `Subtype.val ⁻¹' A'`
and applying `nestedSubtypeMeasurableEquiv hsub` agrees deterministically with `inducedEquiv T hA'`
at every point whose ambient coordinate lies in both birecurrent sets. -/
theorem nestedSubtypeMeasurableEquiv_inducedEquiv_of_mem_biRecurrentSet
    {T : X ≃ᵐ X} {A A' : Set X} (hA : MeasurableSet A) (hA' : MeasurableSet A') (hsub : A' ⊆ A)
    {x : ↥(Subtype.val ⁻¹' A' : Set ↥A)}
    (hxA : x.1.1 ∈ biRecurrentSet T A) (hxA' : x.1.1 ∈ biRecurrentSet T A') :
    nestedSubtypeMeasurableEquiv hsub
      (inducedEquiv (inducedEquiv T hA) (measurable_subtype_coe hA') x) =
      inducedEquiv T hA' (nestedSubtypeMeasurableEquiv hsub x) := by
  let S' : Set ↥A := Subtype.val ⁻¹' A'
  have hy_bi : x.1 ∈ biRecurrentSet (inducedEquiv T hA) S' :=
    mem_biRecurrentSet_inducedEquiv_of_mem_biRecurrentSet hA hsub hxA hxA'
  obtain ⟨n₀, hn₀1, hret_n₀⟩ := exists_firstReturnTime_eq_nat_of_mem_biRecurrentSet hxA'
  obtain ⟨_, hn₀A', hn₀_min⟩ := firstReturnTime_eq_nat_iff.mp hret_n₀
  obtain ⟨m₀, hm₀Eq⟩ := (mem_iff_exists_cumulativeReturnTime hA hxA n₀).mp (hsub hn₀A')
  have hmono : StrictMono (cumulativeReturnTime T hA x.1) := cumulativeReturnTime_strictMono hA hxA
  have hm₀1 : 1 ≤ m₀ := by
    by_contra h0
    obtain rfl : m₀ = 0 := by omega
    change 0 = n₀ at hm₀Eq
    omega
  have hret_m₀ : firstReturnTime (inducedEquiv T hA) S' x.1 = (m₀ : ℕ∞) := by
    rw [firstReturnTime_eq_nat_iff]
    refine ⟨hm₀1, ?_, fun j hj1 hjm₀ ↦ ?_⟩
    · change ((inducedEquiv T hA)^[m₀] x.1 : X) ∈ A'
      rwa [coe_iterate_inducedEquiv_eq_cumulativeReturnTime hA hxA m₀, hm₀Eq]
    · change ((inducedEquiv T hA)^[j] x.1 : X) ∉ A'
      rw [coe_iterate_inducedEquiv_eq_cumulativeReturnTime hA hxA j]
      have hτj_pos : 1 ≤ cumulativeReturnTime T hA x.1 j :=
        le_trans hj1 (hmono.id_le j)
      have hτj_lt : cumulativeReturnTime T hA x.1 j < n₀ := hm₀Eq ▸ hmono hjm₀
      exact hn₀_min _ hτj_pos hτj_lt
  apply Subtype.ext
  have hLHS : ((inducedEquiv (inducedEquiv T hA) (measurable_subtype_coe hA') x : ↥S') : ↥A) =
      inducedMap (inducedEquiv T hA) S' x.1 :=
    coe_inducedEquiv_of_mem_biRecurrentSet (measurable_subtype_coe hA') hy_bi
  have hRHS : (inducedEquiv T hA' (nestedSubtypeMeasurableEquiv hsub x) : X) =
      inducedMap T A' x.1.1 :=
    coe_inducedEquiv_of_mem_biRecurrentSet hA' hxA'
  change (((inducedEquiv (inducedEquiv T hA) (measurable_subtype_coe hA') x : ↥S') : ↥A) : X) =
    (inducedEquiv T hA' (nestedSubtypeMeasurableEquiv hsub x) : X)
  rw [hLHS, hRHS, inducedMap_of_firstReturnTime_eq_nat hret_m₀,
    inducedMap_of_firstReturnTime_eq_nat hret_n₀,
    coe_iterate_inducedEquiv_eq_cumulativeReturnTime hA hxA m₀, hm₀Eq]

/-- **Almost-everywhere transitivity of Kakutani's induced equivalence**: for a measurable
equivalence `T : X ≃ᵐ X` preserving a finite measure `μ` and nested measurable sets `A' ⊆ A`,
`(inducedEquiv T hA)_{A'}` is conjugate almost everywhere via `nestedSubtypeMeasurableEquiv hsub`
to `inducedEquiv T hA'`. -/
theorem ae_nestedSubtypeMeasurableEquiv_inducedEquiv {μ : Measure X} [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {A A' : Set X}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (hsub : A' ⊆ A) :
    ∀ᵐ x ∂(inducedMeasure (inducedMeasure μ A) (Subtype.val ⁻¹' A')),
      nestedSubtypeMeasurableEquiv hsub
        (inducedEquiv (inducedEquiv T hA) (measurable_subtype_coe hA') x) =
        inducedEquiv T hA' (nestedSubtypeMeasurableEquiv hsub x) := by
  let S' : Set ↥A := Subtype.val ⁻¹' A'
  have hS' : MeasurableSet S' := measurable_subtype_coe hA'
  have hae : ∀ᵐ x ∂(inducedMeasure (inducedMeasure μ A) S'),
      x.1.1 ∈ biRecurrentSet T A ∧ x.1.1 ∈ biRecurrentSet T A' := by
    simp only [ae_iff, inducedMeasure_apply hS', inducedMeasure_apply hA]
    have hbad : Subtype.val '' (Subtype.val ''
        {x : ↥S' | ¬ (x.1.1 ∈ biRecurrentSet T A ∧ x.1.1 ∈ biRecurrentSet T A')}) ⊆
        (A \ biRecurrentSet T A) ∪ (A' \ biRecurrentSet T A') := by
      rintro _ ⟨y, ⟨x, hxNot, rfl⟩, rfl⟩
      by_cases h1 : x.1.1 ∈ biRecurrentSet T A
      · exact Or.inr ⟨x.2, fun h2 ↦ hxNot ⟨h1, h2⟩⟩
      · exact Or.inl ⟨x.1.2, h1⟩
    have hnull : μ ((A \ biRecurrentSet T A) ∪ (A' \ biRecurrentSet T A')) = 0 :=
      measure_union_null (MeasurePreserving.measure_diff_biRecurrentSet_eq_zero hT hA)
        (MeasurePreserving.measure_diff_biRecurrentSet_eq_zero hT hA')
    rw [measure_mono_null hbad hnull, mul_zero, mul_zero]
  filter_upwards [hae] with x ⟨hxA, hxA'⟩
  exact nestedSubtypeMeasurableEquiv_inducedEquiv_of_mem_biRecurrentSet hA hA' hsub hxA hxA'

end OrbitEnumerationAndEquivTransitivity

end Transitivity

/-! ### 5. Concrete Finite Cyclic-Shift and Infinite Translation Witnesses -/

section Witnesses

private lemma measurePreserving_count_of_measurableEquiv {α : Type*} [MeasurableSpace α]
    (e : α ≃ᵐ α) :
    MeasurePreserving e (Measure.count : Measure α) Measure.count := by
  refine ⟨e.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.measurable hs, Measure.count_apply (e.measurable hs),
    Measure.count_apply hs, Set.encard_preimage_of_bijective e.bijective]

/-- Cyclic shift `x ↦ x + 1` on `Fin 3` packaged as a measurable equivalence. -/
private def fin3AddOneEquiv : Fin 3 ≃ᵐ Fin 3 where
  toEquiv := Equiv.addRight (1 : Fin 3)
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private lemma fin3AddOneEquiv_iterate_three (x : Fin 3) :
    (fin3AddOneEquiv : Fin 3 → Fin 3)^[3] x = x := by
  fin_cases x <;> rfl

private lemma fin3AddOneEquiv_symm_iterate_three (x : Fin 3) :
    (fin3AddOneEquiv.symm : Fin 3 → Fin 3)^[3] x = x := by
  fin_cases x <;> rfl

private lemma fin3AddOneEquiv_iterate_mul_three (k : ℕ) (x : Fin 3) :
    (fin3AddOneEquiv : Fin 3 → Fin 3)^[3 * k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, iterate_add_apply, ih, fin3AddOneEquiv_iterate_three]

private lemma fin3AddOneEquiv_symm_iterate_mul_three (k : ℕ) (x : Fin 3) :
    (fin3AddOneEquiv.symm : Fin 3 → Fin 3)^[3 * k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, iterate_add_apply, ih, fin3AddOneEquiv_symm_iterate_three]

/-- Under the cyclic shift `fin3AddOneEquiv` on `Fin 3`, `0 ∈ {0, 1}` has first return time `1`. -/
private theorem firstReturnTime_fin3AddOneEquiv_zero :
    firstReturnTime fin3AddOneEquiv ({0, 1} : Set (Fin 3)) 0 = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, firstReturnTime_eq_nat_iff]
  exact ⟨le_rfl, Or.inr rfl, fun _ hm1 hlt ↦ by omega⟩

/-- Under the cyclic shift `fin3AddOneEquiv` on `Fin 3`, `1 ∈ {0, 1}` has nontrivial first return
time `2 > 1` (visiting `2 ∉ {0, 1}` before returning to `0 ∈ {0, 1}`). -/
private theorem firstReturnTime_fin3AddOneEquiv_one :
    firstReturnTime fin3AddOneEquiv ({0, 1} : Set (Fin 3)) 1 = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, firstReturnTime_eq_nat_iff]
  refine ⟨by omega, Or.inl rfl, fun m hm1 hlt ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  decide

/-- Every point of `{0, 1} ⊆ Fin 3` is birecurrent under `fin3AddOneEquiv`. -/
private theorem biRecurrentSet_fin3AddOneEquiv_zero_one :
    biRecurrentSet fin3AddOneEquiv ({0, 1} : Set (Fin 3)) = {0, 1} := by
  refine Subset.antisymm (biRecurrentSet_subset _ _) fun x hx ↦ ?_
  rw [mem_biRecurrentSet_iff]
  refine ⟨hx, fun m ↦ ⟨3 * (m + 1), by omega, ?_⟩, fun m ↦ ⟨3 * (m + 1), by omega, ?_⟩⟩
  · rwa [fin3AddOneEquiv_iterate_mul_three]
  · rwa [fin3AddOneEquiv_symm_iterate_mul_three]

/-- `inducedEquiv` of `fin3AddOneEquiv` on `{0, 1}` sends `0` to `1`. -/
private theorem coe_inducedEquiv_fin3AddOneEquiv_zero :
    (inducedEquiv fin3AddOneEquiv (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 3))))
      ⟨0, Or.inl rfl⟩ : Fin 3) = 1 := by
  have hbi : (0 : Fin 3) ∈ biRecurrentSet fin3AddOneEquiv ({0, 1} : Set (Fin 3)) := by
    rw [biRecurrentSet_fin3AddOneEquiv_zero_one]; exact Or.inl rfl
  rw [coe_inducedEquiv_of_mem_biRecurrentSet _ hbi,
    inducedMap_of_firstReturnTime_eq_nat firstReturnTime_fin3AddOneEquiv_zero]
  rfl

/-- `inducedEquiv` of `fin3AddOneEquiv` on `{0, 1}` sends `1` to `0` (via return time `2`). -/
private theorem coe_inducedEquiv_fin3AddOneEquiv_one :
    (inducedEquiv fin3AddOneEquiv (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 3))))
      ⟨1, Or.inr rfl⟩ : Fin 3) = 0 := by
  have hbi : (1 : Fin 3) ∈ biRecurrentSet fin3AddOneEquiv ({0, 1} : Set (Fin 3)) := by
    rw [biRecurrentSet_fin3AddOneEquiv_zero_one]; exact Or.inr rfl
  rw [coe_inducedEquiv_of_mem_biRecurrentSet _ hbi,
    inducedMap_of_firstReturnTime_eq_nat firstReturnTime_fin3AddOneEquiv_one]
  rfl

/-- `inducedEquiv` of `fin3AddOneEquiv` on `{0, 1}` is the transposition swapping `0` and `1`,
hence involutive (`f (f x) = x` everywhere). -/
private theorem involutive_inducedEquiv_fin3AddOneEquiv_zero_one :
    Involutive
      (inducedEquiv fin3AddOneEquiv (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 3))))) := by
  rintro ⟨x, hx⟩
  apply Subtype.ext
  rcases hx with rfl | rfl
  · have h1 : inducedEquiv fin3AddOneEquiv
        (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 3)))) ⟨0, Or.inl rfl⟩ =
        ⟨1, Or.inr rfl⟩ := Subtype.ext coe_inducedEquiv_fin3AddOneEquiv_zero
    rw [h1, coe_inducedEquiv_fin3AddOneEquiv_one]
  · have h0 : inducedEquiv fin3AddOneEquiv
        (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 3)))) ⟨1, Or.inr rfl⟩ =
        ⟨0, Or.inl rfl⟩ := Subtype.ext coe_inducedEquiv_fin3AddOneEquiv_one
    rw [h0, coe_inducedEquiv_fin3AddOneEquiv_zero]

/-- Positive ergodic witness: `inducedEquiv` of `fin3AddOneEquiv` on `{0, 1}` is ergodic with
respect to `inducedMeasure Measure.count {0, 1}`. -/
private theorem ergodic_inducedEquiv_fin3AddOneEquiv_zero_one :
    Ergodic
      (inducedEquiv fin3AddOneEquiv (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 3)))))
      (inducedMeasure (Measure.count : Measure (Fin 3)) ({0, 1} : Set (Fin 3))) := by
  have hmp : MeasurePreserving fin3AddOneEquiv (Measure.count : Measure (Fin 3)) Measure.count :=
    measurePreserving_count_of_measurableEquiv fin3AddOneEquiv
  have herg : Ergodic fin3AddOneEquiv (Measure.count : Measure (Fin 3)) := by
    refine Ergodic.of_preimage_eq hmp fun s _ hinv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases h0 : (0 : Fin 3) ∈ s
    · right
      have h2 : (2 : Fin 3) ∈ s := by rw [← hinv]; exact h0
      have h1 : (1 : Fin 3) ∈ s := by rw [← hinv]; exact h2
      have huniv : s = Set.univ := eq_univ_of_forall fun x ↦ by fin_cases x <;> assumption
      simp [huniv]
    · left
      have h2 : (2 : Fin 3) ∉ s := fun h2 ↦ h0 (by rw [← hinv] at h2; exact h2)
      have h1 : (1 : Fin 3) ∉ s := fun h1 ↦ h2 (by rw [← hinv] at h1; exact h1)
      have hemp : s = ∅ := eq_empty_of_forall_notMem fun x ↦ by fin_cases x <;> assumption
      simp [hemp]
  exact Ergodic.inducedEquiv herg MeasurableSet.of_discrete

/-- Negative aperiodicity witness: `inducedEquiv` of `fin3AddOneEquiv` on `{0, 1}` is not aperiodic
under `inducedMeasure Measure.count {0, 1}`. -/
private theorem not_isAperiodic_inducedEquiv_fin3AddOneEquiv_zero_one :
    ¬ IsAperiodic
      (inducedEquiv fin3AddOneEquiv (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 3)))))
      (inducedMeasure (Measure.count : Measure (Fin 3)) ({0, 1} : Set (Fin 3))) := by
  intro haper
  have hprob : IsProbabilityMeasure
      (inducedMeasure (Measure.count : Measure (Fin 3)) ({0, 1} : Set (Fin 3))) := by
    refine isProbabilityMeasure_inducedMeasure_of_ne_zero MeasurableSet.of_discrete ?_
    intro h0
    have h1 : (Measure.count : Measure (Fin 3)) {(0 : Fin 3)} ≤
        (Measure.count : Measure (Fin 3)) ({0, 1} : Set (Fin 3)) :=
      measure_mono (singleton_subset_iff.mpr (Or.inl rfl))
    simp [h0] at h1
  have hper_univ : Function.periodicPts
      (inducedEquiv fin3AddOneEquiv (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 3))))) =
      Set.univ :=
    eq_univ_of_forall fun x ↦ ⟨2, by omega,
      involutive_inducedEquiv_fin3AddOneEquiv_zero_one x⟩
  have h0 := haper.measure_periodicPts
  rw [hper_univ, measure_univ] at h0
  exact one_ne_zero h0

/-- Unit translation `x ↦ x + 1` on `ℤ` packaged as a measurable equivalence. -/
private def intAddOneEquiv : ℤ ≃ᵐ ℤ where
  toEquiv := Equiv.addRight (1 : ℤ)
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private lemma intAddOneEquiv_iterate (n : ℕ) (x : ℤ) :
    (intAddOneEquiv : ℤ → ℤ)^[n] x = x + n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    change (x + 1 : ℤ) + n = x + ↑(n + 1)
    omega

/-- On `ℤ` under `intAddOneEquiv`, `{0, 2}` has empty birecurrent set (`biRecurrentSet = ∅`),
even though `0 ∈ {0, 2}` has finite first return time `2`. -/
private theorem biRecurrentSet_intAddOneEquiv_zero_two :
    biRecurrentSet intAddOneEquiv ({0, 2} : Set ℤ) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  rcases mem_biRecurrentSet_iff.mp hx with ⟨hxA, hfwd, _⟩
  obtain ⟨n, hn, hnA⟩ := hfwd 3
  rw [intAddOneEquiv_iterate] at hnA
  simp only [mem_insert_iff, mem_singleton_iff] at hxA hnA
  rcases hxA with rfl | rfl <;> rcases hnA with h | h <;> omega

/-- Because `biRecurrentSet intAddOneEquiv {0, 2} = ∅`, `inducedEquiv` on `{0, 2}` equals
`MeasurableEquiv.refl _` (hence is bijective everywhere on `↥({0, 2} : Set ℤ)`). -/
private theorem inducedEquiv_intAddOneEquiv_zero_two_eq_refl :
    inducedEquiv intAddOneEquiv (MeasurableSet.of_discrete (s := ({0, 2} : Set ℤ))) =
      MeasurableEquiv.refl ↥({0, 2} : Set ℤ) := by
  ext x
  have hx : x.1 ∉ biRecurrentSet intAddOneEquiv ({0, 2} : Set ℤ) := by
    simp [biRecurrentSet_intAddOneEquiv_zero_two]
  exact coe_inducedEquiv_of_notMem_biRecurrentSet _ hx

/-- Sharpness of restricting to `biRecurrentSet`: Kakutani's unguarded ambient `inducedMap` on
`{0, 2} ⊆ ℤ` sends both `0` and `2` to `2`, failing injectivity on `{0, 2}`. -/
private theorem not_injOn_inducedMap_intAddOneEquiv_zero_two :
    ¬ Set.InjOn (inducedMap intAddOneEquiv ({0, 2} : Set ℤ)) ({0, 2} : Set ℤ) := by
  intro hinj
  have h0 : inducedMap intAddOneEquiv ({0, 2} : Set ℤ) 0 = 2 :=
    inducedMap_int_add_one_zero_two_zero
  have h2 : inducedMap intAddOneEquiv ({0, 2} : Set ℤ) 2 = 2 :=
    inducedMap_int_add_one_zero_two_two
  have heq : (0 : ℤ) = 2 := hinj (by simp) (by simp) (h0.trans h2.symm)
  omega

/-- Sharpness of `[IsFiniteMeasure μ]` in `MeasurePreserving.measure_diff_biRecurrentSet_eq_zero`:
`intAddOneEquiv` preserves infinite counting measure on `ℤ`, yet
`Measure.count ({0, 2} \ biRecurrentSet intAddOneEquiv {0, 2}) ≠ 0`. -/
private theorem count_diff_biRecurrentSet_intAddOneEquiv_zero_two_ne_zero :
    MeasurePreserving intAddOneEquiv (Measure.count : Measure ℤ) Measure.count ∧
      (Measure.count : Measure ℤ)
        (({0, 2} : Set ℤ) \ biRecurrentSet intAddOneEquiv ({0, 2} : Set ℤ)) ≠ 0 := by
  refine ⟨measurePreserving_count_of_measurableEquiv intAddOneEquiv, fun h0 ↦ ?_⟩
  rw [biRecurrentSet_intAddOneEquiv_zero_two, sdiff_empty] at h0
  have hle : (Measure.count : Measure ℤ) {(0 : ℤ)} ≤ (Measure.count : Measure ℤ) ({0, 2} : Set ℤ) :=
    measure_mono (by simp)
  simp [h0] at hle

/-- Sharpness of `μ A ≠ ∞` in `map_nestedSubtypeMeasurableEquiv_inducedMeasure`: for
`{0} ⊆ Set.univ` in `ℤ` under infinite counting measure `Measure.count`, iterated inducing yields
the zero measure whereas direct inducing on `{0}` yields a probability measure. -/
private theorem map_nestedSubtypeMeasurableEquiv_inducedMeasure_count_int_ne :
    Measure.map (nestedSubtypeMeasurableEquiv (subset_univ ({(0 : ℤ)} : Set ℤ)))
      (inducedMeasure (inducedMeasure (Measure.count : Measure ℤ) Set.univ)
        (Subtype.val ⁻¹' ({(0 : ℤ)} : Set ℤ))) ≠
      inducedMeasure (Measure.count : Measure ℤ) ({(0 : ℤ)} : Set ℤ) := by
  intro hEq
  have huniv : inducedMeasure (Measure.count : Measure ℤ) (Set.univ : Set ℤ) Set.univ = 0 := by
    rw [inducedMeasure_apply MeasurableSet.univ, Subtype.coe_image_univ, Measure.count_univ]
    simp
  have hLHS : Measure.map (nestedSubtypeMeasurableEquiv (subset_univ ({(0 : ℤ)} : Set ℤ)))
      (inducedMeasure (inducedMeasure (Measure.count : Measure ℤ) Set.univ)
        (Subtype.val ⁻¹' ({(0 : ℤ)} : Set ℤ))) Set.univ = 0 := by
    rw [Measure.map_apply (nestedSubtypeMeasurableEquiv _).measurable MeasurableSet.univ,
      preimage_univ, inducedMeasure_apply (measurable_subtype_coe MeasurableSet.of_discrete)]
    have hle : inducedMeasure (Measure.count : Measure ℤ) (Set.univ : Set ℤ)
        (Subtype.val '' (Set.univ : Set ↥(Subtype.val ⁻¹' ({(0 : ℤ)} : Set ℤ)))) ≤ 0 :=
      huniv ▸ measure_mono (subset_univ _)
    rw [nonpos_iff_eq_zero.mp hle, mul_zero]
  have hRHS : inducedMeasure (Measure.count : Measure ℤ) ({(0 : ℤ)} : Set ℤ) Set.univ = 1 := by
    rw [inducedMeasure_apply MeasurableSet.of_discrete, Subtype.coe_image_univ,
      Measure.count_singleton]
    simp
  exact zero_ne_one (hLHS.symm.trans (congrArg (· Set.univ) hEq |>.trans hRHS))

end Witnesses

end PaperLib.MeasureTheory

end
