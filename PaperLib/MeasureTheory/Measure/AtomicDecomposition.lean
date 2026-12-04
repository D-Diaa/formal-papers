/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.ConditionalExpectation
public import PaperLib.MeasureTheory.Measure.Atomless

/-!
# Atomic Structure of $\sigma$-Finite Sub-$\sigma$-Algebras and Conditional Expectation

This module develops the atomic–atomless structural theory of a $\sigma$-finite
sub-$\sigma$-algebra $h_m : \mathcal{M} \le \mathcal{M}_0$ on a measure space
$(X, \mathcal{M}_0, \mu)$ and evaluates conditional expectations on $\mathcal{M}$-atoms. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `MeasureTheory.AtomIndex`: canonical countable index type of non-empty atoms in Johnson's
  atomic–atomless decomposition of `μ.trim hm`.
- `MeasureTheory.atomSet`: canonical pairwise disjoint family of $\mathcal{M}$-atoms indexed by
  `AtomIndex hm μ`.
- `MeasureTheory.atomlessSet`: complementary atomless carrier `(μ.trim hm).purelyAtomicSupportᶜ`.

## Main results

- `MeasureTheory.measure_pos_of_isAtom_trim`, `MeasureTheory.measure_lt_top_of_isAtom_trim`,
  `MeasureTheory.ae_eqOn_const_of_isAtom_measurable_of_measure_lt_top`,
  `MeasureTheory.ae_eqOn_const_of_isAtom_measurable`,
  `MeasureTheory.integrableOn_atom_of_conditionable`: positivity and finiteness of $\mu$-measure on
  $\mathcal{M}$-atoms, $\mu$-a.e. constancy of $\mathcal{M}$-measurable maps into second-countable
  Hausdorff spaces, and local Bochner integrability of conditionable functions on atoms.
- `MeasureTheory.ae_eqOn_condLExp_atom`, `MeasureTheory.ae_eqOn_condExpGen_atom`: explicit
  constant formulas on $\mathcal{M}$-atoms for both `condLExp` and `condExpGen`.
- `MeasureTheory.instCountableAtomIndex`, `MeasureTheory.atomlessSet_def`,
  `MeasureTheory.mem_atomlessSet_iff`, `MeasureTheory.isAtom_atomSet`,
  `MeasureTheory.measurableSet_atomSet`, `MeasureTheory.measure_atomSet_pos`,
  `MeasureTheory.measure_atomSet_lt_top`, `MeasureTheory.pairwise_disjoint_atomSet`,
  `MeasureTheory.measurableSet_atomlessSet`, `MeasureTheory.disjoint_atomSet_atomlessSet`,
  `MeasureTheory.iUnion_atomSet_union_atomlessSet`,
  `MeasureTheory.isAtomless_trim_restrict_atomlessSet`,
  `MeasureTheory.measure_atomlessSet_eq_zero_of_isPurelyAtomic`: complete canonical partition API.
- `MeasureTheory.isAtom_inter_eq_or_measure_inter_eq_zero`,
  `MeasureTheory.ae_eq_of_isAtom_of_measure_inter_ne_zero`,
  `MeasureTheory.exists_equiv_of_countable_pairwise_disjoint_isAtom`,
  `MeasureTheory.exists_equiv_between_countable_atom_partitions`: intersection dichotomy,
  $\mu$-a.e. agreement, and uniqueness up to $\mu$-null sets and index bijection of any countable
  exhausting $\mathcal{M}$-atom partition.
- `MeasureTheory.isEmpty_atomIndex_and_atomlessSet_volume_real`,
  `MeasureTheory.purelyAtomic_benchmarks_count_nat`,
  `MeasureTheory.mixed_atomic_atomless_dirac_add_volume_real`,
  `MeasureTheory.exists_isAtom_not_ae_const_of_not_sigmaFinite`: concrete benchmarks on
  $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \mathrm{volume})$,
  $(\mathbb{N}, \top, \mathrm{Measure.count})$, and
  $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \delta_0 + \mathrm{volume})$, together with the
  infinite-measure atom sharpness witness on `Bool`.

## References

- R. A. Johnson, *Atomic and Nonatomic Measures*, Proc. Amer. Math. Soc. **25** (1970), no. 3,
  650–655, `doi:10.1090/s0002-9939-1970-0279266-8`.
- P. R. Halmos, *Measure Theory*, Springer-Verlag, New York, 1950,
  `doi:10.1007/978-1-4684-9440-2`, ISBN 978-1-4684-9440-2.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, ISBN 978-3-540-34513-8.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer Nature Switzerland, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN 978-3-030-61871-1.

## Tags

atomic measure, atomless measure, Johnson decomposition, conditional expectation, sub-sigma-algebra
-/

public section

open Filter Set Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section AtomEvaluation

variable {X Y 𝕜 : Type*} {m₀ m : MeasurableSpace X} {μ : Measure[m₀] X}

private lemma false_of_disjoint_subset_measure_eq {Z : Type*} {mZ : MeasurableSpace Z}
    {ν : Measure[mZ] Z} {A S T : Set Z} (hApos : 0 < ν A) (hAfin : ν A < ∞)
    (hdisj : Disjoint S T) (hTm : MeasurableSet[mZ] T) (hSA : S ⊆ A) (hTA : T ⊆ A)
    (hSeq : ν S = ν A) (hTeq : ν T = ν A) : False := by
  have hle : ν A + ν A ≤ ν A := by
    calc ν A + ν A
        = ν S + ν T := by rw [hSeq, hTeq]
      _ = ν (S ∪ T) := (measure_union hdisj hTm).symm
      _ ≤ ν A := measure_mono (union_subset hSA hTA)
  have hzero : ν A = 0 :=
    nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left hAfin.ne (by simpa using hle))
  exact hApos.ne' hzero

/-- Every atom $A$ of $\mu.\mathrm{trim}\,h_m$ has strictly positive $\mu$-measure. -/
theorem measure_pos_of_isAtom_trim (hm : m ≤ m₀) {A : Set X} (hA : (μ.trim hm).IsAtom A) :
    0 < μ A := by
  rw [← trim_measurableSet_eq hm hA.measurableSet]
  exact hA.pos

/-- Every atom $A$ of a $\sigma$-finite trimmed measure $\mu.\mathrm{trim}\,h_m$ has finite
$\mu$-measure. -/
theorem measure_lt_top_of_isAtom_trim (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {A : Set X} (hA : (μ.trim hm).IsAtom A) : μ A < ∞ := by
  rw [← trim_measurableSet_eq hm hA.measurableSet]
  exact hA.measure_ne_top.lt_top

/-- Any `m`-measurable function into a second-countable Hausdorff space is `μ`-a.e. constant
on any finite-measure atom `A` of `μ.trim hm`. -/
theorem ae_eqOn_const_of_isAtom_measurable_of_measure_lt_top
    [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hm : m ≤ m₀) {h : X → Y} (hh : Measurable[m] h)
    {A : Set X} (hA : (μ.trim hm).IsAtom A) (hAfin : μ A < ∞) :
    ∃ c : Y, ∀ᵐ x ∂μ, x ∈ A → h x = c := by
  rcases hA with ⟨hAm, hApos, hAsub⟩
  have hA_trim_fin : (μ.trim hm) A < ∞ := by rwa [trim_measurableSet_eq hm hAm]
  -- Step 1: form the maximal open null union `W` in `Y` and verify `(μ.trim hm) (A ∩ h ⁻¹' W) = 0`.
  let 𝒰 : Set (Set Y) := {U : Set Y | IsOpen U ∧ (μ.trim hm) (A ∩ h ⁻¹' U) = 0}
  let W : Set Y := ⋃₀ 𝒰
  obtain ⟨b, hb_cnt, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis Y
  let ℱ : Set (Set Y) := {B ∈ b | (μ.trim hm) (A ∩ h ⁻¹' B) = 0}
  have hℱ_cnt : ℱ.Countable := hb_cnt.mono (Set.sep_subset b _)
  have hℱ_sub : ℱ ⊆ 𝒰 := fun B hB ↦ ⟨hb_basis.isOpen hB.1, hB.2⟩
  have hℱ_eq : ⋃₀ ℱ = W := by
    refine Subset.antisymm (Set.sUnion_subset_sUnion hℱ_sub) ?_
    rintro y ⟨U, hU, hyU⟩
    obtain ⟨B, hBb, hyB, hBU⟩ := hb_basis.exists_subset_of_mem_open hyU hU.1
    have hB_mem : B ∈ ℱ := ⟨hBb,
      measure_mono_null (Set.inter_subset_inter_right A (Set.preimage_mono hBU)) hU.2⟩
    exact Set.subset_sUnion_of_mem hB_mem hyB
  have hW_open : IsOpen W := isOpen_sUnion fun _ hU ↦ hU.1
  have hW_null : (μ.trim hm) (A ∩ h ⁻¹' W) = 0 := by
    have heq : A ∩ h ⁻¹' W = ⋃ U ∈ ℱ, (A ∩ h ⁻¹' U) := by
      rw [← hℱ_eq, Set.preimage_sUnion, Set.inter_iUnion₂]
    rw [heq]
    exact (measure_biUnion_null_iff hℱ_cnt).mpr fun U hU ↦ (hℱ_sub hU).2
  -- Step 2: pick `x₀ ∈ A` with `h x₀ ∉ W` since `μ A > 0`.
  have hnot_sub : ¬ (A ⊆ h ⁻¹' W) := by
    intro hsub
    have hinter : A ∩ h ⁻¹' W = A := inter_eq_left.mpr hsub
    rw [hinter] at hW_null
    exact hApos.ne' hW_null
  obtain ⟨x₀, _, hx₀W⟩ := Set.not_subset.mp hnot_sub
  refine ⟨h x₀, ?_⟩
  -- Step 3: any `x ∈ A` with `h x ≠ h x₀` is separated into `W` by Hausdorffness and atomicity.
  have hsub_W : {x ∈ A | h x ≠ h x₀} ⊆ A ∩ h ⁻¹' W := by
    rintro x ⟨hxA, hne⟩
    refine ⟨hxA, ?_⟩
    obtain ⟨U, V, hUo, hVo, hxU, hx₀V, hUV⟩ := t2_separation hne
    have hV_ne : (μ.trim hm) (A ∩ h ⁻¹' V) ≠ 0 := by
      intro hV0
      exact hx₀W (Set.subset_sUnion_of_mem (⟨hVo, hV0⟩ : V ∈ 𝒰) hx₀V)
    have hV_eq : (μ.trim hm) (A ∩ h ⁻¹' V) = (μ.trim hm) A :=
      (hAsub _ inter_subset_left (hAm.inter (hh hVo.measurableSet))).resolve_left hV_ne
    have hU0 : (μ.trim hm) (A ∩ h ⁻¹' U) = 0 := by
      by_contra hUne
      have hU_eq : (μ.trim hm) (A ∩ h ⁻¹' U) = (μ.trim hm) A :=
        (hAsub _ inter_subset_left (hAm.inter (hh hUo.measurableSet))).resolve_left hUne
      have hdisj : Disjoint (A ∩ h ⁻¹' U) (A ∩ h ⁻¹' V) :=
        Set.disjoint_left.mpr fun _ hz1 hz2 ↦ Set.disjoint_left.mp hUV hz1.2 hz2.2
      exact false_of_disjoint_subset_measure_eq hApos hA_trim_fin hdisj
        (hAm.inter (hh hVo.measurableSet)) inter_subset_left inter_subset_left hU_eq hV_eq
    exact Set.subset_sUnion_of_mem (⟨hUo, hU0⟩ : U ∈ 𝒰) hxU
  have hAW_null : μ (A ∩ h ⁻¹' W) = 0 := by
    rw [← trim_measurableSet_eq hm (hAm.inter (hh hW_open.measurableSet))]
    exact hW_null
  filter_upwards [compl_mem_ae_iff.mpr hAW_null] with x hx hxA
  by_contra hne
  exact hx (hsub_W ⟨hxA, hne⟩)

/-- Any `m`-measurable function into a second-countable Hausdorff space is `μ`-a.e. constant
on any atom `A` of `μ.trim hm` when `μ.trim hm` is $\sigma$-finite. -/
theorem ae_eqOn_const_of_isAtom_measurable
    [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {h : X → Y} (hh : Measurable[m] h)
    {A : Set X} (hA : (μ.trim hm).IsAtom A) :
    ∃ c : Y, ∀ᵐ x ∂μ, x ∈ A → h x = c :=
  ae_eqOn_const_of_isAtom_measurable_of_measure_lt_top hm hh hA
    (measure_lt_top_of_isAtom_trim hm hA)

/-- Any `𝕜`-valued conditionable function is Bochner integrable on every atom `A` of
`μ.trim hm`. -/
theorem integrableOn_atom_of_conditionable [RCLike 𝕜]
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {A : Set X} (hA : (μ.trim hm).IsAtom A)
    {g : X → 𝕜} (hg : Conditionable hm μ g) :
    IntegrableOn g A μ := by
  have hAm : MeasurableSet[m] A := hA.measurableSet
  have hApos : 0 < μ A := measure_pos_of_isAtom_trim hm hA
  have hAfin : μ A < ∞ := measure_lt_top_of_isAtom_trim hm hA
  let L : X → ℝ≥0∞ := μ⁻[fun y ↦ ‖g y‖ₑ | m]
  obtain ⟨c, hc⟩ := ae_eqOn_const_of_isAtom_measurable hm (measurable_condLExp m μ _) hA
  have hc_lt : c < ∞ := by
    by_contra hnot
    have hctop : c = ∞ := top_unique (not_lt.mp hnot)
    have hnullA : ∀ᵐ x ∂μ, x ∉ A := by
      filter_upwards [hc, hg.2] with x hx hfin hxA
      have h1 := hx hxA
      rw [hctop] at h1
      exact hfin.ne h1
    have hA0 : μ A = 0 := by
      have h := ae_iff.mp hnullA
      simpa only [not_not, Set.ofPred_mem_eq] using h
    exact hApos.ne' hA0
  refine ⟨hg.1.restrict, ?_⟩
  calc ∫⁻ y in A, ‖g y‖ₑ ∂μ
      = ∫⁻ x in A, L x ∂μ := (setLIntegral_condLExp hm μ (fun y ↦ ‖g y‖ₑ) hAm).symm
    _ = ∫⁻ _ in A, c ∂μ :=
        setLIntegral_congr_fun_ae (hm A hAm) (hc.mono fun x hx hxA ↦ hx hxA)
    _ = c * μ A := setLIntegral_const A c
    _ < ∞ := ENNReal.mul_lt_top hc_lt hAfin

/-- On any atom `A` of `μ.trim hm`, `μ⁻[f | m]` equals `(μ A)⁻¹ * ∫⁻ y in A, f y ∂μ`
`μ`-almost everywhere. -/
theorem ae_eqOn_condLExp_atom (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {A : Set X} (hA : (μ.trim hm).IsAtom A) {f : X → ℝ≥0∞} :
    ∀ᵐ x ∂μ, x ∈ A → μ⁻[f | m] x = (μ A)⁻¹ * ∫⁻ y in A, f y ∂μ := by
  have hAm : MeasurableSet[m] A := hA.measurableSet
  have hApos : 0 < μ A := measure_pos_of_isAtom_trim hm hA
  have hAfin : μ A < ∞ := measure_lt_top_of_isAtom_trim hm hA
  obtain ⟨c, hc⟩ := ae_eqOn_const_of_isAtom_measurable hm (measurable_condLExp m μ f) hA
  have hint : ∫⁻ y in A, f y ∂μ = c * μ A := by
    calc ∫⁻ y in A, f y ∂μ
        = ∫⁻ x in A, μ⁻[f | m] x ∂μ := (setLIntegral_condLExp hm μ f hAm).symm
      _ = ∫⁻ _ in A, c ∂μ :=
          setLIntegral_congr_fun_ae (hm A hAm) (hc.mono fun x hx hxA ↦ hx hxA)
      _ = c * μ A := setLIntegral_const A c
  have hc_eq : c = (μ A)⁻¹ * ∫⁻ y in A, f y ∂μ := by
    rw [hint, mul_comm c (μ A), ← mul_assoc, ENNReal.inv_mul_cancel hApos.ne' hAfin.ne, one_mul]
  filter_upwards [hc] with x hx hxA
  exact (hx hxA).trans hc_eq

/-- On any atom `A` of `μ.trim hm`, `condExpGen hm μ g` equals
`(μ A).toReal⁻¹ • ∫ y in A, g y ∂μ` `μ`-almost everywhere. -/
theorem ae_eqOn_condExpGen_atom [RCLike 𝕜] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {A : Set X} (hA : (μ.trim hm).IsAtom A) {g : X → 𝕜} (hg : Conditionable hm μ g) :
    ∀ᵐ x ∂μ, x ∈ A → condExpGen hm μ g x = (μ A).toReal⁻¹ • ∫ y in A, g y ∂μ := by
  have hAm : MeasurableSet[m] A := hA.measurableSet
  have hApos : 0 < μ A := measure_pos_of_isAtom_trim hm hA
  have hAfin : μ A < ∞ := measure_lt_top_of_isAtom_trim hm hA
  have hgA : IntegrableOn g A μ := integrableOn_atom_of_conditionable hm hA hg
  have hset := (setIntegral_condExpGen_of_integrableOn hm hAm hgA).2
  obtain ⟨c, hc⟩ :=
    ae_eqOn_const_of_isAtom_measurable hm (stronglyMeasurable_condExpGen hm μ g).measurable hA
  have hint : ∫ x in A, condExpGen hm μ g x ∂μ = (μ A).toReal • c := by
    calc ∫ x in A, condExpGen hm μ g x ∂μ
        = ∫ _ in A, c ∂μ :=
            setIntegral_congr_ae (hm A hAm) (hc.mono fun x hx hxA ↦ hx hxA)
      _ = (μ A).toReal • c := setIntegral_const c
  have hreal_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hApos.ne' hAfin.ne
  have hc_eq : c = (μ A).toReal⁻¹ • ∫ y in A, g y ∂μ := by
    rw [← hset, hint, inv_smul_smul₀ hreal_pos.ne']
  filter_upwards [hc] with x hx hxA
  exact (hx hxA).trans hc_eq

end AtomEvaluation

section CanonicalPartition

variable {X : Type*} {m₀ m : MeasurableSpace X} {μ : Measure[m₀] X}

/-- Canonical countable index type of non-empty atoms in Johnson's atomic–atomless
decomposition of `μ.trim hm`. -/
@[expose]
def AtomIndex (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)] : Type :=
  {n : ℕ // (μ.trim hm).IsAtom
    (Classical.choose (Measure.exists_seq_atoms_purelyAtomicSupport (μ.trim hm)) n)}

/-- Countability of `AtomIndex hm μ`. -/
instance instCountableAtomIndex (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)] :
    Countable (AtomIndex hm μ) :=
  Subtype.countable

/-- Canonical family of pairwise disjoint `m`-atoms indexed by `AtomIndex hm μ`. -/
@[expose]
noncomputable def atomSet (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)]
    (i : AtomIndex hm μ) : Set X :=
  Classical.choose (Measure.exists_seq_atoms_purelyAtomicSupport (μ.trim hm)) i.1

/-- Canonical atomless complement `(μ.trim hm).purelyAtomicSupportᶜ` of a $\sigma$-finite
sub-$\sigma$-algebra. -/
@[expose]
noncomputable def atomlessSet (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)] :
    Set X :=
  (μ.trim hm).purelyAtomicSupportᶜ

/-- Unfolding identity for `atomlessSet`. -/
theorem atomlessSet_def (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)] :
    atomlessSet hm μ = (μ.trim hm).purelyAtomicSupportᶜ :=
  rfl

/-- Membership characterization of `atomlessSet`. -/
@[simp]
theorem mem_atomlessSet_iff (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)]
    (x : X) :
    x ∈ atomlessSet hm μ ↔ x ∉ (μ.trim hm).purelyAtomicSupport :=
  Iff.rfl

/-- Every canonical atom `atomSet hm μ i` is an atom of `μ.trim hm`. -/
theorem isAtom_atomSet (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)]
    (i : AtomIndex hm μ) : (μ.trim hm).IsAtom (atomSet hm μ i) :=
  i.2

/-- Every canonical atom `atomSet hm μ i` is `m`-measurable. -/
@[simp]
theorem measurableSet_atomSet (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)]
    (i : AtomIndex hm μ) : MeasurableSet[m] (atomSet hm μ i) :=
  (isAtom_atomSet hm μ i).measurableSet

/-- Every canonical atom `atomSet hm μ i` has strictly positive $\mu$-measure. -/
theorem measure_atomSet_pos (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)]
    (i : AtomIndex hm μ) : 0 < μ (atomSet hm μ i) :=
  measure_pos_of_isAtom_trim hm (isAtom_atomSet hm μ i)

/-- Every canonical atom `atomSet hm μ i` has finite $\mu$-measure. -/
theorem measure_atomSet_lt_top (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)]
    (i : AtomIndex hm μ) : μ (atomSet hm μ i) < ∞ :=
  measure_lt_top_of_isAtom_trim hm (isAtom_atomSet hm μ i)

/-- The canonical atom family `atomSet hm μ` is pairwise disjoint. -/
theorem pairwise_disjoint_atomSet (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)] :
    Pairwise (Disjoint on atomSet hm μ) := by
  intro i j hij
  have hspec := Classical.choose_spec (Measure.exists_seq_atoms_purelyAtomicSupport (μ.trim hm))
  exact hspec.1 (Subtype.coe_ne_coe.mpr hij)

/-- The canonical atomless complement `atomlessSet hm μ` is `m`-measurable. -/
@[simp]
theorem measurableSet_atomlessSet (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)] :
    MeasurableSet[m] (atomlessSet hm μ) :=
  (Measure.measurableSet_purelyAtomicSupport (μ.trim hm)).compl

private lemma iUnion_atomSet_eq_purelyAtomicSupport (hm : m ≤ m₀) (μ : Measure[m₀] X)
    [SigmaFinite (μ.trim hm)] :
    (⋃ i : AtomIndex hm μ, atomSet hm μ i) = (μ.trim hm).purelyAtomicSupport := by
  have hspec := Classical.choose_spec (Measure.exists_seq_atoms_purelyAtomicSupport (μ.trim hm))
  rw [hspec.2.2]
  ext x
  simp only [Set.mem_iUnion, atomSet]
  constructor
  · rintro ⟨⟨n, _⟩, hx⟩
    exact ⟨n, hx⟩
  · rintro ⟨n, hx⟩
    rcases hspec.2.1 n with h0 | ⟨hatom, _⟩
    · rw [h0] at hx
      exact (Set.notMem_empty x hx).elim
    · exact ⟨⟨n, hatom⟩, hx⟩

/-- Every canonical atom `atomSet hm μ i` is disjoint from `atomlessSet hm μ`. -/
theorem disjoint_atomSet_atomlessSet (hm : m ≤ m₀) (μ : Measure[m₀] X) [SigmaFinite (μ.trim hm)]
    (i : AtomIndex hm μ) : Disjoint (atomSet hm μ i) (atomlessSet hm μ) := by
  rw [atomlessSet_def, ← iUnion_atomSet_eq_purelyAtomicSupport hm μ]
  exact disjoint_compl_right.mono_left (Set.subset_iUnion (atomSet hm μ) i)

/-- The canonical atoms and the atomless complement partition `Set.univ`. -/
theorem iUnion_atomSet_union_atomlessSet (hm : m ≤ m₀) (μ : Measure[m₀] X)
    [SigmaFinite (μ.trim hm)] :
    (⋃ i, atomSet hm μ i) ∪ atomlessSet hm μ = Set.univ := by
  rw [iUnion_atomSet_eq_purelyAtomicSupport hm μ, atomlessSet_def]
  exact Set.union_compl_self _

/-- Restricting `μ.trim hm` to `atomlessSet hm μ` yields an atomless measure. -/
theorem isAtomless_trim_restrict_atomlessSet (hm : m ≤ m₀) (μ : Measure[m₀] X)
    [SigmaFinite (μ.trim hm)] :
    IsAtomless ((μ.trim hm).restrict (atomlessSet hm μ)) := by
  rw [atomlessSet_def, ← Measure.atomlessPart_def (μ.trim hm)]
  infer_instance

/-- When `μ.trim hm` is purely atomic, `atomlessSet hm μ` has $\mu$-measure zero. -/
theorem measure_atomlessSet_eq_zero_of_isPurelyAtomic (hm : m ≤ m₀) (μ : Measure[m₀] X)
    [SigmaFinite (μ.trim hm)] [IsPurelyAtomic (μ.trim hm)] :
    μ (atomlessSet hm μ) = 0 := by
  have hadd : μ.trim hm + (0 : Measure[m] X) = μ.trim hm := add_zero _
  have h0 : (0 : Measure[m] X) = (μ.trim hm).atomlessPart :=
    (Measure.eq_purelyAtomicPart_and_atomlessPart hadd).2
  have hm_eq : (μ.trim hm).atomlessPart (atomlessSet hm μ) = 0 := by
    rw [← h0]; rfl
  rw [Measure.atomlessPart_apply (measurableSet_atomlessSet hm μ), ← atomlessSet_def, inter_self,
    trim_measurableSet_eq hm (measurableSet_atomlessSet hm μ)] at hm_eq
  exact hm_eq

end CanonicalPartition

section PartitionUniqueness

variable {X : Type*} {m₀ m : MeasurableSpace X} {μ : Measure[m₀] X}

/-- Two atoms of `μ.trim hm` are either $\mu$-a.e. disjoint or agree on their intersection up to
their full measures. -/
theorem isAtom_inter_eq_or_measure_inter_eq_zero (hm : m ≤ m₀) {A B : Set X}
    (hA : (μ.trim hm).IsAtom A) (hB : (μ.trim hm).IsAtom B) :
    μ (A ∩ B) = 0 ∨ (μ (A ∩ B) = μ A ∧ μ (A ∩ B) = μ B) := by
  rcases hA with ⟨hAm, hApos, hAsub⟩
  rcases hB with ⟨hBm, _, hBsub⟩
  have hABm : MeasurableSet[m] (A ∩ B) := hAm.inter hBm
  rcases hAsub _ inter_subset_left hABm with h0 | hAeq
  · left; rwa [← trim_measurableSet_eq hm hABm]
  · right
    have hne0 : (μ.trim hm) (A ∩ B) ≠ 0 := hAeq ▸ hApos.ne'
    have hBeq : (μ.trim hm) (A ∩ B) = (μ.trim hm) B :=
      (hBsub _ inter_subset_right hABm).resolve_left hne0
    rw [← trim_measurableSet_eq hm hABm, ← trim_measurableSet_eq hm hAm,
      ← trim_measurableSet_eq hm hBm]
    exact ⟨hAeq, hBeq⟩

/-- Two atoms of `μ.trim hm` whose intersection has nonzero $\mu$-measure agree `μ`-almost
everywhere when `μ.trim hm` is $\sigma$-finite. -/
theorem ae_eq_of_isAtom_of_measure_inter_ne_zero (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {A B : Set X} (hA : (μ.trim hm).IsAtom A) (hB : (μ.trim hm).IsAtom B)
    (hne : μ (A ∩ B) ≠ 0) :
    A =ᵐ[μ] B := by
  obtain ⟨h1, h2⟩ := (isAtom_inter_eq_or_measure_inter_eq_zero hm hA hB).resolve_left hne
  have hAm := hm A hA.measurableSet
  have hBm := hm B hB.measurableSet
  have hABm := hAm.inter hBm
  have hBAm := hBm.inter hAm
  have hAfin : μ A < ∞ := measure_lt_top_of_isAtom_trim hm hA
  have hBfin : μ B < ∞ := measure_lt_top_of_isAtom_trim hm hB
  have hdiff1_eq : A \ B = A \ (A ∩ B) := by ext x; simp
  have hdiff2_eq : B \ A = B \ (B ∩ A) := by ext x; simp
  have hdiff1 : μ (A \ B) = 0 := by
    rw [hdiff1_eq,
      measure_sdiff inter_subset_left hABm.nullMeasurableSet (h1 ▸ hAfin.ne), h1, tsub_self]
  have hdiff2 : μ (B \ A) = 0 := by
    rw [hdiff2_eq,
      measure_sdiff inter_subset_left hBAm.nullMeasurableSet (inter_comm B A ▸ h2 ▸ hBfin.ne),
      inter_comm, h2, tsub_self]
  exact ae_eq_set.mpr ⟨hdiff1, hdiff2⟩

private lemma existsUnique_index_of_isAtom_of_exhaust (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {K : Type*} [Countable K] {F : K → Set X}
    (hF_disj : Pairwise (Disjoint on F)) (hF_atom : ∀ k, (μ.trim hm).IsAtom (F k))
    (hF_exh : IsAtomless ((μ.trim hm).restrict (⋃ k, F k)ᶜ))
    {C : Set X} (hC : (μ.trim hm).IsAtom C) :
    ∃! k : K, μ (C ∩ F k) ≠ 0 := by
  have hCm : MeasurableSet[m] C := hC.measurableSet
  have hCpos : 0 < μ C := measure_pos_of_isAtom_trim hm hC
  have hCfin : μ C < ∞ := measure_lt_top_of_isAtom_trim hm hC
  have hFm : ∀ k, MeasurableSet[m] (F k) := fun k ↦ (hF_atom k).measurableSet
  have hUm : MeasurableSet[m] (⋃ k, F k) := MeasurableSet.iUnion hFm
  -- Step 1: some `F k₀` meets `C` in positive measure; otherwise `C \ ⋃ k, F k` would be an atom.
  have hex : ∃ k : K, μ (C ∩ F k) ≠ 0 := by
    by_contra hno
    push Not at hno
    have hCU0 : μ (C ∩ ⋃ k, F k) = 0 := by
      rw [Set.inter_iUnion]
      exact measure_iUnion_null hno
    have hdiff_eq : μ (C \ ⋃ k, F k) = μ C := by
      have hsplit := measure_inter_add_sdiff (μ := μ) C (hm _ hUm)
      rwa [hCU0, zero_add] at hsplit
    have hinter : (C \ ⋃ k, F k) ∩ (⋃ k, F k)ᶜ = C \ ⋃ k, F k := by
      rw [sdiff_eq, inter_assoc, inter_self]
    have hCU_atom : ((μ.trim hm).restrict (⋃ k, F k)ᶜ).IsAtom (C \ ⋃ k, F k) := by
      refine ⟨hCm.diff hUm, ?_, fun E hEsub hEm ↦ ?_⟩
      · rw [Measure.restrict_apply (hCm.diff hUm), hinter,
          trim_measurableSet_eq hm (hCm.diff hUm), hdiff_eq]
        exact hCpos
      · have hE_inter : E ∩ (⋃ k, F k)ᶜ = E := inter_eq_left.mpr fun _ hx ↦ (hEsub hx).2
        rcases hC.measure_eq_zero_or_eq' E (hEsub.trans sdiff_subset) hEm with hE0 | hECeq
        · left
          rw [Measure.restrict_apply hEm, hE_inter]
          exact hE0
        · right
          rw [Measure.restrict_apply hEm, hE_inter, Measure.restrict_apply (hCm.diff hUm), hinter,
            trim_measurableSet_eq hm (hCm.diff hUm), hdiff_eq, ← trim_measurableSet_eq hm hCm]
          exact hECeq
    exact hF_exh.not_isAtom hCU_atom
  obtain ⟨k₀, hk₀⟩ := hex
  -- Step 2: uniqueness follows from pairwise disjointness of `F` and finiteness of `μ C`.
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  by_contra hne
  have h1 : μ (C ∩ F k) = μ C :=
    ((isAtom_inter_eq_or_measure_inter_eq_zero hm hC (hF_atom k)).resolve_left hk).1
  have h2 : μ (C ∩ F k₀) = μ C :=
    ((isAtom_inter_eq_or_measure_inter_eq_zero hm hC (hF_atom k₀)).resolve_left hk₀).1
  have hdisj : Disjoint (C ∩ F k) (C ∩ F k₀) :=
    (hF_disj hne).mono inter_subset_right inter_subset_right
  exact False.elim (false_of_disjoint_subset_measure_eq hCpos hCfin hdisj
    (hm _ (hCm.inter (hFm k₀))) inter_subset_left inter_subset_left h1 h2)

private lemma iUnion_ae_eq_of_equiv {X I J : Type*} {m₀ : MeasurableSpace X} {μ : Measure[m₀] X}
    [Countable I] {U : I → Set X} {V : J → Set X} (e : I ≃ J)
    (hae : ∀ i, U i =ᵐ[μ] V (e i)) :
    (⋃ i, U i) =ᵐ[μ] (⋃ j, V j) := by
  have hall : ∀ᵐ x ∂μ, ∀ i, x ∈ U i ↔ x ∈ V (e i) := ae_all_iff.mpr hae
  filter_upwards [hall] with x hx
  exact ⟨fun h ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp h; Set.mem_iUnion.mpr ⟨e i, (hx i).mp hi⟩,
    fun h ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp h
      Set.mem_iUnion.mpr ⟨e.symm j, (hx (e.symm j)).mpr (by rwa [e.apply_symm_apply])⟩⟩

/-- Any countable pairwise disjoint family of `m`-atoms exhausting the atomic part of `μ.trim hm`
is equivalent to the canonical family `atomSet hm μ` via a bijection `e : AtomIndex hm μ ≃ J`
matching each atom up to a $\mu$-null set and matching their unions up to a $\mu$-null set. -/
theorem exists_equiv_of_countable_pairwise_disjoint_isAtom (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] {J : Type*} [Countable J] {B : J → Set X}
    (hB_disj : Pairwise (Disjoint on B)) (hB_atom : ∀ j, (μ.trim hm).IsAtom (B j))
    (hB_exh : IsAtomless ((μ.trim hm).restrict (⋃ j, B j)ᶜ)) :
    ∃ e : AtomIndex hm μ ≃ J,
      (∀ i, atomSet hm μ i =ᵐ[μ] B (e i)) ∧
      (⋃ i, atomSet hm μ i) =ᵐ[μ] (⋃ j, B j) := by
  -- Step 1: pair each canonical atom with its unique non-null-intersecting `B j` and vice versa.
  have hcan_exh : IsAtomless ((μ.trim hm).restrict (⋃ i, atomSet hm μ i)ᶜ) := by
    rw [iUnion_atomSet_eq_purelyAtomicSupport hm μ, ← atomlessSet_def hm μ]
    exact isAtomless_trim_restrict_atomlessSet hm μ
  have hto : ∀ i : AtomIndex hm μ, ∃! j : J, μ (atomSet hm μ i ∩ B j) ≠ 0 :=
    fun i ↦ existsUnique_index_of_isAtom_of_exhaust hm hB_disj hB_atom hB_exh
      (isAtom_atomSet hm μ i)
  have hinv : ∀ j : J, ∃! i : AtomIndex hm μ, μ (B j ∩ atomSet hm μ i) ≠ 0 :=
    fun j ↦ existsUnique_index_of_isAtom_of_exhaust hm (pairwise_disjoint_atomSet hm μ)
      (isAtom_atomSet hm μ) hcan_exh (hB_atom j)
  let toFun : AtomIndex hm μ → J := fun i ↦ Classical.choose (hto i).exists
  let invFun : J → AtomIndex hm μ := fun j ↦ Classical.choose (hinv j).exists
  have hto_spec : ∀ i, μ (atomSet hm μ i ∩ B (toFun i)) ≠ 0 :=
    fun i ↦ Classical.choose_spec (hto i).exists
  have hinv_spec : ∀ j, μ (B j ∩ atomSet hm μ (invFun j)) ≠ 0 :=
    fun j ↦ Classical.choose_spec (hinv j).exists
  let e : AtomIndex hm μ ≃ J :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun i ↦
        (hinv (toFun i)).unique (hinv_spec (toFun i)) (by rw [inter_comm]; exact hto_spec i)
      right_inv := fun j ↦
        (hto (invFun j)).unique (hto_spec (invFun j)) (by rw [inter_comm]; exact hinv_spec j) }
  -- Step 2: upgrade nonzero intersection to `μ`-a.e. atomwise and union equality.
  have hae_each : ∀ i, atomSet hm μ i =ᵐ[μ] B (e i) := fun i ↦
    ae_eq_of_isAtom_of_measure_inter_ne_zero hm (isAtom_atomSet hm μ i) (hB_atom (e i))
      (hto_spec i)
  exact ⟨e, hae_each, iUnion_ae_eq_of_equiv e hae_each⟩

/-- Any two countable pairwise disjoint families of `m`-atoms exhausting the atomic part of
`μ.trim hm` admit an explicit index bijection matching corresponding atoms up to $\mu$-null sets
and matching their unions up to a $\mu$-null set. -/
theorem exists_equiv_between_countable_atom_partitions (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] {I J : Type*} [Countable I] [Countable J]
    {A : I → Set X} (hA_disj : Pairwise (Disjoint on A)) (hA_atom : ∀ i, (μ.trim hm).IsAtom (A i))
    (hA_exh : IsAtomless ((μ.trim hm).restrict (⋃ i, A i)ᶜ))
    {B : J → Set X} (hB_disj : Pairwise (Disjoint on B)) (hB_atom : ∀ j, (μ.trim hm).IsAtom (B j))
    (hB_exh : IsAtomless ((μ.trim hm).restrict (⋃ j, B j)ᶜ)) :
    ∃ e : I ≃ J, (∀ i, A i =ᵐ[μ] B (e i)) ∧ (⋃ i, A i) =ᵐ[μ] (⋃ j, B j) := by
  obtain ⟨e₁, hae₁, hu₁⟩ :=
    exists_equiv_of_countable_pairwise_disjoint_isAtom hm hA_disj hA_atom hA_exh
  obtain ⟨e₂, hae₂, hu₂⟩ :=
    exists_equiv_of_countable_pairwise_disjoint_isAtom hm hB_disj hB_atom hB_exh
  refine ⟨e₁.symm.trans e₂, fun i ↦ ?_, hu₁.symm.trans hu₂⟩
  calc A i =ᵐ[μ] atomSet hm μ (e₁.symm i) := by
        simpa only [Equiv.apply_symm_apply] using (hae₁ (e₁.symm i)).symm
    _ =ᵐ[μ] B (e₂ (e₁.symm i)) := hae₂ (e₁.symm i)

end PartitionUniqueness

section Benchmarks

/-- Atomless benchmark on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \mathrm{volume})$:
the canonical atom index type is empty and `atomlessSet` equals `Set.univ`. -/
theorem isEmpty_atomIndex_and_atomlessSet_volume_real :
    let hm : Real.measurableSpace ≤ Real.measurableSpace := le_rfl
    let _ : SigmaFinite ((volume : Measure ℝ).trim hm) := by
      simpa using (inferInstance : SigmaFinite (volume : Measure ℝ))
    IsEmpty (AtomIndex hm (volume : Measure ℝ)) ∧
      atomlessSet hm (volume : Measure ℝ) = Set.univ ∧
      ¬ IsPurelyAtomic ((volume : Measure ℝ).trim hm) := by
  intro hm _
  have htrim_vol : (volume : Measure ℝ).trim hm = volume :=
    Measure.ext fun s hs ↦ trim_measurableSet_eq hm hs
  have hnot_pa : ¬ IsPurelyAtomic ((volume : Measure ℝ).trim hm) := by
    rw [htrim_vol]
    exact not_isPurelyAtomic_volume_real
  have hempty : IsEmpty (AtomIndex hm (volume : Measure ℝ)) := by
    refine ⟨fun i ↦ ?_⟩
    have hatom : (volume : Measure ℝ).IsAtom (atomSet hm (volume : Measure ℝ) i) := by
      simpa [htrim_vol] using isAtom_atomSet hm (volume : Measure ℝ) i
    exact IsAtomless.not_isAtom hatom
  have huniv : atomlessSet hm (volume : Measure ℝ) = Set.univ := by
    have h := iUnion_atomSet_union_atomlessSet hm (volume : Measure ℝ)
    rwa [Set.iUnion_of_empty, Set.empty_union] at h
  exact ⟨hempty, huniv, hnot_pa⟩

/-- Purely atomic benchmark on $(\mathbb{N}, \top, \mathrm{Measure.count})$:
every singleton $\{n\}$ is an atom, `μ.trim hm` is purely atomic, `atomlessSet` has measure zero,
and there is an explicit bijection `AtomIndex hm μ ≃ ℕ` matching `atomSet` with singletons. -/
theorem purelyAtomic_benchmarks_count_nat :
    let hm : (⊤ : MeasurableSpace ℕ) ≤ ⊤ := le_rfl
    let μ : Measure ℕ := Measure.count
    let _ : SigmaFinite (μ.trim hm) := by
      simpa using (inferInstance : SigmaFinite (Measure.count : Measure ℕ))
    (∀ n : ℕ, (μ.trim hm).IsAtom ({n} : Set ℕ)) ∧
      IsPurelyAtomic (μ.trim hm) ∧
      μ (atomlessSet hm μ) = 0 ∧
      (∃ e : AtomIndex hm μ ≃ ℕ, ∀ i, atomSet hm μ i = {e i}) := by
  intro hm μ _
  have hatom : ∀ n : ℕ, (μ.trim hm).IsAtom ({n} : Set ℕ) := fun n ↦ by
    refine ⟨measurableSet_singleton n, by simp [μ], fun B hBn _ ↦ ?_⟩
    rcases Set.subset_singleton_iff_eq.mp hBn with rfl | rfl
    · left; simp
    · right; rfl
  have hpa : IsPurelyAtomic (μ.trim hm) := by
    refine isPurelyAtomic_iff.mpr fun A _ hApos ↦ ?_
    have hAne : A.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty.mp hne] at hApos
      simp at hApos
    obtain ⟨n, hn⟩ := hAne
    exact ⟨{n}, Set.singleton_subset_iff.mpr hn, hatom n⟩
  have hless0 : μ (atomlessSet hm μ) = 0 :=
    measure_atomlessSet_eq_zero_of_isPurelyAtomic hm μ
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({n} : Set ℕ)) :=
    fun m n hmn ↦ Set.disjoint_singleton.mpr hmn
  have hexh : IsAtomless ((μ.trim hm).restrict (⋃ n : ℕ, ({n} : Set ℕ))ᶜ) := by
    have huniv : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := Set.iUnion_of_singleton ℕ
    rw [huniv, Set.compl_univ, Measure.restrict_empty]
    infer_instance
  obtain ⟨e, hae, _⟩ :=
    exists_equiv_of_countable_pairwise_disjoint_isAtom hm hdisj hatom hexh
  have hcount_eq : ∀ {s t : Set ℕ}, s =ᵐ[μ] t → s = t := fun {s t} hst ↦ by
    ext x
    by_contra hne
    have h0 : μ {x} = 0 := by
      by_cases hx : x ∈ s
      · have hmem : x ∈ s \ t := ⟨hx, fun hxt ↦ hne (iff_of_true hx hxt)⟩
        exact measure_mono_null (Set.singleton_subset_iff.mpr hmem) (ae_eq_set.mp hst).1
      · have hmem : x ∈ t \ s := ⟨by_contra fun hxt ↦ hne (iff_of_false hx hxt), hx⟩
        exact measure_mono_null (Set.singleton_subset_iff.mpr hmem) (ae_eq_set.mp hst).2
    simp [μ] at h0
  exact ⟨hatom, hpa, hless0, e, fun i ↦ hcount_eq (hae i)⟩

/-- Mixed atomic and atomless benchmark on $(\mathbb{R}, \mathcal{B}(\mathbb{R}),
\delta_0 + \mathrm{volume})$: $\{0\}$ is an atom, while the measure is neither purely atomic nor
atomless. -/
theorem mixed_atomic_atomless_dirac_add_volume_real :
    let hm : Real.measurableSpace ≤ Real.measurableSpace := le_rfl
    let μ : Measure ℝ := Measure.dirac (0 : ℝ) + volume
    (μ.trim hm).IsAtom ({0} : Set ℝ) ∧
      ¬ IsPurelyAtomic (μ.trim hm) ∧
      ¬ IsAtomless (μ.trim hm) := by
  intro hm μ
  have hatom : (μ.trim hm).IsAtom ({0} : Set ℝ) := by
    refine ⟨measurableSet_singleton 0, by simp [μ], fun B hB0 _ ↦ ?_⟩
    rcases Set.subset_singleton_iff_eq.mp hB0 with rfl | rfl
    · left; simp
    · right; rfl
  have hnot_atomless : ¬ IsAtomless (μ.trim hm) := fun _ ↦ IsAtomless.not_isAtom hatom
  have hnot_pa : ¬ IsPurelyAtomic (μ.trim hm) := by
    intro _
    have hpos : 0 < (μ.trim hm) (Ioo (0 : ℝ) 1) := by
      simp [μ, Real.volume_Ioo]
    obtain ⟨B, hBIoo, hBatom⟩ :=
      IsPurelyAtomic.exists_isAtom_subset (μ := μ.trim hm) measurableSet_Ioo hpos
    have hBvol : (volume : Measure ℝ).IsAtom B := by
      rcases hBatom with ⟨hBm, _, hBsub⟩
      have h0notB : (0 : ℝ) ∉ B := fun h0 ↦ (hBIoo h0).1.false
      have hμ_eq : ∀ C, C ⊆ B → (μ.trim hm) C = volume C := fun C hCB ↦ by
        have h0notC : (0 : ℝ) ∉ C := fun h0 ↦ h0notB (hCB h0)
        simp [μ, Measure.dirac_apply, h0notC]
      refine ⟨hBm, ?_, fun C hCB hCm ↦ ?_⟩
      · rwa [← hμ_eq B Subset.rfl]
      · rw [← hμ_eq C hCB, ← hμ_eq B Subset.rfl]
        exact hBsub C hCB hCm
    exact IsAtomless.not_isAtom hBvol
  exact ⟨hatom, hnot_pa, hnot_atomless⟩

/-- Sharpness witness for `ae_eqOn_const_of_isAtom_measurable_of_measure_lt_top`: on `Bool`
equipped with `∞ • Measure.count`, `Set.univ` is an atom of infinite measure on which the
measurable indicator `fun b ↦ if b then (1 : ℝ) else 0` is not `μ`-a.e. constant. -/
theorem exists_isAtom_not_ae_const_of_not_sigmaFinite :
    let μ : Measure Bool := (∞ : ℝ≥0∞) • Measure.count
    let h : Bool → ℝ := fun b ↦ if b then 1 else 0
    (μ.trim (le_rfl : (⊤ : MeasurableSpace Bool) ≤ ⊤)).IsAtom Set.univ ∧
      Measurable[(⊤ : MeasurableSpace Bool)] h ∧
      ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x ∈ (Set.univ : Set Bool) → h x = c := by
  intro μ h
  have hμ_apply : ∀ S : Set Bool, μ S = ∞ * Measure.count S := fun _ ↦ rfl
  have hpos_univ : 0 < Measure.count (Set.univ : Set Bool) := by
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = Measure.count ({true} : Set Bool) := by simp
      _ ≤ Measure.count (Set.univ : Set Bool) := measure_mono (Set.subset_univ _)
  have hatom : (μ.trim (le_rfl : (⊤ : MeasurableSpace Bool) ≤ ⊤)).IsAtom Set.univ := by
    refine ⟨MeasurableSet.univ, ?_, fun B _ _ ↦ ?_⟩
    · rw [trim_measurableSet_eq _ MeasurableSet.univ, hμ_apply]
      exact ENNReal.mul_pos ENNReal.top_ne_zero hpos_univ.ne'
    · rcases eq_empty_or_nonempty B with rfl | ⟨b, hb⟩
      · left; simp
      · right
        have h1 : (1 : ℝ≥0∞) ≤ Measure.count B := by
          calc (1 : ℝ≥0∞) = Measure.count ({b} : Set Bool) := by simp
            _ ≤ Measure.count B := measure_mono (Set.singleton_subset_iff.mpr hb)
        have hne0 : Measure.count B ≠ 0 := (zero_lt_one.trans_le h1).ne'
        have htop : μ B = ∞ := by rw [hμ_apply, ENNReal.top_mul hne0]
        have hBm : MeasurableSet[(⊤ : MeasurableSpace Bool)] B := trivial
        rw [trim_measurableSet_eq _ MeasurableSet.univ, trim_measurableSet_eq _ hBm, htop,
          hμ_apply, ENNReal.top_mul hpos_univ.ne']
  refine ⟨hatom, measurable_from_top, ?_⟩
  rintro ⟨c, hc⟩
  have hnull : μ {x : Bool | h x ≠ c} = 0 := by
    rw [ae_iff] at hc
    simpa only [Set.mem_univ, forall_true_left] using hc
  by_cases hc1 : c = 1
  · have hsub : ({false} : Set Bool) ⊆ {x : Bool | h x ≠ c} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, hc1]
      simp [h]
    have h0 : μ {false} = 0 := measure_mono_null hsub hnull
    simp [μ] at h0
  · have hsub : ({true} : Set Bool) ⊆ {x : Bool | h x ≠ c} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      simp [h, Ne.symm hc1]
    have h0 : μ {true} = 0 := measure_mono_null hsub hnull
    simp [μ] at h0

end Benchmarks

end MeasureTheory
