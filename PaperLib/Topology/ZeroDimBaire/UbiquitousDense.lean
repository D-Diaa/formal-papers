module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Perfect

import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Ubiquitously Dense Sets and Countable-Dense Partitions

This module defines ubiquitously dense subsets `TopologicalSpace.IsUbiquitouslyDense` of a
topological space---subsets meeting every nonempty open set in full cardinality---establishes
density, infinitude, non-isolation (`PerfectSpace` / `Preperfect`), and homeomorphism/scaling
transfer, proves the transfinite partition theorem decomposing any ubiquitously dense subset of a
second-countable Hausdorff (or separable pseudometrizable Hausdorff) space with at least two points
into `#S` pairwise disjoint countable dense subsets, and records positive and negative witnesses on
`ℝ`, `[0, ∞)`, `(0, ∞)`, and `ℚ`.

## Main declarations

- `TopologicalSpace.IsUbiquitouslyDense`, `TopologicalSpace.isUbiquitouslyDense_def`,
  `TopologicalSpace.isUbiquitouslyDense_iff`, `TopologicalSpace.isUbiquitouslyDense_empty`,
  `TopologicalSpace.IsUbiquitouslyDense.inter_open_card_eq`,
  `TopologicalSpace.IsUbiquitouslyDense.dense`,
  `TopologicalSpace.IsUbiquitouslyDense.not_isOpen_singleton_of_one_lt_card`,
  `TopologicalSpace.IsUbiquitouslyDense.aleph0_le_card`,
  `TopologicalSpace.IsUbiquitouslyDense.infinite`,
  `TopologicalSpace.IsUbiquitouslyDense.noIsolatedPoints`,
  `TopologicalSpace.IsUbiquitouslyDense.perfectSpace`,
  `TopologicalSpace.IsUbiquitouslyDense.preperfect`.
- `Homeomorph.isUbiquitouslyDense_image_iff`, `Homeomorph.isUbiquitouslyDense_preimage_iff`,
  `TopologicalSpace.IsUbiquitouslyDense.smul_real`,
  `TopologicalSpace.IsUbiquitouslyDense.smul_Ici_zero_real`.
- `TopologicalSpace.IsUbiquitouslyDense.exists_disjoint_countable_dense_partition_of_sc`,
  `TopologicalSpace.IsUbiquitouslyDense.exists_disjoint_countable_dense_partition_of_card_eq`,
  `TopologicalSpace.IsUbiquitouslyDense.exists_disjoint_countable_dense_partition`,
  `TopologicalSpace.IsUbiquitouslyDense.exists_disjoint_countable_dense_partition_subtype`.
- `Dense.infinite_inter_open`, `Dense.isUbiquitouslyDense_of_countable`,
  `TopologicalSpace.isUbiquitouslyDense_univ_real`,
  `TopologicalSpace.isUbiquitouslyDense_univ_Ici_zero_real`,
  `TopologicalSpace.isUbiquitouslyDense_Ioi_in_Ici_zero_real`,
  `TopologicalSpace.isUbiquitouslyDense_univ_Ioi_zero_real`,
  `TopologicalSpace.isUbiquitouslyDense_rat_real`,
  `TopologicalSpace.not_isUbiquitouslyDense_Ici_zero_real`,
  `TopologicalSpace.not_isUbiquitouslyDense_singleton_real`,
  `TopologicalSpace.not_isUbiquitouslyDense_rat_union_Ioi_zero_real`.
-/

@[expose] public section

open Cardinal Function Ordinal Set Topology

universe u v

namespace TopologicalSpace

section DefinitionAndBasic

variable {X : Type u} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is *ubiquitously dense* if for every nonempty open set $U \subseteq X$,
the intersection $U \cap S$ has the same cardinality as $S$. -/
def IsUbiquitouslyDense (S : Set X) : Prop :=
  ∀ ⦃U : Set X⦄, IsOpen U → U.Nonempty → Cardinal.mk ↥(U ∩ S) = Cardinal.mk S

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.IsUbiquitouslyDense`. -/
theorem isUbiquitouslyDense_def (S : Set X) :
    IsUbiquitouslyDense S =
      (∀ ⦃U : Set X⦄, IsOpen U → U.Nonempty → Cardinal.mk ↥(U ∩ S) = Cardinal.mk S) :=
  rfl

/-- Characterization of `TopologicalSpace.IsUbiquitouslyDense`. -/
@[simp, grind =]
theorem isUbiquitouslyDense_iff {S : Set X} :
    IsUbiquitouslyDense S ↔
      ∀ ⦃U : Set X⦄, IsOpen U → U.Nonempty → Cardinal.mk ↥(U ∩ S) = Cardinal.mk S :=
  Iff.rfl

/-- The empty subset is vacuously ubiquitously dense in any topological space. -/
theorem isUbiquitouslyDense_empty : IsUbiquitouslyDense (∅ : Set X) := by
  intro U _ _
  simp

/-- A ubiquitously dense set meets every nonempty open set in cardinality `#S`. -/
theorem IsUbiquitouslyDense.inter_open_card_eq {S : Set X} (hS : IsUbiquitouslyDense S)
    {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    Cardinal.mk ↥(U ∩ S) = Cardinal.mk S :=
  hS hUo hUne

/-- Every nonempty ubiquitously dense subset is dense. -/
theorem IsUbiquitouslyDense.dense {S : Set X} (hS : IsUbiquitouslyDense S) (hSne : S.Nonempty) :
    Dense S := by
  refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
  have hne : Cardinal.mk ↥(U ∩ S) ≠ 0 := by
    rw [hS hUo hUne]
    exact Cardinal.mk_ne_zero_iff.mpr hSne.to_subtype
  exact nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp hne)

/-- Any ubiquitously dense subset of cardinality strictly greater than `1` precludes open
singletons in `X`. -/
theorem IsUbiquitouslyDense.not_isOpen_singleton_of_one_lt_card {S : Set X}
    (hS : IsUbiquitouslyDense S) (hcard : 1 < Cardinal.mk S) (x : X) :
    ¬ IsOpen ({x} : Set X) := by
  intro hx
  have heq : Cardinal.mk ↥(({x} : Set X) ∩ S) = Cardinal.mk S := hS hx (singleton_nonempty x)
  have hle : Cardinal.mk ↥(({x} : Set X) ∩ S) ≤ 1 :=
    (Cardinal.mk_le_mk_of_subset inter_subset_left).trans_eq (by simp)
  exact not_lt_of_ge (heq ▸ hle) hcard

/-- In a Hausdorff space with at least two points, every nonempty ubiquitously dense subset has
cardinality at least `ℵ₀`. -/
theorem IsUbiquitouslyDense.aleph0_le_card [T2Space X] (hX : 1 < Cardinal.mk X) {S : Set X}
    (hS : IsUbiquitouslyDense S) (hSne : S.Nonempty) :
    Cardinal.aleph0 ≤ Cardinal.mk S := by
  by_contra hlt
  have hlt' : Cardinal.mk S < Cardinal.aleph0 := lt_of_not_ge hlt
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt'
  have hnpos : 0 < n := by
    have hne : (n : Cardinal.{u}) ≠ 0 := hn ▸ Cardinal.mk_ne_zero_iff.mpr hSne.to_subtype
    exact Nat.pos_of_ne_zero (by exact_mod_cast hne)
  have hnt : Nontrivial X := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hle1 : Cardinal.mk X ≤ 1 := by
      calc Cardinal.mk X ≤ Cardinal.mk (ULift.{u} Unit) :=
            Cardinal.mk_le_of_injective (f := fun _ ↦ ULift.up ()) fun _ _ _ ↦
              Subsingleton.elim _ _
        _ = 1 := by simp
    exact not_lt_of_ge hle1 hX
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy
  have hUcard : Cardinal.mk ↥(U ∩ S) = n := hn ▸ hS hUo ⟨x, hxU⟩
  have hVcard : Cardinal.mk ↥(V ∩ S) = n := hn ▸ hS hVo ⟨y, hyV⟩
  have hdisj : Disjoint (U ∩ S) (V ∩ S) := hUV.mono inter_subset_left inter_subset_left
  have hinj : Function.Injective
      (Sum.elim (fun a : ↥(U ∩ S) ↦ (⟨a.1, a.2.2⟩ : S))
        (fun b : ↥(V ∩ S) ↦ (⟨b.1, b.2.2⟩ : S))) := by
    rintro (a | a) (b | b) hab
    · dsimp at hab; exact congrArg Sum.inl (Subtype.ext (Subtype.mk_eq_mk.mp hab))
    · dsimp at hab
      exact False.elim (Set.disjoint_left.mp hdisj a.2 (Subtype.mk_eq_mk.mp hab ▸ b.2))
    · dsimp at hab
      exact False.elim (Set.disjoint_left.mp hdisj b.2 (Subtype.mk_eq_mk.mp hab ▸ a.2))
    · dsimp at hab; exact congrArg Sum.inr (Subtype.ext (Subtype.mk_eq_mk.mp hab))
  have hsum : (n : Cardinal.{u}) + n ≤ n := by
    calc (n : Cardinal.{u}) + n = Cardinal.mk ↥(U ∩ S) + Cardinal.mk ↥(V ∩ S) := by
          rw [hUcard, hVcard]
      _ = Cardinal.mk (↥(U ∩ S) ⊕ ↥(V ∩ S)) := by simp [Cardinal.mk_sum]
      _ ≤ Cardinal.mk S := Cardinal.mk_le_of_injective hinj
      _ = n := hn
  have hnat : n + n ≤ n := by exact_mod_cast hsum
  omega

/-- In a Hausdorff space with at least two points, every nonempty ubiquitously dense subset is
infinite. -/
theorem IsUbiquitouslyDense.infinite [T2Space X] (hX : 1 < Cardinal.mk X) {S : Set X}
    (hS : IsUbiquitouslyDense S) (hSne : S.Nonempty) : S.Infinite := by
  rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff]
  exact hS.aleph0_le_card hX hSne

/-- In a Hausdorff space with at least two points, the existence of a nonempty ubiquitously dense
subset ensures that `X` has no isolated points. -/
theorem IsUbiquitouslyDense.noIsolatedPoints [T2Space X] (hX : 1 < Cardinal.mk X) {S : Set X}
    (hS : IsUbiquitouslyDense S) (hSne : S.Nonempty) :
    ∀ x : X, ¬ IsOpen ({x} : Set X) :=
  hS.not_isOpen_singleton_of_one_lt_card
    (one_lt_aleph0.trans_le (hS.aleph0_le_card hX hSne))

/-- In a Hausdorff space with at least two points, the existence of a nonempty ubiquitously dense
subset makes `X` a `PerfectSpace`. -/
theorem IsUbiquitouslyDense.perfectSpace [T2Space X] (hX : 1 < Cardinal.mk X) {S : Set X}
    (hS : IsUbiquitouslyDense S) (hSne : S.Nonempty) : PerfectSpace X := by
  rw [perfectSpace_iff_forall_not_isolated]
  intro x
  by_contra hbot
  rw [Filter.not_neBot] at hbot
  have hxcl : x ∉ closure ({x}ᶜ : Set X) := notMem_closure_iff_nhdsWithin_eq_bot.mpr hbot
  have hsub : (closure ({x}ᶜ : Set X))ᶜ = ({x} : Set X) := by
    refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr hxcl)
    by_contra hyne
    exact hy (subset_closure hyne)
  have hxopen : IsOpen ({x} : Set X) := hsub ▸ isClosed_closure.isOpen_compl
  exact hS.noIsolatedPoints hX hSne x hxopen

/-- In a Hausdorff space with at least two points, every nonempty ubiquitously dense subset is
preperfect (dense-in-itself). -/
theorem IsUbiquitouslyDense.preperfect [T2Space X] (hX : 1 < Cardinal.mk X) {S : Set X}
    (hS : IsUbiquitouslyDense S) (hSne : S.Nonempty) : Preperfect S := by
  rw [preperfect_iff_nhds]
  intro x _ U hU
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk ↥(V ∩ S) := by
    rw [hS hVo ⟨x, hxV⟩]
    exact hS.aleph0_le_card hX hSne
  have hgt : 1 < Cardinal.mk ↥(V ∩ S) := one_lt_aleph0.trans_le hinf
  by_contra hno
  push Not at hno
  have hsub : V ∩ S ⊆ {x} := fun y hy ↦ mem_singleton_iff.mpr (hno y ⟨hVU hy.1, hy.2⟩)
  have hle : Cardinal.mk ↥(V ∩ S) ≤ 1 :=
    (Cardinal.mk_le_mk_of_subset hsub).trans_eq (by simp)
  exact not_lt_of_ge hle hgt

end DefinitionAndBasic

end TopologicalSpace

section Transfer

open TopologicalSpace

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsUbiquitouslyDense` via image. -/
theorem Homeomorph.isUbiquitouslyDense_image_iff (e : X ≃ₜ Y) {S : Set X} :
    IsUbiquitouslyDense (e '' S) ↔ IsUbiquitouslyDense S := by
  constructor
  · intro hS U hUo hUne
    have hVo : IsOpen (e.symm ⁻¹' U) := hUo.preimage e.symm.continuous
    have hVne : (e.symm ⁻¹' U).Nonempty :=
      let ⟨x, hx⟩ := hUne; ⟨e x, by simpa using hx⟩
    have himg : (e.symm ⁻¹' U) ∩ (e '' S) = e '' (U ∩ S) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hyU, x, hxS, rfl⟩
        exact ⟨x, ⟨by simpa using hyU, hxS⟩, rfl⟩
      · rintro ⟨x, ⟨hxU, hxS⟩, rfl⟩
        exact ⟨by simpa using hxU, x, hxS, rfl⟩
    have hcard := hS hVo hVne
    rw [himg] at hcard
    have h1 : Cardinal.lift.{u, v} (Cardinal.mk ↥(e '' (U ∩ S))) =
        Cardinal.lift.{v, u} (Cardinal.mk ↥(U ∩ S)) :=
      Cardinal.lift_mk_eq'.mpr ⟨(Equiv.Set.image e (U ∩ S) e.injective).symm⟩
    have h2 : Cardinal.lift.{u, v} (Cardinal.mk ↥(e '' S)) =
        Cardinal.lift.{v, u} (Cardinal.mk S) :=
      Cardinal.lift_mk_eq'.mpr ⟨(Equiv.Set.image e S e.injective).symm⟩
    have hl := congrArg Cardinal.lift.{u, v} hcard
    rw [h1, h2, Cardinal.lift_inj] at hl
    exact hl
  · intro hS V hVo hVne
    have hUo : IsOpen (e ⁻¹' V) := hVo.preimage e.continuous
    have hUne : (e ⁻¹' V).Nonempty :=
      let ⟨y, hy⟩ := hVne; ⟨e.symm y, by simpa using hy⟩
    have himg : V ∩ (e '' S) = e '' ((e ⁻¹' V) ∩ S) := by
      ext y
      simp only [mem_inter_iff, mem_image, mem_preimage]
      constructor
      · rintro ⟨hyV, x, hxS, rfl⟩
        exact ⟨x, ⟨hyV, hxS⟩, rfl⟩
      · rintro ⟨x, ⟨hxV, hxS⟩, rfl⟩
        exact ⟨hxV, x, hxS, rfl⟩
    rw [himg]
    have h1 : Cardinal.lift.{u, v} (Cardinal.mk ↥(e '' ((e ⁻¹' V) ∩ S))) =
        Cardinal.lift.{v, u} (Cardinal.mk ↥((e ⁻¹' V) ∩ S)) :=
      Cardinal.lift_mk_eq'.mpr ⟨(Equiv.Set.image e ((e ⁻¹' V) ∩ S) e.injective).symm⟩
    have h2 : Cardinal.lift.{u, v} (Cardinal.mk ↥(e '' S)) =
        Cardinal.lift.{v, u} (Cardinal.mk S) :=
      Cardinal.lift_mk_eq'.mpr ⟨(Equiv.Set.image e S e.injective).symm⟩
    rw [← Cardinal.lift_inj.{v, u}, h1, h2, hS hUo hUne]

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsUbiquitouslyDense` via preimage. -/
theorem Homeomorph.isUbiquitouslyDense_preimage_iff (e : X ≃ₜ Y) {S : Set Y} :
    IsUbiquitouslyDense (e ⁻¹' S) ↔ IsUbiquitouslyDense S := by
  have heq : e.symm '' S = e ⁻¹' S := by
    ext x
    simp [mem_image, e.symm_apply_eq]
  rw [← heq, e.symm.isUbiquitouslyDense_image_iff]

end Transfer

namespace TopologicalSpace

section RealScaling

/-- Nonzero scalar multiplication on `ℝ` preserves `TopologicalSpace.IsUbiquitouslyDense`. -/
theorem IsUbiquitouslyDense.smul_real {S : Set ℝ} (hS : IsUbiquitouslyDense S)
    {c : ℝ} (hc : c ≠ 0) : IsUbiquitouslyDense ((fun x : ℝ ↦ c * x) '' S) :=
  (Homeomorph.mulLeft₀ c hc).isUbiquitouslyDense_image_iff.mpr hS

/-- Positive scalar multiplication on `Set.Ici (0 : ℝ)` preserves
`TopologicalSpace.IsUbiquitouslyDense`. -/
theorem IsUbiquitouslyDense.smul_Ici_zero_real {S : Set (Set.Ici (0 : ℝ))}
    (hS : IsUbiquitouslyDense S) {c : ℝ} (hc : 0 < c) :
    IsUbiquitouslyDense
      ((fun x : Set.Ici (0 : ℝ) ↦ (⟨c * x.1, mul_nonneg hc.le x.2⟩ : Set.Ici (0 : ℝ))) '' S) := by
  let e : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ) :=
    { toFun := fun x ↦ ⟨c * x.1, mul_nonneg hc.le x.2⟩
      invFun := fun x ↦ ⟨c⁻¹ * x.1, mul_nonneg (inv_nonneg.mpr hc.le) x.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by simp [hc.ne'])
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by simp [hc.ne'])
      continuous_toFun :=
        (continuous_const.mul continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_const.mul continuous_subtype_val).subtype_mk _ }
  exact e.isUbiquitouslyDense_image_iff.mpr hS

end RealScaling

section CountableDensePartition

private lemma exists_disjoint_countable_dense_partition_nonempty
    {X : Type u} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
    (hX : 1 < Cardinal.mk X) {S : Set X} (hS : IsUbiquitouslyDense S) (hSne : S.Nonempty)
    {ι : Type v} (hι : Cardinal.lift.{u} (Cardinal.mk ι) = Cardinal.lift.{v} (Cardinal.mk S)) :
    ∃ A : ι → Set X,
      (∀ i, (A i).Countable) ∧
      (∀ i, Dense (A i)) ∧
      Pairwise (Disjoint on A) ∧
      S = ⋃ i, A i := by
  classical
  have haleph : Cardinal.aleph0 ≤ Cardinal.mk S := hS.aleph0_le_card hX hSne
  have haleph_ι : Cardinal.aleph0 ≤ Cardinal.mk ι := by
    rw [← Cardinal.aleph0_le_lift.{v, u}, hι, Cardinal.aleph0_le_lift]
    exact haleph
  have hmul_eq : Cardinal.mk (ι × ℕ) = Cardinal.mk ι := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.mul_aleph0_eq haleph_ι
  obtain ⟨e⟩ := Cardinal.eq.mp hmul_eq.symm
  obtain ⟨_, _, hord⟩ := Cardinal.exists_ord_eq_type_lt ι
  let B := countableBasis X
  have hBne : Nonempty B := by
    obtain ⟨x⟩ := hSne
    obtain ⟨U, hUB, _, _⟩ :=
      (isBasis_countableBasis X).exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨⟨U, hUB⟩⟩
  obtain ⟨b, hb⟩ := exists_surjective_nat B
  have hstep : ∀ (i : ι) (g : ∀ j : ι, j < i → X),
      ∃ x : X, x ∈ (b (e i).2 : Set X) ∩ S ∧ x ∉ Set.range (fun j : Iio i ↦ g j.1 j.2) := by
    intro i g
    let U : Set X := (b (e i).2 : Set X)
    have hUo : IsOpen U := isOpen_of_mem_countableBasis (b (e i).2).2
    have hUne : U.Nonempty := nonempty_of_mem_countableBasis (b (e i).2).2
    let R : Set X := Set.range (fun j : Iio i ↦ g j.1 j.2)
    have hRlt : Cardinal.lift.{v} (Cardinal.mk R) < Cardinal.lift.{v} (Cardinal.mk ↥(U ∩ S)) := by
      have hsurj : Surjective (fun j : Iio i ↦ (⟨g j.1 j.2, mem_range_self j⟩ : R)) := by
        rintro ⟨x, j, rfl⟩
        exact ⟨j, rfl⟩
      calc Cardinal.lift.{v, u} (Cardinal.mk R)
          ≤ Cardinal.lift.{u, v} (Cardinal.mk (Iio i)) :=
            Cardinal.lift_mk_le_lift_mk_of_surjective hsurj
        _ < Cardinal.lift.{u, v} (Cardinal.mk ι) := by
            rw [Cardinal.lift_lt]
            exact Cardinal.mk_Iio_lt i hord
        _ = Cardinal.lift.{v, u} (Cardinal.mk S) := hι
        _ = Cardinal.lift.{v, u} (Cardinal.mk ↥(U ∩ S)) := by rw [hS hUo hUne]
    have hRlt' : Cardinal.mk R < Cardinal.mk ↥(U ∩ S) := Cardinal.lift_lt.mp hRlt
    have hne : ((U ∩ S) \ R).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
      exact not_lt_of_ge (Cardinal.mk_le_mk_of_subset hem) hRlt'
    obtain ⟨x, hxUS, hxR⟩ := hne
    exact ⟨x, hxUS, hxR⟩
  let q : ι → X := WellFounded.fix wellFounded_lt fun i g ↦ (hstep i g).choose
  have hq_spec (i : ι) :
      q i ∈ (b (e i).2 : Set X) ∩ S ∧
      q i ∉ Set.range (fun j : Iio i ↦ q j.1) := by
    have hfix : q i = (hstep i (fun j _ ↦ q j)).choose :=
      WellFounded.fix_eq wellFounded_lt (fun i g ↦ (hstep i g).choose) i
    rw [hfix]
    exact (hstep i (fun j _ ↦ q j)).choose_spec
  have hq_inj : Injective q := by
    intro i₁ i₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hq_spec i₂).2 ⟨⟨i₁, hlt⟩, heq⟩
    · exact (hq_spec i₁).2 ⟨⟨i₂, hlt⟩, heq.symm⟩
  let Bset : ι → Set X := fun i ↦ Set.range (fun n : ℕ ↦ q (e.symm (i, n)))
  have hBset_cnt (i : ι) : (Bset i).Countable := Set.countable_range _
  have hBset_sub (i : ι) : Bset i ⊆ S := by
    rintro _ ⟨n, rfl⟩
    exact (hq_spec _).1.2
  have hBset_disj : Pairwise (Disjoint on Bset) := by
    intro i₁ i₂ hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨n₁, rfl⟩ ⟨n₂, heq⟩
    have h1 := hq_inj heq.symm
    have h2 := e.symm.injective h1
    exact hij (congrArg Prod.fst h2)
  have hBset_dense (i : ι) : Dense (Bset i) := by
    refine dense_iff_inter_open.mpr fun V hVo hVne ↦ ?_
    obtain ⟨v, hvB, hvne, hvV⟩ := (isBasis_countableBasis X).exists_nonempty_subset hVne hVo
    obtain ⟨n, hn⟩ := hb ⟨v, hvB⟩
    have hbn : (b n : Set X) = v := congrArg Subtype.val hn
    refine ⟨q (e.symm (i, n)), hvV ?_, ⟨n, rfl⟩⟩
    rw [← hbn]
    have hmem := (hq_spec (e.symm (i, n))).1.1
    simpa only [Equiv.apply_symm_apply] using hmem
  let R : Set X := S \ ⋃ i, Bset i
  have hR_le : Cardinal.lift.{v, u} (Cardinal.mk R) ≤ Cardinal.lift.{u, v} (Cardinal.mk ι) := by
    calc Cardinal.lift.{v, u} (Cardinal.mk R)
        ≤ Cardinal.lift.{v, u} (Cardinal.mk S) :=
          Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset Set.sdiff_subset)
      _ = Cardinal.lift.{u, v} (Cardinal.mk ι) := hι.symm
  obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp hR_le
  let A : ι → Set X := fun i ↦ Bset i ∪ (Subtype.val '' (g ⁻¹' {i}))
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    have hsub : (g ⁻¹' {i}).Subsingleton := fun a ha b hb ↦ g.injective (ha.trans hb.symm)
    exact (hBset_cnt i).union (hsub.countable.image _)
  · intro i
    exact (hBset_dense i).mono subset_union_left
  · intro i₁ i₂ hij
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases hx₁ with hx₁B | ⟨r₁, hr₁, rfl⟩ <;> rcases hx₂ with hx₂B | ⟨r₂, hr₂, heq⟩
    · exact Set.disjoint_left.mp (hBset_disj hij) hx₁B hx₂B
    · exact r₂.2.2 (mem_iUnion.mpr ⟨i₁, heq ▸ hx₁B⟩)
    · exact r₁.2.2 (mem_iUnion.mpr ⟨i₂, hx₂B⟩)
    · have hr : r₁ = r₂ := Subtype.ext heq.symm
      rw [← hr] at hr₂
      exact hij (hr₁.symm.trans hr₂)
  · refine Subset.antisymm (fun x hxS ↦ ?_) (iUnion_subset fun i ↦ union_subset (hBset_sub i) ?_)
    · by_cases hxB : x ∈ ⋃ i, Bset i
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxB
        exact mem_iUnion.mpr ⟨i, Or.inl hxi⟩
      · refine mem_iUnion.mpr ⟨g ⟨x, hxS, hxB⟩, Or.inr ⟨⟨x, hxS, hxB⟩, rfl, rfl⟩⟩
    · rintro _ ⟨r, _, rfl⟩
      exact r.2.1

/-- **Countable-dense partition theorem** (second-countable Hausdorff form): every ubiquitously
dense subset $S$ of a second-countable Hausdorff space $X$ with $|X| > 1$ admits a partition into
pairwise disjoint countable dense subsets indexed by any type $\iota$ of the same cardinality as $S$
(up to universe lifting). -/
theorem IsUbiquitouslyDense.exists_disjoint_countable_dense_partition_of_sc
    {X : Type u} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
    (hX : 1 < Cardinal.mk X) {S : Set X} (hS : IsUbiquitouslyDense S)
    {ι : Type v} (hι : Cardinal.lift.{u} (Cardinal.mk ι) = Cardinal.lift.{v} (Cardinal.mk S)) :
    ∃ A : ι → Set X,
      (∀ i, (A i).Countable) ∧
      (∀ i, Dense (A i)) ∧
      Pairwise (Disjoint on A) ∧
      S = ⋃ i, A i := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hemp : IsEmpty ι := by
      have hzero : Cardinal.lift.{u} (Cardinal.mk ι) = 0 := by simpa using hι
      rw [Cardinal.lift_eq_zero, Cardinal.mk_eq_zero_iff] at hzero
      exact hzero
    exact ⟨fun _ ↦ ∅, fun i ↦ hemp.elim i, fun i ↦ hemp.elim i,
      fun i ↦ hemp.elim i, by simp⟩
  · exact exists_disjoint_countable_dense_partition_nonempty hX hS hSne hι

/-- **Countable-dense partition theorem** (same-universe index type form on separable
pseudometrizable Hausdorff spaces): every ubiquitously dense subset $S \subseteq X$ with
$|X| > 1$ splits into $\#\iota = \#S$ pairwise disjoint countable dense subsets. -/
theorem IsUbiquitouslyDense.exists_disjoint_countable_dense_partition_of_card_eq
    {X : Type u} [TopologicalSpace X] [SeparableSpace X] [PseudoMetrizableSpace X] [T2Space X]
    (hX : 1 < Cardinal.mk X) {S : Set X} (hS : IsUbiquitouslyDense S)
    {ι : Type u} (hι : Cardinal.mk ι = Cardinal.mk S) :
    ∃ A : ι → Set X,
      (∀ i, (A i).Countable) ∧
      (∀ i, Dense (A i)) ∧
      Pairwise (Disjoint on A) ∧
      S = ⋃ i, A i := by
  have _ : SecondCountableTopology X :=
    @UniformSpace.secondCountable_of_separable X
      (TopologicalSpace.pseudoMetrizableSpaceUniformity X)
      (TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X) ‹SeparableSpace X›
  exact hS.exists_disjoint_countable_dense_partition_of_sc hX (congrArg Cardinal.lift hι)

/-- **Countable-dense partition theorem** (initial-ordinal indexed form): every ubiquitously dense
subset $S$ of a separable pseudometrizable Hausdorff (in particular, separable metrizable) space
$X$ with $|X| > 1$ admits a partition $\{A_\alpha\}_{\alpha < \mathrm{ord}(|S|)}$ into pairwise
disjoint countable dense subsets. -/
theorem IsUbiquitouslyDense.exists_disjoint_countable_dense_partition
    {X : Type u} [TopologicalSpace X] [SeparableSpace X] [PseudoMetrizableSpace X] [T2Space X]
    (hX : 1 < Cardinal.mk X) {S : Set X} (hS : IsUbiquitouslyDense S) :
    ∃ A : {α : Ordinal.{u} // α < (Cardinal.mk S).ord} → Set X,
      (∀ α, (A α).Countable) ∧
      (∀ α, Dense (A α)) ∧
      Pairwise (Disjoint on A) ∧
      S = ⋃ α, A α := by
  have _ : SecondCountableTopology X :=
    @UniformSpace.secondCountable_of_separable X
      (TopologicalSpace.pseudoMetrizableSpaceUniformity X)
      (TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X) ‹SeparableSpace X›
  have hι : Cardinal.lift.{u, u + 1} (Cardinal.mk {α : Ordinal.{u} // α < (Cardinal.mk S).ord}) =
      Cardinal.lift.{u + 1, u} (Cardinal.mk S) := by
    change Cardinal.lift.{u, u + 1} (Cardinal.mk (Iio (Cardinal.mk S).ord)) = _
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_lift]
  exact hS.exists_disjoint_countable_dense_partition_of_sc hX hι

/-- **Countable-dense partition theorem** indexed directly by `↥S`. -/
theorem IsUbiquitouslyDense.exists_disjoint_countable_dense_partition_subtype
    {X : Type u} [TopologicalSpace X] [SeparableSpace X] [PseudoMetrizableSpace X] [T2Space X]
    (hX : 1 < Cardinal.mk X) {S : Set X} (hS : IsUbiquitouslyDense S) :
    ∃ A : S → Set X,
      (∀ s, (A s).Countable) ∧
      (∀ s, Dense (A s)) ∧
      Pairwise (Disjoint on A) ∧
      S = ⋃ s, A s :=
  hS.exists_disjoint_countable_dense_partition_of_card_eq hX rfl

end CountableDensePartition

end TopologicalSpace

section Witnesses

open TopologicalSpace

/-- In a $T_1$ `PerfectSpace`, every dense subset meets every nonempty open set in an infinite
set. -/
theorem Dense.infinite_inter_open {X : Type*} [TopologicalSpace X] [T1Space X] [PerfectSpace X]
    {S : Set X} (hS : Dense S) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    (U ∩ S).Infinite := by
  intro hfin
  have hVo : IsOpen (U \ (U ∩ S)) := hUo.sdiff hfin.isClosed
  have hVne : (U \ (U ∩ S)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hUfin : U.Finite := hfin.subset hemp
    obtain ⟨x, hxU⟩ := hUne
    have hx_open : IsOpen ({x} : Set X) := by
      have hsub : (U \ (U \ {x})) = ({x} : Set X) := by
        ext y
        simp only [Set.mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨hyU, hy⟩ ↦ not_not.mp fun hne ↦ hy ⟨hyU, hne⟩,
          fun hy ↦ ⟨hy ▸ hxU, fun h ↦ h.2 hy⟩⟩
      rw [← hsub]
      exact hUo.sdiff (hUfin.subset Set.sdiff_subset).isClosed
    exact not_isOpen_singleton x hx_open
  obtain ⟨y, ⟨_, hyS⟩, hyS'⟩ := hS.inter_open_nonempty (U \ (U ∩ S)) hVo hVne
  exact hyS (mem_inter ‹_› hyS')

/-- Every countable dense subset of a $T_1$ `PerfectSpace` is ubiquitously dense. -/
theorem Dense.isUbiquitouslyDense_of_countable {X : Type*} [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] {S : Set X} (hS_dense : Dense S) (hS_cnt : S.Countable) :
    IsUbiquitouslyDense S := by
  intro U hUo hUne
  have hinf : (U ∩ S).Infinite := hS_dense.infinite_inter_open hUo hUne
  have hcnt : (U ∩ S).Countable := hS_cnt.mono inter_subset_right
  have hUS_card : Cardinal.mk ↥(U ∩ S) = Cardinal.aleph0 := by
    rw [← Cardinal.le_aleph0_iff_set_countable] at hcnt
    exact le_antisymm hcnt (Cardinal.aleph0_le_mk_iff.mpr hinf.to_subtype)
  have hS_inf : S.Infinite := hinf.mono inter_subset_right
  have hS_card : Cardinal.mk S = Cardinal.aleph0 := by
    rw [← Cardinal.le_aleph0_iff_set_countable] at hS_cnt
    exact le_antisymm hS_cnt (Cardinal.aleph0_le_mk_iff.mpr hS_inf.to_subtype)
  exact hUS_card.trans hS_card.symm

namespace TopologicalSpace

/-- Positive witness: `Set.univ : Set ℝ` is ubiquitously dense in `ℝ`. -/
theorem isUbiquitouslyDense_univ_real : IsUbiquitouslyDense (Set.univ : Set ℝ) := by
  intro U hUo hUne
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  have hsub : Ioo (x - ε) (x + ε) ⊆ U ∩ Set.univ := fun y hy ↦ ⟨hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩, mem_univ y⟩
  refine le_antisymm (Cardinal.mk_le_mk_of_subset inter_subset_right) ?_
  calc Cardinal.mk (Set.univ : Set ℝ) = 𝔠 := Cardinal.mk_univ_real
    _ = Cardinal.mk (Ioo (x - ε) (x + ε)) := (Cardinal.mk_Ioo_real (by linarith)).symm
    _ ≤ Cardinal.mk ↥(U ∩ Set.univ) := Cardinal.mk_le_mk_of_subset hsub

private lemma isUbiquitouslyDense_subtype_real {P : ℝ → Prop} {S : Set (Subtype P)}
    (hScard : Cardinal.mk S = 𝔠)
    (hIoo : ∀ {a ε : ℝ}, P a → 0 < ε → ∀ y ∈ Ioo a (a + ε), ∃ hy : P y, ⟨y, hy⟩ ∈ S) :
    IsUbiquitouslyDense S := by
  intro U hUo hUne
  obtain ⟨⟨x, hxP⟩, hxU⟩ := hUne
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x hxU
  have hIoo_sub : Ioo x (x + ε) ⊆
      (Subtype.val : Subtype P → ℝ) '' ((Subtype.val ⁻¹' V) ∩ S) := by
    intro y hy
    obtain ⟨hyP, hyS⟩ := hIoo hxP hε y hy
    refine ⟨⟨y, hyP⟩, ⟨hball ?_, hyS⟩, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hval_le : Cardinal.mk ↥(Ioo x (x + ε)) ≤ Cardinal.mk ↥((Subtype.val ⁻¹' V) ∩ S) :=
    (Cardinal.mk_le_mk_of_subset hIoo_sub).trans Cardinal.mk_image_le
  refine le_antisymm (Cardinal.mk_le_mk_of_subset inter_subset_right) ?_
  calc Cardinal.mk S = 𝔠 := hScard
    _ = Cardinal.mk ↥(Ioo x (x + ε)) := (Cardinal.mk_Ioo_real (by linarith)).symm
    _ ≤ Cardinal.mk ↥((Subtype.val ⁻¹' V) ∩ S) := hval_le

/-- Positive witness: `Set.univ : Set (Set.Ici (0 : ℝ))` is ubiquitously dense in `[0, ∞)`. -/
theorem isUbiquitouslyDense_univ_Ici_zero_real :
    IsUbiquitouslyDense (Set.univ : Set (Set.Ici (0 : ℝ))) :=
  isUbiquitouslyDense_subtype_real (P := (· ∈ Set.Ici (0 : ℝ)))
    (by rw [Cardinal.mk_univ]; exact Cardinal.mk_Ici_real 0)
    fun ha _ y hy ↦ ⟨ha.trans hy.1.le, mem_univ _⟩

/-- Positive witness: `(0, ∞)` inside `[0, ∞)` is ubiquitously dense in `Set.Ici (0 : ℝ)`. -/
theorem isUbiquitouslyDense_Ioi_in_Ici_zero_real :
    IsUbiquitouslyDense ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Ioi (0 : ℝ)) := by
  let S : Set (Set.Ici (0 : ℝ)) := (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Ioi 0
  have hS_card : Cardinal.mk S = 𝔠 := by
    have heq : (Subtype.val : Set.Ici (0 : ℝ) → ℝ) '' S = Set.Ioi (0 : ℝ) := by
      ext y
      simp only [S, mem_image, mem_preimage, mem_Ioi, Subtype.exists, mem_Ici]
      exact ⟨fun ⟨a, _, ha0, hay⟩ ↦ hay ▸ ha0, fun hy0 ↦ ⟨y, hy0.le, hy0, rfl⟩⟩
    rw [← Cardinal.mk_Ioi_real 0, ← heq]
    exact (Cardinal.mk_image_eq Subtype.coe_injective).symm
  exact isUbiquitouslyDense_subtype_real (P := (· ∈ Set.Ici (0 : ℝ))) hS_card fun ha _ y hy ↦
    let hypos : 0 < y := lt_of_le_of_lt ha hy.1
    ⟨hypos.le, hypos⟩

/-- Positive witness: `Set.univ : Set (Set.Ioi (0 : ℝ))` is ubiquitously dense in `(0, ∞)`. -/
theorem isUbiquitouslyDense_univ_Ioi_zero_real :
    IsUbiquitouslyDense (Set.univ : Set (Set.Ioi (0 : ℝ))) :=
  isUbiquitouslyDense_subtype_real (P := (· ∈ Set.Ioi (0 : ℝ)))
    (by rw [Cardinal.mk_univ]; exact Cardinal.mk_Ioi_real 0)
    fun ha _ y hy ↦ ⟨ha.trans hy.1, mem_univ _⟩

/-- Positive witness: `ℚ ⊆ ℝ` is ubiquitously dense in `ℝ`. -/
theorem isUbiquitouslyDense_rat_real :
    IsUbiquitouslyDense (Set.range ((↑) : ℚ → ℝ)) := by
  have hperf : PerfectSpace ℝ := isUbiquitouslyDense_univ_real.perfectSpace
    (by rw [Cardinal.mk_real]; exact one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
    ⟨(0 : ℝ), mem_univ _⟩
  have hdense : Dense (Set.range ((↑) : ℚ → ℝ)) :=
    dense_iff_closure_eq.mpr Rat.denseRange_cast.closure_range
  exact hdense.isUbiquitouslyDense_of_countable (Set.countable_range _)

/-- Positive partition witness: `ℝ` decomposes into `𝔠`-many pairwise disjoint countable dense
subsets indexed by `{α : Ordinal.{0} // α < Cardinal.continuum.{0}.ord}`. -/
theorem exists_disjoint_countable_dense_partition_real :
    ∃ A : {α : Ordinal.{0} // α < (Cardinal.mk (Set.univ : Set ℝ)).ord} → Set ℝ,
      (∀ α, (A α).Countable) ∧
      (∀ α, Dense (A α)) ∧
      Pairwise (Disjoint on A) ∧
      Set.univ = ⋃ α, A α :=
  isUbiquitouslyDense_univ_real.exists_disjoint_countable_dense_partition
    (by rw [Cardinal.mk_real]; exact one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)

/-- Negative witness: `Set.Ici (0 : ℝ)` is not ubiquitously dense in `ℝ`, since `(-∞, 0)` is
disjoint from `[0, ∞)`. -/
theorem not_isUbiquitouslyDense_Ici_zero_real :
    ¬ IsUbiquitouslyDense (Set.Ici (0 : ℝ)) := by
  intro h
  have heq := h (isOpen_Iio (a := (0 : ℝ))) ⟨(-1 : ℝ), by norm_num⟩
  have hem : Iio (0 : ℝ) ∩ Ici (0 : ℝ) = ∅ := by rw [Set.Iio_inter_Ici, Set.Ico_self]
  simp only [hem, Cardinal.mk_Ici_real] at heq
  have hzero : Cardinal.mk ↥(∅ : Set ℝ) = 0 := by simp
  rw [hzero] at heq
  exact Cardinal.continuum_ne_zero heq.symm

/-- Negative witness: a singleton `{0}` is not ubiquitously dense in `ℝ`. -/
theorem not_isUbiquitouslyDense_singleton_real :
    ¬ IsUbiquitouslyDense ({(0 : ℝ)} : Set ℝ) := by
  intro h
  have heq := h (isOpen_Ioi (a := (0 : ℝ))) ⟨(1 : ℝ), by norm_num⟩
  have hem : Ioi (0 : ℝ) ∩ {(0 : ℝ)} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx h0
    linarith
  simp [hem] at heq

/-- Negative sharpness witness: `ℚ ∪ (0, ∞)` is dense in `ℝ` with cardinality `𝔠`, yet is not
ubiquitously dense in `ℝ`. -/
theorem not_isUbiquitouslyDense_rat_union_Ioi_zero_real :
    ¬ IsUbiquitouslyDense (Set.range ((↑) : ℚ → ℝ) ∪ Set.Ioi (0 : ℝ)) := by
  intro h
  let S : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪ Set.Ioi (0 : ℝ)
  have heq := h (isOpen_Iio (a := (0 : ℝ))) ⟨(-1 : ℝ), by norm_num⟩
  have hsub : Iio (0 : ℝ) ∩ S ⊆ Set.range ((↑) : ℚ → ℝ) := by
    rintro x ⟨hx0, hxq | hxp⟩
    · exact hxq
    · exfalso; linarith [mem_Iio.mp hx0, mem_Ioi.mp hxp]
  have hrat_cnt : (Set.range ((↑) : ℚ → ℝ)).Countable := Set.countable_range _
  have hle_cnt : Cardinal.mk ↥(Iio (0 : ℝ) ∩ S) ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_mk_of_subset hsub).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr (hrat_cnt.mono Subset.rfl))
  have hS_ge : 𝔠 ≤ Cardinal.mk S :=
    (Cardinal.mk_Ioi_real 0).symm.trans_le (Cardinal.mk_le_mk_of_subset subset_union_right)
  rw [heq] at hle_cnt
  exact not_lt_of_ge (hS_ge.trans hle_cnt) Cardinal.aleph0_lt_continuum

end TopologicalSpace

end Witnesses
