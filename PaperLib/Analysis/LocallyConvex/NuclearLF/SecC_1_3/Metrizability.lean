module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Metrizable.Uniformity

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Order.Filter.Pi
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Constructions

/-!
# Birkhoff–Kakutani Metrizability and Translation-Invariant Group Norms

This module establishes the Birkhoff–Kakutani metrizability theorem for Hausdorff commutative
topological additive groups: metrizability is equivalent to first-countability and to countable
generation of the neighborhood filter `𝓝 0`, and any such topology or compatible group uniformity
is induced by an `AddGroupNorm` (equivalently, a translation-invariant metric).

## Main declarations

* `LocallyConvex.firstCountableTopology_iff_isCountablyGenerated_nhds_zero`: a topological additive
  group is first-countable iff `𝓝 0` is countably generated.
* `LocallyConvex.metrizableSpace_iff_isCountablyGenerated_nhds_zero`: a Hausdorff commutative
  topological additive group is metrizable iff `𝓝 0` is countably generated.
* `LocallyConvex.metrizableSpace_iff_firstCountableTopology`: a Hausdorff commutative topological
  additive group is metrizable iff it is first-countable.
* `LocallyConvex.exists_addGroupNorm_inducing_uniformity`: a Hausdorff uniform commutative additive
  group with countably generated `𝓝 0` admits an `AddGroupNorm` whose induced uniformity coincides
  with the given uniformity.
* `LocallyConvex.exists_addGroupNorm_inducing_topology`: a Hausdorff commutative topological
  additive group with countably generated `𝓝 0` admits an `AddGroupNorm` inducing its topology.
* `LocallyConvex.exists_translationInvariant_metricSpace`: a Hausdorff commutative topological
  additive group with countably generated `𝓝 0` admits a compatible translation-invariant metric.
* `LocallyConvex.euclideanSpace_fin_two_metrizable_witness`,
  `LocallyConvex.seqSpace_real_metrizable_witness`: positive metrizability witnesses on
  `EuclideanSpace ℝ (Fin 2)` and `ℕ → ℝ`.
* `LocallyConvex.not_isCountablyGenerated_nhds_zero_real_to_real`,
  `LocallyConvex.not_firstCountableTopology_real_to_real`,
  `LocallyConvex.not_metrizableSpace_real_to_real`,
  `LocallyConvex.real_to_real_nonmetrizable_witness`: negative witness showing that `ℝ → ℝ` with
  the product topology is a Hausdorff locally convex real topological vector space that is neither
  first-countable nor metrizable.

## Source correspondence

Birkhoff–Kakutani metrizability theorem (Section C.1.3):
* Metrizability characterizations for Hausdorff commutative topological additive groups:
  `LocallyConvex.metrizableSpace_iff_isCountablyGenerated_nhds_zero`,
  `LocallyConvex.metrizableSpace_iff_firstCountableTopology`.
* Existence of a compatible translation-invariant group norm (`AddGroupNorm`) and metric:
  `LocallyConvex.exists_addGroupNorm_inducing_uniformity`,
  `LocallyConvex.exists_addGroupNorm_inducing_topology`,
  `LocallyConvex.exists_translationInvariant_metricSpace`.
* Concrete positive and negative witnesses:
  `LocallyConvex.euclideanSpace_fin_two_metrizable_witness`,
  `LocallyConvex.seqSpace_real_metrizable_witness`,
  `LocallyConvex.not_isCountablyGenerated_nhds_zero_real_to_real`,
  `LocallyConvex.not_firstCountableTopology_real_to_real`,
  `LocallyConvex.not_metrizableSpace_real_to_real`,
  `LocallyConvex.real_to_real_nonmetrizable_witness`.
-/

@[expose] public section

open Filter Set Function List Topology
open scoped NNReal Pointwise Uniformity

namespace LocallyConvex

section MetrizabilityEquiv

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- A topological commutative additive group is first-countable if and only if the neighborhood
filter at `0` is countably generated. -/
theorem firstCountableTopology_iff_isCountablyGenerated_nhds_zero :
    FirstCountableTopology E ↔ (𝓝 (0 : E)).IsCountablyGenerated := by
  refine ⟨fun h ↦ h.nhds_generated_countable 0, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  rw [← map_add_left_nhds_zero x]
  exact Filter.map.isCountablyGenerated (𝓝 (0 : E)) (x + ·)

/-- **Birkhoff–Kakutani criterion (countably generated `𝓝 0`)**: a Hausdorff commutative
topological additive group is metrizable if and only if `𝓝 0` is countably generated. -/
theorem metrizableSpace_iff_isCountablyGenerated_nhds_zero [T2Space E] :
    TopologicalSpace.MetrizableSpace E ↔ (𝓝 (0 : E)).IsCountablyGenerated := by
  constructor
  · intro _
    exact (inferInstance : FirstCountableTopology E).nhds_generated_countable 0
  · intro _
    let u : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    have hu : @IsUniformAddGroup E u _ := isUniformAddGroup_of_addCommGroup
    have hcg : (𝓤[u]).IsCountablyGenerated :=
      @IsUniformAddGroup.uniformity_countably_generated E u _ hu ‹_›
    exact @UniformSpace.metrizableSpace E u hcg _

/-- **Birkhoff–Kakutani criterion (first-countability)**: a Hausdorff commutative topological
additive group is metrizable if and only if it is first-countable. -/
theorem metrizableSpace_iff_firstCountableTopology [T2Space E] :
    TopologicalSpace.MetrizableSpace E ↔ FirstCountableTopology E :=
  metrizableSpace_iff_isCountablyGenerated_nhds_zero.trans
    firstCountableTopology_iff_isCountablyGenerated_nhds_zero.symm

end MetrizabilityEquiv

section BirkhoffKakutani

private lemma exists_symmetric_triple_basis_nhds_zero
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [(𝓝 (0 : E)).IsCountablyGenerated] :
    ∃ W : ℕ → Set E,
      (𝓝 (0 : E)).HasAntitoneBasis W ∧
      (∀ n x, -x ∈ W n ↔ x ∈ W n) ∧
      (∀ n, W (n + 1) + W (n + 1) + W (n + 1) ⊆ W n) := by
  have _ : FirstCountableTopology E :=
    firstCountableTopology_iff_isCountablyGenerated_nhds_zero.mpr ‹_›
  obtain ⟨u, hu, hu_add⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  refine ⟨fun n ↦ u (2 * n) ∩ -u (2 * n), ?_, ?_, ?_⟩
  · refine ⟨⟨fun s ↦ ?_⟩, fun a b hab ↦
      Set.inter_subset_inter (hu.antitone (by omega))
        (Set.neg_subset_neg.mpr (hu.antitone (by omega)))⟩
    constructor
    · intro hs
      obtain ⟨m, -, hm⟩ := hu.toHasBasis.mem_iff.mp hs
      exact ⟨m, trivial, Set.inter_subset_left.trans ((hu.antitone (by omega)).trans hm)⟩
    · rintro ⟨n, -, hn⟩
      have hpos : u (2 * n) ∈ 𝓝 (0 : E) := hu.mem (2 * n)
      have hneg : -u (2 * n) ∈ 𝓝 (0 : E) := by
        simpa using continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hpos)
      exact Filter.mem_of_superset (Filter.inter_mem hpos hneg) hn
  · intro n x
    simp [Set.mem_neg, and_comm]
  · intro n z hz
    rcases hz with ⟨a, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
    have h_step : ∀ k, u (k + 2) + u (k + 2) + u (k + 2) ⊆ u k := by
      intro k
      calc u (k + 2) + u (k + 2) + u (k + 2)
          ⊆ u (k + 1) + u (k + 2) := Set.add_subset_add_right (hu_add (k + 1))
        _ ⊆ u (k + 1) + u (k + 1) :=
            Set.add_subset_add_left (hu.antitone (Nat.le_succ (k + 1)))
        _ ⊆ u k := hu_add k
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    constructor
    · refine h_step (2 * n) ?_
      rw [← h2]
      exact ⟨x + y, ⟨x, hx.1, y, hy.1, rfl⟩, w, hw.1, rfl⟩
    · rw [Set.mem_neg, neg_add, neg_add]
      refine h_step (2 * n) ?_
      rw [← h2]
      exact ⟨-x + -y, ⟨-x, hx.2, -y, hy.2, rfl⟩, -w, hw.2, rfl⟩

private lemma dist_ofPreNNDist_add_right
    {E : Type*} [AddCommGroup E] (d : E → E → ℝ≥0)
    (hself : ∀ x, d x x = 0) (hcomm : ∀ x y, d x y = d y x)
    (hinv : ∀ x y z, d (x + z) (y + z) = d x y) (x y z : E) :
    @dist E (PseudoMetricSpace.ofPreNNDist d hself hcomm).toDist (x + z) (y + z) =
      @dist E (PseudoMetricSpace.ofPreNNDist d hself hcomm).toDist x y := by
  simp only [PseudoMetricSpace.dist_ofPreNNDist]
  congr 1
  have hsurj : Function.Surjective (List.map (· + z)) := fun l ↦
    ⟨l.map (· - z), by simp [List.map_map, Function.comp_def]⟩
  refine (hsurj.iInf_congr _ fun l ↦ ?_).symm
  have h1 : (x + z) :: l.map (· + z) = (x :: l).map (· + z) := rfl
  have h2 : l.map (· + z) ++ [y + z] = (l ++ [y]).map (· + z) := by simp
  rw [h1, h2, List.zipWith_map_left, List.zipWith_map_right]
  simp only [hinv]

/-- **Birkhoff–Kakutani theorem (uniform version)**: every Hausdorff uniform commutative additive
group whose neighborhood filter `𝓝 0` is countably generated admits an `AddGroupNorm` whose induced
uniformity equals the given uniformity. -/
theorem exists_addGroupNorm_inducing_uniformity
    {E : Type*} [AddCommGroup E] [u : UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [(𝓝 (0 : E)).IsCountablyGenerated] :
    ∃ p : AddGroupNorm E, p.toNormedAddCommGroup.toUniformSpace = u := by
  classical
  obtain ⟨W, hW_basis, hW_symm, hW_triple⟩ := exists_symmetric_triple_basis_nhds_zero (E := E)
  set d : E → E → ℝ≥0 :=
    fun x y ↦ if h : ∃ n, x - y ∉ W n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
  have hzero_mem : ∀ n, (0 : E) ∈ W n := fun n ↦ mem_of_mem_nhds (hW_basis.mem n)
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by
    have h : ¬∃ n, x - x ∉ W n := by
      push Not
      intro n
      simpa using hzero_mem n
    exact dite_eq_right h
  have hd_comm : ∀ x y, d x y = d y x := by
    intro x y
    have hiff : ∀ n, x - y ∉ W n ↔ y - x ∉ W n := fun n ↦ by
      rw [← neg_sub x y, hW_symm]
    simp only [d, hiff]
  have hd_inv : ∀ x y z, d (x + z) (y + z) = d x y := by
    intro x y z
    simp only [d, add_sub_add_right_eq_sub]
  have hr : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨half_pos one_pos, NNReal.half_lt_self one_ne_zero⟩
  have hle_d : ∀ {x y : E} {n : ℕ}, (1 / 2 : ℝ≥0) ^ n ≤ d x y ↔ x - y ∉ W n := by
    intro x y n
    dsimp only [d]
    split_ifs with h
    · rw [(pow_right_strictAnti₀ hr.1 hr.2).le_iff_ge, Nat.find_le_iff]
      exact ⟨fun ⟨m, hmn, hm⟩ hn ↦ hm (hW_basis.antitone hmn hn), fun hx ↦ ⟨n, le_rfl, hx⟩⟩
    · push Not at h
      simp only [h, not_true_eq_false, (pow_pos hr.1 _).not_ge]
  have hd_triple : ∀ x₁ x₂ x₃ x₄,
      d x₁ x₄ ≤ 2 * max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) := by
    intro x₁ x₂ x₃ x₄
    by_cases H : ∃ n, x₁ - x₄ ∉ W n
    · refine (dite_eq_left H).trans_le ?_
      rw [← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ]
      simp only [le_max_iff, hle_d, ← not_and_or]
      rintro ⟨h₁₂, h₂₃, h₃₄⟩
      have hmem : (x₁ - x₂) + (x₂ - x₃) + (x₃ - x₄) ∈ W (Nat.find H) :=
        hW_triple (Nat.find H)
          ⟨(x₁ - x₂) + (x₂ - x₃), ⟨x₁ - x₂, h₁₂, x₂ - x₃, h₂₃, rfl⟩, x₃ - x₄, h₃₄, rfl⟩
      have hsum : (x₁ - x₂) + (x₂ - x₃) + (x₃ - x₄) = x₁ - x₄ := by abel
      rw [hsum] at hmem
      exact Nat.find_spec H hmem
    · exact (dite_eq_right H).trans_le zero_le
  let I : PseudoMetricSpace E := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
  have hI_dist_le : ∀ x y, @dist E I.toDist x y ≤ d x y :=
    PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm
  have hI_le_two : ∀ x y, (d x y : ℝ) ≤ 2 * @dist E I.toDist x y :=
    PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm hd_triple
  have hI_inv : ∀ x y z, @dist E I.toDist (x + z) (y + z) = @dist E I.toDist x y :=
    dist_ofPreNNDist_add_right d hd_self hd_comm hd_inv
  have hI_dist_sub : ∀ x y, @dist E I.toDist (x - y) 0 = @dist E I.toDist x y := fun x y ↦ by
    simpa [sub_add_cancel, zero_add] using (hI_inv (x - y) 0 y).symm
  let p : AddGroupNorm E :=
    { toFun := fun x ↦ @dist E I.toDist x 0
      map_zero' := @dist_self E I 0
      add_le' := fun x y ↦ by
        calc @dist E I.toDist (x + y) 0
            ≤ @dist E I.toDist (x + y) y + @dist E I.toDist y 0 :=
              @dist_triangle E I (x + y) y 0
          _ = @dist E I.toDist x 0 + @dist E I.toDist y 0 := by
              have hxy : @dist E I.toDist (x + y) y = @dist E I.toDist x 0 := by
                simpa [zero_add] using hI_inv x 0 y
              rw [hxy]
      neg' := fun x ↦ by
        calc @dist E I.toDist (-x) 0
            = @dist E I.toDist (-x + x) (0 + x) := (hI_inv (-x) 0 x).symm
          _ = @dist E I.toDist 0 x := by rw [neg_add_cancel, zero_add]
          _ = @dist E I.toDist x 0 := @dist_comm E I 0 x
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have hdx0 : d x 0 = 0 := by
          have hle : (d x 0 : ℝ) ≤ 0 := by
            simpa [hx] using hI_le_two x 0
          exact NNReal.coe_eq_zero.mp (le_antisymm hle (NNReal.coe_nonneg _))
        have hxW : ∀ n, x ∈ W n := fun n ↦ by
          by_contra hxn
          have hpos : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) ^ n := pow_pos hr.1 n
          have hle : (1 / 2 : ℝ≥0) ^ n ≤ d x 0 := hle_d.mpr (by simpa using hxn)
          rw [hdx0] at hle
          exact not_lt_of_ge hle hpos
        have hmem_nhds : ∀ s ∈ 𝓝 (0 : E), x ∈ s := fun s hs ↦ by
          obtain ⟨n, -, hn⟩ := hW_basis.toHasBasis.mem_iff.mp hs
          exact hn (hxW n)
        exact eq_of_nhds_neBot (by
          refine Filter.neBot_of_le (f := pure x) ?_
          rw [le_inf_iff]
          exact ⟨pure_le_nhds x, fun s hs ↦ hmem_nhds s hs⟩) }
  refine ⟨p, ?_⟩
  have hp_dist : ∀ x y, @dist E p.toNormedAddCommGroup.toDist x y = @dist E I.toDist x y := by
    intro x y
    change p (-x + y) = @dist E I.toDist x y
    rw [show -x + y = -(x - y) by abel, map_neg_eq_map]
    exact hI_dist_sub x y
  have hU_basis : (𝓤[u]).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ {q : E × E | q.1 - q.2 ∈ W n}) := by
    rw [uniformity_eq_comap_nhds_zero_swapped E]
    exact hW_basis.toHasBasis.comap (fun q : E × E ↦ q.1 - q.2)
  have hr_real : (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := ⟨by norm_num, by norm_num⟩
  have hP_basis :
      (𝓤[p.toNormedAddCommGroup.toUniformSpace]).HasBasis (fun _ : ℕ ↦ True)
        (fun n ↦ {q : E × E | @dist E I.toDist q.1 q.2 < (1 / 2 : ℝ) ^ n}) := by
    simpa only [hp_dist] using
      @Metric.uniformity_basis_dist_pow E p.toNormedAddCommGroup.toPseudoMetricSpace (1 / 2 : ℝ)
        hr_real.1 hr_real.2
  refine UniformSpace.ext (hP_basis.ext hU_basis ?_ ?_)
  · intro n _
    refine ⟨n, trivial, fun q hq ↦ (hI_dist_le q.1 q.2).trans_lt ?_⟩
    have hq' : q.1 - q.2 ∈ W n := hq
    have hnot : ¬ (1 / 2 : ℝ≥0) ^ n ≤ d q.1 q.2 := by
      rwa [hle_d, Classical.not_not]
    have hlt : d q.1 q.2 < (1 / 2 : ℝ≥0) ^ n := lt_of_not_ge hnot
    exact_mod_cast hlt
  · intro n _
    refine ⟨n + 1, trivial, fun q hq ↦ ?_⟩
    change @dist E I.toDist q.1 q.2 < (1 / 2 : ℝ) ^ (n + 1) at hq
    change q.1 - q.2 ∈ W n
    by_contra hqn
    have h1 : ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ (d q.1 q.2 : ℝ) := by
      exact_mod_cast hle_d.mpr hqn
    have h2 : (d q.1 q.2 : ℝ) ≤ 2 * @dist E I.toDist q.1 q.2 := hI_le_two q.1 q.2
    have h3 : 2 * @dist E I.toDist q.1 q.2 < 2 * (1 / 2 : ℝ) ^ (n + 1) :=
      mul_lt_mul_of_pos_left hq zero_lt_two
    have h4 : 2 * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by
      rw [pow_succ']
      ring
    have h5 : ((1 / 2 : ℝ≥0) ^ n : ℝ) = (1 / 2 : ℝ) ^ n := by
      push_cast
      rfl
    linarith

/-- **Birkhoff–Kakutani theorem (topological `AddGroupNorm` version)**: every Hausdorff
commutative topological additive group whose neighborhood filter `𝓝 0` is countably generated
admits an `AddGroupNorm` inducing its topology. -/
theorem exists_addGroupNorm_inducing_topology
    {E : Type*} [AddCommGroup E] [t : TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [(𝓝 (0 : E)).IsCountablyGenerated] :
    ∃ p : AddGroupNorm E, p.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace = t := by
  let u : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have hu : @IsUniformAddGroup E u _ := isUniformAddGroup_of_addCommGroup
  obtain ⟨p, hp⟩ := @exists_addGroupNorm_inducing_uniformity E _ u hu _ ‹_›
  exact ⟨p, hp ▸ rfl⟩

/-- **Birkhoff–Kakutani theorem (translation-invariant metric version)**: every Hausdorff
commutative topological additive group whose neighborhood filter `𝓝 0` is countably generated
admits a compatible translation-invariant metric. -/
theorem exists_translationInvariant_metricSpace
    {E : Type*} [AddCommGroup E] [t : TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [(𝓝 (0 : E)).IsCountablyGenerated] :
    ∃ m : MetricSpace E,
      m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ x y z : E, @dist E m.toDist (x + z) (y + z) = @dist E m.toDist x y := by
  obtain ⟨p, hp⟩ := exists_addGroupNorm_inducing_topology (E := E)
  refine ⟨p.toNormedAddCommGroup.toMetricSpace, hp, fun x y z ↦ ?_⟩
  change p (-(x + z) + (y + z)) = p (-x + y)
  congr 1
  abel

end BirkhoffKakutani

section Witnesses

/-- Positive metrizability witness: `EuclideanSpace ℝ (Fin 2)` is metrizable and has countably
generated neighborhood filter at `0`. -/
theorem euclideanSpace_fin_two_metrizable_witness :
    TopologicalSpace.MetrizableSpace (EuclideanSpace ℝ (Fin 2)) ∧
      (𝓝 (0 : EuclideanSpace ℝ (Fin 2))).IsCountablyGenerated :=
  ⟨inferInstance,
    metrizableSpace_iff_isCountablyGenerated_nhds_zero.mp inferInstance⟩

/-- Positive metrizability witness: the countable product `ℕ → ℝ` is metrizable and has countably
generated neighborhood filter at `0`. -/
theorem seqSpace_real_metrizable_witness :
    TopologicalSpace.MetrizableSpace (ℕ → ℝ) ∧
      (𝓝 (0 : ℕ → ℝ)).IsCountablyGenerated :=
  ⟨inferInstance,
    metrizableSpace_iff_isCountablyGenerated_nhds_zero.mp inferInstance⟩

/-- The uncountable product `ℝ → ℝ` (with the product topology) does not have a countably
generated neighborhood filter at `0`. -/
theorem not_isCountablyGenerated_nhds_zero_real_to_real :
    ¬ (𝓝 (0 : ℝ → ℝ)).IsCountablyGenerated := by
  intro hcg
  obtain ⟨U, hU⟩ := (𝓝 (0 : ℝ → ℝ)).exists_antitone_basis
  have hmem : ∀ n, ∃ I : Finset ℝ, ∃ t : ℝ → Set ℝ,
      (∀ r, t r ∈ 𝓝 (0 : ℝ)) ∧ Set.pi (I : Set ℝ) t ⊆ U n := fun n ↦ by
    have hUn : U n ∈ 𝓝 (0 : ℝ → ℝ) := hU.mem n
    rw [nhds_pi] at hUn
    exact Filter.mem_pi'.mp hUn
  choose I t ht hsub using hmem
  have hcount : (⋃ n : ℕ, (I n : Set ℝ)).Countable :=
    Set.countable_iUnion fun n ↦ (I n).countable_toSet
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ ∉ ⋃ n : ℕ, (I n : Set ℝ) := by
    by_contra h
    push Not at h
    have huniv : (Set.univ : Set ℝ).Countable := by
      refine hcount.mono fun r _ ↦ h r
    exact not_countable_iff.mpr (inferInstance : Uncountable ℝ)
      (Set.countable_univ_iff.mp huniv)
  have hV_mem : {f : ℝ → ℝ | |f r₀| < 1} ∈ 𝓝 (0 : ℝ → ℝ) := by
    have hcont : Continuous (fun f : ℝ → ℝ ↦ |f r₀|) :=
      continuous_abs.comp (continuous_apply r₀)
    have hopen : IsOpen {f : ℝ → ℝ | |f r₀| < 1} := isOpen_lt hcont continuous_const
    exact hopen.mem_nhds (by simp)
  obtain ⟨n, -, hUnV⟩ := hU.toHasBasis.mem_iff.mp hV_mem
  have h0_mem : ∀ r, (0 : ℝ) ∈ t n r := fun r ↦ mem_of_mem_nhds (ht n r)
  classical
  let f : ℝ → ℝ := Function.update 0 r₀ 1
  have hf_pi : f ∈ Set.pi (I n : Set ℝ) (t n) := by
    intro r hr
    have hne : r ≠ r₀ := fun heq ↦ hr₀ (Set.mem_iUnion.mpr ⟨n, heq ▸ hr⟩)
    simp only [f, Function.update_of_ne hne, Pi.zero_apply]
    exact h0_mem r
  have hf_V : |f r₀| < 1 := hUnV (hsub n hf_pi)
  simp [f] at hf_V

/-- The uncountable product `ℝ → ℝ` (with the product topology) is not first-countable. -/
theorem not_firstCountableTopology_real_to_real :
    ¬ FirstCountableTopology (ℝ → ℝ) := fun h ↦
  not_isCountablyGenerated_nhds_zero_real_to_real (h.nhds_generated_countable 0)

/-- The uncountable product `ℝ → ℝ` (with the product topology) is not metrizable. -/
theorem not_metrizableSpace_real_to_real :
    ¬ TopologicalSpace.MetrizableSpace (ℝ → ℝ) := fun h ↦
  not_isCountablyGenerated_nhds_zero_real_to_real
    (metrizableSpace_iff_isCountablyGenerated_nhds_zero.mp h)

/-- Negative metrizability witness: `ℝ → ℝ` with the product topology is a Hausdorff locally
convex real topological vector space that is neither first-countable nor metrizable. -/
theorem real_to_real_nonmetrizable_witness :
    T2Space (ℝ → ℝ) ∧
      LocallyConvexSpace ℝ (ℝ → ℝ) ∧
      ¬ FirstCountableTopology (ℝ → ℝ) ∧
      ¬ TopologicalSpace.MetrizableSpace (ℝ → ℝ) :=
  ⟨inferInstance, inferInstance, not_firstCountableTopology_real_to_real,
    not_metrizableSpace_real_to_real⟩

end Witnesses

end LocallyConvex
