module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.Examples
public import PaperLib.Probability.RandomWalk.BiasedTreeWalk.Conductance
public import PaperLib.Probability.MarkovChain.ExcessiveTransience
public import PaperLib.Probability.MarkovChain.LyapunovRecurrence
public import TauCeti.MeasureTheory.MeasurableSpace.List

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# $\lambda$-Biased Random Walks on Rooted $b$-ary Trees and Lyons' Criterion

This module develops the $\lambda$-biased random walk $\mathrm{RW}_\lambda$ on the rooted $b$-ary
tree `SimpleGraph.homogeneousTree b` (`1 ≤ b`, `0 < lam`) and proves Lyons' branching-number
transience–recurrence dichotomy 100% unconditionally under standard Lean axioms:

1. **Vertex-weight representation**: `PaperLib.ProbabilityTheory.biasedTreeVertexWeight lam v =`
   `lam⁻¹ ^ |v|` and the $\lambda$-biased transition kernel
   `PaperLib.ProbabilityTheory.biasedTreeWalkKernel`, realized via
   `PaperLib.ProbabilityTheory.weightedNeighborKernel` at weight
   `biasedTreeVertexWeight (Real.sqrt lam)`, together with the quadratic reparametrization identity
   `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_eq_weightedNeighborKernel`
   (`P_{w(λ)} = P_{λ^2}`), reversibility, and stationarity.
2. **Exact transition probabilities**: closed-form `ENNReal` and `.real` transition masses
   `1 / b` from `.root _` to children, `1 / (b + lam)` from non-root vertices to children,
   `lam / (b + lam)` from non-root vertices to parents, and `0` on non-edges.
3. **Irreducibility**: positivity of the `(|u| + |v|)`-step transition mass and counting-measure
   irreducibility `PaperLib.ProbabilityTheory.instIsIrreducibleBiasedTreeWalkKernel` for all
   `1 ≤ b` and `0 < lam`.
4. **Lyons' branching-number criterion**:
   - Subcritical transience (`lam < b`): via `Kernel.isTransient_of_excessive_weights_not_invariant`
     with the locally finite excessive non-invariant weight `w(.root _) = b`,
     `w(v) = (b + lam) * b⁻¹ ^ |v|` (`v ≠ .root _`).
   - Critical and supercritical recurrence (`b ≤ lam`): via `Kernel.isRecurrent_of_lyapunov_real`
     outside `{.root _}` using `h(v) = Real.log (|v| + 2)` at `lam = b` and
     `h(v) = ((1 + lam / b) / 2) ^ |v|` at `b < lam`.
   - Exact characterizations `isTransient_biasedTreeWalkKernel_iff`,
     `isRecurrent_biasedTreeWalkKernel_iff`,
     `isTransient_biasedTreeWalkKernel_iff_lt_branchingNumber`, and simple random walk (`lam = 1`)
     corollaries `isRecurrent_srw_unaryTree` (`b = 1`) and `isTransient_srw_homogeneousTree`
     (`2 ≤ b`).
5. **Concrete binary-tree examples**: subcritical transience at `(b = 2, lam = 1 / 2)`, critical
   recurrence at `(b = 2, lam = 2)`, supercritical recurrence at `(b = 2, lam = 3)`, and strict
   non-invariance of the excessive weight at the root
   (`PaperLib.ProbabilityTheory.not_invariant_excessive_weight_binaryTree_half`).

## Main declarations

- `PaperLib.ProbabilityTheory.biasedTreeVertexWeight`,
  `PaperLib.ProbabilityTheory.biasedTreeVertexWeight_def`,
  `PaperLib.ProbabilityTheory.biasedTreeVertexWeight_root`,
  `PaperLib.ProbabilityTheory.biasedTreeVertexWeight_snoc`,
  `PaperLib.ProbabilityTheory.biasedTreeVertexWeight_parent`,
  `PaperLib.ProbabilityTheory.biasedTreeVertexWeight_pos`.
- `PaperLib.ProbabilityTheory.biasedTreeWalkKernel`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_def`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelBiasedTreeWalkKernel`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_eq_weightedNeighborKernel`,
  `PaperLib.ProbabilityTheory.isReversible_biasedTreeWalkKernel`,
  `PaperLib.ProbabilityTheory.invariant_biasedTreeWalkKernel`.
- `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_root_snoc`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_real_root_snoc`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_snoc`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_real_snoc`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_parent`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_real_parent`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_eq_zero_of_not_adj`,
  `PaperLib.ProbabilityTheory.biasedTreeWalkKernel_real_eq_zero_of_not_adj`.
- `PaperLib.ProbabilityTheory.pow_length_add_apply_pos`,
  `PaperLib.ProbabilityTheory.instIsIrreducibleBiasedTreeWalkKernel`.
- `PaperLib.ProbabilityTheory.isTransient_biasedTreeWalkKernel_of_lt`,
  `PaperLib.ProbabilityTheory.isRecurrent_biasedTreeWalkKernel_of_le`,
  `PaperLib.ProbabilityTheory.isTransient_biasedTreeWalkKernel_iff`,
  `PaperLib.ProbabilityTheory.isRecurrent_biasedTreeWalkKernel_iff`,
  `PaperLib.ProbabilityTheory.isTransient_biasedTreeWalkKernel_iff_lt_branchingNumber`,
  `PaperLib.ProbabilityTheory.isRecurrent_srw_unaryTree`,
  `PaperLib.ProbabilityTheory.isTransient_srw_homogeneousTree`.
- `PaperLib.ProbabilityTheory.not_invariant_excessive_weight_binaryTree_half`.

## References

- R. Lyons, *Random Walks and Percolation on Trees*, Ann. Probab. (1990),
  doi:10.1214/aop/1176990730.
- R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  doi:10.1017/9781316672815.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999,
  doi:10.1007/978-3-662-06400-9.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Vertex weights and transition kernel of $\mathrm{RW}_\lambda$ -/

section KernelDefinition

/-- Exponentially decaying vertex weight `w(v) = lam⁻¹ ^ |v|` on the rooted `b`-ary tree
`SimpleGraph.homogeneousTree b`. -/
noncomputable def biasedTreeVertexWeight {b : ℕ} (lam : ℝ)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) : ℝ :=
  lam⁻¹ ^ v.1.length

/-- Definitional expansion of `PaperLib.ProbabilityTheory.biasedTreeVertexWeight`. -/
theorem biasedTreeVertexWeight_def {b : ℕ} (lam : ℝ)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    biasedTreeVertexWeight lam v = lam⁻¹ ^ v.1.length := by rfl

/-- At the root of `SimpleGraph.homogeneousTree b`, `biasedTreeVertexWeight lam` equals `1`. -/
@[simp, grind =]
theorem biasedTreeVertexWeight_root {b : ℕ} (lam : ℝ) :
    biasedTreeVertexWeight lam
      (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) = 1 := by
  simp [biasedTreeVertexWeight_def]

/-- Appending a child index multiplies `biasedTreeVertexWeight lam` by `lam⁻¹`. -/
@[simp, grind =]
theorem biasedTreeVertexWeight_snoc {b : ℕ} (lam : ℝ)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) (k : ℕ) (hk : k < b) :
    biasedTreeVertexWeight lam (v.snoc k hk) = biasedTreeVertexWeight lam v * lam⁻¹ := by
  simp [biasedTreeVertexWeight_def, pow_succ]

/-- At any non-root vertex `v`, `biasedTreeVertexWeight lam v.parent` equals
`lam⁻¹ ^ (v.1.length - 1)`. -/
theorem biasedTreeVertexWeight_parent {b : ℕ} (lam : ℝ)
    {v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b}
    (hv : v ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) :
    biasedTreeVertexWeight lam v.parent = lam⁻¹ ^ (v.1.length - 1) := by
  obtain ⟨k, hk, hv_eq⟩ := SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hv, rfl⟩
  have hlen := congrArg (fun x ↦ x.1.length) hv_eq
  simp only [SimpleGraph.SphericallySymmetricVertex.snoc_val, List.length_append,
    List.length_singleton] at hlen
  rw [biasedTreeVertexWeight_def, hlen, Nat.add_sub_cancel]

/-- When `0 < lam`, `biasedTreeVertexWeight lam v` is strictly positive at every vertex `v`. -/
theorem biasedTreeVertexWeight_pos {b : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    0 < biasedTreeVertexWeight lam v := by
  rw [biasedTreeVertexWeight_def]
  exact pow_pos (inv_pos.mpr hlam) _

/-- Every vertex of `SimpleGraph.homogeneousTree b` (`1 ≤ b`) has positive degree. -/
theorem degree_pos_homogeneousTree {b : ℕ} (hb : 1 ≤ b)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    0 < (SimpleGraph.homogeneousTree b).degree v := by
  have hb_pos : 0 < b := by omega
  have hadj : (SimpleGraph.homogeneousTree b).Adj v (v.snoc 0 hb_pos) := by
    rw [SimpleGraph.homogeneousTree_def, SimpleGraph.sphericallySymmetricTree_adj]
    exact Or.inl ⟨0, hb_pos, rfl⟩
  rw [← SimpleGraph.mem_neighborFinset] at hadj
  rw [← (SimpleGraph.homogeneousTree b).card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v.snoc 0 hb_pos, hadj⟩

/-- The **$\lambda$-biased random walk Markov kernel** $\mathrm{RW}_\lambda$ on the rooted
`b`-ary tree `SimpleGraph.homogeneousTree b` (`1 ≤ b`, `0 < lam`), defined as the
vertex-weighted neighbor kernel for `v ↦ biasedTreeVertexWeight (Real.sqrt lam) v`. -/
noncomputable def biasedTreeWalkKernel (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam) :
    Kernel (SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b)
      (SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :=
  weightedNeighborKernel (SimpleGraph.homogeneousTree b)
    (biasedTreeVertexWeight (Real.sqrt lam))
    (biasedTreeVertexWeight_pos (Real.sqrt_pos.mpr hlam))
    (degree_pos_homogeneousTree hb)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.biasedTreeWalkKernel`. -/
theorem biasedTreeWalkKernel_def (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam) :
    biasedTreeWalkKernel b hb lam hlam =
      weightedNeighborKernel (SimpleGraph.homogeneousTree b)
        (biasedTreeVertexWeight (Real.sqrt lam))
        (biasedTreeVertexWeight_pos (Real.sqrt_pos.mpr hlam))
        (degree_pos_homogeneousTree hb) := by rfl

/-- `PaperLib.ProbabilityTheory.biasedTreeWalkKernel b hb lam hlam` is a Markov transition
kernel. -/
instance instIsMarkovKernelBiasedTreeWalkKernel (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam) :
    IsMarkovKernel (biasedTreeWalkKernel b hb lam hlam) := by
  rw [biasedTreeWalkKernel_def]
  infer_instance

/-- Reparametrizing the bias by `lam ^ 2` identifies `biasedTreeWalkKernel` with the
vertex-weighted neighbor kernel for `biasedTreeVertexWeight lam`. -/
theorem biasedTreeWalkKernel_eq_weightedNeighborKernel
    (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam) :
    biasedTreeWalkKernel b hb (lam ^ 2) (sq_pos_of_pos hlam) =
      weightedNeighborKernel (SimpleGraph.homogeneousTree b)
        (biasedTreeVertexWeight lam)
        (biasedTreeVertexWeight_pos hlam)
        (degree_pos_homogeneousTree hb) := by
  have hsq : Real.sqrt (lam ^ 2) = lam := Real.sqrt_sq hlam.le
  simp only [biasedTreeWalkKernel_def, hsq]

/-- `biasedTreeWalkKernel b hb lam hlam` is reversible with respect to
`weightedStationaryMeasure (SimpleGraph.homogeneousTree b)
  (biasedTreeVertexWeight (Real.sqrt lam))`. -/
theorem isReversible_biasedTreeWalkKernel (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam) :
    (biasedTreeWalkKernel b hb lam hlam).IsReversible
      (weightedStationaryMeasure (SimpleGraph.homogeneousTree b)
        (biasedTreeVertexWeight (Real.sqrt lam))) := by
  rw [biasedTreeWalkKernel_def]
  exact isReversible_weightedNeighborKernel (SimpleGraph.homogeneousTree b)
    (biasedTreeVertexWeight (Real.sqrt lam))
    (biasedTreeVertexWeight_pos (Real.sqrt_pos.mpr hlam))
    (degree_pos_homogeneousTree hb)

/-- `weightedStationaryMeasure (SimpleGraph.homogeneousTree b)
(biasedTreeVertexWeight (Real.sqrt lam))` is invariant under `biasedTreeWalkKernel b hb lam hlam`.
-/
theorem invariant_biasedTreeWalkKernel (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam) :
    (biasedTreeWalkKernel b hb lam hlam).Invariant
      (weightedStationaryMeasure (SimpleGraph.homogeneousTree b)
        (biasedTreeVertexWeight (Real.sqrt lam))) :=
  (isReversible_biasedTreeWalkKernel b hb lam hlam).invariant

end KernelDefinition

/-! ### 2. Neighbor sums and exact one-step transition probabilities -/

section TransitionProbabilities

private lemma sum_neighborFinset_homogeneousTree_root {b : ℕ} {M : Type*} [AddCommMonoid M]
    (f : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → M) :
    ∑ v ∈ (SimpleGraph.homogeneousTree b).neighborFinset
        (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b), f v =
      ∑ k : Fin b,
        f ((SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b).snoc k.1 k.2) := by
  classical
  let o := SimpleGraph.SphericallySymmetricVertex.root (fun _ : ℕ ↦ b)
  let g : Fin b → SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) :=
    fun k ↦ o.snoc k.1 k.2
  have hginj : Function.Injective g := fun k₁ k₂ hk ↦ by
    have hval := congrArg Subtype.val hk
    simp only [g, SimpleGraph.SphericallySymmetricVertex.snoc_val,
      List.append_cancel_left_eq, List.cons.injEq, and_true] at hval
    exact Fin.ext hval
  have hset : (SimpleGraph.homogeneousTree b).neighborFinset o = Finset.univ.image g := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.homogeneousTree_def,
      SimpleGraph.sphericallySymmetricTree_adj, Finset.mem_image]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, ho⟩)
      · exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      · have hlen := congrArg (fun x ↦ x.1.length) ho
        simp [o] at hlen
    · rintro ⟨k, _, rfl⟩
      exact Or.inl ⟨k.1, k.2, rfl⟩
  rw [hset, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hginj h)]

private lemma sum_neighborFinset_homogeneousTree_of_ne_root {b : ℕ} {M : Type*} [AddCommMonoid M]
    (f : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → M)
    {u : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b)}
    (hu : u ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) :
    ∑ v ∈ (SimpleGraph.homogeneousTree b).neighborFinset u, f v =
      f u.parent + ∑ k : Fin b, f (u.snoc k.1 k.2) := by
  classical
  let g : Fin b → SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) :=
    fun k ↦ u.snoc k.1 k.2
  have hginj : Function.Injective g := fun k₁ k₂ hk ↦ by
    have hval := congrArg Subtype.val hk
    simp only [g, SimpleGraph.SphericallySymmetricVertex.snoc_val,
      List.append_cancel_left_eq, List.cons.injEq, and_true] at hval
    exact Fin.ext hval
  have hnotmem : u.parent ∉ Finset.univ.image g := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, g]
    intro k hk
    have hlen := congrArg (fun x ↦ x.1.length) hk
    simp only [SimpleGraph.SphericallySymmetricVertex.snoc_val,
      SimpleGraph.SphericallySymmetricVertex.parent_val,
      List.length_append, List.length_singleton, List.length_dropLast] at hlen
    omega
  have hset : (SimpleGraph.homogeneousTree b).neighborFinset u =
      insert u.parent (Finset.univ.image g) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.homogeneousTree_def,
      SimpleGraph.sphericallySymmetricTree_adj, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, hu_eq⟩)
      · exact Or.inr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      · exact Or.inl
          ((SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff.mp
            ⟨k, hk, hu_eq⟩).2.symm)
    · rintro (rfl | ⟨k, _, rfl⟩)
      · exact Or.inr
          (SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hu, rfl⟩)
      · exact Or.inl ⟨k.1, k.2, rfl⟩
  rw [hset, Finset.sum_insert hnotmem, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hginj h)]

private lemma neighborWeightSum_biasedTree_root {b : ℕ} (lam : ℝ) :
    neighborWeightSum (SimpleGraph.homogeneousTree b)
      (biasedTreeVertexWeight (Real.sqrt lam))
      (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) =
      (b : ℝ) * (Real.sqrt lam)⁻¹ := by
  rw [neighborWeightSum_def, sum_neighborFinset_homogeneousTree_root]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma neighborWeightSum_biasedTree_of_ne_root {b : ℕ} (lam : ℝ) (hlam : 0 < lam)
    {u : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b)}
    (hu : u ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) :
    neighborWeightSum (SimpleGraph.homogeneousTree b)
      (biasedTreeVertexWeight (Real.sqrt lam)) u =
      (Real.sqrt lam)⁻¹ ^ (u.1.length - 1) * (((b : ℝ) + lam) / lam) := by
  rw [neighborWeightSum_def, sum_neighborFinset_homogeneousTree_of_ne_root _ hu,
    biasedTreeVertexWeight_parent _ hu]
  have hne : u.1 ≠ [] := fun h ↦ hu (Subtype.ext h)
  have hpos : 0 < u.1.length := List.length_pos_of_ne_nil hne
  have hchild : ∀ k : Fin b,
      biasedTreeVertexWeight (Real.sqrt lam) (u.snoc k.1 k.2) =
        (Real.sqrt lam)⁻¹ ^ (u.1.length - 1) * lam⁻¹ := fun k ↦ by
    rw [biasedTreeVertexWeight_snoc, biasedTreeVertexWeight_def]
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hlam.le]
  simp_rw [hchild, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp; ring

/-- From the root `.root _` of `SimpleGraph.homogeneousTree b`, `biasedTreeWalkKernel` transitions
to each child `(.root _).snoc k hk` with `ENNReal` mass `ENNReal.ofReal (1 / (b : ℝ))`. -/
@[simp, grind =]
theorem biasedTreeWalkKernel_root_snoc (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (k : ℕ) (hk : k < b) :
    biasedTreeWalkKernel b hb lam hlam
      (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b)
      {(SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b).snoc k hk} =
      ENNReal.ofReal (1 / (b : ℝ)) := by
  rw [biasedTreeWalkKernel_def, weightedNeighborKernel_apply_singleton_of_adj]
  · rw [neighborWeightSum_biasedTree_root, biasedTreeVertexWeight_snoc,
      biasedTreeVertexWeight_root, one_mul]
    have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    congr 1; field_simp
  · rw [SimpleGraph.homogeneousTree_def, SimpleGraph.sphericallySymmetricTree_adj]
    exact Or.inl ⟨k, hk, rfl⟩

/-- Real-valued one-step transition probability of `biasedTreeWalkKernel` from `.root _` to
`(.root _).snoc k hk`, equal to `(b : ℝ)⁻¹`. -/
@[simp, grind =]
theorem biasedTreeWalkKernel_real_root_snoc (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (k : ℕ) (hk : k < b) :
    (biasedTreeWalkKernel b hb lam hlam
      (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b)).real
      {(SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b).snoc k hk} =
      (b : ℝ)⁻¹ := by
  rw [Measure.real, biasedTreeWalkKernel_root_snoc, one_div,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg b))]

/-- From any non-root vertex `u ≠ .root _`, `biasedTreeWalkKernel` transitions to each child
`u.snoc k hk` with `ENNReal` mass `ENNReal.ofReal (1 / ((b : ℝ) + lam))`. -/
@[simp, grind =]
theorem biasedTreeWalkKernel_snoc (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    {u : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b}
    (hu : u ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b)
    (k : ℕ) (hk : k < b) :
    biasedTreeWalkKernel b hb lam hlam u {u.snoc k hk} =
      ENNReal.ofReal (1 / ((b : ℝ) + lam)) := by
  rw [biasedTreeWalkKernel_def, weightedNeighborKernel_apply_singleton_of_adj]
  · rw [neighborWeightSum_biasedTree_of_ne_root lam hlam hu, biasedTreeVertexWeight_snoc,
      biasedTreeVertexWeight_def]
    have hne : u.1 ≠ [] := fun h ↦ hu (Subtype.ext h)
    have hpos : 0 < u.1.length := List.length_pos_of_ne_nil hne
    have hpow : (Real.sqrt lam)⁻¹ ^ u.1.length * (Real.sqrt lam)⁻¹ =
        (Real.sqrt lam)⁻¹ ^ (u.1.length - 1) * lam⁻¹ := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
      rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hlam.le]
    have hbl_ne : ((b : ℝ) + lam) ≠ 0 := by positivity
    rw [hpow]
    congr 1
    field_simp
  · rw [SimpleGraph.homogeneousTree_def, SimpleGraph.sphericallySymmetricTree_adj]
    exact Or.inl ⟨k, hk, rfl⟩

/-- Real-valued one-step transition probability of `biasedTreeWalkKernel` from a non-root vertex
`u ≠ .root _` to each child `u.snoc k hk`, equal to `((b : ℝ) + lam)⁻¹`. -/
@[simp, grind =]
theorem biasedTreeWalkKernel_real_snoc (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    {u : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b}
    (hu : u ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b)
    (k : ℕ) (hk : k < b) :
    (biasedTreeWalkKernel b hb lam hlam u).real {u.snoc k hk} = ((b : ℝ) + lam)⁻¹ := by
  rw [Measure.real, biasedTreeWalkKernel_snoc b hb lam hlam hu k hk, one_div,
    ENNReal.toReal_ofReal (by positivity)]

/-- From any non-root vertex `u ≠ .root _`, `biasedTreeWalkKernel` transitions to its parent
`u.parent` with `ENNReal` mass `ENNReal.ofReal (lam / ((b : ℝ) + lam))`. -/
@[simp, grind =]
theorem biasedTreeWalkKernel_parent (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    {u : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b}
    (hu : u ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) :
    biasedTreeWalkKernel b hb lam hlam u {u.parent} =
      ENNReal.ofReal (lam / ((b : ℝ) + lam)) := by
  rw [biasedTreeWalkKernel_def, weightedNeighborKernel_apply_singleton_of_adj]
  · rw [neighborWeightSum_biasedTree_of_ne_root lam hlam hu,
      biasedTreeVertexWeight_parent _ hu]
    have hbl_ne : ((b : ℝ) + lam) ≠ 0 := by positivity
    congr 1
    field_simp
  · rw [SimpleGraph.homogeneousTree_def, SimpleGraph.sphericallySymmetricTree_adj]
    exact Or.inr (SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hu, rfl⟩)

/-- Real-valued one-step transition probability of `biasedTreeWalkKernel` from a non-root vertex
`u ≠ .root _` to its parent `u.parent`, equal to `lam / ((b : ℝ) + lam)`. -/
@[simp, grind =]
theorem biasedTreeWalkKernel_real_parent (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    {u : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b}
    (hu : u ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b hb lam hlam u).real {u.parent} = lam / ((b : ℝ) + lam) := by
  rw [Measure.real, biasedTreeWalkKernel_parent b hb lam hlam hu,
    ENNReal.toReal_ofReal (by positivity)]

/-- `biasedTreeWalkKernel` assigns `0` mass outside neighbors of `u` in
`SimpleGraph.homogeneousTree b`. -/
theorem biasedTreeWalkKernel_eq_zero_of_not_adj (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    {u v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b}
    (h : ¬ (SimpleGraph.homogeneousTree b).Adj u v) :
    biasedTreeWalkKernel b hb lam hlam u {v} = 0 := by
  rw [biasedTreeWalkKernel_def]
  exact weightedNeighborKernel_apply_singleton_of_not_adj _ _ _ h

/-- Real-valued transition probability of `biasedTreeWalkKernel` vanishes outside neighbors of `u`
in `SimpleGraph.homogeneousTree b`. -/
theorem biasedTreeWalkKernel_real_eq_zero_of_not_adj (b : ℕ) (hb : 1 ≤ b) (lam : ℝ)
    (hlam : 0 < lam) {u v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b}
    (h : ¬ (SimpleGraph.homogeneousTree b).Adj u v) :
    (biasedTreeWalkKernel b hb lam hlam u).real {v} = 0 := by
  rw [Measure.real, biasedTreeWalkKernel_eq_zero_of_not_adj b hb lam hlam h,
    ENNReal.toReal_zero]

end TransitionProbabilities

/-! ### 3. Multi-step positivity and irreducibility -/

section Irreducibility

private lemma pow_length_apply_root_pos (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (u : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    0 < (biasedTreeWalkKernel b hb lam hlam ^ u.1.length) u
      {SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b} := by
  suffices ∀ n : ℕ, ∀ x : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b),
      x.1.length = n →
      0 < (biasedTreeWalkKernel b hb lam hlam ^ n) x
        {SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b} from
    this u.1.length u rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    have hrt : x = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b :=
      Subtype.ext (List.eq_nil_of_length_eq_zero hx)
    subst hrt
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact zero_lt_one
  | succ n ih =>
    intro x hx
    have hne : x ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b := fun h ↦ by
      rw [h, SimpleGraph.SphericallySymmetricVertex.root_val, List.length_nil] at hx
      omega
    have hpar_len : x.parent.1.length = n := by simp [hx]
    have hstep : 0 < (biasedTreeWalkKernel b hb lam hlam ^ 1) x {x.parent} := by
      rw [pow_one, biasedTreeWalkKernel_parent b hb lam hlam hne, ENNReal.ofReal_pos]
      positivity
    rw [Nat.add_comm n 1]
    exact Kernel.pow_add_apply_pos hstep (ih x.parent hpar_len)

private lemma root_pow_length_apply_pos (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    0 < (biasedTreeWalkKernel b hb lam hlam ^ v.1.length)
      (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) {v} := by
  suffices ∀ n : ℕ, ∀ y : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b),
      y.1.length = n →
      0 < (biasedTreeWalkKernel b hb lam hlam ^ n)
        (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) {y} from
    this v.1.length v rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    have hrt : y = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b :=
      Subtype.ext (List.eq_nil_of_length_eq_zero hy)
    subst hrt
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact zero_lt_one
  | succ n ih =>
    intro y hy
    have hne : y ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b := fun h ↦ by
      rw [h, SimpleGraph.SphericallySymmetricVertex.root_val, List.length_nil] at hy
      omega
    obtain ⟨k, hk, hy_eq⟩ :=
      SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hne, rfl⟩
    have hpar_len : y.parent.1.length = n := by simp [hy]
    have hstep : 0 < (biasedTreeWalkKernel b hb lam hlam ^ 1) y.parent {y} := by
      rw [pow_one]
      by_cases hpar : y.parent = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b
      · rw [hy_eq, SimpleGraph.SphericallySymmetricVertex.parent_snoc, hpar,
          biasedTreeWalkKernel_root_snoc b hb lam hlam k hk, ENNReal.ofReal_pos]
        positivity
      · rw [hy_eq, SimpleGraph.SphericallySymmetricVertex.parent_snoc,
          biasedTreeWalkKernel_snoc b hb lam hlam hpar k hk, ENNReal.ofReal_pos]
        positivity
    exact Kernel.pow_add_apply_pos (ih y.parent hpar_len) hstep

/-- For any two vertices `u, v` of `SimpleGraph.homogeneousTree b`, the `(|u| + |v|)`-step
transition probability of `biasedTreeWalkKernel b hb lam hlam` from `u` to `v` is strictly
positive. -/
theorem pow_length_add_apply_pos (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (u v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    0 < (biasedTreeWalkKernel b hb lam hlam ^ (u.1.length + v.1.length)) u {v} :=
  Kernel.pow_add_apply_pos
    (pow_length_apply_root_pos b hb lam hlam u)
    (root_pow_length_apply_pos b hb lam hlam v)

/-- For all `1 ≤ b` and `0 < lam`, `biasedTreeWalkKernel b hb lam hlam` is irreducible with
respect to `Measure.count`. -/
instance instIsIrreducibleBiasedTreeWalkKernel
    (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam) :
    (biasedTreeWalkKernel b hb lam hlam).IsIrreducible Measure.count :=
  Kernel.isIrreducible_count_iff_forall_reaches.mpr fun u v ↦
    (Kernel.reaches_def u v).mpr
      ⟨u.1.length + v.1.length, pow_length_add_apply_pos b hb lam hlam u v⟩

end Irreducibility

/-! ### 4. Lyons' branching-number transience–recurrence criterion -/

section LyonsCriterion

private noncomputable def biasedTreeExcessiveReal (b : ℕ) (lam : ℝ)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) : ℝ :=
  if v = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b
  then (b : ℝ)
  else ((b : ℝ) + lam) * (b : ℝ)⁻¹ ^ v.1.length

private lemma biasedTreeExcessiveReal_nonneg (b : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    0 ≤ biasedTreeExcessiveReal b lam v := by
  dsimp only [biasedTreeExcessiveReal]
  split_ifs
  · exact Nat.cast_nonneg b
  · positivity

private lemma sum_neighborFinset_biasedTreeExcessiveReal (b : ℕ) (hb : 1 ≤ b) (lam : ℝ)
    (hlam : 0 < lam) (y : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    ∑ x ∈ (SimpleGraph.homogeneousTree b).neighborFinset y,
        biasedTreeExcessiveReal b lam x *
          (biasedTreeWalkKernel b hb lam hlam x).real {y} =
      if y = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b
      then lam
      else biasedTreeExcessiveReal b lam y := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hbl_ne : ((b : ℝ) + lam) ≠ 0 := by positivity
  split_ifs with hy
  · subst hy
    rw [sum_neighborFinset_homogeneousTree_root]
    have hterm : ∀ k : Fin b,
        biasedTreeExcessiveReal b lam
            ((SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b).snoc k.1 k.2) *
          (biasedTreeWalkKernel b hb lam hlam
            ((SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b).snoc k.1 k.2)).real
            {SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b} =
          lam * (b : ℝ)⁻¹ := fun k ↦ by
      let x := (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b).snoc k.1 k.2
      have hx : x ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b := fun h ↦ by
        have hlen := congrArg (fun z ↦ z.1.length) h
        simp [x] at hlen
      have hpar : SimpleGraph.SphericallySymmetricVertex.root (fun _ : ℕ ↦ b) = x.parent := by
        simp [x]
      have hxw : biasedTreeExcessiveReal b lam x = ((b : ℝ) + lam) * (b : ℝ)⁻¹ := by
        simp [biasedTreeExcessiveReal, hx, x]
      change biasedTreeExcessiveReal b lam x *
        (biasedTreeWalkKernel b hb lam hlam x).real
          {SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b} = _
      rw [hpar, biasedTreeWalkKernel_real_parent b hb lam hlam hx, hxw]
      field_simp
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  · rw [sum_neighborFinset_homogeneousTree_of_ne_root _ hy]
    have hchild : ∀ k : Fin b,
        biasedTreeExcessiveReal b lam (y.snoc k.1 k.2) *
          (biasedTreeWalkKernel b hb lam hlam (y.snoc k.1 k.2)).real {y} =
          lam * (b : ℝ)⁻¹ ^ (y.1.length + 1) := fun k ↦ by
      let x := y.snoc k.1 k.2
      have hx : x ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b := fun h ↦ by
        have hlen := congrArg (fun z ↦ z.1.length) h
        simp [x] at hlen
      have hpar : y = x.parent := by simp [x]
      have hxw : biasedTreeExcessiveReal b lam x =
          ((b : ℝ) + lam) * (b : ℝ)⁻¹ ^ (y.1.length + 1) := by
        simp [biasedTreeExcessiveReal, hx, x]
      change biasedTreeExcessiveReal b lam x *
        (biasedTreeWalkKernel b hb lam hlam x).real {y} = _
      rw [hpar, biasedTreeWalkKernel_real_parent b hb lam hlam hx, hxw, ← hpar]
      field_simp
    simp_rw [hchild, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hchild_sum : (b : ℝ) * (lam * (b : ℝ)⁻¹ ^ (y.1.length + 1)) =
        lam * (b : ℝ)⁻¹ ^ y.1.length := by
      rw [pow_succ', mul_left_comm (b : ℝ) lam, ← mul_assoc (b : ℝ) (b : ℝ)⁻¹,
        mul_inv_cancel₀ hb_ne, one_mul]
    obtain ⟨k₀, hk₀, hy_eq⟩ :=
      SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hy, rfl⟩
    have hpar_term : biasedTreeExcessiveReal b lam y.parent *
        (biasedTreeWalkKernel b hb lam hlam y.parent).real {y} =
        (b : ℝ)⁻¹ ^ (y.1.length - 1) := by
      by_cases hpar : y.parent = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b
      · have hy_len : y.1.length = 1 := by
          conv_lhs => rw [hy_eq, hpar]
          simp
        have hkernel : (biasedTreeWalkKernel b hb lam hlam y.parent).real {y} = (b : ℝ)⁻¹ := by
          nth_rw 2 [hy_eq]
          rw [hpar]
          exact biasedTreeWalkKernel_real_root_snoc b hb lam hlam k₀ hk₀
        have hwpar : biasedTreeExcessiveReal b lam y.parent = (b : ℝ) := by
          simp [biasedTreeExcessiveReal, hpar]
        rw [hwpar, hkernel, mul_inv_cancel₀ hb_ne, hy_len, Nat.sub_self, pow_zero]
      · have hwpar : biasedTreeExcessiveReal b lam y.parent =
            ((b : ℝ) + lam) * (b : ℝ)⁻¹ ^ (y.1.length - 1) := by
          simp [biasedTreeExcessiveReal, hpar]
        have hkernel : (biasedTreeWalkKernel b hb lam hlam y.parent).real {y} =
            ((b : ℝ) + lam)⁻¹ := by
          nth_rw 2 [hy_eq]
          exact biasedTreeWalkKernel_real_snoc b hb lam hlam hpar k₀ hk₀
        rw [hwpar, hkernel, mul_right_comm, mul_inv_cancel₀ hbl_ne, one_mul]
    rw [hchild_sum, hpar_term]
    have hne : y.1 ≠ [] := fun h ↦ hy (Subtype.ext h)
    have hpos : 0 < y.1.length := List.length_pos_of_ne_nil hne
    have hpow_par : (b : ℝ)⁻¹ ^ (y.1.length - 1) = (b : ℝ) * (b : ℝ)⁻¹ ^ y.1.length := by
      conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ', ← mul_assoc,
        mul_inv_cancel₀ hb_ne, one_mul]
    rw [hpow_par, ← add_mul]
    simp [biasedTreeExcessiveReal, hy]

private lemma tsum_biasedTreeExcessive (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (y : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    ∑' x : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b),
        ENNReal.ofReal (biasedTreeExcessiveReal b lam x) *
          biasedTreeWalkKernel b hb lam hlam x {y} =
      if y = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b
      then ENNReal.ofReal lam
      else ENNReal.ofReal (biasedTreeExcessiveReal b lam y) := by
  have htsum :
      (∑' x : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b),
        ENNReal.ofReal (biasedTreeExcessiveReal b lam x) *
          biasedTreeWalkKernel b hb lam hlam x {y}) =
      ∑ x ∈ (SimpleGraph.homogeneousTree b).neighborFinset y,
        ENNReal.ofReal (biasedTreeExcessiveReal b lam x) *
          biasedTreeWalkKernel b hb lam hlam x {y} := by
    refine tsum_eq_sum fun x hx ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hnot : ¬ (SimpleGraph.homogeneousTree b).Adj x y := fun hxy ↦ hx hxy.symm
    rw [biasedTreeWalkKernel_eq_zero_of_not_adj b hb lam hlam hnot, mul_zero]
  rw [htsum]
  have hterm : ∀ x ∈ (SimpleGraph.homogeneousTree b).neighborFinset y,
      ENNReal.ofReal (biasedTreeExcessiveReal b lam x) *
        biasedTreeWalkKernel b hb lam hlam x {y} =
      ENNReal.ofReal (biasedTreeExcessiveReal b lam x *
        (biasedTreeWalkKernel b hb lam hlam x).real {y}) := fun x _ ↦ by
    rw [← ofReal_measureReal,
      ← ENNReal.ofReal_mul (biasedTreeExcessiveReal_nonneg b hlam x)]
  have hnonneg : ∀ x ∈ (SimpleGraph.homogeneousTree b).neighborFinset y,
      0 ≤ biasedTreeExcessiveReal b lam x *
        (biasedTreeWalkKernel b hb lam hlam x).real {y} := fun x _ ↦
    mul_nonneg (biasedTreeExcessiveReal_nonneg b hlam x) ENNReal.toReal_nonneg
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hnonneg,
    sum_neighborFinset_biasedTreeExcessiveReal]
  split_ifs <;> rfl

/-- **Subcritical transience of $\mathrm{RW}_\lambda$ on $T_b$**: if `0 < lam < (b : ℝ)`, then
`biasedTreeWalkKernel b hb lam hlam` is transient at every vertex `v`. -/
theorem isTransient_biasedTreeWalkKernel_of_lt (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (hblam : lam < (b : ℝ))
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b hb lam hlam).IsTransient v := by
  let w : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → ℝ≥0∞ := fun x ↦
    if x = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b
    then ENNReal.ofReal (b : ℝ)
    else ENNReal.ofReal (((b : ℝ) + lam) * (b : ℝ)⁻¹ ^ x.1.length)
  have hw_eq : ∀ x, w x = ENNReal.ofReal (biasedTreeExcessiveReal b lam x) := fun x ↦ by
    dsimp only [w, biasedTreeExcessiveReal]
    split_ifs <;> rfl
  have hw_fin : ∀ x, w x ≠ ∞ := fun x ↦ by
    rw [hw_eq]
    exact ENNReal.ofReal_ne_top
  have hw_exc : ∀ y,
      ∑' x, w x * biasedTreeWalkKernel b hb lam hlam x {y} ≤ w y := fun y ↦ by
    simp_rw [hw_eq, tsum_biasedTreeExcessive]
    split_ifs with hy
    · rw [hy]
      exact ENNReal.ofReal_le_ofReal hblam.le
    · exact le_rfl
  have hw_strict : ∃ z,
      ∑' x, w x * biasedTreeWalkKernel b hb lam hlam x {z} < w z := by
    refine ⟨SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b, ?_⟩
    simp_rw [hw_eq, tsum_biasedTreeExcessive]
    simp only [↓reduceIte, biasedTreeExcessiveReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (by omega))).mpr hblam
  exact Kernel.isTransient_of_excessive_weights_not_invariant
    (biasedTreeWalkKernel b hb lam hlam) hw_fin hw_exc hw_strict v

private lemma finite_setOf_length_le (b N : ℕ) :
    {x : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) | x.1.length ≤ N}.Finite := by
  refine ((SimpleGraph.isTree_homogeneousTree b).ballFinset
    (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) N).finite_toSet.subset
    fun x hx ↦ ?_
  rw [Finset.mem_coe, SimpleGraph.IsTree.mem_ballFinset_iff, SimpleGraph.vertexLength_def,
    SimpleGraph.homogeneousTree_def, SimpleGraph.dist_root_sphericallySymmetricTree]
  exact hx

private lemma summable_biasedTreeWalkKernel_real_mul (b : ℕ) (hb : 1 ≤ b) (lam : ℝ)
    (hlam : 0 < lam) (x : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b)
    (h : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → ℝ) :
    Summable fun y ↦ (biasedTreeWalkKernel b hb lam hlam x).real {y} * h y := by
  refine summable_of_ne_finset_zero (s := (SimpleGraph.homogeneousTree b).neighborFinset x)
    fun y hy ↦ ?_
  rw [SimpleGraph.mem_neighborFinset] at hy
  rw [biasedTreeWalkKernel_real_eq_zero_of_not_adj b hb lam hlam hy, zero_mul]

private lemma tsum_biasedTreeWalkKernel_real_mul_of_ne_root (b : ℕ) (hb : 1 ≤ b) (lam : ℝ)
    (hlam : 0 < lam) {x : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b}
    (hx : x ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b)
    (h : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → ℝ) :
    ∑' y, (biasedTreeWalkKernel b hb lam hlam x).real {y} * h y =
      (lam / ((b : ℝ) + lam)) * h x.parent +
        ((b : ℝ) + lam)⁻¹ * ∑ k : Fin b, h (x.snoc k.1 k.2) := by
  have htsum :
      (∑' y, (biasedTreeWalkKernel b hb lam hlam x).real {y} * h y) =
      ∑ y ∈ (SimpleGraph.homogeneousTree b).neighborFinset x,
        (biasedTreeWalkKernel b hb lam hlam x).real {y} * h y := by
    refine tsum_eq_sum fun y hy ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hy
    rw [biasedTreeWalkKernel_real_eq_zero_of_not_adj b hb lam hlam hy, zero_mul]
  rw [htsum, sum_neighborFinset_homogeneousTree_of_ne_root _ hx,
    biasedTreeWalkKernel_real_parent b hb lam hlam hx]
  have hchild : ∀ k : Fin b,
      (biasedTreeWalkKernel b hb lam hlam x).real {x.snoc k.1 k.2} * h (x.snoc k.1 k.2) =
        ((b : ℝ) + lam)⁻¹ * h (x.snoc k.1 k.2) := fun k ↦ by
    rw [biasedTreeWalkKernel_real_snoc b hb lam hlam hx k.1 k.2]
  simp_rw [hchild, ← Finset.mul_sum]

private lemma isRecurrent_biasedTreeWalkKernel_of_eq (b : ℕ) (hb : 1 ≤ b) (lam : ℝ)
    (hlam : 0 < lam) (hbeq : lam = (b : ℝ))
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b hb lam hlam).IsRecurrent v := by
  let h : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → ℝ :=
    fun x ↦ Real.log ((x.1.length : ℝ) + 2)
  have hnonneg : ∀ x, 0 ≤ h x := fun x ↦
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x.1.length])
  have hcoerc : ∀ M : ℝ, {x | h x ≤ M}.Finite := fun M ↦ by
    refine (finite_setOf_length_le b (Nat.ceil (Real.exp M))).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, h] at hx ⊢
    have hle : (x.1.length : ℝ) + 2 ≤ Real.exp M := by
      calc (x.1.length : ℝ) + 2
        _ = Real.exp (Real.log ((x.1.length : ℝ) + 2)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp M := Real.exp_le_exp.mpr hx
    have hceil : (x.1.length : ℝ) ≤ (Nat.ceil (Real.exp M) : ℝ) := by
      linarith [Nat.le_ceil (Real.exp M)]
    exact_mod_cast hceil
  have hdrift : ∀ x,
      x ∉ ({SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b} :
        Set (SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b)) →
      Summable (fun y ↦ (biasedTreeWalkKernel b hb lam hlam x).real {y} * h y) ∧
        ∑' y, (biasedTreeWalkKernel b hb lam hlam x).real {y} * h y ≤ h x := by
    intro x hx
    have hx' : x ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b := by simpa using hx
    refine ⟨summable_biasedTreeWalkKernel_real_mul b hb lam hlam x h, ?_⟩
    rw [tsum_biasedTreeWalkKernel_real_mul_of_ne_root b hb lam hlam hx' h]
    have hne : x.1 ≠ [] := fun h0 ↦ hx' (Subtype.ext h0)
    have hpos : 0 < x.1.length := List.length_pos_of_ne_nil hne
    have hpar : h x.parent = Real.log ((x.1.length : ℝ) + 1) := by
      simp only [h, SimpleGraph.SphericallySymmetricVertex.parent_val, List.length_dropLast]
      rw [Nat.cast_sub hpos, Nat.cast_one]
      ring_nf
    have hchild : ∀ k : Fin b, h (x.snoc k.1 k.2) = Real.log ((x.1.length : ℝ) + 3) :=
      fun k ↦ by
        simp only [h, SimpleGraph.SphericallySymmetricVertex.snoc_val, List.length_append,
          List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring_nf
    simp_rw [hpar, hchild, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
    have hcoeff1 : lam / ((b : ℝ) + lam) = 1 / 2 := by rw [hbeq]; field_simp; ring
    have hcoeff2 : ((b : ℝ) + lam)⁻¹ * (b : ℝ) = 1 / 2 := by rw [hbeq]; field_simp; ring
    rw [hcoeff1, ← mul_assoc, hcoeff2, ← mul_add, ← Real.log_mul (by positivity) (by positivity)]
    have hlog_le : Real.log (((x.1.length : ℝ) + 1) * ((x.1.length : ℝ) + 3)) ≤
        Real.log (((x.1.length : ℝ) + 2) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hhalf_le : (1 / 2 : ℝ) * Real.log (((x.1.length : ℝ) + 1) * ((x.1.length : ℝ) + 3)) ≤
        (1 / 2 : ℝ) * Real.log (((x.1.length : ℝ) + 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_le (by norm_num)
    refine hhalf_le.trans_eq ?_
    rw [Real.log_pow]
    simp only [h, Nat.cast_ofNat]
    ring
  exact Kernel.isRecurrent_of_lyapunov_real (biasedTreeWalkKernel b hb lam hlam)
    {SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b}
    (Set.finite_singleton _) h hnonneg hdrift hcoerc v

private lemma isRecurrent_biasedTreeWalkKernel_of_gt (b : ℕ) (hb : 1 ≤ b) (lam : ℝ)
    (hlam : 0 < lam) (hblt : (b : ℝ) < lam)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b hb lam hlam).IsRecurrent v := by
  let r : ℝ := (1 + lam / (b : ℝ)) / 2
  let h : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → ℝ := fun x ↦ r ^ x.1.length
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hr_gt_one : 1 < r := by
    have hdiv : 1 < lam / (b : ℝ) := (one_lt_div hb_pos).mpr hblt
    dsimp only [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hbr_lt_lam : (b : ℝ) * r < lam := by
    calc (b : ℝ) * r = ((b : ℝ) + lam) / 2 := by dsimp only [r]; field_simp
      _ < lam := by linarith
  have hnonneg : ∀ x, 0 ≤ h x := fun x ↦ pow_nonneg hr_pos.le x.1.length
  have hcoerc : ∀ M : ℝ, {x | h x ≤ M}.Finite := fun M ↦ by
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (r - 1) ≤ r ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        have h1 : 0 ≤ (n : ℝ) * (r - 1) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
        have h2 : (n : ℝ) * (r - 1) ≤ (n : ℝ) * (r - 1) * r :=
          le_mul_of_one_le_right h1 hr_gt_one.le
        have hstep : 1 + ((n : ℝ) + 1) * (r - 1) ≤ (1 + (n : ℝ) * (r - 1)) * r := by linarith
        exact hstep.trans (mul_le_mul_of_nonneg_right ih hr_pos.le)
    refine (finite_setOf_length_le b (Nat.ceil ((M - 1) / (r - 1)))).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, h] at hx ⊢
    have hlen_le : (x.1.length : ℝ) ≤ (M - 1) / (r - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith [hbern x.1.length]
    exact_mod_cast hlen_le.trans (Nat.le_ceil _)
  have hdrift : ∀ x,
      x ∉ ({SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b} :
        Set (SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b)) →
      Summable (fun y ↦ (biasedTreeWalkKernel b hb lam hlam x).real {y} * h y) ∧
        ∑' y, (biasedTreeWalkKernel b hb lam hlam x).real {y} * h y ≤ h x := by
    intro x hx
    have hx' : x ≠ SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b := by simpa using hx
    refine ⟨summable_biasedTreeWalkKernel_real_mul b hb lam hlam x h, ?_⟩
    rw [tsum_biasedTreeWalkKernel_real_mul_of_ne_root b hb lam hlam hx' h]
    have hne : x.1 ≠ [] := fun h0 ↦ hx' (Subtype.ext h0)
    have hpos : 0 < x.1.length := List.length_pos_of_ne_nil hne
    have hchild : ∀ k : Fin b, h (x.snoc k.1 k.2) = r ^ (x.1.length + 1) := fun k ↦ by simp [h]
    simp_rw [hchild, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hpar_pow : r ^ (x.1.length - 1) * r = r ^ x.1.length := by
      conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    have hchild_pow : r ^ (x.1.length + 1) = r ^ (x.1.length - 1) * r ^ 2 := by
      rw [pow_succ, ← hpar_pow]
      ring
    have hpar_val : h x.parent = r ^ (x.1.length - 1) := by simp [h]
    rw [hpar_val, hchild_pow]
    have hdiff : 0 ≤ (r - 1) * (lam - (b : ℝ) * r) := mul_nonneg (by linarith) (by linarith)
    have hfrac_le : (lam + (b : ℝ) * r ^ 2) / ((b : ℝ) + lam) ≤ r :=
      (div_le_iff₀ (by positivity : 0 < (b : ℝ) + lam)).mpr (by linarith)
    calc
      (lam / ((b : ℝ) + lam)) * r ^ (x.1.length - 1) +
          ((b : ℝ) + lam)⁻¹ * ((b : ℝ) * (r ^ (x.1.length - 1) * r ^ 2))
        = r ^ (x.1.length - 1) * ((lam + (b : ℝ) * r ^ 2) / ((b : ℝ) + lam)) := by field_simp
      _ ≤ r ^ (x.1.length - 1) * r := mul_le_mul_of_nonneg_left hfrac_le (pow_nonneg hr_pos.le _)
      _ = h x := hpar_pow
  exact Kernel.isRecurrent_of_lyapunov_real (biasedTreeWalkKernel b hb lam hlam)
    {SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b}
    (Set.finite_singleton _) h hnonneg hdrift hcoerc v

/-- **Critical and supercritical recurrence of $\mathrm{RW}_\lambda$ on $T_b$**: if `(b : ℝ) ≤ lam`,
then `biasedTreeWalkKernel b hb lam hlam` is recurrent at every vertex `v`. -/
theorem isRecurrent_biasedTreeWalkKernel_of_le (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (hble : (b : ℝ) ≤ lam)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b hb lam hlam).IsRecurrent v := by
  rcases eq_or_lt_of_le hble with hbeq | hblt
  · exact isRecurrent_biasedTreeWalkKernel_of_eq b hb lam hlam hbeq.symm v
  · exact isRecurrent_biasedTreeWalkKernel_of_gt b hb lam hlam hblt v

/-- **Lyons' transience dichotomy on $T_b$**: `biasedTreeWalkKernel b hb lam hlam` is transient at
`v` if and only if `lam < (b : ℝ)`. -/
theorem isTransient_biasedTreeWalkKernel_iff (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b hb lam hlam).IsTransient v ↔ lam < (b : ℝ) := by
  refine ⟨fun htr ↦ ?_, fun hlt ↦ isTransient_biasedTreeWalkKernel_of_lt b hb lam hlam hlt v⟩
  by_contra hle
  push Not at hle
  exact (Kernel.isTransient_iff.mp htr)
    (isRecurrent_biasedTreeWalkKernel_of_le b hb lam hlam hle v)

/-- **Lyons' recurrence dichotomy on $T_b$**: `biasedTreeWalkKernel b hb lam hlam` is recurrent at
`v` if and only if `(b : ℝ) ≤ lam`. -/
theorem isRecurrent_biasedTreeWalkKernel_iff (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b hb lam hlam).IsRecurrent v ↔ (b : ℝ) ≤ lam := by
  rw [← not_iff_not, ← Kernel.isTransient_iff, isTransient_biasedTreeWalkKernel_iff, not_le]

/-- **Lyons' branching-number criterion on $T_b$**: `biasedTreeWalkKernel b hb lam hlam` is
transient at `v` if and only if `ENNReal.ofReal lam` is strictly less than the branching number
`(SimpleGraph.isTree_homogeneousTree b).branchingNumber (.root _)`. -/
theorem isTransient_biasedTreeWalkKernel_iff_lt_branchingNumber
    (b : ℕ) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 < lam)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b hb lam hlam).IsTransient v ↔
      ENNReal.ofReal lam <
        (SimpleGraph.isTree_homogeneousTree b).branchingNumber
          (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ b) := by
  rw [isTransient_biasedTreeWalkKernel_iff, SimpleGraph.branchingNumber_homogeneousTree,
    ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (by omega))]

/-- The symmetric simple random walk (`lam = 1`) on the unary half-line tree
`SimpleGraph.homogeneousTree 1` is recurrent at every vertex. -/
theorem isRecurrent_srw_unaryTree
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ 1) :
    (biasedTreeWalkKernel 1 le_rfl 1 zero_lt_one).IsRecurrent v :=
  (isRecurrent_biasedTreeWalkKernel_iff 1 le_rfl 1 zero_lt_one v).mpr (by norm_num)

/-- The symmetric simple random walk (`lam = 1`) on `SimpleGraph.homogeneousTree b` (`2 ≤ b`)
is transient at every vertex. -/
theorem isTransient_srw_homogeneousTree {b : ℕ} (hb : 2 ≤ b)
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ b) :
    (biasedTreeWalkKernel b (by omega) 1 zero_lt_one).IsTransient v :=
  (isTransient_biasedTreeWalkKernel_iff b (by omega) 1 zero_lt_one v).mpr
    (by exact_mod_cast (by omega : 1 < b))

end LyonsCriterion

/-! ### 5. Concrete binary-tree witnesses -/

section Witnesses

/-- Subcritical transience witness on the binary tree `SimpleGraph.homogeneousTree 2`: at bias
`lam = 1 / 2 < 2`, `biasedTreeWalkKernel` is transient (and not recurrent) at every vertex. -/
private theorem isTransient_binaryTree_half_witness
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ 2) :
    (biasedTreeWalkKernel 2 (by omega) (1 / 2) (by norm_num)).IsTransient v ∧
      ¬ (biasedTreeWalkKernel 2 (by omega) (1 / 2) (by norm_num)).IsRecurrent v := by
  have htr : (biasedTreeWalkKernel 2 (by omega) (1 / 2) (by norm_num)).IsTransient v :=
    (isTransient_biasedTreeWalkKernel_iff 2 (by omega) (1 / 2) (by norm_num) v).mpr (by norm_num)
  exact ⟨htr, Kernel.isTransient_iff.mp htr⟩

/-- Critical recurrence witness on the binary tree `SimpleGraph.homogeneousTree 2`: at the
critical bias `lam = 2 = b`, `biasedTreeWalkKernel` is recurrent at every vertex. -/
private theorem isRecurrent_binaryTree_two_witness
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ 2) :
    (biasedTreeWalkKernel 2 (by omega) 2 (by norm_num)).IsRecurrent v :=
  (isRecurrent_biasedTreeWalkKernel_iff 2 (by omega) 2 (by norm_num) v).mpr (by norm_num)

/-- Supercritical recurrence witness on the binary tree `SimpleGraph.homogeneousTree 2`: at
supercritical bias `lam = 3 > 2`, `biasedTreeWalkKernel` is recurrent at every vertex. -/
private theorem isRecurrent_binaryTree_three_witness
    (v : SimpleGraph.SphericallySymmetricVertex fun _ : ℕ ↦ 2) :
    (biasedTreeWalkKernel 2 (by omega) 3 (by norm_num)).IsRecurrent v :=
  (isRecurrent_biasedTreeWalkKernel_iff 2 (by omega) 3 (by norm_num) v).mpr (by norm_num)

/-- Explicit strict-excessiveness witness at the root of `SimpleGraph.homogeneousTree 2` for
`lam = 1 / 2`: the excessive weight `w(v) = if v = .root _ then 2 else (5 / 2) * (1 / 2) ^ |v|`
receives incoming mass `1 / 2 < 2 = w(.root _)` and hence is not invariant. -/
theorem not_invariant_excessive_weight_binaryTree_half :
    let w : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ 2) → ℝ≥0∞ := fun x ↦
      if x = SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ 2
      then 2
      else ENNReal.ofReal ((5 / 2 : ℝ) * (1 / 2 : ℝ) ^ x.1.length)
    ∑' x, w x * biasedTreeWalkKernel 2 (by omega) (1 / 2) (by norm_num) x
        {SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ 2} =
      ENNReal.ofReal (1 / 2) ∧
      ENNReal.ofReal (1 / 2) < w (SimpleGraph.SphericallySymmetricVertex.root fun _ : ℕ ↦ 2) := by
  intro w
  have hw_eq : ∀ x, w x = ENNReal.ofReal (biasedTreeExcessiveReal 2 (1 / 2) x) := fun x ↦ by
    dsimp only [w, biasedTreeExcessiveReal]
    split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · simp_rw [hw_eq, tsum_biasedTreeExcessive]
    simp
  · simp only [w, ↓reduceIte]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Witnesses

end PaperLib.ProbabilityTheory
