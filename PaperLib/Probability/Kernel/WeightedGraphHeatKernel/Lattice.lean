/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.GreenBounds

import PaperLib.Probability.RandomWalk.PolyaDimension

/-!
# Reversible Random Walks on Euclidean Integer Lattices

Concrete realization of the reversible weighted-graph random walk and heat kernel framework on the
one-dimensional lazy integer lattice $(\mathbb{Z}, \mu_{\mathrm{lat}, 1})$ and the $d$-dimensional
Euclidean integer lattice $(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$:

* One-dimensional lazy nearest-neighbor conductance `lazyIntWeight` on $\mathbb{Z}$, constant vertex
  weight $3$, standard weighted-graph regularity, uniform laziness, and sharpness counterexamples
  for the identically zero kernel and the non-lazy nearest-neighbor kernel;
* Squared Euclidean increment `latticeSqDist` and lazy nearest-neighbor conductance `latticeWeight`
  on $\mathbb{Z}^d$ ($\mathrm{Fin}\, d \to \mathbb{Z}$), unit-ball neighbor characterization,
  constant vertex weight $2 d + 1$, standard weighted-graph regularity for $d \ge 1$, and exact
  identification of the combinatorial graph metric $d_{\mu_{\mathrm{lat}, d}}(x, y)$ with the
  $\ell^1$ distance $\sum_{i=1}^d |x_i - y_i|$;
* Uniform polynomial ball-volume growth $V(d)$ (`HasVolumeGrowth (latticeWeight d) d`) and metric
  volume doubling (`HasVolumeDoubling (latticeWeight d)`) for $d \ge 1$;
* Scale-invariant discrete $L^2$ Poincaré inequality $\mathrm{PI}(2)$
  (`HasPoincareInequality (latticeWeight d) 2`) with ball-dilation factor $C' = 2$ via two-stage
  coordinate and unit-step Cauchy–Schwarz telescoping and axis-aligned box congestion counting;
* Pólya's transience dichotomy on $(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$: transience holds if and
  only if $d \ge 3$, so $(\mathbb{Z}^1, \mu_{\mathrm{lat}, 1})$,
  $(\mathbb{Z}^2, \mu_{\mathrm{lat}, 2})$, and $(\mathbb{Z}, \text{lazyIntWeight})$ are recurrent
  while $(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ is transient for all $d \ge 3$.

## Main declarations

* **One-dimensional lazy integer lattice**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.lazyIntWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight_lazyIntWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isStandardWeightedGraph_lazyIntWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isUniformlyLazy_lazyIntWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isStandardWeightedGraph_zero_int`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isUniformlyLazy_nonLazyIntWeight`.
* **$d$-dimensional lazy integer lattice & $\ell^1$ graph distance**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.latticeSqDist`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.latticeSqDist_comm`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.latticeSqDist_self`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.latticeWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.latticeWeight_self`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.latticeWeight_symm`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.latticeSqDist_le_one_iff`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight_latticeWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isStandardWeightedGraph_latticeWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphDist_latticeWeight`.
* **Polynomial volume growth $V(d)$, volume doubling & $\mathrm{PI}(2)$**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeGrowth_latticeWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeDoubling_latticeWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasPoincareInequality_latticeWeight`.
* **Pólya's transience dichotomy**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isTransient_latticeWeight_iff`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isTransient_latticeWeight_one`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isTransient_latticeWeight_two`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isTransient_latticeWeight_of_three_le`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isTransient_lazyIntWeight`.

## References

* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, Cambridge University Press (2017),
  doi:10.1017/9781107415690.
* T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*,
  Rev. Mat. Iberoam. 15 (1999), 181–232, doi:10.4171/RMI/254.
* W. Hebisch and L. Saloff-Coste, *Gaussian estimates for Markov chains and random walks on
  groups*, Ann. Probab. 21 (1993), 673–709, doi:10.1214/aop/1176989263.
* G. Pólya, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im
  Straßennetz*, Math. Ann. 84 (1921), 149–160, doi:10.1007/bf01458701.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge University Press (2000),
  doi:10.1017/cbo9780511470967.
-/

public section

open scoped ENNReal

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: One-Dimensional Lazy Integer Lattice (`lazyIntWeight`) -/

section LazyIntLattice

/-- Lazy nearest-neighbor edge weight on $\mathbb{Z}$: $\mu(x, y) = 1$ if $|x - y| \le 1$, and $0$
otherwise. -/
def lazyIntWeight (x y : ℤ) : ℝ := if |x - y| ≤ 1 then 1 else 0

lemma lazyIntWeight_def (x y : ℤ) :
    lazyIntWeight x y = if |x - y| ≤ 1 then 1 else 0 := by rfl

@[simp, grind =]
lemma lazyIntWeight_self (x : ℤ) : lazyIntWeight x x = 1 := by simp [lazyIntWeight_def]

private lemma lazyIntWeight_support (x : ℤ) :
    ∀ y : ℤ, y ∉ ({x - 1, x, x + 1} : Finset ℤ) → lazyIntWeight x y = 0 := by
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  simp only [lazyIntWeight_def, ite_eq_right_iff, one_ne_zero, imp_false, not_le]
  rcases lt_or_gt_of_ne hy.1 with h1 | h1
  · rw [abs_of_pos (by omega)]; omega
  · rcases lt_or_gt_of_ne hy.2.1 with h2 | h2
    · omega
    · rw [abs_of_neg (by omega)]; omega

/-- Every vertex in $(\mathbb{Z}, \text{lazyIntWeight})$ has total vertex weight $3$. -/
theorem vertexWeight_lazyIntWeight (x : ℤ) : vertexWeight lazyIntWeight x = 3 := by
  rw [vertexWeight_def,
    tsum_eq_sum (s := ({x - 1, x, x + 1} : Finset ℤ)) (lazyIntWeight_support x)]
  have h1 : x - 1 ∉ ({x, x + 1} : Finset ℤ) := by simp; omega
  have h2 : x ∉ ({x + 1} : Finset ℤ) := by simp
  have hd1 : x - (x - 1) = 1 := by omega
  have hd2 : x - (x + 1) = -1 := by omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [lazyIntWeight_def, hd1, hd2]; norm_num

/-- The one-dimensional lazy integer lattice $(\mathbb{Z}, \text{lazyIntWeight})$ satisfies
`IsStandardWeightedGraph`. -/
theorem isStandardWeightedGraph_lazyIntWeight : IsStandardWeightedGraph lazyIntWeight := by
  have hwg : IsWeightedGraph lazyIntWeight :=
    (isWeightedGraph_iff _).mpr
      ⟨fun _ _ ↦ by simp only [lazyIntWeight_def]; split_ifs <;> norm_num,
        fun _ _ ↦ by simp only [lazyIntWeight_def, abs_sub_comm],
        fun x ↦ summable_of_ne_finset_zero (s := {x - 1, x, x + 1}) (lazyIntWeight_support x),
        fun x ↦ by rw [vertexWeight_lazyIntWeight]; norm_num⟩
  have hstep : ∀ x : ℤ, (graphAdj lazyIntWeight).Adj x (x + 1) := fun x ↦ by
    have hd : x - (x + 1) = -1 := by omega
    rw [hwg.graphAdj_adj_iff]; simp [lazyIntWeight_def, hd]
  have hreach_nat : ∀ n : ℕ, (graphAdj lazyIntWeight).Reachable 0 (n : ℤ) := fun n ↦ by
    induction n with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (by simpa [Nat.cast_succ] using hstep (k : ℤ)))
  have hreach_neg : ∀ n : ℕ, (graphAdj lazyIntWeight).Reachable 0 (-(n : ℤ)) := fun n ↦ by
    induction n with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      have hadj : (graphAdj lazyIntWeight).Adj (-(k : ℤ)) (-((k + 1 : ℕ) : ℤ)) := by
        simpa [Nat.cast_succ, neg_add, add_assoc] using (hstep (-((k + 1 : ℕ) : ℤ))).symm
      exact ih.trans hadj.reachable
  have hreach_zero : ∀ x : ℤ, (graphAdj lazyIntWeight).Reachable 0 x := fun x ↦ by
    cases Int.natAbs_eq x with
    | inl h => rw [h]; exact hreach_nat x.natAbs
    | inr h => rw [h]; exact hreach_neg x.natAbs
  have hconn : (graphAdj lazyIntWeight).Connected :=
    SimpleGraph.Connected.mk fun x y ↦ (hreach_zero x).symm.trans (hreach_zero y)
  have hcw : HasControlledWeights lazyIntWeight :=
    (hasControlledWeights_iff _).mpr ⟨3, by norm_num, fun x y hadj ↦ by
      have hpos := ((hwg.graphAdj_adj_iff x y).mp hadj).2
      have hone : lazyIntWeight x y = 1 := by
        simp only [lazyIntWeight_def] at hpos ⊢; split_ifs at hpos ⊢ <;> linarith
      rw [markovKernel_def, hone, vertexWeight_lazyIntWeight]⟩
  have hlazy : IsUniformlyLazy lazyIntWeight :=
    (isUniformlyLazy_iff _).mpr ⟨1 / 3, by norm_num, fun x ↦ by
      rw [markovKernel_def, lazyIntWeight_self, vertexWeight_lazyIntWeight]⟩
  exact (isStandardWeightedGraph_iff _).mpr ⟨hwg, inferInstance, hconn, hcw, hlazy⟩

/-- The one-dimensional lazy integer lattice $(\mathbb{Z}, \text{lazyIntWeight})$ is uniformly
lazy. -/
theorem isUniformlyLazy_lazyIntWeight : IsUniformlyLazy lazyIntWeight :=
  isStandardWeightedGraph_lazyIntWeight.isUniformlyLazy

/-- The identically zero edge weight on $\mathbb{Z}$ fails `IsStandardWeightedGraph`. -/
theorem not_isStandardWeightedGraph_zero_int :
    ¬ IsStandardWeightedGraph (fun _ _ : ℤ ↦ (0 : ℝ)) := fun h ↦ by
  have hpos := h.isWeightedGraph.vertexWeight_pos 0; simp [vertexWeight_def] at hpos

/-- The nearest-neighbor integer lattice weight without self-loops fails `IsUniformlyLazy`. -/
theorem not_isUniformlyLazy_nonLazyIntWeight :
    ¬ IsUniformlyLazy (fun x y : ℤ ↦ if |x - y| = 1 then (1 : ℝ) else 0) := fun h ↦ by
  rcases (isUniformlyLazy_iff _).mp h with ⟨c, hc, hbound⟩
  have h0 := hbound 0; rw [markovKernel_def] at h0
  simp only [sub_self, abs_zero, zero_ne_one, ↓reduceIte, zero_div] at h0; linarith

end LazyIntLattice

/-! ### Section 2: $d$-Dimensional Lazy Integer Lattice and $\ell^1$ Graph Distance -/

section LatticeMetricAndRegularity

/-- Squared Euclidean increment $\|x - y\|_2^2 = \sum_{i=1}^d (x_i - y_i)^2$ on $\mathbb{Z}^d$. -/
def latticeSqDist (d : ℕ) (x y : Fin d → ℤ) : ℕ := ∑ i : Fin d, (x i - y i).natAbs ^ 2

lemma latticeSqDist_def (d : ℕ) (x y : Fin d → ℤ) :
    latticeSqDist d x y = ∑ i : Fin d, (x i - y i).natAbs ^ 2 := by rfl

/-- Symmetry of the squared Euclidean increment on $\mathbb{Z}^d$. -/
theorem latticeSqDist_comm (d : ℕ) (x y : Fin d → ℤ) :
    latticeSqDist d x y = latticeSqDist d y x := by
  rw [latticeSqDist_def, latticeSqDist_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← neg_sub (y i) (x i), Int.natAbs_neg]

/-- The squared Euclidean increment from any point $x \in \mathbb{Z}^d$ to itself vanishes. -/
@[simp, grind =]
theorem latticeSqDist_self (d : ℕ) (x : Fin d → ℤ) : latticeSqDist d x x = 0 := by
  simp [latticeSqDist_def]

/-- Lazy nearest-neighbor conductance on $\mathbb{Z}^d$: $\mu_{\mathrm{lat}, d}(x, y) = 1$ if
$\|x - y\|_2^2 \le 1$, and $0$ otherwise. -/
noncomputable def latticeWeight (d : ℕ) (x y : Fin d → ℤ) : ℝ :=
  if latticeSqDist d x y ≤ 1 then 1 else 0

lemma latticeWeight_def (d : ℕ) (x y : Fin d → ℤ) :
    latticeWeight d x y = if latticeSqDist d x y ≤ 1 then 1 else 0 := by rfl

/-- Self-loop conductance $\mu_{\mathrm{lat}, d}(x, x) = 1$ on $\mathbb{Z}^d$. -/
@[simp, grind =]
theorem latticeWeight_self (d : ℕ) (x : Fin d → ℤ) : latticeWeight d x x = 1 := by
  simp [latticeWeight_def]

/-- Symmetry of the lazy nearest-neighbor conductance on $\mathbb{Z}^d$. -/
theorem latticeWeight_symm (d : ℕ) (x y : Fin d → ℤ) :
    latticeWeight d x y = latticeWeight d y x := by
  simp [latticeWeight_def, latticeSqDist_comm]

/-- A pair $(x, y)$ in $\mathbb{Z}^d$ satisfies $\|x - y\|_2^2 \le 1$ if and only if either
$y = x$ or $y$ differs from $x$ by $\pm 1$ in a single coordinate. -/
theorem latticeSqDist_le_one_iff (d : ℕ) (x y : Fin d → ℤ) :
    latticeSqDist d x y ≤ 1 ↔
      y = x ∨ ∃ (i : Fin d) (s : Bool),
        y = Function.update x i (x i + if s then 1 else -1) := by
  constructor
  · intro hle
    by_cases h0 : ∀ i : Fin d, x i = y i
    · exact Or.inl (funext fun i ↦ (h0 i).symm)
    · push Not at h0; obtain ⟨i₀, hi₀⟩ := h0
      have hpos : 1 ≤ (x i₀ - y i₀).natAbs :=
        Nat.pos_of_ne_zero fun h ↦ hi₀ (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h))
      have hsplit : (x i₀ - y i₀).natAbs ^ 2 +
          ∑ j ∈ Finset.univ.erase i₀, (x j - y j).natAbs ^ 2 = latticeSqDist d x y := by
        rw [latticeSqDist_def, Finset.add_sum_erase (s := Finset.univ)
          (f := fun j ↦ (x j - y j).natAbs ^ 2) (Finset.mem_univ i₀)]
      have hterm_ge1 : 1 ≤ (x i₀ - y i₀).natAbs ^ 2 := by nlinarith
      have hother0 : ∀ j : Fin d, j ≠ i₀ → y j = x j := fun j hj ↦ by
        have hle0 := Finset.single_le_sum (f := fun k ↦ (x k - y k).natAbs ^ 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hsq0 : (x j - y j).natAbs ^ 2 = 0 := by omega
        exact (sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by nlinarith [hsq0]))).symm
      have hle1 : (x i₀ - y i₀).natAbs ^ 2 ≤ 1 := by omega
      have hi₀_eq1 : (x i₀ - y i₀).natAbs = 1 := by nlinarith
      refine Or.inr ⟨i₀, decide (y i₀ = x i₀ + 1), funext fun j ↦ ?_⟩
      by_cases hj : j = i₀
      · subst hj; by_cases hp : y j = x j + 1 <;> simp [hp]; omega
      · simp [Function.update_of_ne hj, hother0 j hj]
  · rintro (rfl | ⟨i₀, s, rfl⟩)
    · simp
    · rw [latticeSqDist_def, ← Finset.add_sum_erase (s := Finset.univ)
        (f := fun j ↦ (x j - Function.update x i₀ (x i₀ + if s then 1 else -1) j).natAbs ^ 2)
        (Finset.mem_univ i₀)]
      have hrest : ∑ j ∈ Finset.univ.erase i₀,
          (x j - Function.update x i₀ (x i₀ + if s then 1 else -1) j).natAbs ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; simp
      rw [hrest, add_zero, Function.update_self]; cases s <;> simp

private def latticeClosedNbhd (d : ℕ) (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  insert x ((Finset.univ : Finset (Fin d)).biUnion fun i ↦
    {Function.update x i (x i + 1), Function.update x i (x i - 1)})

private lemma mem_latticeClosedNbhd_iff (d : ℕ) (x y : Fin d → ℤ) :
    y ∈ latticeClosedNbhd d x ↔ latticeSqDist d x y ≤ 1 := by
  rw [latticeSqDist_le_one_iff]
  simp only [latticeClosedNbhd, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨i, rfl | rfl⟩)
    exacts [Or.inl rfl, Or.inr ⟨i, true, rfl⟩, Or.inr ⟨i, false, by simp [sub_eq_add_neg]⟩]
  · rintro (rfl | ⟨i, s, rfl⟩)
    · exact Or.inl rfl
    · cases s
      exacts [Or.inr ⟨i, Or.inr (by simp [sub_eq_add_neg])⟩, Or.inr ⟨i, Or.inl (by simp)⟩]

private lemma card_latticeClosedNbhd (d : ℕ) (x : Fin d → ℤ) :
    (latticeClosedNbhd d x).card = 2 * d + 1 := by
  have hx_not : x ∉ (Finset.univ : Finset (Fin d)).biUnion fun i ↦
      {Function.update x i (x i + 1), Function.update x i (x i - 1)} := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_exists, not_or]
    intro i; constructor <;> intro h <;> have h1 := congrFun h i <;> simp at h1; omega
  rw [latticeClosedNbhd, Finset.card_insert_of_notMem hx_not, Finset.card_biUnion]
  · have hpair : ∀ i : Fin d, ({Function.update x i (x i + 1),
        Function.update x i (x i - 1)} : Finset (Fin d → ℤ)).card = 2 := fun i ↦
      Finset.card_pair fun h ↦ by have h1 := congrFun h i; simp at h1; omega
    simp [hpair, mul_comm]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun y hyi hyj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyi hyj
    have h1 : y i ≠ x i := by rcases hyi with rfl | rfl <;> simp
    have h2 : y i = x i := by rcases hyj with rfl | rfl <;> simp [Function.update_of_ne hij]
    exact h1 h2

/-- Every vertex in $(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ has constant vertex weight
$2 d + 1$. -/
theorem vertexWeight_latticeWeight (d : ℕ) (x : Fin d → ℤ) :
    vertexWeight (latticeWeight d) x = 2 * (d : ℝ) + 1 := by
  rw [vertexWeight_def, tsum_eq_sum (s := latticeClosedNbhd d x)]
  · have h1 : ∀ y ∈ latticeClosedNbhd d x, latticeWeight d x y = 1 := fun y hy ↦ by
      rw [latticeWeight_def, ite_eq_left_iff]
      exact fun hnot ↦ absurd ((mem_latticeClosedNbhd_iff d x y).mp hy) hnot
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_latticeClosedNbhd d x]; push_cast; ring
  · intro y hy; rw [latticeWeight_def, ite_eq_right_iff]
    exact fun hle ↦ absurd ((mem_latticeClosedNbhd_iff d x y).mpr hle) hy

private lemma graphAdj_latticeWeight_iff (d : ℕ) (x y : Fin d → ℤ) :
    (graphAdj (latticeWeight d)).Adj x y ↔
      ∃ (i : Fin d) (s : Bool), y = Function.update x i (x i + if s then 1 else -1) := by
  rw [graphAdj_adj_iff_of_symm (latticeWeight_symm d)]
  constructor
  · rintro ⟨hxy, hpos⟩
    have hle : latticeSqDist d x y ≤ 1 := by
      rw [latticeWeight_def] at hpos; split_ifs at hpos with h <;> [exact h; linarith]
    rcases (latticeSqDist_le_one_iff d x y).mp hle with rfl | hstep
    · exact absurd rfl hxy
    · exact hstep
  · rintro ⟨i, s, rfl⟩
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hi := congrFun h i; rw [Function.update_self] at hi; cases s <;> simp at hi
    · have hle : latticeSqDist d x (Function.update x i (x i + if s then 1 else -1)) ≤ 1 :=
        (latticeSqDist_le_one_iff d _ _).mpr (Or.inr ⟨i, s, rfl⟩)
      rw [latticeWeight_def, ite_eq_left hle]; exact zero_lt_one

private lemma exists_walk_length_eq_l1 (d : ℕ) :
    ∀ (n : ℕ) (x y : Fin d → ℤ), ∑ i : Fin d, (x i - y i).natAbs = n →
      ∃ p : (graphAdj (latticeWeight d)).Walk x y, p.length = n
  | 0, x, y, hn => by
    have hxy : x = y := funext fun i ↦ by
      have := Finset.single_le_sum (f := fun j ↦ (x j - y j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
    subst hxy; exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | n + 1, x, y, hn => by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, x i ≠ y i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin d, (x i - y i).natAbs = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      omega
    let s : Bool := decide (x i₀ < y i₀)
    let x' : Fin d → ℤ := Function.update x i₀ (x i₀ + if s then 1 else -1)
    have hadj : (graphAdj (latticeWeight d)).Adj x x' :=
      (graphAdj_latticeWeight_iff d x x').mpr ⟨i₀, s, rfl⟩
    have hstep : (x' i₀ - y i₀).natAbs + 1 = (x i₀ - y i₀).natAbs := by
      dsimp only [x', s]; rw [Function.update_self]
      by_cases hlt : x i₀ < y i₀ <;> simp [hlt] <;> omega
    have hsum' : ∑ i : Fin d, (x' i - y i).natAbs = n := by
      have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun j ↦ (x j - y j).natAbs)
        (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase (s := Finset.univ) (f := fun j ↦ (x' j - y j).natAbs)
        (Finset.mem_univ i₀)
      have hrest : ∑ j ∈ Finset.univ.erase i₀, (x' j - y j).natAbs =
          ∑ j ∈ Finset.univ.erase i₀, (x j - y j).natAbs :=
        Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [x']; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      omega
    obtain ⟨q, hq⟩ := exists_walk_length_eq_l1 d n x' y hsum'
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

private lemma l1_le_walk_length {d : ℕ} {x y : Fin d → ℤ}
    (p : (graphAdj (latticeWeight d)).Walk x y) :
    ∑ i : Fin d, (x i - y i).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    obtain ⟨i₀, s, rfl⟩ := (graphAdj_latticeWeight_iff d u v).mp hadj
    have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun j ↦ (u j - w j).natAbs)
      (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase (s := Finset.univ)
      (f := fun j ↦ (Function.update u i₀ (u i₀ + if s then 1 else -1) j - w j).natAbs)
      (Finset.mem_univ i₀)
    have hrest : ∑ j ∈ Finset.univ.erase i₀,
        (Function.update u i₀ (u i₀ + if s then 1 else -1) j - w j).natAbs =
        ∑ j ∈ Finset.univ.erase i₀, (u j - w j).natAbs :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hcoord : (u i₀ - w i₀).natAbs ≤
        (Function.update u i₀ (u i₀ + if s then 1 else -1) i₀ - w i₀).natAbs + 1 := by
      rw [Function.update_self]; cases s <;> simp <;> omega
    rw [SimpleGraph.Walk.length_cons]; omega

/-- The combinatorial graph distance on $(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ equals the
$\ell^1$ metric $\sum_{i=1}^d |x_i - y_i|$. -/
theorem graphDist_latticeWeight (d : ℕ) (x y : Fin d → ℤ) :
    graphDist (latticeWeight d) x y = ∑ i : Fin d, (x i - y i).natAbs := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_l1 d _ x y rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm (by rw [graphDist_def, ← hp]; exact SimpleGraph.dist_le p)
    (by rw [graphDist_def, ← hq]; exact l1_le_walk_length q)

/-- For every $d \ge 1$, the $d$-dimensional lazy integer lattice
$(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ satisfies `IsStandardWeightedGraph`. -/
theorem isStandardWeightedGraph_latticeWeight {d : ℕ} (hd : 1 ≤ d) :
    IsStandardWeightedGraph (latticeWeight d) := by
  have hμ : IsWeightedGraph (latticeWeight d) :=
    (isWeightedGraph_iff _).mpr
      ⟨fun _ _ ↦ by rw [latticeWeight_def]; split_ifs <;> norm_num, latticeWeight_symm d,
        fun x ↦ summable_of_hasFiniteSupport <| (latticeClosedNbhd d x).finite_toSet.subset
          fun y hy ↦ by
            rw [Finset.mem_coe, mem_latticeClosedNbhd_iff]; by_contra hnot
            exact hy (by rw [latticeWeight_def, ite_eq_right_iff]; exact fun h ↦ absurd h hnot),
        fun x ↦ by rw [vertexWeight_latticeWeight d x]; positivity⟩
  have hlazy : IsUniformlyLazy (latticeWeight d) :=
    (isUniformlyLazy_iff _).mpr ⟨1 / (2 * (d : ℝ) + 1), by positivity, fun x ↦ by
      rw [markovKernel_def, latticeWeight_self, vertexWeight_latticeWeight]⟩
  have hcw : HasControlledWeights (latticeWeight d) :=
    (hasControlledWeights_iff _).mpr ⟨2 * (d : ℝ) + 1,
      by have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith,
      fun x y hxy ↦ by
        have hpos : 0 < latticeWeight d x y := ((hμ.graphAdj_adj_iff x y).mp hxy).2
        have h1 : latticeWeight d x y = 1 := by
          rw [latticeWeight_def] at hpos ⊢; split_ifs at hpos ⊢ <;> [rfl; linarith]
        rw [markovKernel_def, h1, vertexWeight_latticeWeight]⟩
  have hconn : (graphAdj (latticeWeight d)).Connected :=
    ⟨fun x y ↦ let ⟨p, _⟩ := exists_walk_length_eq_l1 d _ x y rfl; p.reachable⟩
  have hinf : Infinite (Fin d → ℤ) := Infinite.of_injective (fun (n : ℕ) _ ↦ (n : ℤ))
    fun a b h ↦ by simpa using congrFun h ⟨0, by omega⟩
  exact (isStandardWeightedGraph_iff _).mpr ⟨hμ, hinf, hconn, hcw, hlazy⟩

end LatticeMetricAndRegularity

/-! ### Section 3: Axis-Aligned Boxes, Polynomial Volume Growth $V(d)$, and Volume Doubling -/

section LatticeVolumeGrowth

private def latticeBox (d : ℕ) (x : Fin d → ℤ) (R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))

private lemma mem_latticeBox_iff (d : ℕ) (x y : Fin d → ℤ) (R : ℕ) :
    y ∈ latticeBox d x R ↔ ∀ i : Fin d, (x i - y i).natAbs ≤ R := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun _ ↦ by omega

private lemma card_latticeBox (d : ℕ) (x : Fin d → ℤ) (R : ℕ) :
    (latticeBox d x R).card = (2 * R + 1) ^ d := by
  rw [latticeBox, Fintype.card_piFinset]
  have hcard : ∀ i : Fin d, (Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))).card = 2 * R + 1 :=
    fun i ↦ by rw [Int.card_Icc]; omega
  simp [hcard]

private lemma closedBall_toFinset_subset_latticeBox {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ)
    (r : ℝ) :
    ((isStandardWeightedGraph_latticeWeight hd).finite_closedBall x r).toFinset ⊆
      latticeBox d x (Nat.floor r) := by
  intro y hy
  have hmem := ((isStandardWeightedGraph_latticeWeight hd).finite_closedBall x r).mem_toFinset.mp hy
  have hdist : graphDist (latticeWeight d) x y ≤ Nat.floor r :=
    Nat.le_floor ((mem_closedBall_iff _ x y r).mp hmem)
  rw [graphDist_latticeWeight] at hdist
  exact (mem_latticeBox_iff d x y _).mpr fun i ↦
    le_trans (Finset.single_le_sum (f := fun j ↦ (x j - y j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hdist

private lemma volumeBall_latticeWeight_ge {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) {r : ℝ}
    (hr : 0 ≤ r) :
    ((2 * (d : ℝ) + 1) / (d : ℝ) ^ d) * r ^ d ≤ volumeBall (latticeWeight d) x r := by
  have hstd := isStandardWeightedGraph_latticeWeight hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hfin := hstd.finite_closedBall x r
  let m := Nat.floor (r / (d : ℝ))
  have hsub : latticeBox d x m ⊆ hfin.toFinset := fun y hy ↦ by
    rw [Set.Finite.mem_toFinset, mem_closedBall_iff, graphDist_latticeWeight]
    have hsum_le : ∑ i : Fin d, (x i - y i).natAbs ≤ d * m :=
      le_trans (Finset.sum_le_sum fun i _ ↦ (mem_latticeBox_iff d x y m).mp hy i) (by simp)
    have hm_le : (m : ℝ) ≤ r / (d : ℝ) := Nat.floor_le (by positivity)
    calc ((∑ i : Fin d, (x i - y i).natAbs : ℕ) : ℝ)
        ≤ ((d * m : ℕ) : ℝ) := by exact_mod_cast hsum_le
      _ = (d : ℝ) * (m : ℝ) := by push_cast; rfl
      _ ≤ (d : ℝ) * (r / (d : ℝ)) := mul_le_mul_of_nonneg_left hm_le hd_pos.le
      _ = r := mul_div_cancel₀ r hd_pos.ne'
  have hcard_ge : (2 * m + 1) ^ d ≤ hfin.toFinset.card := by
    rw [← card_latticeBox d x m]; exact Finset.card_le_card hsub
  have hbase : r / (d : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one (r / (d : ℝ)), Nat.cast_nonneg (α := ℝ) m]
  have hpow : (r / (d : ℝ)) ^ d ≤ (hfin.toFinset.card : ℝ) :=
    le_trans (pow_le_pow_left₀ (by positivity) hbase d) (by exact_mod_cast hcard_ge)
  rw [div_pow] at hpow
  rw [volumeBall_eq_sum_finset hfin]
  simp only [vertexWeight_latticeWeight, Finset.sum_const, nsmul_eq_mul]
  calc (2 * (d : ℝ) + 1) / (d : ℝ) ^ d * r ^ d
      = (r ^ d / (d : ℝ) ^ d) * (2 * (d : ℝ) + 1) := by ring
    _ ≤ (hfin.toFinset.card : ℝ) * (2 * (d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)

/-- For every $d \ge 1$, the $d$-dimensional lazy integer lattice
$(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ satisfies polynomial ball-volume growth $V(d)$. -/
theorem hasVolumeGrowth_latticeWeight {d : ℕ} (hd : 1 ≤ d) :
    HasVolumeGrowth (latticeWeight d) (d : ℝ) := by
  have hstd := isStandardWeightedGraph_latticeWeight hd
  rw [hasVolumeGrowth_iff]
  refine ⟨Nat.cast_pos.mpr hd, (2 * (d : ℝ) + 1) / (d : ℝ) ^ d, (2 * (d : ℝ) + 1) * (3 : ℝ) ^ d,
    by positivity, by positivity, fun x r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  rw [Real.rpow_natCast]
  refine ⟨volumeBall_latticeWeight_ge hd x hr0, ?_⟩
  have hfin := hstd.finite_closedBall x r
  let R := Nat.floor r
  have hcard_le : hfin.toFinset.card ≤ (2 * R + 1) ^ d := by
    rw [← card_latticeBox d x R]
    exact Finset.card_le_card (closedBall_toFinset_subset_latticeBox hd x r)
  have hbase : 2 * (R : ℝ) + 1 ≤ 3 * r := by linarith [Nat.floor_le hr0]
  have hpow : (hfin.toFinset.card : ℝ) ≤ (3 : ℝ) ^ d * r ^ d := by
    calc (hfin.toFinset.card : ℝ)
        ≤ (((2 * R + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ = (2 * (R : ℝ) + 1) ^ d := by push_cast; rfl
      _ ≤ (3 * r) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (3 : ℝ) ^ d * r ^ d := mul_pow 3 r d
  rw [volumeBall_eq_sum_finset hfin]
  simp only [vertexWeight_latticeWeight, Finset.sum_const, nsmul_eq_mul]
  calc (hfin.toFinset.card : ℝ) * (2 * (d : ℝ) + 1)
      ≤ ((3 : ℝ) ^ d * r ^ d) * (2 * (d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (2 * (d : ℝ) + 1) * (3 : ℝ) ^ d * r ^ d := by ring

/-- For every $d \ge 1$, the $d$-dimensional lazy integer lattice
$(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ satisfies metric volume doubling. -/
theorem hasVolumeDoubling_latticeWeight {d : ℕ} (hd : 1 ≤ d) :
    HasVolumeDoubling (latticeWeight d) :=
  hasVolumeDoubling_of_hasVolumeGrowth (isStandardWeightedGraph_latticeWeight hd)
    (hasVolumeGrowth_latticeWeight hd)

end LatticeVolumeGrowth

/-! ### Section 4: Discrete $L^2$ Poincaré Inequality $\mathrm{PI}(2)$ on $\mathbb{Z}^d$ -/

section LatticePoincare

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, g i ^ 2 - (∑ i ∈ s, g i) ^ 2) := by
    have hterm : ∀ i j : ι, (g i - g j) ^ 2 = g i ^ 2 + g j ^ 2 - 2 * (g i * g j) :=
      fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ s, ∑ _j ∈ s, g i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
      simp [Finset.mul_sum]
    have h2 : ∑ _i ∈ s, ∑ j ∈ s, g j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, g j ^ 2 := by simp
    have h3 : ∑ i ∈ s, ∑ j ∈ s, 2 * (g i * g j) = 2 * (∑ i ∈ s, g i) ^ 2 := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sq]
    rw [h1, h2, h3]; ring
  linarith

private lemma sum_range_sub_succ {α : Type*} [AddCommGroup α] (g : ℕ → α) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, (g j - g (j + 1)) = g 0 - g n
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_range_sub_succ g n]; abel

private lemma sq_sub_le_natAbs_mul_sum_Ico (g : ℤ → ℝ) (a b : ℤ) :
    (g a - g b) ^ 2 ≤ ((a - b).natAbs : ℝ) *
      ∑ z ∈ Finset.Ico (min a b) (max a b), (g z - g (z + 1)) ^ 2 := by
  let lo := min a b
  let hi := max a b
  let n := (hi - lo).toNat
  have hlo_add : lo + (n : ℤ) = hi := by dsimp [lo, hi, n]; omega
  have hn_abs : n = (a - b).natAbs := by dsimp [lo, hi, n]; omega
  have hsq_eq : (g a - g b) ^ 2 = (g lo - g (lo + (n : ℤ))) ^ 2 := by
    rw [hlo_add]
    rcases le_total a b with hab | hba
    · simp [lo, hi, min_eq_left hab, max_eq_right hab]
    · simp only [lo, hi, min_eq_right hba, max_eq_left hba]; ring
  have htel : g lo - g (lo + (n : ℤ)) =
      ∑ j ∈ Finset.range n, (g (lo + (j : ℤ)) - g (lo + (j : ℤ) + 1)) := by
    simpa [Nat.cast_add, add_assoc] using
      (sum_range_sub_succ (fun j : ℕ ↦ g (lo + (j : ℤ))) n).symm
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.range n)
    (fun j : ℕ ↦ g (lo + (j : ℤ)) - g (lo + (j : ℤ) + 1))
  rw [Finset.card_range, ← htel, ← hsq_eq] at hcs
  let emb : ℕ → ℤ := fun j ↦ lo + (j : ℤ)
  have hemb_inj : Set.InjOn emb (Finset.range n) := fun _ _ _ _ h ↦ by dsimp [emb] at h; omega
  have hsub : (Finset.range n).image emb ⊆ Finset.Ico lo hi := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico]; have hj' := Finset.mem_range.mp hj; dsimp [emb, lo, hi, n] at *; omega
  have hsum_le : ∑ j ∈ Finset.range n, (g (lo + (j : ℤ)) - g (lo + (j : ℤ) + 1)) ^ 2 ≤
      ∑ z ∈ Finset.Ico lo hi, (g z - g (z + 1)) ^ 2 := by
    rw [← Finset.sum_image hemb_inj (f := fun z ↦ (g z - g (z + 1)) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  rw [← hn_abs]
  exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n))

private def coordHybrid {d : ℕ} (x y : Fin d → ℤ) (k : ℕ) : Fin d → ℤ :=
  fun i ↦ if i.1 < k then y i else x i

private lemma coordHybrid_zero {d : ℕ} (x y : Fin d → ℤ) : coordHybrid x y 0 = x := by
  ext i; simp [coordHybrid]

private lemma coordHybrid_self {d : ℕ} (x y : Fin d → ℤ) : coordHybrid x y d = y := by
  ext i; simp [coordHybrid, i.2]

private lemma update_coordHybrid_eq_succ {d : ℕ} (x y : Fin d → ℤ) (k : Fin d) :
    Function.update (coordHybrid x y k.1) k (y k) = coordHybrid x y (k.1 + 1) := by
  ext i
  by_cases hik : i = k
  · subst hik; simp [coordHybrid]
  · have hval : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
    rw [Function.update_of_ne hik]; simp only [coordHybrid]
    by_cases hlt : i.1 < k.1
    · have hlt' : i.1 < k.1 + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ i.1 < k.1 + 1 := by omega
      simp [hlt, hlt']

private lemma sq_sub_le_coordHybrid_sum {d : ℕ} (f : (Fin d → ℤ) → ℝ) (x y : Fin d → ℤ) :
    (f x - f y) ^ 2 ≤
      (d : ℝ) * ∑ k : Fin d, (f (coordHybrid x y k.1) - f (coordHybrid x y (k.1 + 1))) ^ 2 := by
  have htel : f x - f y =
      ∑ k : Fin d, (f (coordHybrid x y k.1) - f (coordHybrid x y (k.1 + 1))) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ f (coordHybrid x y j) - f (coordHybrid x y (j + 1))) d,
      sum_range_sub_succ (fun j ↦ f (coordHybrid x y j)) d, coordHybrid_zero, coordHybrid_self]
  rw [htel]
  simpa using sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin d))
    (fun k : Fin d ↦ f (coordHybrid x y k.1) - f (coordHybrid x y (k.1 + 1)))

private lemma update_coordHybrid_mem_closedBall_two_mul {d : ℕ} {x₀ x y : Fin d → ℤ} {r : ℝ}
    (hx : x ∈ closedBall (latticeWeight d) x₀ r) (hy : y ∈ closedBall (latticeWeight d) x₀ r)
    (k : Fin d) {w : ℤ} (hlo : min (x k) (y k) ≤ w) (hhi : w ≤ max (x k) (y k)) :
    Function.update (coordHybrid x y k.1) k w ∈ closedBall (latticeWeight d) x₀ (2 * r) := by
  rw [mem_closedBall_iff, graphDist_latticeWeight] at hx hy ⊢
  have hcoord : ∀ i : Fin d,
      (x₀ i - Function.update (coordHybrid x y k.1) k w i).natAbs ≤
        (x₀ i - x i).natAbs + (x₀ i - y i).natAbs := fun i ↦ by
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hik]; simp only [coordHybrid]; split_ifs <;> omega
  have hsum : ∑ i : Fin d, (x₀ i - Function.update (coordHybrid x y k.1) k w i).natAbs ≤
      (∑ i : Fin d, (x₀ i - x i).natAbs) + ∑ i : Fin d, (x₀ i - y i).natAbs := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hcast :
      ((∑ i : Fin d, (x₀ i - Function.update (coordHybrid x y k.1) k w i).natAbs : ℕ) : ℝ) ≤
        ((∑ i : Fin d, (x₀ i - x i).natAbs : ℕ) : ℝ) +
          ((∑ i : Fin d, (x₀ i - y i).natAbs : ℕ) : ℝ) := by exact_mod_cast hsum
  linarith

private def latticeCompat {d : ℕ} (k : Fin d) (u x y : Fin d → ℤ) : Prop :=
  (∀ i : Fin d, i.1 < k.1 → y i = u i) ∧ (∀ i : Fin d, k.1 < i.1 → x i = u i)

private lemma latticeCompat_card_le {d : ℕ} (hd : 1 ≤ d) (x₀ : Fin d → ℤ) (r : ℝ)
    (k : Fin d) (u : Fin d → ℤ)
    [DecidablePred fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ latticeCompat k u p.1 p.2] :
    let B := ((isStandardWeightedGraph_latticeWeight hd).finite_closedBall x₀ r).toFinset
    ((B ×ˢ B).filter (fun p ↦ latticeCompat k u p.1 p.2)).card ≤
      (2 * Nat.floor r + 1) ^ (d + 1) := by
  intro B
  let R := Nat.floor r
  let c : Fin (d + 1) → ℤ := fun m ↦
    if h : m.1 ≤ k.1 then x₀ ⟨m.1, by omega⟩ else x₀ ⟨m.1 - 1, by omega⟩
  let ψ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin (d + 1) → ℤ) := fun p m ↦
    if h : m.1 ≤ k.1 then p.1 ⟨m.1, by omega⟩ else p.2 ⟨m.1 - 1, by omega⟩
  have hmaps : Set.MapsTo ψ ((B ×ˢ B).filter (fun p ↦ latticeCompat k u p.1 p.2))
      (latticeBox (d + 1) c R) := by
    intro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    have hx_box := (mem_latticeBox_iff d x₀ x R).mp
      (closedBall_toFinset_subset_latticeBox hd x₀ r hp.1.1)
    have hy_box := (mem_latticeBox_iff d x₀ y R).mp
      (closedBall_toFinset_subset_latticeBox hd x₀ r hp.1.2)
    rw [Finset.mem_coe, mem_latticeBox_iff]; intro m; dsimp only [c, ψ]
    split_ifs with hm
    · exact hx_box ⟨m.1, by omega⟩
    · exact hy_box ⟨m.1 - 1, by omega⟩
  have hinj : Set.InjOn ψ ((B ×ˢ B).filter (fun p ↦ latticeCompat k u p.1 p.2)) := by
    intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hψ
    simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> dsimp only
    · by_cases hi : i.1 ≤ k.1
      · simpa [ψ, hi] using congrFun hψ ⟨i.1, by omega⟩
      · have hik : k.1 < i.1 := by omega
        rw [hp₁.2.2 i hik, hp₂.2.2 i hik]
    · by_cases hi : i.1 < k.1
      · rw [hp₁.2.1 i hi, hp₂.2.1 i hi]
      · have hnot : ¬ i.1 + 1 ≤ k.1 := by omega
        simpa [ψ, hnot] using congrFun hψ ⟨i.1 + 1, by omega⟩
  rw [← card_latticeBox (d + 1) c R]
  exact Finset.card_le_card_of_injOn ψ hmaps hinj

private lemma pairwise_step_sum_le_edge_sum {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → ℤ) → ℝ)
    (x₀ : Fin d → ℤ) {r : ℝ} (hr : 1 ≤ r) :
    let hstd := isStandardWeightedGraph_latticeWeight hd
    let B := (hstd.finite_closedBall x₀ r).toFinset
    let B₂ := (hstd.finite_closedBall x₀ (2 * r)).toFinset
    ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 ≤
      (2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) * r ^ (d + 2) *
        ∑ u ∈ B₂, ∑ v ∈ B₂, (f u - f v) ^ 2 * latticeWeight d u v := by
  classical
  intro hstd B B₂
  let R := Nat.floor r
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  let edgeTerm (k : Fin d) (u : Fin d → ℤ) : ℝ :=
    if Function.update u k (u k + 1) ∈ B₂ then
      (f u - f (Function.update u k (u k + 1))) ^ 2
    else 0
  have hpair_bound : ∀ x ∈ B, ∀ y ∈ B,
      (f x - f y) ^ 2 ≤ (d : ℝ) * (2 * r) *
        ∑ k : Fin d, ∑ u ∈ B₂, if latticeCompat k u x y then edgeTerm k u else 0 := by
    intro x hx y hy
    have hx_ball : x ∈ closedBall (latticeWeight d) x₀ r :=
      (hstd.finite_closedBall x₀ r).mem_toFinset.mp hx
    have hy_ball : y ∈ closedBall (latticeWeight d) x₀ r :=
      (hstd.finite_closedBall x₀ r).mem_toFinset.mp hy
    have hk_bound : ∀ k : Fin d,
        (f (coordHybrid x y k.1) - f (coordHybrid x y (k.1 + 1))) ^ 2 ≤
          (2 * r) * ∑ u ∈ B₂, if latticeCompat k u x y then edgeTerm k u else 0 := fun k ↦ by
      let base := coordHybrid x y k.1
      let g : ℤ → ℝ := fun z ↦ f (Function.update base k z)
      have hgx : g (x k) = f (coordHybrid x y k.1) := by
        dsimp [g, base]
        have hbk : base k = x k := by simp [base, coordHybrid]
        rw [← hbk, Function.update_eq_self]
      have hgy : g (y k) = f (coordHybrid x y (k.1 + 1)) := by
        dsimp [g, base]; rw [update_coordHybrid_eq_succ]
      have h1d := sq_sub_le_natAbs_mul_sum_Ico g (x k) (y k)
      rw [hgx, hgy] at h1d
      have hdist_xy : ((x k - y k).natAbs : ℝ) ≤ 2 * r := by
        have htri := graphDist_triangle hstd.connected x x₀ y
        rw [graphDist_comm _ x x₀] at htri
        have hk_le : (x k - y k).natAbs ≤ graphDist (latticeWeight d) x y := by
          rw [graphDist_latticeWeight]
          exact Finset.single_le_sum (f := fun j ↦ (x j - y j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        have hcast : ((x k - y k).natAbs : ℝ) ≤
            (graphDist (latticeWeight d) x₀ x : ℝ) + (graphDist (latticeWeight d) x₀ y : ℝ) := by
          exact_mod_cast le_trans hk_le htri
        linarith [(mem_closedBall_iff _ x₀ x r).mp hx_ball,
          (mem_closedBall_iff _ x₀ y r).mp hy_ball]
      have hsum_Ico :
          ∑ z ∈ Finset.Ico (min (x k) (y k)) (max (x k) (y k)), (g z - g (z + 1)) ^ 2 ≤
            ∑ u ∈ B₂, if latticeCompat k u x y then edgeTerm k u else 0 := by
        let φ : ℤ → (Fin d → ℤ) := fun z ↦ Function.update base k z
        have hφ_inj : Set.InjOn φ (Finset.Ico (min (x k) (y k)) (max (x k) (y k))) :=
          fun _ _ _ _ h ↦ by simpa [φ, Function.update_self] using congrFun h k
        have hmap : ∑ z ∈ Finset.Ico (min (x k) (y k)) (max (x k) (y k)), (g z - g (z + 1)) ^ 2 =
            ∑ u ∈ (Finset.Ico (min (x k) (y k)) (max (x k) (y k))).image φ,
              (if latticeCompat k u x y then edgeTerm k u else 0) := by
          rw [Finset.sum_image hφ_inj]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [Finset.mem_Ico] at hz
          have hv_eq : Function.update (φ z) k ((φ z) k + 1) = Function.update base k (z + 1) := by
            simp [φ]
          have hv_mem : Function.update (φ z) k ((φ z) k + 1) ∈ B₂ := by
            rw [hv_eq, Set.Finite.mem_toFinset]
            exact update_coordHybrid_mem_closedBall_two_mul hx_ball hy_ball k (by omega) (by omega)
          have hcomp : latticeCompat k (φ z) x y := by
            refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
            · have hik : i ≠ k := fun h ↦ by subst h; omega
              simp [φ, base, coordHybrid, Function.update_of_ne hik, hi]
            · have hik : i ≠ k := fun h ↦ by subst h; omega
              have hnot : ¬ i.1 < k.1 := by omega
              simp [φ, base, coordHybrid, Function.update_of_ne hik, hnot]
          rw [ite_eq_left hcomp]; dsimp only [edgeTerm]; rw [ite_eq_left hv_mem, hv_eq]
        have hsub : (Finset.Ico (min (x k) (y k)) (max (x k) (y k))).image φ ⊆ B₂ := fun u hu ↦ by
          rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
          rw [Finset.mem_Ico] at hz; rw [Set.Finite.mem_toFinset]
          exact update_coordHybrid_mem_closedBall_two_mul hx_ball hy_ball k hz.1 (by omega)
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ by
          split_ifs with h1 <;> [skip; exact le_rfl]
          dsimp [edgeTerm]; split_ifs <;> positivity
      exact le_trans h1d (mul_le_mul hdist_xy hsum_Ico
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    calc (f x - f y) ^ 2
        ≤ (d : ℝ) * ∑ k : Fin d, (f (coordHybrid x y k.1) - f (coordHybrid x y (k.1 + 1))) ^ 2 :=
          sq_sub_le_coordHybrid_sum f x y
      _ ≤ (d : ℝ) * ∑ k : Fin d,
            ((2 * r) * ∑ u ∈ B₂, if latticeCompat k u x y then edgeTerm k u else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_bound k) (Nat.cast_nonneg d)
      _ = (d : ℝ) * (2 * r) *
            ∑ k : Fin d, ∑ u ∈ B₂, if latticeCompat k u x y then edgeTerm k u else 0 := by
          rw [← Finset.mul_sum]; ring
  have hunit_edges : ∀ u ∈ B₂,
      ∑ k : Fin d, edgeTerm k u ≤ ∑ v ∈ B₂, (f u - f v) ^ 2 * latticeWeight d u v := by
    intro u _
    let step : Fin d ↪ (Fin d → ℤ) := ⟨fun k ↦ Function.update u k (u k + 1), fun k₁ k₂ h ↦ by
      dsimp only at h; by_contra hne
      have hk := congrFun h k₁
      rw [Function.update_self, Function.update_of_ne hne] at hk; omega⟩
    let K := (Finset.univ : Finset (Fin d)).filter (fun k ↦ step k ∈ B₂)
    have hfilter : ∑ k : Fin d, edgeTerm k u =
        ∑ k ∈ K, (f u - f (step k)) ^ 2 * latticeWeight d u (step k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (if Function.update u k (u k + 1) ∈ B₂ then
          (f u - f (Function.update u k (u k + 1))) ^ 2 else 0) =
        if Function.update u k (u k + 1) ∈ B₂ then
          (f u - f (Function.update u k (u k + 1))) ^ 2 *
            latticeWeight d u (Function.update u k (u k + 1)) else 0
      split_ifs with hk
      · have hle1 : latticeSqDist d u (Function.update u k (u k + 1)) ≤ 1 :=
          (latticeSqDist_le_one_iff d _ _).mpr (Or.inr ⟨k, true, by simp⟩)
        rw [latticeWeight_def, ite_eq_left hle1, mul_one]
      · rfl
    have hsub : K.map step ⊆ B₂ := fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
    rw [hfilter, ← Finset.sum_map K step (fun v ↦ (f u - f v) ^ 2 * latticeWeight d u v)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦
      mul_nonneg (sq_nonneg _) (hstd.isWeightedGraph.nonneg u v)
  have h2R1 : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * r := by push_cast; linarith [Nat.floor_le hr0]
  have hcong_real : ∀ (k : Fin d) (u : Fin d → ℤ),
      (((B ×ˢ B).filter (fun p ↦ latticeCompat k u p.1 p.2)).card : ℝ) ≤ (3 * r) ^ (d + 1) :=
    fun k u ↦ calc (((B ×ˢ B).filter (fun p ↦ latticeCompat k u p.1 p.2)).card : ℝ)
        ≤ (((2 * R + 1) ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast latticeCompat_card_le hd x₀ r k u
      _ = ((2 * R + 1 : ℕ) : ℝ) ^ (d + 1) := by push_cast; rfl
      _ ≤ (3 * r) ^ (d + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) h2R1 (d + 1)
  have hswap : ∑ x ∈ B, ∑ y ∈ B,
      (∑ k : Fin d, ∑ u ∈ B₂, if latticeCompat k u x y then edgeTerm k u else 0) =
      ∑ u ∈ B₂, ∑ k : Fin d,
        (((B ×ˢ B).filter (fun p ↦ latticeCompat k u p.1 p.2)).card : ℝ) * edgeTerm k u := by
    rw [← Finset.sum_product', Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := B ×ˢ B)]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2
      ≤ ∑ x ∈ B, ∑ y ∈ B, ((d : ℝ) * (2 * r) *
          ∑ k : Fin d, ∑ u ∈ B₂, if latticeCompat k u x y then edgeTerm k u else 0) :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpair_bound x hx y hy
    _ = (d : ℝ) * (2 * r) * ∑ u ∈ B₂, ∑ k : Fin d,
          (((B ×ˢ B).filter (fun p ↦ latticeCompat k u p.1 p.2)).card : ℝ) * edgeTerm k u := by
        simp_rw [← Finset.mul_sum]; rw [hswap]
    _ ≤ (d : ℝ) * (2 * r) * ∑ u ∈ B₂, ∑ k : Fin d, (3 * r) ^ (d + 1) * edgeTerm k u := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hcong_real k u) ?_)
          (by positivity)
        dsimp [edgeTerm]; split_ifs <;> positivity
    _ = (2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) * r ^ (d + 2) * ∑ u ∈ B₂, ∑ k : Fin d, edgeTerm k u := by
        simp_rw [← Finset.mul_sum]; rw [mul_pow 3 r (d + 1)]; ring
    _ ≤ (2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) * r ^ (d + 2) *
          ∑ u ∈ B₂, ∑ v ∈ B₂, (f u - f v) ^ 2 * latticeWeight d u v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ hunit_edges u hu) (by positivity)

/-- For every $d \ge 1$, the $d$-dimensional lazy integer lattice
$(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ satisfies the scale-invariant discrete $L^2$ Poincaré
inequality $\mathrm{PI}(2)$ with dilation factor $C' = 2$. -/
theorem hasPoincareInequality_latticeWeight {d : ℕ} (hd : 1 ≤ d) :
    HasPoincareInequality (latticeWeight d) 2 := by
  have hstd := isStandardWeightedGraph_latticeWeight hd
  have hμ := hstd.isWeightedGraph
  rw [hasPoincareInequality_iff_finset hμ hstd.hasControlledWeights hstd.connected]
  let C_P : ℝ := (2 * (d : ℝ) + 1) * (d : ℝ) ^ (d + 1) * (3 : ℝ) ^ (d + 1)
  refine ⟨C_P, 2, by positivity, by norm_num, fun f x₀ r hr ↦ ?_⟩
  let hfin_r := finite_closedBall hμ hstd.hasControlledWeights hstd.connected x₀ r
  let hfin_2r := finite_closedBall hμ hstd.hasControlledWeights hstd.connected x₀ (2 * r)
  rw [sum_sq_sub_ballAvg_eq_pairwise hμ f hr.le hfin_r, Real.rpow_two]
  by_cases hr1 : 1 ≤ r
  · have hV_lo := volumeBall_latticeWeight_ge hd x₀ hr.le
    have hV_inv : (2 * volumeBall (latticeWeight d) x₀ r)⁻¹ ≤
        (2 * (((2 * (d : ℝ) + 1) / (d : ℝ) ^ d) * r ^ d))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hV_lo (by norm_num))
    have hvw_factor : ∑ x ∈ hfin_r.toFinset, ∑ y ∈ hfin_r.toFinset,
          (f x - f y) ^ 2 * (vertexWeight (latticeWeight d) x * vertexWeight (latticeWeight d) y) =
        (2 * (d : ℝ) + 1) ^ 2 *
          ∑ x ∈ hfin_r.toFinset, ∑ y ∈ hfin_r.toFinset, (f x - f y) ^ 2 := by
      simp_rw [vertexWeight_latticeWeight, ← sq, mul_comm _ ((2 * (d : ℝ) + 1) ^ 2),
        ← Finset.mul_sum]
    have hstep := pairwise_step_sum_le_edge_sum hd f x₀ hr1
    rw [hvw_factor]
    calc (2 * volumeBall (latticeWeight d) x₀ r)⁻¹ *
          ((2 * (d : ℝ) + 1) ^ 2 * ∑ x ∈ hfin_r.toFinset, ∑ y ∈ hfin_r.toFinset, (f x - f y) ^ 2)
        ≤ (2 * (((2 * (d : ℝ) + 1) / (d : ℝ) ^ d) * r ^ d))⁻¹ *
            ((2 * (d : ℝ) + 1) ^ 2 *
              ((2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) * r ^ (d + 2) *
                ∑ u ∈ hfin_2r.toFinset, ∑ v ∈ hfin_2r.toFinset,
                  (f u - f v) ^ 2 * latticeWeight d u v)) :=
          mul_le_mul hV_inv (mul_le_mul_of_nonneg_left hstep (by positivity))
            (by positivity) (by positivity)
      _ = C_P * r ^ 2 *
            ∑ u ∈ hfin_2r.toFinset, ∑ v ∈ hfin_2r.toFinset,
              (f u - f v) ^ 2 * latticeWeight d u v := by
          dsimp only [C_P]
          have hd_ne : (d : ℝ) ^ d ≠ 0 := by positivity
          have h2d1_ne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
          have hrd_ne : r ^ d ≠ 0 := by positivity
          rw [pow_add r d 2, pow_succ (d : ℝ) d]; field_simp
  · push Not at hr1
    have hmem_eq : ∀ z ∈ hfin_r.toFinset, z = x₀ := fun z hz ↦ by
      have hdz : (graphDist (latticeWeight d) x₀ z : ℝ) < 1 :=
        lt_of_le_of_lt ((mem_closedBall_iff _ x₀ z r).mp (hfin_r.mem_toFinset.mp hz)) hr1
      have h0 : graphDist (latticeWeight d) x₀ z = 0 :=
        Nat.lt_one_iff.mp (by exact_mod_cast hdz)
      exact ((graphDist_eq_zero_iff hstd.connected).mp h0).symm
    have hzero_lhs : ∑ x ∈ hfin_r.toFinset, ∑ y ∈ hfin_r.toFinset,
        (f x - f y) ^ 2 * (vertexWeight (latticeWeight d) x * vertexWeight (latticeWeight d) y) =
        0 := Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
      rw [hmem_eq x hx, hmem_eq y hy]; simp
    rw [hzero_lhs, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg u v))

end LatticePoincare

/-! ### Section 5: Pólya's Transience Dichotomy on $(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ -/

section LatticePolyaDichotomy

private lemma markovKernel_latticeWeight_eq {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → ℤ) :
    markovKernel (latticeWeight d) x y =
      ((2 * (d : ℝ)) / (2 * (d : ℝ) + 1)) * ((latticeWalk d x {y}).toReal) +
        (1 / (2 * (d : ℝ) + 1)) * (if x = y then 1 else 0) := by
  classical
  have : NeZero d := ⟨by omega⟩
  rw [markovKernel_def, vertexWeight_latticeWeight, latticeWeight_def]
  have hsq : latticeSqDist d x y ≤ 1 ↔ x = y ∨ ∃ (i : Fin d) (s : Bool),
      y = Function.update x i (x i + if s then 1 else -1) := by
    rw [latticeSqDist_le_one_iff, eq_comm]
  have hwalk0 : ¬ (∃ (i : Fin d) (s : Bool),
      y = Function.update x i (x i + if s then 1 else -1)) →
      latticeWalk d x {y} = 0 := fun hno ↦ by
    rw [latticeWalk_apply_eq_sum, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have h0 : (∑ i : Fin d, (MeasureTheory.Measure.dirac (x + Pi.single i 1) +
        MeasureTheory.Measure.dirac (x - Pi.single i 1)) :
        MeasureTheory.Measure (Fin d → ℤ)) {y} = 0 := by
      refine Finset.sum_induction _ (fun μ : MeasureTheory.Measure (Fin d → ℤ) ↦ μ {y} = 0)
        (fun a b ha hb ↦ by simp [ha, hb]) (by simp) fun i _ ↦ ?_
      have hp : x + Pi.single i 1 ≠ y := fun h ↦ hno ⟨i, true, by
        rw [← h]; ext j; by_cases hj : j = i <;> simp [hj]⟩
      have hm : x - Pi.single i 1 ≠ y := fun h ↦ hno ⟨i, false, by
        rw [← h]; ext j; by_cases hj : j = i <;> simp [hj, sub_eq_add_neg]⟩
      simp [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton y), hp, hm]
    rw [h0, mul_zero]
  by_cases hxy : x = y
  · subst hxy
    have hno : ¬ ∃ (i : Fin d) (s : Bool),
        x = Function.update x i (x i + if s then 1 else -1) := by
      rintro ⟨i, s, h⟩; have hi := congrFun h i
      rw [Function.update_self] at hi; cases s <;> simp at hi
    simp [hwalk0 hno]
  · by_cases hnbr : ∃ (i : Fin d) (s : Bool),
        y = Function.update x i (x i + if s then 1 else -1)
    · rcases hnbr with ⟨i, s, rfl⟩
      have hy_eq : Function.update x i (x i + if s then (1 : ℤ) else -1) =
          x + latticeSignedBasis d (i, s) := by
        ext j; by_cases hj : j = i <;> simp [hj]
      have hle : latticeSqDist d x (x + latticeSignedBasis d (i, s)) ≤ 1 := by
        rw [← hy_eq]; exact hsq.mpr (Or.inr ⟨i, s, rfl⟩)
      have hne : x ≠ x + latticeSignedBasis d (i, s) := fun h ↦ by
        have h0 := congrFun h i
        simp [latticeSignedBasis_apply] at h0; cases s <;> simp at h0
      rw [hy_eq, ite_eq_left hle, latticeWalk_apply_add_signedBasis,
        ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
        ite_eq_right (fun h ↦ absurd h hne), mul_zero, add_zero]
      field_simp
    · have hle : ¬ latticeSqDist d x y ≤ 1 := by
        rw [hsq]; rintro (rfl | h) <;> [exact hxy rfl; exact hnbr h]
      simp [ite_eq_right (fun h ↦ absurd h hle), hwalk0 hnbr, ite_eq_right (fun h ↦ absurd h hxy)]

private lemma markovKernelPow_latticeWeight_eq_binomial {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n : ℕ) (x y : Fin d → ℤ),
      markovKernelPow (latticeWeight d) n x y =
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * ((2 * (d : ℝ)) / (2 * (d : ℝ) + 1)) ^ m *
            (1 / (2 * (d : ℝ) + 1)) ^ (n - m) *
            ((latticeWalk d ^ m) x {y}).toReal := by
  classical
  have : NeZero d := ⟨by omega⟩
  set q : ℝ := (2 * (d : ℝ)) / (2 * (d : ℝ) + 1)
  set p : ℝ := 1 / (2 * (d : ℝ) + 1)
  intro n; induction n with
  | zero =>
    intro x y
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      pow_zero, Nat.sub_self, mul_one, one_mul, _root_.ProbabilityTheory.Kernel.one_def,
      _root_.ProbabilityTheory.Kernel.id_apply,
      MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Set.indicator_of_notMem (fun h ↦ hxy (Set.mem_singleton_iff.mp h)),
        ENNReal.toReal_zero, markovKernelPow_zero_of_ne _ hxy]
  | succ n ih =>
    intro x y
    have hstep_walk (m : ℕ) :
        ∑' z : Fin d → ℤ, ((latticeWalk d ^ m) x {z}).toReal *
            ((latticeWalk d z {y}).toReal) =
          ((latticeWalk d ^ (m + 1)) x {y}).toReal := by
      have hpow : (latticeWalk d ^ (m + 1)) x {y} =
          ∑' z : Fin d → ℤ, (latticeWalk d ^ m) x {z} *
            latticeWalk d z {y} := by
        rw [_root_.ProbabilityTheory.Kernel.pow_succ_apply_eq_lintegral _ m x
          (measurableSet_singleton y), MeasureTheory.lintegral_countable']
        exact tsum_congr fun z ↦ mul_comm _ _
      rw [hpow, ENNReal.tsum_toReal_eq fun z ↦ ENNReal.mul_ne_top
        (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)]
      exact tsum_congr fun z ↦ ENNReal.toReal_mul.symm
    have hS_fin : {z : Fin d → ℤ | markovKernel (latticeWeight d) z y ≠ 0}.Finite :=
      (latticeClosedNbhd d y).finite_toSet.subset fun z hz ↦ by
        rw [Finset.mem_coe, mem_latticeClosedNbhd_iff, latticeSqDist_comm]; by_contra hnot
        exact hz (by rw [markovKernel_def, latticeWeight_def,
          ite_eq_right (fun h ↦ absurd h hnot), zero_div])
    let S := hS_fin.toFinset
    have hS0 : ∀ z ∉ S, markovKernel (latticeWeight d) z y = 0 := fun z hz ↦ by
      by_contra hne; exact hz (hS_fin.mem_toFinset.mpr hne)
    rw [markovKernelPow_succ, tsum_eq_sum (s := S) (fun z hz ↦ by rw [hS0 z hz, mul_zero])]
    simp_rw [ih, markovKernel_latticeWeight_eq hd]
    have hsum_comm : ∀ z ∈ S,
        (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * q ^ m * p ^ (n - m) *
            ((latticeWalk d ^ m) x {z}).toReal) *
          (q * (latticeWalk d z {y}).toReal + p * (if z = y then 1 else 0)) =
        ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * q ^ (m + 1) * p ^ (n - m) *
              (((latticeWalk d ^ m) x {z}).toReal *
                (latticeWalk d z {y}).toReal) +
            (n.choose m : ℝ) * q ^ m * p ^ (n + 1 - m) *
              (((latticeWalk d ^ m) x {z}).toReal *
                (if z = y then 1 else 0))) := fun z _ ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show n + 1 - m = (n - m) + 1 by omega, pow_succ q m, pow_succ p (n - m)]; ring
    rw [Finset.sum_congr rfl hsum_comm, Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
    have hterm1 : ∀ m ∈ Finset.range (n + 1),
        ∑ z ∈ S, (n.choose m : ℝ) * q ^ (m + 1) * p ^ (n - m) *
            (((latticeWalk d ^ m) x {z}).toReal *
              (latticeWalk d z {y}).toReal) =
          (n.choose m : ℝ) * q ^ (m + 1) * p ^ (n - m) *
            ((latticeWalk d ^ (m + 1)) x {y}).toReal := fun m _ ↦ by
      rw [← Finset.mul_sum]; congr 1
      have hz0 : ∀ z ∉ S, ((latticeWalk d ^ m) x {z}).toReal *
          (latticeWalk d z {y}).toReal = 0 := fun z hz ↦ by
        have h1 := hS0 z hz; rw [markovKernel_latticeWeight_eq hd] at h1
        have hq_pos : 0 < q := by dsimp [q]; positivity
        have hp_nn : 0 ≤ p * (if z = y then (1 : ℝ) else 0) := by dsimp [p]; positivity
        have hw_nn : 0 ≤ (latticeWalk d z {y}).toReal := ENNReal.toReal_nonneg
        have hq0 : q * (latticeWalk d z {y}).toReal = 0 := by nlinarith
        rw [(mul_eq_zero.mp hq0).resolve_left hq_pos.ne', mul_zero]
      rw [← hstep_walk m, tsum_eq_sum (s := S) (fun z hz ↦ hz0 z hz)]
    have hterm2 : ∀ m ∈ Finset.range (n + 1),
        ∑ z ∈ S, (n.choose m : ℝ) * q ^ m * p ^ (n + 1 - m) *
            (((latticeWalk d ^ m) x {z}).toReal * (if z = y then 1 else 0)) =
          (n.choose m : ℝ) * q ^ m * p ^ (n + 1 - m) *
            ((latticeWalk d ^ m) x {y}).toReal := fun m _ ↦ by
      rw [← Finset.mul_sum]; congr 1
      have hyS : y ∈ S := hS_fin.mem_toFinset.mpr (by
        change markovKernel (latticeWeight d) y y ≠ 0
        rw [markovKernel_def, latticeWeight_self, vertexWeight_latticeWeight]; positivity)
      rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy]) (fun hy ↦ absurd hyS hy)]; simp
    rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2]
    let f₁ : ℕ → ℝ := fun k ↦ (n.choose (k - 1) : ℝ) * q ^ k * p ^ (n + 1 - k) *
      ((latticeWalk d ^ k) x {y}).toReal
    let f₂ : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * q ^ k * p ^ (n + 1 - k) *
      ((latticeWalk d ^ k) x {y}).toReal
    have hshift1 : (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * q ^ (m + 1) * p ^ (n - m) *
          ((latticeWalk d ^ (m + 1)) x {y}).toReal) =
        ∑ m ∈ Finset.range (n + 1), f₁ (m + 1) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp [f₁]; simp only [Nat.succ_sub_succ_eq_sub]
    rw [hshift1, show (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * q ^ m * p ^ (n + 1 - m) *
        ((latticeWalk d ^ m) x {y}).toReal) =
        ∑ m ∈ Finset.range (n + 1), f₂ m from rfl,
      Finset.sum_range_succ _ n, Finset.sum_range_succ' f₂ n,
      Finset.sum_range_succ (fun k ↦ ((n + 1).choose k : ℝ) * q ^ k * p ^ (n + 1 - k) *
        ((latticeWalk d ^ k) x {y}).toReal) (n + 1),
      Finset.sum_range_succ' (fun k ↦ ((n + 1).choose k : ℝ) * q ^ k * p ^ (n + 1 - k) *
        ((latticeWalk d ^ k) x {y}).toReal) n]
    rw [show (∑ k ∈ Finset.range n, f₁ (k + 1)) + f₁ (n + 1) +
        ((∑ k ∈ Finset.range n, f₂ (k + 1)) + f₂ 0) =
        ((∑ k ∈ Finset.range n, (f₁ (k + 1) + f₂ (k + 1))) + f₂ 0) + f₁ (n + 1) by
      rw [Finset.sum_add_distrib]; ring]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [f₁, f₂]; rw [Nat.choose_succ_succ' n k, Nat.cast_add]; ring
      · dsimp [f₂]; simp
    · dsimp [f₁]; simp

private lemma tsum_markovKernelPow_latticeWeight_eq {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → ℤ) :
    Summable (fun n : ℕ ↦ markovKernelPow (latticeWeight d) n x y) ↔
      Summable (fun m : ℕ ↦ ((latticeWalk d ^ m) x {y}).toReal) := by
  have : NeZero d := ⟨by omega⟩
  have hstd := isStandardWeightedGraph_latticeWeight hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let q : ℝ := (2 * (d : ℝ)) / (2 * (d : ℝ) + 1)
  let p : ℝ := 1 / (2 * (d : ℝ) + 1)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt1 : p < 1 := by dsimp [p]; rw [div_lt_one (by positivity)]; linarith
  have h1p : 1 - p = q := by dsimp [p, q]; field_simp; ring
  let a : ℕ → ℝ := fun m ↦ ((latticeWalk d ^ m) x {y}).toReal
  have ha_nn : ∀ m, 0 ≤ a m := fun _ ↦ ENNReal.toReal_nonneg
  have hmk_nn : ∀ k, 0 ≤ markovKernelPow (latticeWeight d) k x y :=
    fun k ↦ markovKernelPow_nonneg hstd.isWeightedGraph k x y
  let term : ℕ × ℕ → ℝ := fun z ↦ ((z.1 + z.2).choose z.2 : ℝ) * q ^ z.2 * p ^ z.1 * a z.2
  have hterm_nn : ∀ z : ℕ × ℕ, 0 ≤ term z := fun z ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_pos.le _))
      (pow_nonneg hp_pos.le _)) (ha_nn z.2)
  have hdiag (n : ℕ) :
      markovKernelPow (latticeWeight d) n x y = ∑ m ∈ Finset.range (n + 1), term (n - m, m) := by
    rw [markovKernelPow_latticeWeight_eq_binomial hd n x y]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    dsimp [term]; rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  let emb (k : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun m ↦ (k - m, m), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  let diagSet (M : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.range M).biUnion fun k ↦ (Finset.range (k + 1)).map (emb k)
  have hdiag_sum (M : ℕ) :
      ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range (k + 1), term (k - m, m) =
        ∑ z ∈ diagSet M, term z := by
    dsimp only [diagSet]; rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_map]; rfl
    · refine fun k₁ _ k₂ _ hk ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hk ?_
      rcases Finset.mem_map.mp hz₁ with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_map.mp hz₂ with ⟨m₂, hm₂, h₂⟩
      have hm₁' := Finset.mem_range.mp hm₁; have hm₂' := Finset.mem_range.mp hm₂
      have heq := congrArg (fun u : ℕ × ℕ ↦ u.1 + u.2) h₂
      change (k₂ - m₂) + m₂ = (k₁ - m₁) + m₁ at heq; omega
  have hcol_summ (m : ℕ) : Summable (fun j : ℕ ↦ term (j, m)) :=
    ((summable_choose_mul_geometric_of_norm_lt_one m
      (by rw [Real.norm_of_nonneg hp_pos.le]; exact hp_lt1 : ‖p‖ < 1)).mul_left
        (q ^ m * a m)).congr fun j ↦ by dsimp [term]; ring
  have hcol_tsum (m : ℕ) : ∑' j : ℕ, term (j, m) = (1 / q) * a m := by
    have hgeom := tsum_choose_mul_geometric_of_norm_lt_one m
      (by rw [Real.norm_of_nonneg hp_pos.le]; exact hp_lt1 : ‖p‖ < 1)
    rw [show (fun j : ℕ ↦ term (j, m)) =
      fun j : ℕ ↦ (q ^ m * a m) * (((j + m).choose m : ℝ) * p ^ j) by ext j; dsimp [term]; ring,
      tsum_mul_left, hgeom, h1p, pow_succ']; field_simp
  constructor
  · intro hsumm
    refine summable_of_sum_range_le (c := q * ∑' k : ℕ, markovKernelPow (latticeWeight d) k x y)
        ha_nn fun N ↦ ?_
    have hsum_anti (J : ℕ) : ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range J, term (j, m) ≤
        ∑ k ∈ Finset.range (N + J), markovKernelPow (latticeWeight d) k x y := by
      rw [Finset.sum_comm, ← Finset.sum_product']
      have hle_sigma : ∑ z ∈ Finset.range J ×ˢ Finset.range N, term z ≤
          ∑ k ∈ Finset.range (N + J), ∑ m ∈ Finset.range (k + 1), term (k - m, m) := by
        rw [hdiag_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨j, m⟩ hzm ↦ ?_) (fun z _ _ ↦ hterm_nn z)
        simp only [Finset.mem_product, Finset.mem_range] at hzm
        simp only [diagSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
        refine ⟨j + m, by omega, m, by omega, ?_⟩
        change (j + m - m, m) = (j, m); simp
      exact hle_sigma.trans_eq (Finset.sum_congr rfl fun k _ ↦ (hdiag k).symm)
    have hlim_le : ∑ m ∈ Finset.range N, ∑' j : ℕ, term (j, m) ≤
        ∑' k : ℕ, markovKernelPow (latticeWeight d) k x y :=
      le_of_tendsto (tendsto_finsetSum _ fun m _ ↦ (hcol_summ m).hasSum.tendsto_sum_nat) <|
        Filter.Eventually.of_forall fun J ↦
          (hsum_anti J).trans (hsumm.sum_le_tsum _ fun k _ ↦ hmk_nn k)
    have hq_mul : (1 / q) * ∑ m ∈ Finset.range N, a m ≤
        ∑' k : ℕ, markovKernelPow (latticeWeight d) k x y := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun m _ ↦ (hcol_tsum m).symm).le.trans hlim_le
    calc ∑ m ∈ Finset.range N, a m = q * ((1 / q) * ∑ m ∈ Finset.range N, a m) := by field_simp
      _ ≤ q * ∑' k : ℕ, markovKernelPow (latticeWeight d) k x y :=
          mul_le_mul_of_nonneg_left hq_mul hq_pos.le
  · intro hsumm
    refine summable_of_sum_range_le (c := (1 / q) * ∑' m : ℕ, a m) hmk_nn fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, markovKernelPow (latticeWeight d) k x y
        = ∑ z ∈ diagSet N, term z := by
          rw [← hdiag_sum]; exact Finset.sum_congr rfl fun k _ ↦ hdiag k
      _ ≤ ∑ z ∈ Finset.range N ×ˢ Finset.range N, term z :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hzm ↦ by
            simp only [diagSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map] at hzm
            rcases hzm with ⟨k, hk, m', hm', rfl⟩
            change (k - m', m') ∈ Finset.range N ×ˢ Finset.range N
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩) (fun z _ _ ↦ hterm_nn z)
      _ ≤ ∑ m ∈ Finset.range N, ∑' j : ℕ, term (j, m) := by
          rw [Finset.sum_product_right]
          exact Finset.sum_le_sum fun m _ ↦ (hcol_summ m).sum_le_tsum _ fun j _ ↦ hterm_nn (j, m)
      _ ≤ (1 / q) * ∑' m : ℕ, a m := by
          rw [Finset.sum_congr rfl fun m _ ↦ hcol_tsum m, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum _ fun m _ ↦ ha_nn m) (by positivity)

/-- **Pólya's Dimension Theorem** for the lazy integer lattice
$(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$: for every $d \ge 1$,
$(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ is transient if and only if $d \ge 3$. -/
theorem isTransient_latticeWeight_iff {d : ℕ} (hd : 1 ≤ d) :
    IsTransient (latticeWeight d) ↔ 3 ≤ d := by
  have : NeZero d := ⟨by omega⟩
  have hstd := isStandardWeightedGraph_latticeWeight hd
  have h00 : Summable (fun n : ℕ ↦ heatKernel (latticeWeight d) 0 0 n) ↔
      Summable (fun n : ℕ ↦ markovKernelPow (latticeWeight d) n 0 0) := by
    have heq : (fun n : ℕ ↦ heatKernel (latticeWeight d) 0 0 n) =
        fun n ↦ (2 * (d : ℝ) + 1)⁻¹ * markovKernelPow (latticeWeight d) n 0 0 := by
      ext n; rw [heatKernel_def, vertexWeight_latticeWeight, div_eq_inv_mul]
    rw [heq, summable_mul_left_iff (by positivity)]
  constructor
  · intro htrans
    have h0 : Summable (fun n : ℕ ↦ heatKernel (latticeWeight d) 0 0 n) :=
      (isTransient_iff _).mp htrans 0 0
    rw [h00, tsum_markovKernelPow_latticeWeight_eq hd 0 0] at h0
    have henn : ∑' m : ℕ, (latticeWalk d ^ m) 0 {0} < ⊤ := by
      have heq_ofReal : (fun m : ℕ ↦ (latticeWalk d ^ m) 0 {0}) =
          fun m ↦ ENNReal.ofReal ((latticeWalk d ^ m) 0 {0}).toReal :=
        funext fun _ ↦ (ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)).symm
      rw [heq_ofReal, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) h0]
      exact ENNReal.ofReal_lt_top
    exact (latticeWalk_tsum_pow_apply_self_lt_top_iff d 0).mp henn
  · intro hd3
    refine (isTransient_iff_exists hstd).mp ⟨0, 0, ?_⟩
    rw [h00, tsum_markovKernelPow_latticeWeight_eq hd 0 0]
    exact ENNReal.summable_toReal
      ((latticeWalk_tsum_pow_apply_self_lt_top_iff d 0).mpr hd3).ne

/-- The one-dimensional lattice $(\mathbb{Z}^1, \mu_{\mathrm{lat}, 1})$ is recurrent (not
transient). -/
theorem not_isTransient_latticeWeight_one : ¬ IsTransient (latticeWeight 1) := by
  rw [isTransient_latticeWeight_iff (by norm_num)]; omega

/-- The two-dimensional lattice $(\mathbb{Z}^2, \mu_{\mathrm{lat}, 2})$ is recurrent (not
transient). -/
theorem not_isTransient_latticeWeight_two : ¬ IsTransient (latticeWeight 2) := by
  rw [isTransient_latticeWeight_iff (by norm_num)]; omega

/-- Every lazy integer lattice $(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ of dimension $d \ge 3$ is
transient. -/
theorem isTransient_latticeWeight_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    IsTransient (latticeWeight d) :=
  (isTransient_latticeWeight_iff (by omega)).mpr hd

/-- The one-dimensional lazy integer lattice $(\mathbb{Z}, \text{lazyIntWeight})$ is recurrent (not
transient). -/
theorem not_isTransient_lazyIntWeight : ¬ IsTransient lazyIntWeight := by
  let e : (Fin 1 → ℤ) ≃ ℤ :=
    ⟨fun x ↦ x 0, fun z _ ↦ z, fun x ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  have he_weight (x y : Fin 1 → ℤ) : lazyIntWeight (e x) (e y) = latticeWeight 1 x y := by
    rw [lazyIntWeight_def, latticeWeight_def, latticeSqDist_def, Fin.sum_univ_one]
    have habs : |x 0 - y 0| ≤ 1 ↔ (x 0 - y 0).natAbs ^ 2 ≤ 1 := by
      have h1 : |x 0 - y 0| ≤ 1 ↔ (x 0 - y 0).natAbs ≤ 1 := by
        rw [← Int.natCast_natAbs (x 0 - y 0)]; exact_mod_cast Iff.rfl
      have h2 : (x 0 - y 0).natAbs ≤ 1 ↔ (x 0 - y 0).natAbs ^ 2 ≤ 1 := by
        rcases (x 0 - y 0).natAbs with _ | _ | k <;> simp
      exact h1.trans h2
    simp [e, habs]
  have he_vw (x : Fin 1 → ℤ) :
      vertexWeight lazyIntWeight (e x) = vertexWeight (latticeWeight 1) x := by
    rw [vertexWeight_def, vertexWeight_def, ← e.tsum_eq (fun y ↦ lazyIntWeight (e x) y)]
    exact tsum_congr fun y ↦ he_weight x y
  have he_mk (x y : Fin 1 → ℤ) :
      markovKernel lazyIntWeight (e x) (e y) = markovKernel (latticeWeight 1) x y := by
    rw [markovKernel_def, markovKernel_def, he_weight, he_vw]
  have he_pow : ∀ n : ℕ, ∀ x y : Fin 1 → ℤ,
      markovKernelPow lazyIntWeight n (e x) (e y) = markovKernelPow (latticeWeight 1) n x y := by
    intro n; induction n with
    | zero =>
      intro x y; by_cases h : x = y
      · subst h; simp
      · rw [markovKernelPow_zero_of_ne _ (e.injective.ne h), markovKernelPow_zero_of_ne _ h]
    | succ n ih =>
      intro x y
      rw [markovKernelPow_succ, markovKernelPow_succ,
        ← e.tsum_eq (fun z ↦ markovKernelPow lazyIntWeight n (e x) z *
          markovKernel lazyIntWeight z (e y))]
      exact tsum_congr fun z ↦ by rw [ih x z, he_mk z y]
  intro htrans; apply not_isTransient_latticeWeight_one
  rw [isTransient_iff] at htrans ⊢
  exact fun x y ↦ (htrans (e x) (e y)).congr fun n ↦ by
    rw [heatKernel_def, heatKernel_def, he_pow, he_vw]

end LatticePolyaDichotomy

end PaperLib.ProbabilityTheory.WeightedGraphWalk
