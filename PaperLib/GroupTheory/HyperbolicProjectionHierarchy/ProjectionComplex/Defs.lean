module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Data.Int.Interval

/-!
# Bestvina–Bromberg–Fujiwara Projection Families, Intervals, and Threshold Graphs

Given metric spaces $(X_i)_{i \in \iota}$ equipped with coarse projections $\pi_i(j) \subseteq X_i$
($i \ne j$), this module defines the raw projection distance $d_y^\pi(x, z)$, the
Bestvina–Bromberg–Fujiwara (BBF) projection axioms `Metric.IsBBFProjection`, the open projection
intervals $\mathcal{I}_K(x, z)$, and the threshold projection graph $\mathcal{P}_K(\iota)$ in
`namespace Metric`, together with the interval-splitting / disjointness calculus and concrete
positive and negative projection family witnesses.

## Main declarations

- `Metric.bbfDist`, `Metric.IsBBFProjection`, `Metric.IsBBFProjection.bbfDist_self_le`,
  `Metric.IsBBFProjection.bbfDist_le_add`, `Metric.IsBBFProjection.bbfDist_triangle`:
  raw projection distance, BBF axioms, diagonal bound, and coarse triangle inequalities.
- `Metric.bbfInterval`, `Metric.bbfInterval_self`, `Metric.ne_of_mem_bbfInterval`,
  `Metric.IsBBFProjection.finite_bbfInterval`, `Metric.IsBBFProjection.bbfInterval_subset_union`,
  `Metric.IsBBFProjection.disjoint_bbfInterval_of_mem`,
  `Metric.IsBBFProjection.bbfInterval_inter_eq_empty_of_mem`, `Metric.projectionGraph`:
  open projection intervals, interval splitting, disjointness, and threshold projection graphs.
- `Metric.singletonBBFProj`, `Metric.twoLineBBFProj`, `Metric.intSignBBFProj`,
  `Metric.emptyProjFamily`, `Metric.threePointBehrstockFailProj`:
  nontrivial positive and negative projection system witnesses.
-/

public section

open Set

namespace Metric

/-! ### BBF Projection Families and Open Projection Intervals -/

section BasepointSingleton
variable {ι : Type*} {X : ι → Type*}

/-- Basepoint singleton projection family $\pi_i(j) = \{o_i\} \subseteq X_i$. -/
@[expose] def singletonBBFProj (o : ∀ i : ι, X i) (i _ : ι) : Set (X i) := {o i}

/-- Definitional unfolding of `Metric.singletonBBFProj`. -/
theorem singletonBBFProj_def (o : ∀ i : ι, X i) : singletonBBFProj o = fun i _ ↦ {o i} := rfl

@[simp, grind =] theorem singletonBBFProj_apply (o : ∀ i : ι, X i) (i j : ι) :
    singletonBBFProj o i j = {o i} := rfl
end BasepointSingleton

section BBFProjection
variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- The raw projection distance $d_y^\pi(x, z) = \mathrm{diam}(\pi_y(x) \cup \pi_y(z))$ in $X_y$. -/
@[expose] noncomputable def bbfDist (π : ∀ i : ι, ι → Set (X i)) (y x z : ι) : ℝ :=
  Metric.diam (π y x ∪ π y z)

/-- Definitional unfolding of `Metric.bbfDist`. -/
theorem bbfDist_def (π : ∀ i : ι, ι → Set (X i)) (y x z : ι) :
    bbfDist π y x z = Metric.diam (π y x ∪ π y z) := rfl

@[simp, grind =] theorem bbfDist_self (π : ∀ i : ι, ι → Set (X i)) (y x : ι) :
    bbfDist π y x x = Metric.diam (π y x) := by rw [bbfDist, union_self]

/-- Symmetry of the raw projection distance $d_y^\pi(x, z) = d_y^\pi(z, x)$. -/
theorem bbfDist_comm (π : ∀ i : ι, ι → Set (X i)) (y x z : ι) :
    bbfDist π y x z = bbfDist π y z x := by rw [bbfDist, bbfDist, union_comm]

/-- Nonnegativity of the raw projection distance $0 \le d_y^\pi(x, z)$. -/
theorem bbfDist_nonneg (π : ∀ i : ι, ι → Set (X i)) (y x z : ι) : 0 ≤ bbfDist π y x z :=
  Metric.diam_nonneg

/-- A family of subsets $\pi_i(j) \subseteq X_i$ forms a Bestvina–Bromberg–Fujiwara projection
system with constant $\theta \in \mathbb{R}$ if $\theta > 0$, each off-diagonal $\pi_i(j)$
($i \ne j$) is nonempty, bounded, and of diameter at most $\theta$, every pairwise distinct triple
obeys Behrstock's inequality $\min(d_y^\pi(x, z), d_x^\pi(y, z)) \le \theta$, and for every
$x \ne z$ only finitely many $y \notin \{x, z\}$ satisfy $d_y^\pi(x, z) > \theta$. -/
@[expose] def IsBBFProjection (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) : Prop :=
  0 < θ ∧
    (∀ ⦃i j : ι⦄, i ≠ j →
      (π i j).Nonempty ∧ Bornology.IsBounded (π i j) ∧ Metric.diam (π i j) ≤ θ) ∧
    (∀ ⦃x y z : ι⦄, x ≠ y → y ≠ z → x ≠ z → min (bbfDist π y x z) (bbfDist π x y z) ≤ θ) ∧
    (∀ ⦃x z : ι⦄, x ≠ z → {y : ι | y ≠ x ∧ y ≠ z ∧ θ < bbfDist π y x z}.Finite)

/-- Definitional unfolding of `Metric.IsBBFProjection`. -/
theorem isBBFProjection_def (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) :
    IsBBFProjection θ π = (0 < θ ∧
      (∀ ⦃i j : ι⦄, i ≠ j →
        (π i j).Nonempty ∧ Bornology.IsBounded (π i j) ∧ Metric.diam (π i j) ≤ θ) ∧
      (∀ ⦃x y z : ι⦄, x ≠ y → y ≠ z → x ≠ z → min (bbfDist π y x z) (bbfDist π x y z) ≤ θ) ∧
      (∀ ⦃x z : ι⦄, x ≠ z → {y : ι | y ≠ x ∧ y ≠ z ∧ θ < bbfDist π y x z}.Finite)) := rfl

@[simp, grind =] theorem isBBFProjection_iff {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} :
    IsBBFProjection θ π ↔ 0 < θ ∧
      (∀ ⦃i j : ι⦄, i ≠ j →
        (π i j).Nonempty ∧ Bornology.IsBounded (π i j) ∧ Metric.diam (π i j) ≤ θ) ∧
      (∀ ⦃x y z : ι⦄, x ≠ y → y ≠ z → x ≠ z → min (bbfDist π y x z) (bbfDist π x y z) ≤ θ) ∧
      (∀ ⦃x z : ι⦄, x ≠ z → {y : ι | y ≠ x ∧ y ≠ z ∧ θ < bbfDist π y x z}.Finite) := Iff.rfl

section ProjectionAPI
variable {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}

/-- Positivity of the BBF constant $\theta > 0$. -/
theorem IsBBFProjection.theta_pos (h : IsBBFProjection θ π) : 0 < θ := h.1

/-- Nonemptiness of off-diagonal projection sets $\pi_i(j)$ for $i \ne j$. -/
theorem IsBBFProjection.nonempty_proj (h : IsBBFProjection θ π) ⦃i j : ι⦄ (hij : i ≠ j) :
    (π i j).Nonempty := (h.2.1 hij).1

/-- Metric boundedness of off-diagonal projection sets $\pi_i(j)$ for $i \ne j$. -/
theorem IsBBFProjection.isBounded_proj (h : IsBBFProjection θ π) ⦃i j : ι⦄ (hij : i ≠ j) :
    Bornology.IsBounded (π i j) := (h.2.1 hij).2.1

/-- Diameter bound $\mathrm{diam}(\pi_i(j)) \le \theta$ for $i \ne j$. -/
theorem IsBBFProjection.diam_proj_le (h : IsBBFProjection θ π) ⦃i j : ι⦄ (hij : i ≠ j) :
    Metric.diam (π i j) ≤ θ := (h.2.1 hij).2.2

/-- Diagonal bound $d_y^\pi(x, x) \le \theta$ for $x \ne y$. -/
theorem IsBBFProjection.bbfDist_self_le (h : IsBBFProjection θ π) {x y : ι} (hxy : x ≠ y) :
    bbfDist π y x x ≤ θ := bbfDist_self π y x ▸ h.diam_proj_le hxy.symm

/-- Boundedness of $\pi_y(x) \cup \pi_y(z)$ whenever $x \ne y$ and $z \ne y$. -/
theorem IsBBFProjection.isBounded_union (h : IsBBFProjection θ π) {x y z : ι}
    (hxy : x ≠ y) (hzy : z ≠ y) : Bornology.IsBounded (π y x ∪ π y z) :=
  (h.isBounded_proj hxy.symm).union (h.isBounded_proj hzy.symm)

/-- Behrstock's inequality $\min(d_y^\pi(x, z), d_x^\pi(y, z)) \le \theta$ on distinct triples. -/
theorem IsBBFProjection.behrstock_ineq (h : IsBBFProjection θ π) {x y z : ι}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : min (bbfDist π y x z) (bbfDist π x y z) ≤ θ :=
  h.2.2.1 hxy hyz hxz

/-- Contrapositive Behrstock bound: $d_y^\pi(x, z) > \theta$ forces $d_x^\pi(y, z) \le \theta$. -/
theorem IsBBFProjection.behrstock_of_gt (h : IsBBFProjection θ π) {x y z : ι}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hgt : θ < bbfDist π y x z) : bbfDist π x y z ≤ θ :=
  (min_le_iff.mp (h.behrstock_ineq hxy hyz hxz)).elim (fun hle ↦ by linarith) id

/-- Finiteness of $\{y \in \iota \setminus \{x, z\} \mid d_y^\pi(x, z) > \theta\}$ for $x \ne z$. -/
theorem IsBBFProjection.finite_large_proj (h : IsBBFProjection θ π) {x z : ι} (hxz : x ≠ z) :
    {y : ι | y ≠ x ∧ y ≠ z ∧ θ < bbfDist π y x z}.Finite := h.2.2.2 hxz

/-- Monotonicity of `Metric.IsBBFProjection` with respect to enlarging $\theta \le \theta'$. -/
theorem IsBBFProjection.mono {θ' : ℝ} (h : IsBBFProjection θ π) (hθ : θ ≤ θ') :
    IsBBFProjection θ' π :=
  ⟨h.theta_pos.trans_le hθ,
    fun _ _ hij ↦ ⟨h.nonempty_proj hij, h.isBounded_proj hij, (h.diam_proj_le hij).trans hθ⟩,
    fun _ _ _ hxy hyz hxz ↦ (h.behrstock_ineq hxy hyz hxz).trans hθ,
    fun _ _ hxz ↦ (h.finite_large_proj hxz).subset fun _ hy ↦ ⟨hy.1, hy.2.1, hθ.trans_lt hy.2.2⟩⟩

/-- Pointwise bound $\mathrm{dist}(u, v) \le d_y^\pi(x, z)$ for $u \in \pi_y(x)$, $v \in \pi_y(z)$
when $x \ne y$ and $z \ne y$. -/
theorem IsBBFProjection.dist_le_bbfDist (h : IsBBFProjection θ π) {x y z : ι}
    (hxy : x ≠ y) (hzy : z ≠ y) {u v : X y} (hu : u ∈ π y x) (hv : v ∈ π y z) :
    dist u v ≤ bbfDist π y x z :=
  Metric.dist_le_diam_of_mem (h.isBounded_union hxy hzy) (mem_union_left _ hu)
    (mem_union_right _ hv)

/-- Sharp triangle inequality $d_y^\pi(x, z) \le d_y^\pi(x, w) + d_y^\pi(w, z)$ for $x, w, z \ne y$.
-/
theorem IsBBFProjection.bbfDist_le_add (h : IsBBFProjection θ π) {x y w z : ι}
    (hxy : x ≠ y) (hwy : w ≠ y) (hzy : z ≠ y) :
    bbfDist π y x z ≤ bbfDist π y x w + bbfDist π y w z := by
  obtain ⟨p, hp⟩ := h.nonempty_proj hwy.symm
  refine Metric.diam_le_of_forall_dist_le
    (add_nonneg (bbfDist_nonneg π y x w) (bbfDist_nonneg π y w z)) fun a ha b hb ↦ ?_
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : dist a b ≤ bbfDist π y x w := Metric.dist_le_diam_of_mem
      (h.isBounded_union hxy hwy) (mem_union_left _ ha) (mem_union_left _ hb)
    linarith [bbfDist_nonneg π y w z]
  · linarith [dist_triangle a p b, h.dist_le_bbfDist hxy hwy ha hp, h.dist_le_bbfDist hwy hzy hp hb]
  · have hap : dist a p ≤ bbfDist π y w z := bbfDist_comm π y z w ▸ h.dist_le_bbfDist hzy hwy ha hp
    have hpb : dist p b ≤ bbfDist π y x w := bbfDist_comm π y w x ▸ h.dist_le_bbfDist hwy hxy hp hb
    linarith [dist_triangle a p b]
  · have hab : dist a b ≤ bbfDist π y w z := Metric.dist_le_diam_of_mem
      (h.isBounded_union hwy hzy) (mem_union_right _ ha) (mem_union_right _ hb)
    linarith [bbfDist_nonneg π y x w]

/-- Coarse triangle inequality $d_y^\pi(x, z) \le d_y^\pi(x, w) + \theta + d_y^\pi(w, z)$ for
$x, w, z$ distinct from $y$. -/
theorem IsBBFProjection.bbfDist_triangle (h : IsBBFProjection θ π) {x y w z : ι}
    (hxy : x ≠ y) (hwy : w ≠ y) (hzy : z ≠ y) :
    bbfDist π y x z ≤ bbfDist π y x w + θ + bbfDist π y w z := by
  linarith [h.bbfDist_le_add hxy hwy hzy, h.theta_pos]
end ProjectionAPI

/-- Open projection interval $\mathcal{I}_K(x, z) = \{y \in \iota \mid x \ne z \wedge y \ne x
\wedge y \ne z \wedge K < d_y^\pi(x, z)\}$, equal to $\emptyset$ on the diagonal $x = z$. -/
@[expose] def bbfInterval (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) (x z : ι) : Set ι :=
  {y : ι | x ≠ z ∧ y ≠ x ∧ y ≠ z ∧ K < bbfDist π y x z}

/-- Definitional unfolding of `Metric.bbfInterval`. -/
theorem bbfInterval_def (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) (x z : ι) :
    bbfInterval π K x z = {y : ι | x ≠ z ∧ y ≠ x ∧ y ≠ z ∧ K < bbfDist π y x z} := rfl

@[simp, grind =] theorem mem_bbfInterval_iff {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {x y z : ι} :
    y ∈ bbfInterval π K x z ↔ x ≠ z ∧ y ≠ x ∧ y ≠ z ∧ K < bbfDist π y x z := Iff.rfl

@[simp, grind =] theorem bbfInterval_self (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) (x : ι) :
    bbfInterval π K x x = ∅ := by ext; simp

/-- Every element $y \in \mathcal{I}_K(x, z)$ witnesses $x \ne z$. -/
theorem ne_of_mem_bbfInterval {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {x y z : ι} :
    y ∈ bbfInterval π K x z → x ≠ z := fun h ↦ h.1

/-- Symmetry of open projection intervals $\mathcal{I}_K(x, z) = \mathcal{I}_K(z, x)$. -/
theorem bbfInterval_comm (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) (x z : ι) :
    bbfInterval π K x z = bbfInterval π K z x := by
  ext y; simp only [mem_bbfInterval_iff, ne_comm (a := x), bbfDist_comm π y x z]; tauto

/-- The left endpoint $x$ never belongs to $\mathcal{I}_K(x, z)$. -/
theorem notMem_bbfInterval_left (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) (x z : ι) :
    x ∉ bbfInterval π K x z := fun h ↦ h.2.1 rfl

/-- The right endpoint $z$ never belongs to $\mathcal{I}_K(x, z)$. -/
theorem notMem_bbfInterval_right (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) (x z : ι) :
    z ∉ bbfInterval π K x z := fun h ↦ h.2.2.1 rfl

/-- Antitonicity of `Metric.bbfInterval` in the threshold parameter $K_1 \le K_2$. -/
theorem bbfInterval_anti {π : ∀ i : ι, ι → Set (X i)} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (x z : ι) :
    bbfInterval π K₂ x z ⊆ bbfInterval π K₁ x z :=
  fun _ hy ↦ ⟨hy.1, hy.2.1, hy.2.2.1, hK.trans_lt hy.2.2.2⟩

section IntervalCalculus
variable {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}

/-- Finiteness of $\mathcal{I}_K(x, z)$ for $\theta \le K$ and all $x, z \in \iota$. -/
theorem IsBBFProjection.finite_bbfInterval (h : IsBBFProjection θ π) {K : ℝ} (hK : θ ≤ K)
    (x z : ι) : (bbfInterval π K x z).Finite := by
  by_cases hxz : x = z; · simp [hxz]
  exact (h.finite_large_proj hxz).subset fun _ hy ↦ ⟨hy.2.1, hy.2.2.1, hK.trans_lt hy.2.2.2⟩

/-- If $y \in \mathcal{I}_K(x, z)$ with $\theta \le K$, Behrstock's inequality bounds both
endpoint projections $d_x^\pi(y, z) \le \theta$ and $d_z^\pi(x, y) \le \theta$. -/
theorem IsBBFProjection.behrstock_of_mem_bbfInterval (h : IsBBFProjection θ π) {K : ℝ}
    (hK : θ ≤ K) {x y z : ι} (hy : y ∈ bbfInterval π K x z) :
    bbfDist π x y z ≤ θ ∧ bbfDist π z x y ≤ θ := by
  rcases hy with ⟨hxz, hyx, hyz, hgt⟩
  refine ⟨h.behrstock_of_gt hyx.symm hyz hxz (hK.trans_lt hgt), ?_⟩
  rw [bbfDist_comm π z x y]
  exact h.behrstock_of_gt hyz.symm hyx hxz.symm (bbfDist_comm π y x z ▸ hK.trans_lt hgt)

/-- Pointwise interval splitting for $K \ge 3\theta$: if $y \in \mathcal{I}_K(x, z)$ and $w \ne y$,
then either $d_y^\pi(x, w) > \theta$ or $d_y^\pi(w, z) > \theta$. -/
theorem IsBBFProjection.bbfInterval_split (h : IsBBFProjection θ π) {K : ℝ} (hK : 3 * θ ≤ K)
    {x y z : ι} (hy : y ∈ bbfInterval π K x z) {w : ι} (hwy : w ≠ y) :
    θ < bbfDist π y x w ∨ θ < bbfDist π y w z := by
  rcases hy with ⟨_, hyx, hyz, hgt⟩
  have htri := h.bbfDist_triangle hyx.symm hwy hyz.symm; by_contra! hle; linarith

/-- Interval splitting inclusion: when $K \ge 3\theta$, $\mathcal{I}_K(x, z) \subseteq
\mathcal{I}_\theta(x, w) \cup \{w\} \cup \mathcal{I}_\theta(w, z)$. -/
theorem IsBBFProjection.bbfInterval_subset_union (h : IsBBFProjection θ π) {K : ℝ}
    (hK : 3 * θ ≤ K) (x w z : ι) :
    bbfInterval π K x z ⊆ bbfInterval π θ x w ∪ {w} ∪ bbfInterval π θ w z := by
  intro y hy
  by_cases hyw : y = w; · exact Or.inl (Or.inr hyw)
  rcases h.bbfInterval_split hK hy (Ne.symm hyw) with hlt | hlt
  · refine Or.inl (Or.inl ⟨?_, hy.2.1, hyw, hlt⟩)
    rintro rfl; exact hlt.not_ge (h.bbfDist_self_le hy.2.1.symm)
  · refine Or.inr ⟨?_, hyw, hy.2.2.1, hlt⟩
    rintro rfl; exact hlt.not_ge (h.bbfDist_self_le hy.2.2.1.symm)

/-- Sub-interval disjointness: if $K \ge 3\theta$ and $w \in \mathcal{I}_K(x, z)$, then
$\mathcal{I}_\theta(x, w)$ and $\mathcal{I}_\theta(w, z)$ are disjoint. -/
theorem IsBBFProjection.disjoint_bbfInterval_of_mem (h : IsBBFProjection θ π) {K : ℝ}
    (hK : 3 * θ ≤ K) {x w z : ι} (hw : w ∈ bbfInterval π K x z) :
    Disjoint (bbfInterval π θ x w) (bbfInterval π θ w z) := by
  rw [Set.disjoint_left]; intro y hyxw hywz
  linarith [(h.behrstock_of_mem_bbfInterval le_rfl hyxw).2,
    (h.behrstock_of_mem_bbfInterval le_rfl hywz).1,
    h.bbfDist_triangle hw.2.1.symm hyxw.2.2.1 hw.2.2.1.symm, hw.2.2.2]

/-- Intersection form of sub-interval disjointness: if $K \ge 3\theta$ and $w \in
\mathcal{I}_K(x, z)$, then $\mathcal{I}_\theta(x, w) \cap \mathcal{I}_\theta(w, z) = \emptyset$. -/
theorem IsBBFProjection.bbfInterval_inter_eq_empty_of_mem (h : IsBBFProjection θ π) {K : ℝ}
    (hK : 3 * θ ≤ K) {x w z : ι} (hw : w ∈ bbfInterval π K x z) :
    bbfInterval π θ x w ∩ bbfInterval π θ w z = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (h.disjoint_bbfInterval_of_mem hK hw)

/-- Left sub-interval persistence: if $K \ge 3\theta$, $y \in \mathcal{I}_K(x, z)$, and
$w \in \mathcal{I}_K(x, y)$, then $w \in \mathcal{I}_{K - 2\theta}(x, z)$. -/
theorem IsBBFProjection.mem_bbfInterval_sub_of_mem_left (h : IsBBFProjection θ π) {K : ℝ}
    (hK : 3 * θ ≤ K) {x y z w : ι} (hy : y ∈ bbfInterval π K x z)
    (hw : w ∈ bbfInterval π K x y) : w ∈ bbfInterval π (K - 2 * θ) x z := by
  have hyxw := (h.behrstock_of_mem_bbfInterval (by linarith [h.theta_pos]) hw).2
  rcases hy with ⟨hxz, hyx, hyz, hygt⟩; rcases hw with ⟨_, hwx, hwy, hwgt⟩
  have htri_y := h.bbfDist_triangle hyx.symm hwy hyz.symm
  have hwz : w ≠ z := by rintro rfl; linarith [h.theta_pos]
  have hwyz := h.behrstock_of_gt hwy hyz hwz (by linarith)
  have htri_w := h.bbfDist_triangle hwx.symm hwz.symm hwy.symm
  rw [bbfDist_comm π w z y] at htri_w; exact ⟨hxz, hwx, hwz, by linarith⟩

/-- Right sub-interval persistence: if $K \ge 3\theta$, $y \in \mathcal{I}_K(x, z)$, and
$w \in \mathcal{I}_K(y, z)$, then $w \in \mathcal{I}_{K - 2\theta}(x, z)$. -/
theorem IsBBFProjection.mem_bbfInterval_sub_of_mem_right (h : IsBBFProjection θ π) {K : ℝ}
    (hK : 3 * θ ≤ K) {x y z w : ι} (hy : y ∈ bbfInterval π K x z)
    (hw : w ∈ bbfInterval π K y z) : w ∈ bbfInterval π (K - 2 * θ) x z := by
  rw [bbfInterval_comm] at hy hw ⊢; exact h.mem_bbfInterval_sub_of_mem_left hK hy hw
end IntervalCalculus

/-- The threshold projection graph $\mathcal{P}_K(\iota)$, in which distinct indices $x \ne z$ span
an edge if and only if $\mathcal{I}_K(x, z) = \emptyset$. -/
@[expose] def projectionGraph (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) : SimpleGraph ι where
  Adj x z := x ≠ z ∧ bbfInterval π K x z = ∅
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, bbfInterval_comm π K _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of `Metric.projectionGraph`. -/
theorem projectionGraph_def (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) :
    projectionGraph π K =
      { Adj := fun x z ↦ x ≠ z ∧ bbfInterval π K x z = ∅
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, bbfInterval_comm π K _ _ ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem projectionGraph_adj_iff {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {x z : ι} :
    (projectionGraph π K).Adj x z ↔ x ≠ z ∧ bbfInterval π K x z = ∅ := Iff.rfl

/-- Pointwise characterization of adjacency in `Metric.projectionGraph`. -/
theorem projectionGraph_adj_iff_forall {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {x z : ι} :
    (projectionGraph π K).Adj x z ↔ x ≠ z ∧ ∀ y : ι, y ≠ x → y ≠ z → bbfDist π y x z ≤ K := by
  rw [projectionGraph_adj_iff, eq_empty_iff_forall_notMem]
  simp only [mem_bbfInterval_iff, not_and, not_lt]
  exact ⟨fun ⟨hxz, h⟩ ↦ ⟨hxz, fun y ↦ h y hxz⟩, fun ⟨hxz, h⟩ ↦ ⟨hxz, fun y _ ↦ h y⟩⟩

/-- Increasing the threshold $K_1 \le K_2$ enlarges `Metric.projectionGraph`. -/
theorem projectionGraph_mono {π : ∀ i : ι, ι → Set (X i)} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    projectionGraph π K₁ ≤ projectionGraph π K₂ :=
  fun x z h ↦ ⟨h.1, eq_empty_of_subset (bbfInterval_anti hK x z) h.2⟩

@[simp] theorem bbfDist_singletonBBFProj (o : ∀ i : ι, X i) (y x z : ι) :
    bbfDist (singletonBBFProj o) y x z = 0 := by simp [bbfDist]

/-- For any basepoints $o_i \in X_i$ and $\theta > 0$, `Metric.singletonBBFProj o` is a BBF
projection system. -/
theorem isBBFProjection_singletonBBFProj (o : ∀ i : ι, X i) {θ : ℝ} (hθ : 0 < θ) :
    IsBBFProjection θ (singletonBBFProj o) :=
  ⟨hθ, fun i _ _ ↦ ⟨singleton_nonempty (o i), Bornology.isBounded_singleton, by simp [hθ.le]⟩,
    fun _ _ _ _ _ _ ↦ by simp [hθ.le],
    fun _ _ _ ↦ Set.finite_empty.subset fun _ hy ↦ (hθ.not_gt (by simpa using hy.2.2)).elim⟩

/-- For $0 \le K$, the projection graph of `Metric.singletonBBFProj o` is complete ($\top$). -/
theorem projectionGraph_singletonBBFProj_eq_top (o : ∀ i : ι, X i) {K : ℝ} (hK : 0 ≤ K) :
    projectionGraph (singletonBBFProj o) K = ⊤ := by
  ext x z; simp [SimpleGraph.top_adj, eq_empty_iff_forall_notMem, hK.not_gt]
end BBFProjection

/-! ### Concrete Nontrivial Positive and Negative BBF Projection Witnesses -/

section Witnesses

/-- Concrete two-line BBF projection family on $\mathrm{Fin}\,2 \to \mathbb{R}$ sending every pair
of indices to $\{0\} \subseteq \mathbb{R}$. -/
@[expose] def twoLineBBFProj : ∀ _ : Fin 2, Fin 2 → Set ℝ :=
  singletonBBFProj (fun _ : Fin 2 ↦ (0 : ℝ))

/-- Definitional unfolding of `Metric.twoLineBBFProj` via `Metric.singletonBBFProj`. -/
theorem twoLineBBFProj_def : twoLineBBFProj = singletonBBFProj (fun _ : Fin 2 ↦ (0 : ℝ)) := rfl

@[simp, grind =] theorem twoLineBBFProj_apply (i j : Fin 2) :
    twoLineBBFProj i j = ({0} : Set ℝ) := rfl

@[simp] theorem bbfDist_twoLineBBFProj (y x z : Fin 2) : bbfDist twoLineBBFProj y x z = 0 :=
  bbfDist_singletonBBFProj _ y x z

/-- `Metric.twoLineBBFProj` satisfies `Metric.IsBBFProjection` with constant $\theta = 1$. -/
theorem isBBFProjection_twoLineBBFProj : IsBBFProjection 1 twoLineBBFProj :=
  isBBFProjection_singletonBBFProj _ zero_lt_one

/-- At threshold $K = 3$, `Metric.projectionGraph Metric.twoLineBBFProj 3` is connected. -/
theorem connected_projectionGraph_twoLineBBFProj :
    (projectionGraph twoLineBBFProj 3).Connected := by
  rw [twoLineBBFProj_def, projectionGraph_singletonBBFProj_eq_top _ (by norm_num)]
  exact ⟨fun i j ↦ if hij : i = j then hij ▸ .refl _ else SimpleGraph.Adj.reachable hij⟩

/-- Infinite-index BBF projection family on $\mathbb{Z} \to \mathbb{R}$ sending $x < y$ to $\{-1\}$,
$x > y$ to $\{1\}$, and $x = y$ to $\{0\}$. -/
@[expose] def intSignBBFProj (y x : ℤ) : Set ℝ := if x < y then {-1} else if y < x then {1} else {0}

/-- Definitional unfolding of `Metric.intSignBBFProj`. -/
theorem intSignBBFProj_def (y x : ℤ) :
    intSignBBFProj y x = if x < y then {-1} else if y < x then {1} else {0} := rfl

private lemma bbfDist_intSignBBFProj_of_between {x y z : ℤ}
    (hbtw : (x < y ∧ y < z) ∨ (z < y ∧ y < x)) : bbfDist intSignBBFProj y x z = 2 := by
  wlog hlt : x < y ∧ y < z generalizing x z
  · exact bbfDist_comm intSignBBFProj y x z ▸ this hbtw.symm (hbtw.resolve_left hlt)
  rw [bbfDist, show intSignBBFProj y x = {-1} by simp [intSignBBFProj, hlt.1],
    show intSignBBFProj y z = {1} by simp [intSignBBFProj, not_lt.mpr hlt.2.le, hlt.2],
    singleton_union, Metric.diam_pair]; norm_num [Real.dist_eq]

private lemma bbfDist_intSignBBFProj_of_not_between {x y z : ℤ} (hxy : x ≠ y) (hzy : z ≠ y)
    (hnot : ¬ ((x < y ∧ y < z) ∨ (z < y ∧ y < x))) : bbfDist intSignBBFProj y x z = 0 := by
  rcases lt_or_gt_of_ne hxy with hxlt | hxgt <;> rcases lt_or_gt_of_ne hzy with hzlt | hzgt
  · simp [bbfDist, intSignBBFProj, hxlt, hzlt]
  · exact False.elim (hnot (Or.inl ⟨hxlt, hzgt⟩))
  · exact False.elim (hnot (Or.inr ⟨hzlt, hxgt⟩))
  · simp [bbfDist, intSignBBFProj, not_lt.mpr hxgt.le, hxgt, not_lt.mpr hzgt.le, hzgt]

/-- `Metric.intSignBBFProj` is an infinite-index BBF projection family with $\theta = 1 / 2$. -/
theorem isBBFProjection_intSignBBFProj : IsBBFProjection (1 / 2) intSignBBFProj := by
  refine ⟨by norm_num, fun i j hij ↦ ?_, fun x y z hxy hyz hxz ↦ ?_, fun x z _ ↦ ?_⟩
  · rcases lt_or_gt_of_ne hij.symm with hlt | hgt
    · simp [intSignBBFProj, hlt, Bornology.isBounded_singleton]
    · simp [intSignBBFProj, not_lt.mpr hgt.le, hgt, Bornology.isBounded_singleton]
  · by_cases hbtw : (x < y ∧ y < z) ∨ (z < y ∧ y < x)
    · rw [bbfDist_intSignBBFProj_of_not_between hxy.symm hxz.symm (by omega)]
      exact (min_le_right _ _).trans (by norm_num)
    · rw [bbfDist_intSignBBFProj_of_not_between hxy hyz.symm hbtw]
      exact (min_le_left _ _).trans (by norm_num)
  · refine (Set.finite_Ioo (min x z) (max x z)).subset fun y ⟨hyx, hyz, hgt⟩ ↦ ?_
    have hbtw : (x < y ∧ y < z) ∨ (z < y ∧ y < x) := by
      by_contra hnot; linarith [bbfDist_intSignBBFProj_of_not_between hyx.symm hyz.symm hnot]
    simp only [mem_Ioo, lt_max_iff, min_lt_iff]; omega

/-- For $0 \le K < 2$, `Metric.bbfInterval Metric.intSignBBFProj K x z` is the open integer
interval $(\min(x, z), \max(x, z))$. -/
theorem bbfInterval_intSignBBFProj_eq {K : ℝ} (hK0 : 0 ≤ K) (hK2 : K < 2) (x z : ℤ) :
    bbfInterval intSignBBFProj K x z = Ioo (min x z) (max x z) := by
  ext y; simp only [mem_bbfInterval_iff, mem_Ioo, min_lt_iff, lt_max_iff]
  refine ⟨fun ⟨_, hyx, hyz, hgt⟩ ↦ ?_, fun hmem ↦ ⟨by omega, by omega, by omega, ?_⟩⟩
  · by_contra hnot; linarith [bbfDist_intSignBBFProj_of_not_between hyx.symm hyz.symm (by omega)]
  · rw [bbfDist_intSignBBFProj_of_between (by omega)]; exact hK2

/-- Negative witness: the empty projection family on $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
@[expose] def emptyProjFamily : ∀ _ : Fin 2, Fin 2 → Set ℝ := fun _ _ ↦ ∅

/-- Definitional unfolding of `Metric.emptyProjFamily`. -/
theorem emptyProjFamily_def : emptyProjFamily = fun _ _ ↦ (∅ : Set ℝ) := rfl

@[simp, grind =] theorem emptyProjFamily_apply (i j : Fin 2) : emptyProjFamily i j = ∅ := rfl

/-- `Metric.emptyProjFamily` fails `Metric.IsBBFProjection` for every $\theta \in \mathbb{R}$. -/
theorem not_isBBFProjection_emptyProjFamily (θ : ℝ) : ¬ IsBBFProjection θ emptyProjFamily :=
  fun h ↦ let ⟨_, hx⟩ := h.nonempty_proj (by decide : (0 : Fin 2) ≠ 1); hx

/-- Three-point projection family on $\mathrm{Fin}\,3 \to \mathbb{R}$ setting
$\pi_0(1) = \pi_1(0) = \{0\}$, $\pi_0(2) = \pi_1(2) = \{2\theta\}$, and
$\pi_2(0) = \pi_2(1) = \{0\}$. -/
@[expose] def threePointBehrstockFailProj (θ : ℝ) (i j : Fin 3) : Set ℝ :=
  if i ≠ 2 ∧ j = 2 then {2 * θ} else {0}

/-- Definitional unfolding of `Metric.threePointBehrstockFailProj`. -/
theorem threePointBehrstockFailProj_def (θ : ℝ) :
    threePointBehrstockFailProj θ = fun i j ↦ if i ≠ 2 ∧ j = 2 then {2 * θ} else {0} := rfl

@[simp, grind =] theorem threePointBehrstockFailProj_apply (θ : ℝ) (i j : Fin 3) :
    threePointBehrstockFailProj θ i j = if i ≠ 2 ∧ j = 2 then {2 * θ} else {0} := rfl

/-- Every projection set of `Metric.threePointBehrstockFailProj θ` is nonempty, bounded, and of
diameter $0$, and every large-projection set on $\mathrm{Fin}\,3$ is finite. -/
theorem nonempty_isBounded_diam_finite_threePointBehrstockFailProj (θ : ℝ) :
    (∀ i j : Fin 3, (threePointBehrstockFailProj θ i j).Nonempty ∧
      Bornology.IsBounded (threePointBehrstockFailProj θ i j) ∧
      Metric.diam (threePointBehrstockFailProj θ i j) = 0) ∧
    (∀ x z : Fin 3,
      {y : Fin 3 | y ≠ x ∧ y ≠ z ∧ θ < bbfDist (threePointBehrstockFailProj θ) y x z}.Finite) :=
  ⟨fun i j ↦ by
      rw [threePointBehrstockFailProj_apply]
      split_ifs <;> exact ⟨singleton_nonempty _, Bornology.isBounded_singleton, diam_singleton⟩,
    fun _ _ ↦ Set.toFinite _⟩

/-- `Metric.threePointBehrstockFailProj θ` violates Behrstock's inequality and hence fails
`Metric.IsBBFProjection θ` for every $\theta \in \mathbb{R}$. -/
theorem not_isBBFProjection_threePointBehrstockFailProj (θ : ℝ) :
    ¬ IsBBFProjection θ (threePointBehrstockFailProj θ) := by
  intro h
  have hbehr := h.behrstock_ineq (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 2)
  have hd (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) :
      bbfDist (threePointBehrstockFailProj θ) i j 2 = 2 * θ := by
    simp [bbfDist, threePointBehrstockFailProj_apply, hi, hj, Metric.diam_pair, Real.dist_eq,
      abs_of_nonneg (mul_nonneg zero_le_two h.theta_pos.le)]
  rw [hd 1 0 (by decide) (by decide), hd 0 1 (by decide) (by decide), min_self] at hbehr
  linarith [h.theta_pos]
end Witnesses

end Metric

end
