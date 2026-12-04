module

public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration

/-!
# Lattice Geometry, Oriented Walks, Spanning Trees, and Sup-Norms for the East Model

Discrete lattice geometry, order-convexity, oriented predecessor walks, explicit spanning-tree
parent maps, and observable support / supremum-norm infrastructure on $\mathbb{Z}^d$ (modeled as
`Fin d → ℤ`) and Boolean spin configuration spaces `Λ → Bool` (`false` = spin `0` / facilitating
zero, `true` = spin `1` / occupied), reusing
`PaperLib.Probability.InteractingParticleSystem.SpinConfiguration`.

## Main declarations

- `ProbabilityTheory.eastBasisVec`, `ProbabilityTheory.eastPredecessors`: canonical basis vectors
  $e_i$ and East predecessor sets $\{x - e_i : i \in \mathrm{Fin}\, d\}$.
- `ProbabilityTheory.eastNonposOrthant`, `ProbabilityTheory.eastPastCone`,
  `ProbabilityTheory.eastPastBall`, `ProbabilityTheory.eastNonposCube`: nonpositive orthant, past
  cones, finite $\ell^1$-past balls, and nonpositive cubes $\{-m, \dots, 0\}^d$.
- `ProbabilityTheory.eastPuncturedBox`, `ProbabilityTheory.eastObsBox`,
  `ProbabilityTheory.disjoint_eastPastCone_of_ordConnected`,
  `ProbabilityTheory.eastPuncturedBoxParent`, `ProbabilityTheory.eastPuncturedBoxParent_wf`:
  punctured box, observation box $\Lambda(r)$, order-convex boundary disjointness, and explicit
  well-founded spanning-tree parent map.
- `ProbabilityTheory.eastDiagHyperplane`, `ProbabilityTheory.eastStrictPastOrthant`,
  `ProbabilityTheory.IsEastOrientedWalk`,
  `ProbabilityTheory.IsEastOrientedWalk.exists_mem_eastDiagHyperplane`,
  `ProbabilityTheory.sum_le_neg_of_mem_eastNonposCube_sdiff`: diagonal hyperplanes, strict past
  orthant, oriented predecessor walks, discrete intermediate-value hitting, and shell sum bound.
- `ProbabilityTheory.eastCoordPrefix`, `ProbabilityTheory.eastCoordSegment`,
  `ProbabilityTheory.eastCoordSegmentParent`, `ProbabilityTheory.eastCoordSegmentParent_wf`:
  coordinate-prefix corner path, 1D coordinate segment, and explicit spanning-tree parent map.
- `ProbabilityTheory.HasEastSupport`, `ProbabilityTheory.hasEastSupport_coe_iff_hasCylinderSupport`,
  `ProbabilityTheory.eastSupNorm`, `ProbabilityTheory.abs_le_eastSupNorm`,
  `ProbabilityTheory.eastSupNorm_sub_le`: arbitrary-set support predicate, cylinder-support bridge,
  and `BddAbove`-guarded $\ell^\infty$ supremum norm.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Canonical basis vectors and East predecessors -/

section BasisAndPredecessors

variable {d : ℕ}

/-- Canonical basis vector $e_i \in \mathbb{Z}^d$ with entry `1` at `i` and `0` elsewhere. -/
def eastBasisVec (i : Fin d) : Fin d → ℤ := Pi.single i 1

theorem eastBasisVec_def (i : Fin d) : eastBasisVec i = Pi.single i 1 := rfl

@[simp, grind =]
theorem eastBasisVec_apply (i j : Fin d) : eastBasisVec i j = if j = i then 1 else 0 := by
  simp [eastBasisVec_def, Pi.single_apply]

/-- The map `i ↦ eastBasisVec i` is injective on `Fin d`. -/
theorem eastBasisVec_injective : Function.Injective (eastBasisVec (d := d)) := by
  intro i j h; simpa using congrFun h i

@[grind =]
theorem sum_eastBasisVec (i : Fin d) : ∑ j : Fin d, eastBasisVec i j = 1 := by
  simp [eastBasisVec_apply]

/-- Finite set of East predecessors $\{x - e_i : i \in \mathrm{Fin}\, d\}$ of $x \in \mathbb{Z}^d$.
-/
def eastPredecessors (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (fun i ↦ x - eastBasisVec i)

theorem eastPredecessors_def (x : Fin d → ℤ) :
    eastPredecessors x = Finset.univ.image (fun i ↦ x - eastBasisVec i) := rfl

@[simp, grind =]
theorem mem_eastPredecessors_iff {x y : Fin d → ℤ} :
    y ∈ eastPredecessors x ↔ ∃ i : Fin d, y = x - eastBasisVec i := by
  simp [eastPredecessors_def, eq_comm]

theorem sub_eastBasisVec_mem_eastPredecessors (x : Fin d → ℤ) (i : Fin d) :
    x - eastBasisVec i ∈ eastPredecessors x :=
  mem_eastPredecessors_iff.mpr ⟨i, rfl⟩

/-- No site is an East predecessor of itself. -/
theorem self_notMem_eastPredecessors (x : Fin d → ℤ) : x ∉ eastPredecessors x := by
  rw [mem_eastPredecessors_iff]
  rintro ⟨i, hi⟩
  have h := congrFun hi i; simp only [Pi.sub_apply, eastBasisVec_apply, ↓reduceIte] at h; omega

/-- Stepping to an East predecessor lowers the coordinate sum by exactly `1`. -/
theorem sum_eq_sub_one_of_mem_eastPredecessors {x y : Fin d → ℤ} (hy : y ∈ eastPredecessors x) :
    ∑ i : Fin d, y i = (∑ i : Fin d, x i) - 1 := by
  rcases mem_eastPredecessors_iff.mp hy with ⟨k, rfl⟩; simp [Finset.sum_sub_distrib]

/-- Every East predecessor of `x` is coordinatewise bounded above by `x`. -/
theorem le_of_mem_eastPredecessors {x y : Fin d → ℤ} (hy : y ∈ eastPredecessors x) : y ≤ x := by
  rcases mem_eastPredecessors_iff.mp hy with ⟨k, rfl⟩
  intro j; by_cases h : j = k <;> simp [h]

/-- Every site in $\mathbb{Z}^d$ has exactly `d` distinct East predecessors. -/
@[simp, grind =]
theorem card_eastPredecessors (x : Fin d → ℤ) : (eastPredecessors x).card = d := by
  rw [eastPredecessors_def, Finset.card_image_of_injective _ fun _ _ h ↦
    eastBasisVec_injective (sub_right_injective h)]
  simp

end BasisAndPredecessors

/-! ### Nonpositive orthant, past cones, past balls, and nonpositive cubes -/

section OrthantConesAndCubes

/-- The nonpositive orthant $\{x \in \mathbb{Z}^d : \forall i,\, x_i \le 0\}$. -/
def eastNonposOrthant (d : ℕ) : Set (Fin d → ℤ) := {x | ∀ i, x i ≤ 0}

theorem eastNonposOrthant_def (d : ℕ) :
    eastNonposOrthant d = {x : Fin d → ℤ | ∀ i, x i ≤ 0} := rfl

@[simp, grind =]
theorem mem_eastNonposOrthant_iff {d : ℕ} {x : Fin d → ℤ} :
    x ∈ eastNonposOrthant d ↔ ∀ i : Fin d, x i ≤ 0 := Iff.rfl

/-- The past cone $\{y \in \mathbb{Z}^d : \forall i,\, y_i \le x_i\}$ of a site $x$. -/
def eastPastCone {d : ℕ} (x : Fin d → ℤ) : Set (Fin d → ℤ) := {y | ∀ i, y i ≤ x i}

theorem eastPastCone_def {d : ℕ} (x : Fin d → ℤ) :
    eastPastCone x = {y : Fin d → ℤ | ∀ i, y i ≤ x i} := rfl

@[simp, grind =]
theorem mem_eastPastCone_iff {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ eastPastCone x ↔ ∀ i : Fin d, y i ≤ x i := Iff.rfl

@[simp, grind =]
theorem eastPastCone_zero_eq_eastNonposOrthant (d : ℕ) :
    eastPastCone (0 : Fin d → ℤ) = eastNonposOrthant d := rfl

/-- If `y ∈ eastPastCone x`, then `eastPastCone y ⊆ eastPastCone x`. -/
theorem eastPastCone_subset_of_mem {d : ℕ} {x y : Fin d → ℤ} (hy : y ∈ eastPastCone x) :
    eastPastCone y ⊆ eastPastCone x :=
  fun _ hz i ↦ (hz i).trans (hy i)

/-- Every East predecessor of `x` lies in `eastPastCone x`. -/
theorem eastPredecessors_subset_eastPastCone {d : ℕ} (x : Fin d → ℤ) :
    (eastPredecessors x : Set (Fin d → ℤ)) ⊆ eastPastCone x :=
  fun _ hy ↦ le_of_mem_eastPredecessors (Finset.mem_coe.mp hy)

/-- Taking an East predecessor shrinks the past cone. -/
theorem eastPastCone_antitone_predecessors {d : ℕ} {x y : Fin d → ℤ}
    (hy : y ∈ eastPredecessors x) : eastPastCone y ⊆ eastPastCone x :=
  eastPastCone_subset_of_mem (le_of_mem_eastPredecessors hy)

/-- Finite past $\ell^1$-ball $\{y \in \mathrm{eastPastCone}\, x : \sum_i (x_i - y_i) \le K\}$,
constructed explicitly by filtering a coordinate box. -/
def eastPastBall {d : ℕ} (x : Fin d → ℤ) (K : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (x i - (K : ℤ)) (x i)).filter
    fun y ↦ ∑ i : Fin d, (x i - y i) ≤ (K : ℤ)

theorem eastPastBall_def {d : ℕ} (x : Fin d → ℤ) (K : ℕ) :
    eastPastBall x K =
      (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (x i - (K : ℤ)) (x i)).filter
        fun y ↦ ∑ i : Fin d, (x i - y i) ≤ (K : ℤ) := rfl

@[simp, grind =]
theorem mem_eastPastBall_iff {d : ℕ} {x y : Fin d → ℤ} {K : ℕ} :
    y ∈ eastPastBall x K ↔
      (∀ i : Fin d, y i ≤ x i) ∧ ∑ i : Fin d, (x i - y i) ≤ (K : ℤ) := by
  rw [eastPastBall_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hb, hs⟩ ↦ ⟨fun i ↦ (Finset.mem_Icc.mp (hb i)).2, hs⟩,
    fun ⟨hl, hs⟩ ↦ ⟨fun i ↦ Finset.mem_Icc.mpr ⟨?_, hl i⟩, hs⟩⟩
  linarith [Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hl j)) (Finset.mem_univ i)]

theorem self_mem_eastPastBall {d : ℕ} (x : Fin d → ℤ) (K : ℕ) : x ∈ eastPastBall x K :=
  mem_eastPastBall_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩

/-- Past balls are monotone in the radius `K`. -/
theorem eastPastBall_mono {d : ℕ} (x : Fin d → ℤ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    eastPastBall x K₁ ⊆ eastPastBall x K₂ := fun _ hy ↦ by
  rw [mem_eastPastBall_iff] at hy ⊢; exact ⟨hy.1, hy.2.trans (Int.ofNat_le.mpr hK)⟩

/-- Any East predecessor of a site in `eastPastBall x K` lies in `eastPastBall x (K + 1)`. -/
theorem mem_eastPastBall_succ_of_mem_eastPredecessors {d : ℕ} {x y z : Fin d → ℤ} {K : ℕ}
    (hy : y ∈ eastPastBall x K) (hz : z ∈ eastPredecessors y) : z ∈ eastPastBall x (K + 1) := by
  rw [mem_eastPastBall_iff] at hy ⊢
  refine ⟨fun i ↦ (le_of_mem_eastPredecessors hz i).trans (hy.1 i), ?_⟩
  have hsum_z := sum_eq_sub_one_of_mem_eastPredecessors hz
  have : ∑ i : Fin d, (x i - z i) = (∑ i : Fin d, (x i - y i)) + 1 := by
    simp only [Finset.sum_sub_distrib]; linarith
  push_cast; linarith [hy.2]

theorem eastPastBall_subset_eastPastCone {d : ℕ} (x : Fin d → ℤ) (K : ℕ) :
    (eastPastBall x K : Set (Fin d → ℤ)) ⊆ eastPastCone x :=
  fun _ hy ↦ (mem_eastPastBall_iff.mp (Finset.mem_coe.mp hy)).1

/-- The finite nonpositive cube $\{-m, \dots, 0\}^d \subseteq \mathbb{Z}^d$. -/
def eastNonposCube (d m : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) 0

theorem eastNonposCube_def (d m : ℕ) :
    eastNonposCube d m = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) 0 := rfl

@[simp, grind =]
theorem mem_eastNonposCube_iff {d m : ℕ} {x : Fin d → ℤ} :
    x ∈ eastNonposCube d m ↔ ∀ i : Fin d, -(m : ℤ) ≤ x i ∧ x i ≤ 0 := by
  simp [eastNonposCube_def]

theorem zero_mem_eastNonposCube (d m : ℕ) : (0 : Fin d → ℤ) ∈ eastNonposCube d m :=
  mem_eastNonposCube_iff.mpr fun _ ↦ ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m), le_rfl⟩

/-- The cardinality of `eastNonposCube d m` is `(m + 1) ^ d`. -/
@[simp, grind =]
theorem card_eastNonposCube (d m : ℕ) : (eastNonposCube d m).card = (m + 1) ^ d := by
  rw [eastNonposCube_def, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; omega

/-- Nonpositive cubes are monotone in the side length `m`. -/
theorem eastNonposCube_mono (d : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    eastNonposCube d m₁ ⊆ eastNonposCube d m₂ := fun _ hx ↦ by
  rw [mem_eastNonposCube_iff] at hx ⊢
  exact fun i ↦ ⟨by linarith [Int.ofNat_le.mpr hm, (hx i).1], (hx i).2⟩

theorem coe_eastNonposCube_subset_eastNonposOrthant (d m : ℕ) :
    (eastNonposCube d m : Set (Fin d → ℤ)) ⊆ eastNonposOrthant d :=
  fun _ hx i ↦ ((mem_eastNonposCube_iff.mp (Finset.mem_coe.mp hx)) i).2

/-- The coordinate sum of any site in `eastNonposCube d m` is at least `-d * m`. -/
theorem sum_neg_le_of_mem_eastNonposCube {d m : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ eastNonposCube d m) : -((d : ℤ) * (m : ℤ)) ≤ ∑ i : Fin d, x i := by
  simpa [Finset.sum_const, nsmul_eq_mul, mul_neg] using
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (mem_eastNonposCube_iff.mp hx i).1

/-- The coordinate sum of any site in `eastNonposCube d m` is nonpositive. -/
theorem sum_nonpos_of_mem_eastNonposCube {d m : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ eastNonposCube d m) : ∑ i : Fin d, x i ≤ 0 :=
  Finset.sum_nonpos fun i _ ↦ (mem_eastNonposCube_iff.mp hx i).2

end OrthantConesAndCubes

/-! ### Punctured boxes, observation boxes, order-convexity, and spanning trees -/

section PuncturedAndObsBox

variable {d : ℕ}

/-- Punctured nonnegative box $\bigl(\prod_{i=1}^d \{0, \dots, a_i\}\bigr) \setminus \{0\}$. -/
def eastPuncturedBox (a : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (0 : ℤ) (a i)).erase 0

theorem eastPuncturedBox_def (a : Fin d → ℕ) :
    eastPuncturedBox a =
      (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (0 : ℤ) (a i)).erase 0 := rfl

@[simp, grind =]
theorem mem_eastPuncturedBox_iff {a : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ eastPuncturedBox a ↔ x ≠ 0 ∧ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ (a i : ℤ) := by
  simp [eastPuncturedBox_def]

theorem zero_notMem_eastPuncturedBox (a : Fin d → ℕ) :
    (0 : Fin d → ℤ) ∉ eastPuncturedBox a := by simp

/-- The cardinality of `eastPuncturedBox a` is `∏ i, (a i + 1) - 1`. -/
@[simp, grind =]
theorem card_eastPuncturedBox (a : Fin d → ℕ) :
    (eastPuncturedBox a).card = (∏ i : Fin d, (a i + 1)) - 1 := by
  have h0 : (0 : Fin d → ℤ) ∈ Fintype.piFinset fun i : Fin d ↦ Finset.Icc (0 : ℤ) (a i) :=
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg (a i)⟩
  rw [eastPuncturedBox_def, Finset.card_erase_of_mem h0, Fintype.card_piFinset]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [Int.card_Icc]; omega

/-- Every punctured box `eastPuncturedBox a` is order-connected (order-convex) in `Fin d → ℤ`. -/
theorem ordConnected_eastPuncturedBox (a : Fin d → ℕ) :
    Set.OrdConnected (eastPuncturedBox a : Set (Fin d → ℤ)) := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rw [Finset.mem_coe, mem_eastPuncturedBox_iff] at hx hy ⊢
  refine ⟨fun hz0 ↦ hx.1 (funext fun i ↦ le_antisymm ((hz.1 i).trans (by simp [hz0])) (hx.2 i).1),
    fun i ↦ ⟨(hx.2 i).1.trans (hz.1 i), (hz.2 i).trans (hy.2 i).2⟩⟩

/-- General order-convex boundary theorem: if a finite set `Λ ⊆ ℤ^d` is order-connected, `x ∈ Λ`,
and `y ∈ eastPredecessors x` lies outside `Λ`, then the entire past cone of `y` is disjoint from
`Λ`. -/
theorem disjoint_eastPastCone_of_ordConnected {Λ : Finset (Fin d → ℤ)}
    (hΛ : Set.OrdConnected (Λ : Set (Fin d → ℤ))) {x y : Fin d → ℤ}
    (hx : x ∈ Λ) (hy : y ∈ eastPredecessors x) (hy_out : y ∉ Λ) :
    Disjoint (eastPastCone y) (Λ : Set (Fin d → ℤ)) :=
  Set.disjoint_left.mpr fun _ hzy hzΛ ↦ hy_out <|
    Finset.mem_coe.mp (hΛ.out hzΛ (Finset.mem_coe.mpr hx) ⟨hzy, le_of_mem_eastPredecessors hy⟩)

/-- Every site in `eastPuncturedBox a` has at least one strictly positive coordinate. -/
theorem exists_pos_coord_of_mem_eastPuncturedBox {a : Fin d → ℕ} {x : Fin d → ℤ}
    (hx : x ∈ eastPuncturedBox a) : (Finset.univ.filter fun i : Fin d ↦ 0 < x i).Nonempty := by
  rw [mem_eastPuncturedBox_iff] at hx; by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  refine hx.1 (funext fun i ↦ le_antisymm (not_lt.mp fun hp ↦ ?_) (hx.2 i).1)
  have hm : i ∈ Finset.univ.filter fun j : Fin d ↦ 0 < x j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
  rw [h] at hm; exact Finset.notMem_empty i hm

/-- Smallest index `i : Fin d` with positive coordinate `0 < x.1 i` for `x ∈ eastPuncturedBox a`. -/
def eastPuncturedBoxFirstPos (a : Fin d → ℕ) (x : ↥(eastPuncturedBox a)) : Fin d :=
  (Finset.univ.filter fun i : Fin d ↦ 0 < x.1 i).min'
    (exists_pos_coord_of_mem_eastPuncturedBox x.2)

theorem eastPuncturedBoxFirstPos_def (a : Fin d → ℕ) (x : ↥(eastPuncturedBox a)) :
    eastPuncturedBoxFirstPos a x =
      (Finset.univ.filter fun i : Fin d ↦ 0 < x.1 i).min'
        (exists_pos_coord_of_mem_eastPuncturedBox x.2) := rfl

theorem eastPuncturedBoxFirstPos_pos (a : Fin d → ℕ) (x : ↥(eastPuncturedBox a)) :
    0 < x.1 (eastPuncturedBoxFirstPos a x) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (exists_pos_coord_of_mem_eastPuncturedBox x.2))).2

/-- Decreasing the first positive coordinate of `x ∈ eastPuncturedBox a` by `1` stays inside
`eastPuncturedBox a` whenever the result is nonzero. -/
theorem sub_eastBasisVec_firstPos_mem_eastPuncturedBox {a : Fin d → ℕ}
    (x : ↥(eastPuncturedBox a))
    (hne : x.1 - eastBasisVec (eastPuncturedBoxFirstPos a x) ≠ 0) :
    x.1 - eastBasisVec (eastPuncturedBoxFirstPos a x) ∈ eastPuncturedBox a := by
  rw [mem_eastPuncturedBox_iff]; refine ⟨hne, fun j ↦ ?_⟩
  have hx := (mem_eastPuncturedBox_iff.mp x.2).2 j
  by_cases hji : j = eastPuncturedBoxFirstPos a x
  · subst hji; have := eastPuncturedBoxFirstPos_pos a x
    simp only [Pi.sub_apply, eastBasisVec_apply, ↓reduceIte]; omega
  · simp only [Pi.sub_apply, eastBasisVec_apply, hji, ↓reduceIte, sub_zero]; exact hx

/-- Explicit spanning-tree parent map on `eastPuncturedBox a`: decreases the first positive
coordinate of `x` by `1`, returning `none` precisely when that yields `0`. -/
def eastPuncturedBoxParent (a : Fin d → ℕ) (x : ↥(eastPuncturedBox a)) :
    Option ↥(eastPuncturedBox a) :=
  if hu : x.1 - eastBasisVec (eastPuncturedBoxFirstPos a x) = 0 then none
  else some ⟨x.1 - eastBasisVec (eastPuncturedBoxFirstPos a x),
    sub_eastBasisVec_firstPos_mem_eastPuncturedBox x hu⟩

theorem eastPuncturedBoxParent_def (a : Fin d → ℕ) (x : ↥(eastPuncturedBox a)) :
    eastPuncturedBoxParent a x =
      if hu : x.1 - eastBasisVec (eastPuncturedBoxFirstPos a x) = 0 then none
      else some ⟨x.1 - eastBasisVec (eastPuncturedBoxFirstPos a x),
        sub_eastBasisVec_firstPos_mem_eastPuncturedBox x hu⟩ := rfl

/-- `eastPuncturedBoxParent a x = none` if and only if the origin is an East predecessor of `x`. -/
theorem eastPuncturedBoxParent_none_iff (a : Fin d → ℕ) (x : ↥(eastPuncturedBox a)) :
    eastPuncturedBoxParent a x = none ↔ (0 : Fin d → ℤ) ∈ eastPredecessors x.1 := by
  constructor
  · intro h; rw [eastPuncturedBoxParent_def] at h; split_ifs at h with hu
    rw [← hu]; exact sub_eastBasisVec_mem_eastPredecessors x.1 (eastPuncturedBoxFirstPos a x)
  · intro h; rcases mem_eastPredecessors_iff.mp h with ⟨k, hk⟩
    have hxk : x.1 = eastBasisVec k := sub_eq_zero.mp hk.symm
    have hpos := eastPuncturedBoxFirstPos_pos a x; rw [hxk, eastBasisVec_apply] at hpos
    have hi0 : eastPuncturedBoxFirstPos a x = k := by by_contra hne; simp [hne] at hpos
    rw [eastPuncturedBoxParent_def]; simp [hi0, hxk]

/-- Whenever `eastPuncturedBoxParent a x = some u`, `u` is an East predecessor of `x`. -/
theorem eastPuncturedBoxParent_some_mem_eastPredecessors (a : Fin d → ℕ)
    {x u : ↥(eastPuncturedBox a)} (h : eastPuncturedBoxParent a x = some u) :
    u.1 ∈ eastPredecessors x.1 := by
  rw [eastPuncturedBoxParent_def] at h; split_ifs at h with hu
  rw [(congrArg Subtype.val (Option.some.inj h)).symm]
  exact sub_eastBasisVec_mem_eastPredecessors x.1 (eastPuncturedBoxFirstPos a x)

/-- The parent relation on `eastPuncturedBox a` is well-founded (every step strictly lowers the
nonnegative coordinate sum by `1`). -/
theorem eastPuncturedBoxParent_wf (a : Fin d → ℕ) :
    WellFounded (fun u v : ↥(eastPuncturedBox a) ↦ eastPuncturedBoxParent a v = some u) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun x : ↥(eastPuncturedBox a) ↦
    (∑ i : Fin d, x.1 i).toNat) ?_ (InvImage.wf _ wellFounded_lt)
  intro u v h
  have hsum := sum_eq_sub_one_of_mem_eastPredecessors
    (eastPuncturedBoxParent_some_mem_eastPredecessors a h)
  have hu_nn : 0 ≤ ∑ i : Fin d, u.1 i :=
    Finset.sum_nonneg fun i _ ↦ ((mem_eastPuncturedBox_iff.mp u.2).2 i).1
  change (∑ i : Fin d, u.1 i).toNat < (∑ i : Fin d, v.1 i).toNat; omega

/-- Observation box $\Lambda(r) = \{0, \dots, \lfloor r \rfloor\}^d \setminus \{0\}$ (empty when
$r < 1$, using `Int.toNat` clamping for $r < 0$). -/
noncomputable def eastObsBox (d : ℕ) (r : ℝ) : Finset (Fin d → ℤ) :=
  eastPuncturedBox (fun _ : Fin d ↦ ⌊r⌋.toNat)

theorem eastObsBox_def (d : ℕ) (r : ℝ) :
    eastObsBox d r = eastPuncturedBox (fun _ : Fin d ↦ ⌊r⌋.toNat) := rfl

@[simp, grind =]
theorem mem_eastObsBox_iff {r : ℝ} {x : Fin d → ℤ} :
    x ∈ eastObsBox d r ↔ x ≠ 0 ∧ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ (⌊r⌋.toNat : ℤ) :=
  mem_eastPuncturedBox_iff

/-- For `0 ≤ r`, membership in `eastObsBox d r` avoids the `Int.toNat` clamp. -/
theorem mem_eastObsBox_iff_of_nonneg {r : ℝ} (hr : 0 ≤ r) {x : Fin d → ℤ} :
    x ∈ eastObsBox d r ↔ x ≠ 0 ∧ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ ⌊r⌋ := by
  rw [mem_eastObsBox_iff, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hr)]

/-- For `r < 1`, the observation box `eastObsBox d r` is empty. -/
theorem eastObsBox_eq_empty_of_lt_one {r : ℝ} (hr : r < 1) : eastObsBox d r = ∅ := by
  have hfl : ⌊r⌋ ≤ 0 := by have : ⌊r⌋ < 1 := Int.floor_lt.mpr (by exact_mod_cast hr); omega
  ext x; simp only [mem_eastObsBox_iff, Finset.notMem_empty, iff_false, not_and]
  intro hne hb; exact hne (funext fun i ↦ by have := hb i; simp only [Pi.zero_apply]; omega)

@[simp, grind =]
theorem card_eastObsBox (d : ℕ) (r : ℝ) : (eastObsBox d r).card = (⌊r⌋.toNat + 1) ^ d - 1 := by
  rw [eastObsBox_def, card_eastPuncturedBox, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Upper bound `(eastObsBox d r).card ≤ (⌊r⌋.toNat + 1) ^ d`. -/
theorem card_eastObsBox_le_pow (d : ℕ) (r : ℝ) :
    (eastObsBox d r).card ≤ (⌊r⌋.toNat + 1) ^ d := by
  rw [card_eastObsBox]; exact Nat.sub_le _ 1

/-- Observation boxes are monotone in the radius `r`. -/
theorem eastObsBox_mono (d : ℕ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    eastObsBox d r₁ ⊆ eastObsBox d r₂ := fun _ hx ↦ by
  rw [mem_eastObsBox_iff] at hx ⊢
  have hfl : (⌊r₁⌋.toNat : ℤ) ≤ (⌊r₂⌋.toNat : ℤ) :=
    Int.ofNat_le.mpr (Int.toNat_le_toNat (Int.floor_mono hr))
  exact ⟨hx.1, fun i ↦ ⟨(hx.2 i).1, (hx.2 i).2.trans hfl⟩⟩

/-- Every observation box `eastObsBox d r` is order-connected in `Fin d → ℤ`. -/
theorem ordConnected_eastObsBox (d : ℕ) (r : ℝ) :
    Set.OrdConnected (eastObsBox d r : Set (Fin d → ℤ)) :=
  ordConnected_eastPuncturedBox (fun _ : Fin d ↦ ⌊r⌋.toNat)

end PuncturedAndObsBox

/-! ### Diagonal hyperplanes, strict past orthant, and oriented predecessor walks -/

section HyperplanesAndWalks

/-- Diagonal hyperplane $\{x \in \{-m, \dots, 0\}^d : \sum_i x_i = -k\}$. -/
def eastDiagHyperplane (d m k : ℕ) : Finset (Fin d → ℤ) :=
  (eastNonposCube d m).filter fun x ↦ ∑ i : Fin d, x i = -(k : ℤ)

theorem eastDiagHyperplane_def (d m k : ℕ) :
    eastDiagHyperplane d m k =
      (eastNonposCube d m).filter fun x ↦ ∑ i : Fin d, x i = -(k : ℤ) := rfl

@[simp, grind =]
theorem mem_eastDiagHyperplane_iff {d m k : ℕ} {x : Fin d → ℤ} :
    x ∈ eastDiagHyperplane d m k ↔
      (∀ i : Fin d, -(m : ℤ) ≤ x i ∧ x i ≤ 0) ∧ ∑ i : Fin d, x i = -(k : ℤ) := by
  simp [eastDiagHyperplane_def]

/-- Strict past orthant $\{x \in \mathbb{Z}_{\le 0}^d : \sum_i x_i < -k\}$. -/
def eastStrictPastOrthant (d k : ℕ) : Set (Fin d → ℤ) :=
  {x ∈ eastNonposOrthant d | ∑ i : Fin d, x i < -(k : ℤ)}

theorem eastStrictPastOrthant_def (d k : ℕ) :
    eastStrictPastOrthant d k =
      {x ∈ eastNonposOrthant d | ∑ i : Fin d, x i < -(k : ℤ)} := rfl

@[simp, grind =]
theorem mem_eastStrictPastOrthant_iff {d k : ℕ} {x : Fin d → ℤ} :
    x ∈ eastStrictPastOrthant d k ↔
      (∀ i : Fin d, x i ≤ 0) ∧ ∑ i : Fin d, x i < -(k : ℤ) := Iff.rfl

/-- At the same level `k`, `eastStrictPastOrthant d k` and `eastDiagHyperplane d m k` are
disjoint. -/
theorem disjoint_eastStrictPastOrthant_eastDiagHyperplane (d m k : ℕ) :
    Disjoint (eastStrictPastOrthant d k) (eastDiagHyperplane d m k : Set (Fin d → ℤ)) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [(mem_eastStrictPastOrthant_iff.mp h1).2,
      (mem_eastDiagHyperplane_iff.mp (Finset.mem_coe.mp h2)).2]

/-- Every East predecessor of a nonpositive site with sum `≤ -k` lies in
`eastStrictPastOrthant d k`. -/
theorem eastPredecessors_subset_eastStrictPastOrthant {d k : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ eastNonposOrthant d) (hsum : ∑ i : Fin d, x i ≤ -(k : ℤ)) :
    (eastPredecessors x : Set (Fin d → ℤ)) ⊆ eastStrictPastOrthant d k := fun _ hy ↦ by
  have hy' : _ ∈ eastPredecessors x := Finset.mem_coe.mp hy
  refine ⟨fun i ↦ (le_of_mem_eastPredecessors hy' i).trans (hx i), ?_⟩
  linarith [sum_eq_sub_one_of_mem_eastPredecessors hy']

/-- Any diagonal hyperplane at level `ℓ > k` is contained in `eastStrictPastOrthant d k`. -/
theorem eastDiagHyperplane_subset_eastStrictPastOrthant {d m k ℓ : ℕ} (h : k < ℓ) :
    (eastDiagHyperplane d m ℓ : Set (Fin d → ℤ)) ⊆ eastStrictPastOrthant d k := fun _ hx ↦ by
  have hx' := mem_eastDiagHyperplane_iff.mp (Finset.mem_coe.mp hx)
  exact ⟨fun i ↦ (hx'.1 i).2, by omega⟩

/-- Every East predecessor of a site on `eastDiagHyperplane d m k` lies in
`eastStrictPastOrthant d k`. -/
theorem eastPredecessors_eastDiagHyperplane_subset_eastStrictPastOrthant {d m k : ℕ}
    {x : Fin d → ℤ} (hx : x ∈ eastDiagHyperplane d m k) :
    (eastPredecessors x : Set (Fin d → ℤ)) ⊆ eastStrictPastOrthant d k :=
  have hx' := mem_eastDiagHyperplane_iff.mp hx
  eastPredecessors_subset_eastStrictPastOrthant (fun i ↦ (hx'.1 i).2) hx'.2.le

/-- An oriented predecessor walk in $\mathbb{Z}^d$ is a list $w = [w_0, \dots, w_n]$ such that
$w_{j+1} \in \mathrm{eastPredecessors}(w_j)$ for every step $j$. -/
def IsEastOrientedWalk {d : ℕ} (w : List (Fin d → ℤ)) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < w.length), w[j + 1] ∈ eastPredecessors w[j]

theorem isEastOrientedWalk_def {d : ℕ} (w : List (Fin d → ℤ)) :
    IsEastOrientedWalk w =
      ∀ (j : ℕ) (hj : j + 1 < w.length), w[j + 1] ∈ eastPredecessors w[j] := rfl

/-- Along an oriented predecessor walk `w`, the coordinate sum at index `j` decreases by `j`. -/
theorem IsEastOrientedWalk.sum_getElem {d : ℕ} {w : List (Fin d → ℤ)}
    (hw : IsEastOrientedWalk w) :
    ∀ {j : ℕ} (hj : j < w.length),
      ∑ i : Fin d, w[j] i = (∑ i : Fin d, (w[0]'(Nat.zero_lt_of_lt hj)) i) - (j : ℤ) := by
  intro j; induction j with
  | zero => intro hj; simp
  | succ j ih =>
    intro hj
    have hstep := sum_eq_sub_one_of_mem_eastPredecessors (hw j hj)
    have hprev := ih (Nat.lt_of_succ_lt hj)
    push_cast; linarith

/-- Every oriented predecessor walk visits distinct vertices (`w.Nodup`). -/
theorem IsEastOrientedWalk.nodup {d : ℕ} {w : List (Fin d → ℤ)}
    (hw : IsEastOrientedWalk w) : w.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
  dsimp only at heq
  have hsum : ∑ i : Fin d, w[j₁] i = ∑ i : Fin d, w[j₂] i := by rw [heq]
  rw [hw.sum_getElem hj₁, hw.sum_getElem hj₂] at hsum
  have hj : j₁ = j₂ := by omega
  subst hj; rfl

/-- Discrete intermediate-value hitting theorem: an oriented predecessor walk inside
`eastNonposCube d m` starting at level `≤ k` and ending at level `≥ k` must hit
`eastDiagHyperplane d m k`. -/
theorem IsEastOrientedWalk.exists_mem_eastDiagHyperplane {d m k : ℕ} {w : List (Fin d → ℤ)}
    (hw : IsEastOrientedWalk w) (hne : 0 < w.length)
    (hcube : ∀ x ∈ w, x ∈ eastNonposCube d m)
    (hstart : -(∑ i : Fin d, (w[0]'hne) i) ≤ (k : ℤ))
    (hend : (k : ℤ) ≤ -(∑ i : Fin d, (w[w.length - 1]'(Nat.sub_lt hne Nat.one_pos)) i)) :
    ∃ x ∈ w, x ∈ eastDiagHyperplane d m k := by
  set s₀ : ℤ := ∑ i : Fin d, (w[0]'hne) i
  set j : ℕ := ((k : ℤ) + s₀).toNat
  have hj_cast : (j : ℤ) = (k : ℤ) + s₀ := Int.toNat_of_nonneg (by linarith)
  have hlast := hw.sum_getElem (Nat.sub_lt hne Nat.one_pos)
  have hj_lt : j < w.length := by
    have : (j : ℤ) ≤ ((w.length - 1 : ℕ) : ℤ) := by linarith
    omega
  refine ⟨w[j], List.getElem_mem hj_lt, mem_eastDiagHyperplane_iff.mpr
    ⟨mem_eastNonposCube_iff.mp (hcube _ (List.getElem_mem hj_lt)), ?_⟩⟩
  rw [hw.sum_getElem hj_lt, hj_cast]; ring

/-- Finite boundary exit lemma: any site in the outer shell
`eastNonposCube d m \ eastNonposCube d (m - 1)` has coordinate sum at most `-m`. -/
theorem sum_le_neg_of_mem_eastNonposCube_sdiff {d m : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ eastNonposCube d m \ eastNonposCube d (m - 1)) :
    ∑ i : Fin d, x i ≤ -(m : ℤ) := by
  rcases Finset.mem_sdiff.mp hx with ⟨hmem, hnot⟩
  by_cases hm : m = 0
  · subst hm; exact (hnot hmem).elim
  · rw [mem_eastNonposCube_iff] at hmem hnot; push Not at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub (Nat.one_le_iff_ne_zero.mpr hm)
    have hxi0 : x i₀ ≤ -(m : ℤ) := by
      by_cases hlt : -((m - 1 : ℕ) : ℤ) ≤ x i₀
      · exact (not_le.mpr (hi₀ hlt) (hmem i₀).2).elim
      · omega
    have hneg : -x i₀ ≤ ∑ i : Fin d, (-x i) :=
      Finset.single_le_sum (fun i _ ↦ neg_nonneg.mpr (hmem i).2) (Finset.mem_univ i₀)
    simp only [Finset.sum_neg_distrib] at hneg; linarith

end HyperplanesAndWalks

/-! ### Coordinate-prefix corner paths and 1D segments -/

section CoordPrefixAndSegment

variable {d : ℕ}

/-- Coordinate-prefix corner site `(0, ..., 0, y_k, ..., y_{d-1})` obtained by zeroing the first
`k` coordinates of `y`. -/
def eastCoordPrefix (y : Fin d → ℤ) (k : ℕ) : Fin d → ℤ :=
  fun j ↦ if (j : ℕ) < k then 0 else y j

theorem eastCoordPrefix_def (y : Fin d → ℤ) (k : ℕ) :
    eastCoordPrefix y k = fun j : Fin d ↦ if (j : ℕ) < k then 0 else y j := rfl

@[simp, grind =]
theorem eastCoordPrefix_apply (y : Fin d → ℤ) (k : ℕ) (j : Fin d) :
    eastCoordPrefix y k j = if (j : ℕ) < k then 0 else y j := rfl

@[simp, grind =]
theorem eastCoordPrefix_zero (y : Fin d → ℤ) : eastCoordPrefix y 0 = y := by ext j; simp

theorem eastCoordPrefix_of_ge (y : Fin d → ℤ) {k : ℕ} (hk : d ≤ k) :
    eastCoordPrefix y k = 0 := by ext j; simp [Nat.lt_of_lt_of_le j.isLt hk]

@[simp, grind =]
theorem eastCoordPrefix_self (y : Fin d → ℤ) : eastCoordPrefix y d = 0 :=
  eastCoordPrefix_of_ge y le_rfl

/-- Successor coordinate-evaluation identity for `eastCoordPrefix`. -/
theorem eastCoordPrefix_succ_apply (y : Fin d → ℤ) (k : ℕ) (j : Fin d) :
    eastCoordPrefix y (k + 1) j = if (j : ℕ) = k then 0 else eastCoordPrefix y k j := by
  simp only [eastCoordPrefix_apply]
  by_cases hlt : (j : ℕ) < k
  · simp [hlt, ne_of_lt hlt, Nat.lt_succ_of_lt hlt]
  · by_cases heq : (j : ℕ) = k
    · simp [heq]
    · have : ¬ (j : ℕ) < k + 1 := by omega
      simp [hlt, heq, this]

/-- One-dimensional coordinate segment
`{(0, ..., 0, c, y_{i+1}, ..., y_{d-1}) : y i < c ∧ c ≤ 0}` (empty when `0 ≤ y i`). -/
def eastCoordSegment (y : Fin d → ℤ) (i : Fin d) : Finset (Fin d → ℤ) :=
  (Finset.Ioc (y i) 0).image (fun c : ℤ ↦ Function.update (eastCoordPrefix y i) i c)

theorem eastCoordSegment_def (y : Fin d → ℤ) (i : Fin d) :
    eastCoordSegment y i =
      (Finset.Ioc (y i) 0).image (fun c : ℤ ↦ Function.update (eastCoordPrefix y i) i c) := rfl

@[simp, grind =]
theorem mem_eastCoordSegment_iff {y : Fin d → ℤ} {i : Fin d} {x : Fin d → ℤ} :
    x ∈ eastCoordSegment y i ↔
      y i < x i ∧ x i ≤ 0 ∧
        ∀ j : Fin d, j ≠ i → x j = if (j : ℕ) < (i : ℕ) then 0 else y j := by
  rw [eastCoordSegment_def, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩; rw [Finset.mem_Ioc] at hc
    exact ⟨by simpa using hc.1, by simpa using hc.2, fun j hj ↦ by simp [Function.update_of_ne hj]⟩
  · rintro ⟨hgt, hle, hrest⟩
    refine ⟨x i, Finset.mem_Ioc.mpr ⟨hgt, hle⟩, funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, hrest j hj]

/-- When `0 ≤ y i`, the 1D coordinate segment `eastCoordSegment y i` is empty. -/
theorem eastCoordSegment_eq_empty_of_nonneg {y : Fin d → ℤ} {i : Fin d} (hy : 0 ≤ y i) :
    eastCoordSegment y i = ∅ := by
  rw [eastCoordSegment_def, Finset.Ioc_eq_empty (not_lt.mpr hy), Finset.image_empty]

/-- For `y i ≤ 0`, the cardinality of `eastCoordSegment y i` is `(y i).natAbs`. -/
theorem card_eastCoordSegment {y : Fin d → ℤ} {i : Fin d} (hy : y i ≤ 0) :
    (eastCoordSegment y i).card = (y i).natAbs := by
  rw [eastCoordSegment_def, Finset.card_image_of_injective _ fun _ _ h ↦ by
    simpa using congrFun h i, Int.card_Ioc]
  omega

/-- Every 1D coordinate segment `eastCoordSegment y i` is order-connected in `Fin d → ℤ`. -/
theorem ordConnected_eastCoordSegment (y : Fin d → ℤ) (i : Fin d) :
    Set.OrdConnected (eastCoordSegment y i : Set (Fin d → ℤ)) := by
  refine ⟨fun u hu v hv z hz ↦ ?_⟩
  rw [Finset.mem_coe, mem_eastCoordSegment_iff] at hu hv ⊢
  exact ⟨lt_of_lt_of_le hu.1 (hz.1 i), (hz.2 i).trans hv.2.1, fun j hj ↦
    le_antisymm ((hz.2 j).trans (hv.2.2 j hj).le) ((hu.2.2 j hj).symm.le.trans (hz.1 j))⟩

/-- When `y i < 0`, the upper corner `eastCoordPrefix y (i + 1)` belongs to
`eastCoordSegment y i`. -/
theorem eastCoordPrefix_succ_mem_eastCoordSegment {y : Fin d → ℤ} {i : Fin d} (hy : y i < 0) :
    eastCoordPrefix y ((i : ℕ) + 1) ∈ eastCoordSegment y i := by
  rw [mem_eastCoordSegment_iff]
  refine ⟨by simp [hy], by simp, fun j hj ↦ ?_⟩
  have hlt : (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ) := by
    have : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj (Fin.ext h); omega
  simp [hlt]

/-- The lower corner `eastCoordPrefix y i` never belongs to `eastCoordSegment y i`. -/
theorem eastCoordPrefix_notMem_eastCoordSegment (y : Fin d → ℤ) (i : Fin d) :
    eastCoordPrefix y i ∉ eastCoordSegment y i := by
  rw [mem_eastCoordSegment_iff]; rintro ⟨hgt, _, _⟩; simp at hgt

/-- Decrementing coordinate `i` inside `eastCoordSegment y i` stays in `eastCoordSegment y i`
whenever the result is distinct from `eastCoordPrefix y i`. -/
theorem sub_eastBasisVec_mem_eastCoordSegment {y : Fin d → ℤ} {i : Fin d}
    (x : ↥(eastCoordSegment y i)) (hne : x.1 - eastBasisVec i ≠ eastCoordPrefix y i) :
    x.1 - eastBasisVec i ∈ eastCoordSegment y i := by
  have hx := mem_eastCoordSegment_iff.mp x.2; rw [mem_eastCoordSegment_iff]
  refine ⟨?_, ?_, fun j hj ↦ by simp [hj, hx.2.2 j hj]⟩
  · have hneq : x.1 i - 1 ≠ y i := fun heq ↦ hne <| funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [heq]
      · simp [hj, hx.2.2 j hj]
    simp only [Pi.sub_apply, eastBasisVec_apply, ↓reduceIte]; omega
  · simp only [Pi.sub_apply, eastBasisVec_apply, ↓reduceIte]; omega

/-- Explicit 1D-path spanning-tree parent map on `eastCoordSegment y i`: decreases the `i`-th
coordinate by `1`, returning `none` precisely when that yields `eastCoordPrefix y i`. -/
def eastCoordSegmentParent (y : Fin d → ℤ) (i : Fin d)
    (x : ↥(eastCoordSegment y i)) : Option ↥(eastCoordSegment y i) :=
  if hu : x.1 - eastBasisVec i = eastCoordPrefix y i then none
  else some ⟨x.1 - eastBasisVec i, sub_eastBasisVec_mem_eastCoordSegment x hu⟩

theorem eastCoordSegmentParent_def (y : Fin d → ℤ) (i : Fin d)
    (x : ↥(eastCoordSegment y i)) :
    eastCoordSegmentParent y i x =
      if hu : x.1 - eastBasisVec i = eastCoordPrefix y i then none
      else some ⟨x.1 - eastBasisVec i, sub_eastBasisVec_mem_eastCoordSegment x hu⟩ := rfl

/-- `eastCoordSegmentParent y i x = none` iff stepping down along `e_i` hits
`eastCoordPrefix y i`. -/
theorem eastCoordSegmentParent_none_iff (y : Fin d → ℤ) (i : Fin d)
    (x : ↥(eastCoordSegment y i)) :
    eastCoordSegmentParent y i x = none ↔ x.1 - eastBasisVec i = eastCoordPrefix y i := by
  rw [eastCoordSegmentParent_def]; split_ifs with hu <;> simp [hu]

/-- Whenever `eastCoordSegmentParent y i x = some u`, `u` is an East predecessor of `x`. -/
theorem eastCoordSegmentParent_some_mem_eastPredecessors (y : Fin d → ℤ) (i : Fin d)
    {x u : ↥(eastCoordSegment y i)} (h : eastCoordSegmentParent y i x = some u) :
    u.1 ∈ eastPredecessors x.1 := by
  rw [eastCoordSegmentParent_def] at h; split_ifs at h with hu
  rw [(congrArg Subtype.val (Option.some.inj h)).symm]
  exact sub_eastBasisVec_mem_eastPredecessors x.1 i

/-- The parent relation on `eastCoordSegment y i` is well-founded (every step strictly lowers the
positive quantity `x.1 i - y i` by `1`). -/
theorem eastCoordSegmentParent_wf (y : Fin d → ℤ) (i : Fin d) :
    WellFounded (fun u v : ↥(eastCoordSegment y i) ↦ eastCoordSegmentParent y i v = some u) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun x : ↥(eastCoordSegment y i) ↦
    (x.1 i - y i).toNat) ?_ (InvImage.wf _ wellFounded_lt)
  intro u v h; rw [eastCoordSegmentParent_def] at h; split_ifs at h with hu
  have hval : u.1 = v.1 - eastBasisVec i := (congrArg Subtype.val (Option.some.inj h)).symm
  have hv_gt := (mem_eastCoordSegment_iff.mp v.2).1
  have hu_gt := (mem_eastCoordSegment_iff.mp u.2).1
  have hcoord : u.1 i = v.1 i - 1 := by simpa using congrFun hval i
  change (u.1 i - y i).toNat < (v.1 i - y i).toNat; omega

end CoordPrefixAndSegment

/-! ### General observable support and supremum norm on `Λ → Bool` -/

section SupportAndSupNorm

variable {Λ : Type*}

/-- An observable $f : (\Lambda \to \mathrm{Bool}) \to \mathbb{R}$ is supported in a (possibly
infinite) subset $S \subseteq \Lambda$ if $f(\eta) = f(\eta')$ whenever $\eta$ and $\eta'$ agree on
$S$. -/
def HasEastSupport (S : Set Λ) (f : (Λ → Bool) → ℝ) : Prop :=
  ∀ η η' : Λ → Bool, (∀ x ∈ S, η x = η' x) → f η = f η'

theorem hasEastSupport_def (S : Set Λ) (f : (Λ → Bool) → ℝ) :
    HasEastSupport S f =
      ∀ η η' : Λ → Bool, (∀ x ∈ S, η x = η' x) → f η = f η' := rfl

/-- On finite subsets `I : Finset Λ`, `HasEastSupport (I : Set Λ)` coincides with
`HasCylinderSupport I`. -/
@[simp, grind =]
theorem hasEastSupport_coe_iff_hasCylinderSupport (I : Finset Λ) (f : (Λ → Bool) → ℝ) :
    HasEastSupport (I : Set Λ) f ↔ HasCylinderSupport I f :=
  ⟨fun hf _ _ h ↦ hf _ _ h, fun hf _ _ h ↦ hf h⟩

/-- Monotonicity of `HasEastSupport` under set inclusion $S \subseteq T$. -/
theorem hasEastSupport_mono {S T : Set Λ} (hST : S ⊆ T) {f : (Λ → Bool) → ℝ}
    (hf : HasEastSupport S f) : HasEastSupport T f :=
  fun η η' h ↦ hf η η' fun x hx ↦ h x (hST hx)

/-- Every constant observable is supported on any subset `S`. -/
theorem hasEastSupport_const (S : Set Λ) (c : ℝ) : HasEastSupport S (fun _ ↦ c) :=
  fun _ _ _ ↦ rfl

/-- An observable is supported on `∅` if and only if it is constant. -/
theorem hasEastSupport_empty_iff_const (f : (Λ → Bool) → ℝ) :
    HasEastSupport (∅ : Set Λ) f ↔ ∃ c : ℝ, f = fun _ ↦ c :=
  ⟨fun hf ↦ ⟨f (fun _ ↦ false), funext fun η ↦ hf η (fun _ ↦ false) (by simp)⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ hasEastSupport_const ∅ c⟩

/-- Subtracting a constant preserves `HasEastSupport`. -/
theorem hasEastSupport_sub_const {S : Set Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasEastSupport S f) (c : ℝ) : HasEastSupport S (fun η ↦ f η - c) :=
  fun η η' h ↦ by simp [hf η η' h]

/-- Supremum norm $\|f\|_\infty = \sup_{\eta \in \mathrm{Bool}^\Lambda} |f(\eta)|$ of an observable
$f : (\Lambda \to \mathrm{Bool}) \to \mathbb{R}$. For unbounded observables, Mathlib's totalized
`ciSup` defaults to `0`; always pair with a `BddAbove (Set.range fun η ↦ |f η|)` guard. -/
noncomputable def eastSupNorm (f : (Λ → Bool) → ℝ) : ℝ := ⨆ η : Λ → Bool, |f η|

theorem eastSupNorm_def (f : (Λ → Bool) → ℝ) : eastSupNorm f = ⨆ η : Λ → Bool, |f η| := rfl

theorem eastSupNorm_nonneg (f : (Λ → Bool) → ℝ) : 0 ≤ eastSupNorm f :=
  Real.iSup_nonneg fun η ↦ abs_nonneg (f η)

/-- Pointwise bound `|f η| ≤ eastSupNorm f` under the explicit `BddAbove` guard. -/
theorem abs_le_eastSupNorm {f : (Λ → Bool) → ℝ}
    (hbdd : BddAbove (Set.range fun η : Λ → Bool ↦ |f η|)) (η : Λ → Bool) :
    |f η| ≤ eastSupNorm f :=
  le_ciSup hbdd η

/-- Every cylinder-supported observable has `BddAbove` absolute-value range. -/
theorem HasCylinderSupport.bddAbove_range_abs {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) : BddAbove (Set.range fun η : Λ → Bool ↦ |f η|) :=
  let ⟨C, _, hC⟩ := hf.exists_abs_le; ⟨C, Set.forall_mem_range.mpr hC⟩

/-- Every cylinder-supported observable satisfies `|f η| ≤ eastSupNorm f` at all configurations. -/
theorem HasCylinderSupport.abs_le_eastSupNorm {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) (η : Λ → Bool) : |f η| ≤ eastSupNorm f :=
  ProbabilityTheory.abs_le_eastSupNorm hf.bddAbove_range_abs η

@[simp]
theorem eastSupNorm_const (c : ℝ) : eastSupNorm (fun _ : Λ → Bool ↦ c) = |c| := by
  rw [eastSupNorm_def]; exact ciSup_const

/-- Positive homogeneity of `eastSupNorm`: `‖c · f‖_∞ = |c| · ‖f‖_∞`. -/
theorem eastSupNorm_const_mul (c : ℝ) (f : (Λ → Bool) → ℝ) :
    eastSupNorm (fun η ↦ c * f η) = |c| * eastSupNorm f := by
  simp only [eastSupNorm_def, abs_mul]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) (fun η : Λ → Bool ↦ |f η|)).symm

/-- Triangle inequality for differences under explicit `BddAbove` guards on both observables. -/
theorem eastSupNorm_sub_le {f g : (Λ → Bool) → ℝ}
    (hf : BddAbove (Set.range fun η : Λ → Bool ↦ |f η|))
    (hg : BddAbove (Set.range fun η : Λ → Bool ↦ |g η|)) :
    eastSupNorm (fun η ↦ f η - g η) ≤ eastSupNorm f + eastSupNorm g := by
  rw [eastSupNorm_def]
  exact ciSup_le fun η ↦ (abs_sub (f η) (g η)).trans
    (add_le_add (abs_le_eastSupNorm hf η) (abs_le_eastSupNorm hg η))

end SupportAndSupNorm

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete 2D witness for `eastObsBox`, `eastPuncturedBox`, and `eastPuncturedBoxParent`:
`eastObsBox 2 1` has cardinality `3`, `eastObsBox 2 (1 / 2) = ∅`, `0 ∉ eastObsBox 2 1`, and
`eastPuncturedBox (fun _ ↦ 1)` contains both a root (`none` parent) and a non-root (`some` parent).
-/
theorem exists_nontrivial_eastPuncturedBox_and_parent :
    let a : Fin 2 → ℕ := fun _ ↦ 1
    (eastObsBox 2 1).card = 3 ∧ eastObsBox 2 (1 / 2) = ∅ ∧ (0 : Fin 2 → ℤ) ∉ eastObsBox 2 1 ∧
      ∃ x₁ x₂ : ↥(eastPuncturedBox a),
        eastPuncturedBoxParent a x₁ = none ∧ ∃ u, eastPuncturedBoxParent a x₂ = some u := by
  intro a
  have hfl : ⌊(1 : ℝ)⌋.toNat = 1 := by norm_num
  have hx1 : eastBasisVec (0 : Fin 2) ∈ eastPuncturedBox a := mem_eastPuncturedBox_iff.mpr
    ⟨fun h ↦ by have := congrFun h 0; simp at this, fun i ↦ by fin_cases i <;> simp [a]⟩
  have hx2 : (fun _ : Fin 2 ↦ (1 : ℤ)) ∈ eastPuncturedBox a := mem_eastPuncturedBox_iff.mpr
    ⟨fun h ↦ by have := congrFun h 0; simp at this, fun _ ↦ by simp [a]⟩
  refine ⟨by rw [card_eastObsBox, hfl]; norm_num, eastObsBox_eq_empty_of_lt_one (by norm_num),
    zero_notMem_eastPuncturedBox _, ⟨eastBasisVec 0, hx1⟩, ⟨fun _ ↦ 1, hx2⟩, ?_, ?_⟩
  · rw [eastPuncturedBoxParent_none_iff, mem_eastPredecessors_iff]; exact ⟨0, by simp⟩
  · refine Option.ne_none_iff_exists'.mp fun h ↦ ?_
    have hsum := sum_eq_sub_one_of_mem_eastPredecessors
      ((eastPuncturedBoxParent_none_iff a ⟨fun _ ↦ 1, hx2⟩).mp h)
    norm_num at hsum

/-- Concrete 2D positive and negative witnesses for `IsEastOrientedWalk`, `eastDiagHyperplane`,
and `eastStrictPastOrthant`: a length-3 oriented walk inside `eastNonposCube 2 2` hits
`eastDiagHyperplane 2 2 1` and enters `eastStrictPastOrthant 2 1`, whereas `[0, 0]` is not an
oriented walk. -/
theorem exists_nontrivial_eastOrientedWalk_witness :
    ∃ w₁ w₂ : List (Fin 2 → ℤ),
      IsEastOrientedWalk w₁ ∧ w₁.length = 3 ∧
      (∃ x ∈ w₁, x ∈ eastDiagHyperplane 2 2 1) ∧
      (∃ y ∈ w₁, y ∈ eastStrictPastOrthant 2 1) ∧ ¬ IsEastOrientedWalk w₂ := by
  let p₀ : Fin 2 → ℤ := 0
  let p₁ : Fin 2 → ℤ := p₀ - eastBasisVec 0
  let p₂ : Fin 2 → ℤ := p₁ - eastBasisVec 1
  refine ⟨[p₀, p₁, p₂], [p₀, p₀], fun j hj ↦ ?_, rfl, ?_, ?_, fun hw ↦
    self_notMem_eastPredecessors p₀ (hw 0 (by decide))⟩
  · have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl
    · exact sub_eastBasisVec_mem_eastPredecessors p₀ 0
    · exact sub_eastBasisVec_mem_eastPredecessors p₁ 1
  · exact ⟨p₁, by simp, mem_eastDiagHyperplane_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [p₁, p₀], by simp [p₁, p₀]⟩⟩
  · exact ⟨p₂, by simp, mem_eastStrictPastOrthant_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [p₂, p₁, p₀], by simp [p₂, p₁, p₀]⟩⟩

/-- Concrete 2D positive and negative witnesses for `eastCoordSegment` and `eastCoordSegmentParent`:
for `y = (-2, 1)`, coordinate `0` gives a 2-element segment containing both a root (`none` parent)
and a non-root (`some` parent), whereas coordinate `1` gives the empty segment. -/
theorem exists_nontrivial_eastCoordSegment_witness :
    let y : Fin 2 → ℤ := fun j ↦ if j = 0 then -2 else 1
    (eastCoordSegment y 0).card = 2 ∧ eastCoordSegment y 1 = ∅ ∧
      ∃ x₁ x₂ : ↥(eastCoordSegment y 0),
        eastCoordSegmentParent y 0 x₁ = none ∧ ∃ u, eastCoordSegmentParent y 0 x₂ = some u := by
  intro y
  let x₁ : Fin 2 → ℤ := fun j ↦ if j = 0 then -1 else 1
  let x₂ : Fin 2 → ℤ := fun j ↦ if j = 0 then 0 else 1
  have hx1 : x₁ ∈ eastCoordSegment y 0 := mem_eastCoordSegment_iff.mpr
    ⟨by simp [x₁, y], by simp [x₁], fun j hj ↦ by fin_cases j <;> simp_all [x₁, y]⟩
  have hx2 : x₂ ∈ eastCoordSegment y 0 := mem_eastCoordSegment_iff.mpr
    ⟨by simp [x₂, y], by simp [x₂], fun j hj ↦ by fin_cases j <;> simp_all [x₂, y]⟩
  refine ⟨by rw [card_eastCoordSegment (by simp [y])]; rfl,
    eastCoordSegment_eq_empty_of_nonneg (by simp [y]), ⟨x₁, hx1⟩, ⟨x₂, hx2⟩, ?_, ?_⟩
  · rw [eastCoordSegmentParent_none_iff]; ext j; fin_cases j <;> simp [x₁, y]
  · refine Option.ne_none_iff_exists'.mp fun h ↦ ?_
    have h0 := congrFun ((eastCoordSegmentParent_none_iff y 0 ⟨x₂, hx2⟩).mp h) 0
    simp [x₂, y] at h0

/-- Positive and negative non-vacuity witness for `HasEastSupport` on any nontrivial site type `Λ`:
the single-site occupation indicator at `x` is supported on `{x}` but neither on `∅` nor on `{y}`
for `y ≠ x`. -/
theorem exists_nontrivial_hasEastSupport {Λ : Type*} [Nontrivial Λ] :
    ∃ (x y : Λ) (f : (Λ → Bool) → ℝ), x ≠ y ∧ HasEastSupport ({x} : Set Λ) f ∧
      ¬ HasEastSupport (∅ : Set Λ) f ∧ ¬ HasEastSupport ({y} : Set Λ) f := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Λ
  refine ⟨x, y, fun η ↦ occInd (η x), hxy, fun _ _ h ↦ by simp [h x (Set.mem_singleton x)],
    fun hf ↦ by have := hf (fun _ ↦ true) (fun _ ↦ false) (by simp); norm_num at this,
    fun hf ↦ ?_⟩
  have heq := hf (fun z ↦ decide (z = x)) (fun _ ↦ false) fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]; simp [Ne.symm hxy]
  simp at heq

/-- Sharpness witness for the `BddAbove` guards on `eastSupNorm`: on `ℕ → Bool`, there exist
unbounded observables `f, g` with `eastSupNorm f = 0`, `eastSupNorm g = 0`, `|f η| > eastSupNorm f`
for some `η`, and `eastSupNorm (f - g) = 1 > eastSupNorm f + eastSupNorm g`. -/
theorem exists_unbounded_eastSupNorm_sharpness :
    ∃ (f g : (ℕ → Bool) → ℝ) (η : ℕ → Bool),
      eastSupNorm f = 0 ∧ eastSupNorm g = 0 ∧ eastSupNorm f < |f η| ∧
      eastSupNorm f + eastSupNorm g < eastSupNorm (fun ω ↦ f ω - g ω) := by
  classical
  let f : (ℕ → Bool) → ℝ := fun ω ↦
    if h : ∃ n : ℕ, ω n = true then (Nat.find h : ℝ) else 0
  let g : (ℕ → Bool) → ℝ := fun ω ↦ f ω - 1
  have hf_delta : ∀ n : ℕ, f (fun k ↦ decide (k = n)) = (n : ℝ) := fun n ↦ by
    dsimp only [f]
    split_ifs with h
    · have hsp : Nat.find h = n := by simpa using Nat.find_spec h
      exact congrArg Nat.cast hsp
    · exact (h ⟨n, by simp⟩).elim
  have hnb_f : ¬ BddAbove (Set.range fun ω : ℕ → Bool ↦ |f ω|) := by
    rintro ⟨M, hM⟩; obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle : |f (fun k ↦ decide (k = n))| ≤ M := hM ⟨fun k ↦ decide (k = n), rfl⟩
    rw [hf_delta n, abs_of_nonneg (Nat.cast_nonneg n)] at hle; linarith
  have hnb_g : ¬ BddAbove (Set.range fun ω : ℕ → Bool ↦ |g ω|) := by
    rintro ⟨M, hM⟩; apply hnb_f; refine ⟨M + 1, ?_⟩; rintro _ ⟨ω, rfl⟩
    have hle : |f ω - 1| ≤ M := hM ⟨ω, rfl⟩
    have htri : |f ω| - 1 ≤ |f ω - 1| := by simpa using abs_sub_abs_le_abs_sub (f ω) (1 : ℝ)
    linarith
  have hf0 : eastSupNorm f = 0 := by rw [eastSupNorm_def, Real.iSup_of_not_bddAbove hnb_f]
  have hg0 : eastSupNorm g = 0 := by rw [eastSupNorm_def, Real.iSup_of_not_bddAbove hnb_g]
  refine ⟨f, g, fun k ↦ decide (k = 1), hf0, hg0, ?_, ?_⟩
  · rw [hf0, hf_delta 1]; norm_num
  · have hdiff : (fun ω ↦ f ω - g ω) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by simp [g]
    rw [hf0, hg0, hdiff, eastSupNorm_const]; norm_num

end Witnesses

end ProbabilityTheory
