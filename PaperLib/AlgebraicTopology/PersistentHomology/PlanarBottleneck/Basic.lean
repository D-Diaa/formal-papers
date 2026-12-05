module

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Distance
public import Mathlib.Data.Fintype.Option

/-!
# Planar $\ell_1$ Geometry, $y$-Axis Feasible Regions, and Bottleneck Definitions

This module establishes the `Fintype (α ≃. β)` instance for partial equivalences between finite
types, develops the planar $\ell_1$ (taxicab) geometry of persistence diagrams in
$\mathbb{R} \times \mathbb{R}$, defines $y$-axis embeddings and closed feasible regions
$F_{\overline{s}}$, and defines diagonal-padded and bijective planar $\ell_1$ bottleneck
distances alongside the finite sequence $\ell_\infty$ distance `seqSupDist`.

## Main declarations

- `PEquiv.instFintype`: finiteness of `α ≃. β` for finite types `α` and `β`.
- `AlgebraicTopology.planarL1Dist`, `AlgebraicTopology.planarDiagL1Dist`,
  `AlgebraicTopology.yAxisPoint`, `AlgebraicTopology.yAxisFeasibleRegion`: planar $\ell_1$
  distance, diagonal $\ell_1$ distance $|p_2 - p_1|$, $y$-axis embedding $a \mapsto (0, a)$, and
  feasible region $F_{\overline{s}}$.
- `AlgebraicTopology.isClosed_yAxisFeasibleRegion`,
  `AlgebraicTopology.planarL1Dist_yAxisPoint_le_of_mem_yAxisFeasibleRegion`: topological
  closedness and $\ell_1$ lower-bound property of $y$-axis feasible regions.
- `AlgebraicTopology.planarMatchingLeftCost`, `AlgebraicTopology.planarMatchingRightCost`,
  `AlgebraicTopology.planarMatchingCost`, `AlgebraicTopology.planarBottleneckDist`,
  `AlgebraicTopology.planarBijectionBottleneckDist`, `AlgebraicTopology.seqSupDist`: partial and
  bijective planar $\ell_1$ bottleneck distances and sequence $\ell_\infty$ distance.
-/

@[expose] public section

namespace PEquiv

/-- Any pair of finite types admits finitely many partial equivalences `α ≃. β`. -/
noncomputable instance instFintype {α β : Type*} [Fintype α] [Fintype β] :
    Fintype (α ≃. β) := by
  classical
  exact Fintype.ofInjective (fun m : α ≃. β ↦ (m : α → Option β)) DFunLike.coe_injective

end PEquiv

namespace AlgebraicTopology

/-! ### Planar $\ell_1$ geometry, $y$-axis points, and feasible regions -/

section PlanarGeometry

/-- Planar $\ell_1$ (taxicab) distance $\|p - q\|_1 = |p_1 - q_1| + |p_2 - q_2|$ on
$\mathbb{R} \times \mathbb{R}$. -/
def planarL1Dist (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|

/-- Definitional unfolding of `planarL1Dist`. -/
@[grind =]
lemma planarL1Dist_def (p q : ℝ × ℝ) : planarL1Dist p q = |p.1 - q.1| + |p.2 - q.2| := rfl

/-- Reflexivity of `planarL1Dist`: `planarL1Dist p p = 0`. -/
@[simp, grind =]
lemma planarL1Dist_self (p : ℝ × ℝ) : planarL1Dist p p = 0 := by simp [planarL1Dist_def]

/-- Nonnegativity of `planarL1Dist`. -/
lemma planarL1Dist_nonneg (p q : ℝ × ℝ) : 0 ≤ planarL1Dist p q :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Symmetry of `planarL1Dist`. -/
lemma planarL1Dist_comm (p q : ℝ × ℝ) : planarL1Dist p q = planarL1Dist q p := by
  rw [planarL1Dist_def, planarL1Dist_def, abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]

/-- Triangle inequality for `planarL1Dist`. -/
lemma planarL1Dist_triangle (p q r : ℝ × ℝ) :
    planarL1Dist p r ≤ planarL1Dist p q + planarL1Dist q r := by
  rw [planarL1Dist_def, planarL1Dist_def, planarL1Dist_def]
  linarith [abs_sub_le p.1 q.1 r.1, abs_sub_le p.2 q.2 r.2]

/-- Characterization of `planarL1Dist p q = 0` as `p = q`. -/
lemma planarL1Dist_eq_zero_iff {p q : ℝ × ℝ} : planarL1Dist p q = 0 ↔ p = q := by
  rw [planarL1Dist_def, add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero, Prod.ext_iff]

/-- Nonnegative scalar homogeneity of `planarL1Dist`. -/
lemma planarL1Dist_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (p q : ℝ × ℝ) :
    planarL1Dist (c • p) (c • q) = c * planarL1Dist p q := by
  have h1 : (c • p).1 - (c • q).1 = c * (p.1 - q.1) := by
    change c * p.1 - c * q.1 = c * (p.1 - q.1); ring
  have h2 : (c • p).2 - (c • q).2 = c * (p.2 - q.2) := by
    change c * p.2 - c * q.2 = c * (p.2 - q.2); ring
  rw [planarL1Dist_def, planarL1Dist_def, h1, h2, abs_mul, abs_mul, abs_of_nonneg hc, mul_add]

/-- Planar $\ell_1$ distance matches at least the $L^\infty$ product distance on
$\mathbb{R} \times \mathbb{R}$. -/
theorem dist_le_planarL1Dist (p q : ℝ × ℝ) : dist p q ≤ planarL1Dist p q := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, planarL1Dist_def]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- Planar $\ell_1$ distance is at most twice the $L^\infty$ product distance on
$\mathbb{R} \times \mathbb{R}$. -/
theorem planarL1Dist_le_two_mul_dist (p q : ℝ × ℝ) : planarL1Dist p q ≤ 2 * dist p q := by
  rw [planarL1Dist_def, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  linarith [le_max_left |p.1 - q.1| |p.2 - q.2|, le_max_right |p.1 - q.1| |p.2 - q.2|]

/-- Planar $\ell_1$ diagonal distance $\delta_{\Delta, 1}(p) = |p_2 - p_1|$ of
$p \in \mathbb{R} \times \mathbb{R}$. -/
def planarDiagL1Dist (p : ℝ × ℝ) : ℝ := |p.2 - p.1|

/-- Definitional unfolding of `planarDiagL1Dist`. -/
@[grind =]
lemma planarDiagL1Dist_def (p : ℝ × ℝ) : planarDiagL1Dist p = |p.2 - p.1| := rfl

/-- Nonnegativity of `planarDiagL1Dist`. -/
lemma planarDiagL1Dist_nonneg (p : ℝ × ℝ) : 0 ≤ planarDiagL1Dist p := abs_nonneg _

/-- Characterization of `planarDiagL1Dist p = 0` as membership in `Set.diagonal ℝ`. -/
lemma planarDiagL1Dist_eq_zero_iff {p : ℝ × ℝ} :
    planarDiagL1Dist p = 0 ↔ p ∈ Set.diagonal ℝ := by
  rw [planarDiagL1Dist_def, Set.mem_diagonal_iff, abs_eq_zero, sub_eq_zero, eq_comm]

/-- Points on `Set.diagonal ℝ` have zero `planarDiagL1Dist`. -/
lemma planarDiagL1Dist_of_mem_diagonal {p : ℝ × ℝ} (hp : p ∈ Set.diagonal ℝ) :
    planarDiagL1Dist p = 0 :=
  planarDiagL1Dist_eq_zero_iff.mpr hp

/-- Nonnegative scalar homogeneity of `planarDiagL1Dist`. -/
lemma planarDiagL1Dist_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (p : ℝ × ℝ) :
    planarDiagL1Dist (c • p) = c * planarDiagL1Dist p := by
  have h : (c • p).2 - (c • p).1 = c * (p.2 - p.1) := by
    change c * p.2 - c * p.1 = c * (p.2 - p.1); ring
  rw [planarDiagL1Dist_def, planarDiagL1Dist_def, h, abs_mul, abs_of_nonneg hc]

/-- `1`-Lipschitz bound for `planarDiagL1Dist` with respect to `planarL1Dist`. -/
lemma abs_planarDiagL1Dist_sub_le (p q : ℝ × ℝ) :
    |planarDiagL1Dist p - planarDiagL1Dist q| ≤ planarL1Dist p q := by
  have hsub₁ : p.2 - p.1 = (p.2 - q.2) - (p.1 - q.1) + (q.2 - q.1) := by ring
  have hsub₂ : q.2 - q.1 = (q.2 - p.2) - (q.1 - p.1) + (p.2 - p.1) := by ring
  have h1 : |p.2 - p.1| ≤ |p.1 - q.1| + |p.2 - q.2| + |q.2 - q.1| := by
    linarith [hsub₁ ▸ abs_add_le ((p.2 - q.2) - (p.1 - q.1)) (q.2 - q.1),
      abs_sub (p.2 - q.2) (p.1 - q.1)]
  have h2 : |q.2 - q.1| ≤ |p.1 - q.1| + |p.2 - q.2| + |p.2 - p.1| := by
    have hq := hsub₂ ▸ abs_add_le ((q.2 - p.2) - (q.1 - p.1)) (p.2 - p.1)
    have hq' := abs_sub (q.2 - p.2) (q.1 - p.1)
    rw [abs_sub_comm q.2 p.2, abs_sub_comm q.1 p.1] at hq'
    linarith
  rw [planarDiagL1Dist_def, planarDiagL1Dist_def, planarL1Dist_def, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- `planarDiagL1Dist` equals the absolute value of `persistenceLifespan`. -/
theorem planarDiagL1Dist_eq_abs_persistenceLifespan (p : ℝ × ℝ) :
    planarDiagL1Dist p = |persistenceLifespan p| := by
  rw [planarDiagL1Dist_def, persistenceLifespan_apply]

/-- `planarDiagL1Dist p` equals twice the $L^\infty$ distance from $p$ to `diagonalProj p`. -/
theorem planarDiagL1Dist_eq_two_mul_dist_diagonalProj (p : ℝ × ℝ) :
    planarDiagL1Dist p = 2 * dist p (diagonalProj p) := by
  rw [planarDiagL1Dist_def, dist_diagonalProj]; ring

/-- `planarDiagL1Dist p` equals the planar $\ell_1$ distance from $p$ to `diagonalProj p`. -/
theorem planarDiagL1Dist_eq_planarL1Dist_diagonalProj (p : ℝ × ℝ) :
    planarDiagL1Dist p = planarL1Dist p (diagonalProj p) := by
  have h1 : p.1 - (p.1 + p.2) / 2 = -(p.2 - p.1) / 2 := by ring
  have h2 : p.2 - (p.1 + p.2) / 2 = (p.2 - p.1) / 2 := by ring
  rw [planarDiagL1Dist_def, planarL1Dist_def, diagonalProj_fst, diagonalProj_snd, h1, h2,
    abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- `diagonalProj p` minimizes planar $\ell_1$ distance from $p$ to `Set.diagonal ℝ`. -/
theorem planarDiagL1Dist_le_planarL1Dist_of_mem_diagonal (p : ℝ × ℝ) {q : ℝ × ℝ}
    (hq : q ∈ Set.diagonal ℝ) : planarDiagL1Dist p ≤ planarL1Dist p q := by
  have hq' : q.1 = q.2 := hq
  have hsub : p.2 - p.1 = (p.2 - q.2) - (p.1 - q.1) := by linarith
  rw [planarDiagL1Dist_def, planarL1Dist_def, hsub]
  linarith [abs_sub (p.2 - q.2) (p.1 - q.1)]

/-- Embedding $\overline{a} = (0, a) \in \mathbb{R} \times \mathbb{R}$ of a real parameter onto the
$y$-axis. -/
def yAxisPoint (a : ℝ) : ℝ × ℝ := (0, a)

/-- Definitional unfolding of `yAxisPoint`. -/
lemma yAxisPoint_def (a : ℝ) : yAxisPoint a = (0, a) := rfl

/-- First coordinate of `yAxisPoint a` is $0$. -/
@[simp, grind =]
lemma yAxisPoint_fst (a : ℝ) : (yAxisPoint a).1 = 0 := rfl

/-- Second coordinate of `yAxisPoint a` is $a$. -/
@[simp, grind =]
lemma yAxisPoint_snd (a : ℝ) : (yAxisPoint a).2 = a := rfl

/-- Planar $\ell_1$ distance between two $y$-axis points equals $|a - b|$. -/
@[simp, grind =]
lemma planarL1Dist_yAxisPoint (a b : ℝ) :
    planarL1Dist (yAxisPoint a) (yAxisPoint b) = |a - b| := by
  simp [planarL1Dist_def, yAxisPoint_def]

/-- Planar $\ell_1$ diagonal distance of `yAxisPoint a` equals $|a|$. -/
@[simp, grind =]
lemma planarDiagL1Dist_yAxisPoint (a : ℝ) : planarDiagL1Dist (yAxisPoint a) = |a| := by
  simp [planarDiagL1Dist_def, yAxisPoint_def]

/-- The origin `yAxisPoint 0 = (0, 0)` lies on `Set.diagonal ℝ`. -/
lemma yAxisPoint_zero_mem_diagonal : yAxisPoint 0 ∈ Set.diagonal ℝ := rfl

/-- The $y$-axis feasible region
$F_{\overline{s}} = \{z \in \mathbb{R}^2 \mid 0 \le z_1 \le z_2 \text{ and }
s \le z_2 \le z_1 + s\}$. -/
def yAxisFeasibleRegion (s : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ s ≤ z.2 ∧ z.2 ≤ z.1 + s}

/-- Definitional unfolding of `yAxisFeasibleRegion`. -/
lemma yAxisFeasibleRegion_def (s : ℝ) :
    yAxisFeasibleRegion s = {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ s ≤ z.2 ∧ z.2 ≤ z.1 + s} := rfl

/-- Membership characterization for `yAxisFeasibleRegion s`. -/
@[simp, grind =]
lemma mem_yAxisFeasibleRegion_iff {s : ℝ} {z : ℝ × ℝ} :
    z ∈ yAxisFeasibleRegion s ↔ 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ s ≤ z.2 ∧ z.2 ≤ z.1 + s := Iff.rfl

example : ∃ z : ℝ × ℝ, z ∈ yAxisFeasibleRegion 2 := ⟨(1, 3), by norm_num⟩

example : ∃ z : ℝ × ℝ, z ∉ yAxisFeasibleRegion 2 := ⟨(-1, 3), by norm_num⟩

/-- Every $y$-axis feasible region $F_{\overline{s}}$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_yAxisFeasibleRegion (s : ℝ) : IsClosed (yAxisFeasibleRegion s) := by
  have heq : yAxisFeasibleRegion s =
      {z : ℝ × ℝ | 0 ≤ z.1} ∩ ({z | z.1 ≤ z.2} ∩
        ({z | s ≤ z.2} ∩ {z | persistenceLifespan z ≤ s})) := by
    ext z
    simp only [mem_yAxisFeasibleRegion_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      persistenceLifespan_apply]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by linarith⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by linarith⟩⟩
  rw [heq]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_persistenceLifespan continuous_const)))

/-- Every point $z \in F_{\overline{s}}$ has planar $\ell_1$ distance to $\overline{t}$ at least
$\|\overline{s} - \overline{t}\|_1$. -/
theorem planarL1Dist_yAxisPoint_le_of_mem_yAxisFeasibleRegion {s : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ yAxisFeasibleRegion s) (t : ℝ) :
    planarL1Dist (yAxisPoint s) (yAxisPoint t) ≤ planarL1Dist z (yAxisPoint t) := by
  rcases hz with ⟨hz1, _, hs2, hz2s⟩
  rw [planarL1Dist_yAxisPoint, planarL1Dist_def, yAxisPoint_fst, yAxisPoint_snd, sub_zero,
    abs_of_nonneg hz1, abs_sub_le_iff]
  exact ⟨by linarith [le_abs_self (z.2 - t)], by linarith [neg_le_abs (z.2 - t)]⟩

end PlanarGeometry

/-! ### Partial-bijection planar $\ell_1$ matching costs and bottleneck distances -/

section BottleneckDefs

variable {ι ι₁ ι₂ ι₃ κ₁ κ₂ : Type*}

/-- Left index cost $\mathrm{cost}_L(m, i)$ of $i \in \iota_1$ under $m : \iota_1 \simeq. \iota_2$,
equal to $\|D_1(i) - D_2(j)\|_1$ when $m(i) = \mathrm{some}\,j$ and $\delta_{\Delta, 1}(D_1(i))$
when $m(i) = \mathrm{none}$. -/
def planarMatchingLeftCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) : ℝ :=
  match m i with
  | some j => planarL1Dist (D₁ i) (D₂ j)
  | none => planarDiagL1Dist (D₁ i)

/-- Definitional unfolding of `planarMatchingLeftCost`. -/
lemma planarMatchingLeftCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    planarMatchingLeftCost D₁ D₂ m i =
      match m i with
      | some j => planarL1Dist (D₁ i) (D₂ j)
      | none => planarDiagL1Dist (D₁ i) := rfl

/-- Evaluation of `planarMatchingLeftCost` when `m i = some j`. -/
lemma planarMatchingLeftCost_of_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} {j : ι₂} (h : m i = some j) :
    planarMatchingLeftCost D₁ D₂ m i = planarL1Dist (D₁ i) (D₂ j) := by
  simp [planarMatchingLeftCost_def, h]

/-- Evaluation of `planarMatchingLeftCost` when `m i = none`. -/
@[simp, grind =]
lemma planarMatchingLeftCost_of_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} (h : m i = none) :
    planarMatchingLeftCost D₁ D₂ m i = planarDiagL1Dist (D₁ i) := by
  simp [planarMatchingLeftCost_def, h]

/-- Nonnegativity of `planarMatchingLeftCost`. -/
lemma planarMatchingLeftCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (i : ι₁) : 0 ≤ planarMatchingLeftCost D₁ D₂ m i := by
  rcases h : m i with _ | j
  · rw [planarMatchingLeftCost_of_eq_none _ _ _ h]; exact planarDiagL1Dist_nonneg _
  · rw [planarMatchingLeftCost_of_eq_some _ _ _ h]; exact planarL1Dist_nonneg _ _

/-- Right index cost $\mathrm{cost}_R(m, j)$ of $j \in \iota_2$ under $m : \iota_1 \simeq. \iota_2$,
equal to $\|D_1(i) - D_2(j)\|_1$ when $m^{-1}(j) = \mathrm{some}\,i$ and
$\delta_{\Delta, 1}(D_2(j))$ when $m^{-1}(j) = \mathrm{none}$. -/
def planarMatchingRightCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) : ℝ :=
  match m.symm j with
  | some i => planarL1Dist (D₁ i) (D₂ j)
  | none => planarDiagL1Dist (D₂ j)

/-- Definitional unfolding of `planarMatchingRightCost`. -/
lemma planarMatchingRightCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    planarMatchingRightCost D₁ D₂ m j =
      match m.symm j with
      | some i => planarL1Dist (D₁ i) (D₂ j)
      | none => planarDiagL1Dist (D₂ j) := rfl

/-- Evaluation of `planarMatchingRightCost` when `m.symm j = some i`. -/
lemma planarMatchingRightCost_of_symm_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {j : ι₂} {i : ι₁} (h : m.symm j = some i) :
    planarMatchingRightCost D₁ D₂ m j = planarL1Dist (D₁ i) (D₂ j) := by
  simp [planarMatchingRightCost_def, h]

/-- Evaluation of `planarMatchingRightCost` when `m.symm j = none`. -/
@[simp, grind =]
lemma planarMatchingRightCost_of_symm_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {j : ι₂} (h : m.symm j = none) :
    planarMatchingRightCost D₁ D₂ m j = planarDiagL1Dist (D₂ j) := by
  simp [planarMatchingRightCost_def, h]

/-- Duality between `planarMatchingRightCost` on `m` and `planarMatchingLeftCost` on `m.symm`. -/
lemma planarMatchingRightCost_eq_leftCost_symm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (j : ι₂) :
    planarMatchingRightCost D₁ D₂ m j = planarMatchingLeftCost D₂ D₁ m.symm j := by
  rcases h : m.symm j with _ | i
  · rw [planarMatchingRightCost_of_symm_eq_none _ _ _ h, planarMatchingLeftCost_of_eq_none _ _ _ h]
  · rw [planarMatchingRightCost_of_symm_eq_some _ _ _ h,
      planarMatchingLeftCost_of_eq_some _ _ _ h, planarL1Dist_comm]

/-- Nonnegativity of `planarMatchingRightCost`. -/
lemma planarMatchingRightCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (j : ι₂) : 0 ≤ planarMatchingRightCost D₁ D₂ m j := by
  rw [planarMatchingRightCost_eq_leftCost_symm]
  exact planarMatchingLeftCost_nonneg D₂ D₁ m.symm j

/-- Total diagonal-padded planar $\ell_1$ matching cost $\mathrm{cost}_{\Delta, 1}(m; D_1, D_2)$
of $m : \iota_1 \simeq. \iota_2$, taking value $0$ on empty index factors. -/
noncomputable def planarMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) : ℝ :=
  max
    (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
      Finset.univ.sup' h₁ (planarMatchingLeftCost D₁ D₂ m) else 0)
    (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
      Finset.univ.sup' h₂ (planarMatchingRightCost D₁ D₂ m) else 0)

/-- Definitional unfolding of `planarMatchingCost`. -/
lemma planarMatchingCost_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    planarMatchingCost D₁ D₂ m =
      max
        (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
          Finset.univ.sup' h₁ (planarMatchingLeftCost D₁ D₂ m) else 0)
        (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
          Finset.univ.sup' h₂ (planarMatchingRightCost D₁ D₂ m) else 0) := rfl

/-- On empty left and right index types, `planarMatchingCost` evaluates to $0$. -/
@[simp, grind =]
lemma planarMatchingCost_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    planarMatchingCost D₁ D₂ m = 0 := by simp [planarMatchingCost_def]

/-- Every left index cost is bounded above by `planarMatchingCost`. -/
lemma planarMatchingLeftCost_le_planarMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    planarMatchingLeftCost D₁ D₂ m i ≤ planarMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₁).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [planarMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (planarMatchingLeftCost D₁ D₂ m) (Finset.mem_univ i)).trans
    (le_max_left _ _)

/-- Every right index cost is bounded above by `planarMatchingCost`. -/
lemma planarMatchingRightCost_le_planarMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    planarMatchingRightCost D₁ D₂ m j ≤ planarMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₂).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [planarMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (planarMatchingRightCost D₁ D₂ m) (Finset.mem_univ j)).trans
    (le_max_right _ _)

/-- Nonnegativity of `planarMatchingCost`. -/
lemma planarMatchingCost_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    0 ≤ planarMatchingCost D₁ D₂ m := by
  rw [planarMatchingCost_def]
  by_cases h₁ : (Finset.univ : Finset ι₁).Nonempty
  · obtain ⟨i, hi⟩ := h₁
    rw [dite_eq_left ⟨i, hi⟩]
    exact ((planarMatchingLeftCost_nonneg D₁ D₂ m i).trans
      (Finset.le_sup' (planarMatchingLeftCost D₁ D₂ m) hi)).trans (le_max_left _ _)
  · rw [dite_eq_right h₁]; exact le_max_left _ _

/-- Exact upper-bound characterization of `planarMatchingCost` across all finite index types. -/
@[grind =]
theorem planarMatchingCost_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (δ : ℝ) :
    planarMatchingCost D₁ D₂ m ≤ δ ↔
      0 ≤ δ ∧ (∀ i : ι₁, planarMatchingLeftCost D₁ D₂ m i ≤ δ) ∧
        (∀ j : ι₂, planarMatchingRightCost D₁ D₂ m j ≤ δ) := by
  constructor
  · intro h
    exact ⟨(planarMatchingCost_nonneg D₁ D₂ m).trans h,
      fun i ↦ (planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i).trans h,
      fun j ↦ (planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m j).trans h⟩
  · rintro ⟨hδ, hL, hR⟩
    rw [planarMatchingCost_def, max_le_iff]
    constructor
    · split_ifs with h₁
      · exact (Finset.sup'_le_iff h₁ _).mpr fun i _ ↦ hL i
      · exact hδ
    · split_ifs with h₂
      · exact (Finset.sup'_le_iff h₂ _).mpr fun j _ ↦ hR j
      · exact hδ

/-- Upper bound criterion for `planarMatchingCost` from matched and unmatched bounds. -/
lemma planarMatchingCost_le_of_bounds [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {m : ι₁ ≃. ι₂} {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ i j, m i = some j → planarL1Dist (D₁ i) (D₂ j) ≤ δ)
    (hleft : ∀ i, m i = none → planarDiagL1Dist (D₁ i) ≤ δ)
    (hright : ∀ j, m.symm j = none → planarDiagL1Dist (D₂ j) ≤ δ) :
    planarMatchingCost D₁ D₂ m ≤ δ := by
  rw [planarMatchingCost_le_iff]
  refine ⟨hδ, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases h : m i with _ | j
    · rw [planarMatchingLeftCost_of_eq_none _ _ _ h]; exact hleft i h
    · rw [planarMatchingLeftCost_of_eq_some _ _ _ h]; exact hpair i j h
  · rcases h : m.symm j with _ | i
    · rw [planarMatchingRightCost_of_symm_eq_none _ _ _ h]; exact hright j h
    · rw [planarMatchingRightCost_of_symm_eq_some _ _ _ h]; exact hpair i j ((m.eq_some_iff).mp h)

/-- Symmetry of `planarMatchingCost` under `PEquiv.symm`. -/
lemma planarMatchingCost_symm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    planarMatchingCost D₂ D₁ m.symm = planarMatchingCost D₁ D₂ m := by
  apply le_antisymm <;> rw [planarMatchingCost_le_iff]
  · refine ⟨planarMatchingCost_nonneg D₁ D₂ m, fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [← planarMatchingRightCost_eq_leftCost_symm]
      exact planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m j
    · rw [planarMatchingRightCost_eq_leftCost_symm, PEquiv.symm_symm]
      exact planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i
  · refine ⟨planarMatchingCost_nonneg D₂ D₁ m.symm, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h := planarMatchingRightCost_le_planarMatchingCost D₂ D₁ m.symm i
      rwa [planarMatchingRightCost_eq_leftCost_symm, PEquiv.symm_symm] at h
    · rw [planarMatchingRightCost_eq_leftCost_symm]
      exact planarMatchingLeftCost_le_planarMatchingCost D₂ D₁ m.symm j

/-- Diagonal-padded planar $\ell_1$ bottleneck distance
$d_B(D_1, D_2) = \min_{m : \iota_1 \simeq. \iota_2} \mathrm{cost}_{\Delta, 1}(m; D_1, D_2)$. -/
noncomputable def planarBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (planarMatchingCost D₁ D₂)

/-- Definitional unfolding of `planarBottleneckDist`. -/
lemma planarBottleneckDist_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (planarMatchingCost D₁ D₂) := rfl

/-- Attainment of `planarBottleneckDist` by an optimal partial equivalence
$m : \iota_1 \simeq. \iota_2$. -/
theorem exists_pequiv_planarMatchingCost_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∃ m : ι₁ ≃. ι₂, planarMatchingCost D₁ D₂ m = planarBottleneckDist D₁ D₂ := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (planarMatchingCost D₁ D₂)
  exact ⟨m, hm.symm⟩

/-- Every partial equivalence has matching cost at least `planarBottleneckDist`. -/
lemma planarBottleneckDist_le_planarMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    planarBottleneckDist D₁ D₂ ≤ planarMatchingCost D₁ D₂ m :=
  Finset.inf'_le (planarMatchingCost D₁ D₂) (Finset.mem_univ m)

/-- Existential upper-bound characterization of `planarBottleneckDist D₁ D₂ ≤ δ`. -/
@[simp, grind =]
lemma planarBottleneckDist_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    planarBottleneckDist D₁ D₂ ≤ δ ↔ ∃ m : ι₁ ≃. ι₂, planarMatchingCost D₁ D₂ m ≤ δ := by
  rw [planarBottleneckDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm⟩⟩

/-- Universal lower-bound characterization of `δ ≤ planarBottleneckDist D₁ D₂`. -/
@[simp, grind =]
lemma le_planarBottleneckDist_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    δ ≤ planarBottleneckDist D₁ D₂ ↔ ∀ m : ι₁ ≃. ι₂, δ ≤ planarMatchingCost D₁ D₂ m := by
  rw [planarBottleneckDist_def, Finset.le_inf'_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩

/-- On empty left and right index types, `planarBottleneckDist` evaluates to $0$. -/
@[simp, grind =]
lemma planarBottleneckDist_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist D₁ D₂ = 0 := by
  obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
  rw [← hm, planarMatchingCost_of_isEmpty]

/-- Fixed-index bijection planar $\ell_1$ bottleneck distance
$d_{B, \mathrm{bij}}^{\ell_1}(D_1, D_2) =
\mathrm{bijectionBottleneckDist}\,\mathrm{planarL1Dist}\,D_1\,D_2$. -/
noncomputable def planarBijectionBottleneckDist [Fintype ι] (D₁ D₂ : ι → ℝ × ℝ) : ℝ :=
  bijectionBottleneckDist planarL1Dist D₁ D₂

/-- Definitional unfolding of `planarBijectionBottleneckDist`. -/
lemma planarBijectionBottleneckDist_def [Fintype ι] (D₁ D₂ : ι → ℝ × ℝ) :
    planarBijectionBottleneckDist D₁ D₂ = bijectionBottleneckDist planarL1Dist D₁ D₂ := rfl

/-- On an empty index type, `planarBijectionBottleneckDist` evaluates to $0$. -/
@[simp, grind =]
lemma planarBijectionBottleneckDist_of_isEmpty [Fintype ι] [IsEmpty ι] (D₁ D₂ : ι → ℝ × ℝ) :
    planarBijectionBottleneckDist D₁ D₂ = 0 := by
  simp [planarBijectionBottleneckDist_def]

/-- Nonnegativity of `planarBijectionBottleneckDist`. -/
lemma planarBijectionBottleneckDist_nonneg [Fintype ι] (D₁ D₂ : ι → ℝ × ℝ) :
    0 ≤ planarBijectionBottleneckDist D₁ D₂ :=
  bijectionBottleneckDist_nonneg fun _ _ ↦ planarL1Dist_nonneg _ _

/-- Finite sequence $\ell_\infty$ distance $\|a - b\|_\infty = \max_{i \in \iota} |a_i - b_i|$,
taking value $0$ when $\iota$ is empty. -/
noncomputable def seqSupDist [Fintype ι] (a b : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h (fun i ↦ |a i - b i|) else 0

/-- Definitional unfolding of `seqSupDist`. -/
lemma seqSupDist_def [Fintype ι] (a b : ι → ℝ) :
    seqSupDist a b =
      if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h (fun i ↦ |a i - b i|)
      else 0 := rfl

/-- On an empty finite index type, `seqSupDist` evaluates to $0$. -/
@[simp, grind =]
lemma seqSupDist_of_isEmpty [Fintype ι] [IsEmpty ι] (a b : ι → ℝ) : seqSupDist a b = 0 := by
  simp [seqSupDist_def]

/-- On a nonempty finite index type, `seqSupDist` equals `Finset.univ.sup'` of `|a i - b i|`. -/
@[simp, grind =]
lemma seqSupDist_of_nonempty [Fintype ι] [Nonempty ι] (a b : ι → ℝ) :
    seqSupDist a b = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i - b i| := by
  simp [seqSupDist_def, Finset.univ_nonempty]

/-- Coordinatewise difference bound `|a i - b i| ≤ seqSupDist a b`. -/
lemma abs_sub_le_seqSupDist [Fintype ι] (a b : ι → ℝ) (i : ι) :
    |a i - b i| ≤ seqSupDist a b := by
  have : Nonempty ι := ⟨i⟩
  rw [seqSupDist_of_nonempty]
  exact Finset.le_sup' (fun j ↦ |a j - b j|) (Finset.mem_univ i)

/-- Nonnegativity of `seqSupDist`. -/
lemma seqSupDist_nonneg [Fintype ι] (a b : ι → ℝ) : 0 ≤ seqSupDist a b := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne; exact (abs_nonneg _).trans (abs_sub_le_seqSupDist a b i₀)
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Upper-bound characterization of `seqSupDist a b ≤ δ`. -/
@[simp, grind =]
lemma seqSupDist_le_iff [Fintype ι] (a b : ι → ℝ) (δ : ℝ) :
    seqSupDist a b ≤ δ ↔ 0 ≤ δ ∧ ∀ i : ι, |a i - b i| ≤ δ := by
  constructor
  · intro h
    exact ⟨(seqSupDist_nonneg a b).trans h, fun i ↦ (abs_sub_le_seqSupDist a b i).trans h⟩
  · rintro ⟨hδ, h⟩
    by_cases hne : Nonempty ι
    · rw [seqSupDist_of_nonempty, Finset.sup'_le_iff]; exact fun i _ ↦ h i
    · have : IsEmpty ι := not_nonempty_iff.mp hne; simpa using hδ

end BottleneckDefs

end AlgebraicTopology
