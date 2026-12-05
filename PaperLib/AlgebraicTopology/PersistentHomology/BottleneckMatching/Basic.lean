module

public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Birth-Death Pairs, Persistence Lifespan, and Diagonal Projection

This module develops the planar $L^\infty$ geometry of birth-death pairs in
$\mathbb{R} \times \mathbb{R}$, including the persistence lifespan, the diagonal midpoint
projection onto `Set.diagonal ℝ`, signed diagonal distance, closest-point optimality, and
explicit Lipschitz and continuity bounds.

## Main declarations

- `AlgebraicTopology.IsBirthDeathPair`: birth-death order predicate $p_1 \le p_2$.
- `AlgebraicTopology.persistenceLifespan`: persistence lifespan $p_2 - p_1$.
- `AlgebraicTopology.diagonalProj`: diagonal midpoint projection
  $((p_1 + p_2)/2, (p_1 + p_2)/2)$ onto `Set.diagonal ℝ`.
- `AlgebraicTopology.diagSignedDist`: signed $L^\infty$ diagonal distance $(p_2 - p_1)/2$.
- `AlgebraicTopology.dist_diagonalProj`, `AlgebraicTopology.dist_diagonalProj_le_of_mem_diagonal`:
  exact planar $L^\infty$ distance to the diagonal projection and closest-point optimality.
- `AlgebraicTopology.lipschitzWith_persistenceLifespan`,
  `AlgebraicTopology.lipschitzWith_diagSignedDist`,
  `AlgebraicTopology.lipschitzWith_diagonalProj`: Lipschitz and continuity properties.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Birth-death pairs, persistence lifespan, and diagonal projection -/

section BirthDeathAndDiagonal

private lemma prod_real_dist_eq (p q : ℝ × ℝ) : dist p q = max |p.1 - q.1| |p.2 - q.2| := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]

private lemma abs_fst_sub_le_dist (p q : ℝ × ℝ) : |p.1 - q.1| ≤ dist p q :=
  prod_real_dist_eq p q ▸ le_max_left _ _

private lemma abs_snd_sub_le_dist (p q : ℝ × ℝ) : |p.2 - q.2| ≤ dist p q :=
  prod_real_dist_eq p q ▸ le_max_right _ _

/-- Predicate asserting that $p = (b, d) \in \mathbb{R} \times \mathbb{R}$ satisfies $b \le d$. -/
def IsBirthDeathPair (p : ℝ × ℝ) : Prop := p.1 ≤ p.2

/-- Characterization of `IsBirthDeathPair p` as $p_1 \le p_2$. -/
@[simp, grind =]
lemma isBirthDeathPair_iff (p : ℝ × ℝ) : IsBirthDeathPair p ↔ p.1 ≤ p.2 := Iff.rfl

example : ∃ p : ℝ × ℝ, IsBirthDeathPair p := ⟨(1, 3), by norm_num⟩

example : ∃ p : ℝ × ℝ, ¬ IsBirthDeathPair p := ⟨(3, 1), by norm_num⟩

/-- Persistence lifespan $p_2 - p_1$ of $p = (p_1, p_2) \in \mathbb{R} \times \mathbb{R}$. -/
def persistenceLifespan (p : ℝ × ℝ) : ℝ := p.2 - p.1

/-- Evaluation of `persistenceLifespan p` as $p_2 - p_1$. -/
@[simp, grind =]
lemma persistenceLifespan_apply (p : ℝ × ℝ) : persistenceLifespan p = p.2 - p.1 := rfl

/-- Midpoint projection $\pi_\Delta(b, d) = ((b + d)/2, (b + d)/2)$ onto `Set.diagonal ℝ`. -/
noncomputable def diagonalProj (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, (p.1 + p.2) / 2)

/-- Definitional formula for `diagonalProj`. -/
lemma diagonalProj_def (p : ℝ × ℝ) : diagonalProj p = ((p.1 + p.2) / 2, (p.1 + p.2) / 2) := rfl

/-- First coordinate of the diagonal midpoint projection `diagonalProj p`. -/
@[simp, grind =]
lemma diagonalProj_fst (p : ℝ × ℝ) : (diagonalProj p).1 = (p.1 + p.2) / 2 := rfl

/-- Second coordinate of the diagonal midpoint projection `diagonalProj p`. -/
@[simp, grind =]
lemma diagonalProj_snd (p : ℝ × ℝ) : (diagonalProj p).2 = (p.1 + p.2) / 2 := rfl

/-- Signed $L^\infty$ diagonal distance $(p_2 - p_1)/2$ of $p \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def diagSignedDist (p : ℝ × ℝ) : ℝ := (p.2 - p.1) / 2

/-- Evaluation of `diagSignedDist p` as $(p_2 - p_1)/2$. -/
@[simp, grind =]
lemma diagSignedDist_apply (p : ℝ × ℝ) : diagSignedDist p = (p.2 - p.1) / 2 := rfl

/-- Every point on `Set.diagonal ℝ` is a birth-death pair. -/
lemma isBirthDeathPair_of_mem_diagonal {p : ℝ × ℝ} (hp : p ∈ Set.diagonal ℝ) :
    IsBirthDeathPair p := le_of_eq hp

/-- For every $p \in \mathbb{R} \times \mathbb{R}$, `diagonalProj p` lies on `Set.diagonal ℝ`. -/
lemma diagonalProj_mem_diagonal (p : ℝ × ℝ) : diagonalProj p ∈ Set.diagonal ℝ := rfl

/-- Every diagonal midpoint projection is a birth-death pair. -/
lemma isBirthDeathPair_diagonalProj (p : ℝ × ℝ) : IsBirthDeathPair (diagonalProj p) :=
  isBirthDeathPair_of_mem_diagonal (diagonalProj_mem_diagonal p)

/-- Points on `Set.diagonal ℝ` are fixed by `diagonalProj`. -/
lemma diagonalProj_eq_self_of_mem_diagonal {p : ℝ × ℝ} (hp : p ∈ Set.diagonal ℝ) :
    diagonalProj p = p := by
  have heq : p.1 = p.2 := hp
  ext <;> simp [heq]

/-- A point $p \in \mathbb{R} \times \mathbb{R}$ is fixed by `diagonalProj` iff $p \in
\mathrm{diagonal}\,\mathbb{R}$. -/
lemma diagonalProj_eq_self_iff {p : ℝ × ℝ} : diagonalProj p = p ↔ p ∈ Set.diagonal ℝ :=
  ⟨fun h ↦ h ▸ diagonalProj_mem_diagonal p, diagonalProj_eq_self_of_mem_diagonal⟩

/-- Idempotence of the diagonal midpoint projection `diagonalProj`. -/
@[simp, grind =]
lemma diagonalProj_idem (p : ℝ × ℝ) : diagonalProj (diagonalProj p) = diagonalProj p :=
  diagonalProj_eq_self_of_mem_diagonal (diagonalProj_mem_diagonal p)

/-- Every birth-death pair $p = (b, d)$ with $b \le d$ has nonnegative persistence lifespan. -/
lemma IsBirthDeathPair.persistenceLifespan_nonneg {p : ℝ × ℝ} (hp : IsBirthDeathPair p) :
    0 ≤ persistenceLifespan p := sub_nonneg.mpr hp

/-- `persistenceLifespan p = 0` holds if and only if $p \in \mathrm{diagonal}\,\mathbb{R}$. -/
lemma persistenceLifespan_eq_zero_iff {p : ℝ × ℝ} :
    persistenceLifespan p = 0 ↔ p ∈ Set.diagonal ℝ := by
  rw [persistenceLifespan_apply, Set.mem_diagonal_iff, sub_eq_zero, eq_comm]

/-- The signed diagonal distance equals half the persistence lifespan. -/
lemma diagSignedDist_eq_half_persistenceLifespan (p : ℝ × ℝ) :
    diagSignedDist p = persistenceLifespan p / 2 := rfl

/-- Every birth-death pair $p = (b, d)$ with $b \le d$ has nonnegative signed diagonal distance. -/
lemma IsBirthDeathPair.diagSignedDist_nonneg {p : ℝ × ℝ} (hp : IsBirthDeathPair p) :
    0 ≤ diagSignedDist p := div_nonneg hp.persistenceLifespan_nonneg zero_le_two

/-- `diagSignedDist p = 0` holds if and only if $p \in \mathrm{diagonal}\,\mathbb{R}$. -/
lemma diagSignedDist_eq_zero_iff {p : ℝ × ℝ} : diagSignedDist p = 0 ↔ p ∈ Set.diagonal ℝ := by
  rw [diagSignedDist_eq_half_persistenceLifespan, div_eq_zero_iff, persistenceLifespan_eq_zero_iff]
  norm_num

/-- Planar $L^\infty$ distance from $p \in \mathbb{R} \times \mathbb{R}$ to `diagonalProj p`. -/
lemma dist_diagonalProj (p : ℝ × ℝ) : dist p (diagonalProj p) = |p.2 - p.1| / 2 := by
  have h1 : p.1 - (p.1 + p.2) / 2 = -(p.2 - p.1) / 2 := by ring
  have h2 : p.2 - (p.1 + p.2) / 2 = (p.2 - p.1) / 2 := by ring
  rw [prod_real_dist_eq, diagonalProj_fst, diagonalProj_snd, h1, h2, abs_div, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), max_self]

/-- For a birth-death pair $p$, `dist p (diagonalProj p)` equals `diagSignedDist p`. -/
lemma IsBirthDeathPair.dist_diagonalProj_eq {p : ℝ × ℝ} (hp : IsBirthDeathPair p) :
    dist p (diagonalProj p) = diagSignedDist p := by
  rw [dist_diagonalProj, diagSignedDist_apply, abs_of_nonneg (sub_nonneg.mpr hp)]

/-- Closest-point property of `diagonalProj` in the planar $L^\infty$ metric. -/
lemma dist_diagonalProj_le_of_mem_diagonal (p : ℝ × ℝ) {q : ℝ × ℝ} (hq : q ∈ Set.diagonal ℝ) :
    dist p (diagonalProj p) ≤ dist p q := by
  have hq' : q.1 = q.2 := hq
  have h2 : |p.2 - q.1| ≤ dist p q := hq'.symm ▸ abs_snd_sub_le_dist p q
  have hsub : p.2 - p.1 = (p.2 - q.1) - (p.1 - q.1) := by ring
  rw [dist_diagonalProj, hsub]
  linarith [abs_sub (p.2 - q.1) (p.1 - q.1), abs_fst_sub_le_dist p q]

/-- Explicit $2$-Lipschitz bound for `persistenceLifespan` in the planar $L^\infty$ metric. -/
lemma abs_persistenceLifespan_sub_le (p q : ℝ × ℝ) :
    |persistenceLifespan p - persistenceLifespan q| ≤ 2 * dist p q := by
  have hsub : p.2 - p.1 - (q.2 - q.1) = (p.2 - q.2) - (p.1 - q.1) := by ring
  rw [persistenceLifespan_apply, persistenceLifespan_apply, hsub]
  linarith [abs_sub (p.2 - q.2) (p.1 - q.1), abs_fst_sub_le_dist p q, abs_snd_sub_le_dist p q]

/-- The persistence lifespan map $p \mapsto p_2 - p_1$ is $2$-Lipschitz. -/
theorem lipschitzWith_persistenceLifespan : LipschitzWith 2 persistenceLifespan :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simpa [Real.dist_eq] using abs_persistenceLifespan_sub_le p q

/-- Continuity of `persistenceLifespan` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_persistenceLifespan : Continuous persistenceLifespan :=
  lipschitzWith_persistenceLifespan.continuous

/-- Explicit $1$-Lipschitz bound for `diagSignedDist` in the planar $L^\infty$ metric. -/
lemma abs_diagSignedDist_sub_le (p q : ℝ × ℝ) :
    |diagSignedDist p - diagSignedDist q| ≤ dist p q := by
  rw [diagSignedDist_eq_half_persistenceLifespan, diagSignedDist_eq_half_persistenceLifespan,
    ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_persistenceLifespan_sub_le p q]

/-- The signed diagonal distance map $p \mapsto (p_2 - p_1)/2$ is $1$-Lipschitz. -/
theorem lipschitzWith_diagSignedDist : LipschitzWith 1 diagSignedDist :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by simpa [Real.dist_eq] using abs_diagSignedDist_sub_le p q

/-- Continuity of `diagSignedDist` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_diagSignedDist : Continuous diagSignedDist :=
  lipschitzWith_diagSignedDist.continuous

/-- Non-expansiveness of `diagonalProj` in the planar $L^\infty$ product metric. -/
lemma dist_diagonalProj_map_le (p q : ℝ × ℝ) :
    dist (diagonalProj p) (diagonalProj q) ≤ dist p q := by
  have hmid : (p.1 + p.2) / 2 - (q.1 + q.2) / 2 = ((p.1 - q.1) + (p.2 - q.2)) / 2 := by ring
  rw [prod_real_dist_eq, diagonalProj_fst, diagonalProj_fst, diagonalProj_snd, diagonalProj_snd,
    max_self, hmid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (p.1 - q.1) (p.2 - q.2), abs_fst_sub_le_dist p q, abs_snd_sub_le_dist p q]

/-- The diagonal midpoint projection `diagonalProj` is $1$-Lipschitz. -/
theorem lipschitzWith_diagonalProj : LipschitzWith 1 diagonalProj :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by simpa using dist_diagonalProj_map_le p q

/-- Continuity of `diagonalProj` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_diagonalProj : Continuous diagonalProj := lipschitzWith_diagonalProj.continuous

end BirthDeathAndDiagonal

end AlgebraicTopology
