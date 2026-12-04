module

public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Topological Quasimorphisms, Shtern's Continuity Criterion, and Coarse Plane Embeddings

On a topological group $G$, a homogeneous quasimorphism $\varphi \colon G \to \mathbb{R}$ is
continuous everywhere if and only if it is continuous at $1 \in G$, if and only if it is bounded
on a neighborhood of $1 \in G$ (**Shtern's continuity theorem**). When a group equipped with a
left-invariant pseudometric admits two linearly bounded homogeneous quasimorphisms whose evaluation
matrix on a pair of commuting elements is nonsingular, that commuting pair generates an
$(L, C)$-quasi-isometric embedding of $\mathbb{R} \times \mathbb{R}$ and of
`EuclideanSpace ℝ (Fin 2)` into $G$, precluding any quasi-isometry between $G$ and $\mathbb{R}$.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Group.IsHomogeneousQuasimorphism.continuousAt_one_iff_bounded_nhds_one`,
  `PaperLib.Group.IsHomogeneousQuasimorphism.continuous_iff_continuousAt_one`,
  `PaperLib.Group.IsHomogeneousQuasimorphism.continuous_iff_bounded_nhds_one`:
  Shtern's continuity theorem for homogeneous quasimorphisms on topological groups.
- `PaperLib.Group.IsHomogeneousQuasimorphism.isQuasiIsometricEmbedding_prod_of_commute`,
  `PaperLib.Group.IsHomogeneousQuasimorphism.isQuasiIsometricEmbedding_euclideanTwo_of_commute`:
  two-dimensional quasi-isometric plane embeddings into a group with a left-invariant
  pseudometric from two linearly bounded homogeneous quasimorphisms nonsingular on a commuting
  pair.
- `PaperLib.Metric.not_isQuasiIsometricEmbedding_prod_real`,
  `PaperLib.Metric.not_isQuasiIsometricEmbedding_euclideanTwo_real`,
  `PaperLib.Metric.not_isQuasiIsometric_euclideanTwo_real`,
  `PaperLib.Group.not_isQuasiIsometric_real_of_commute`:
  pigeonhole area-vs-length obstruction proving that $\mathbb{R}^2$ does not quasi-isometrically
  embed into $\mathbb{R}$ and that any group admitting two linearly bounded homogeneous
  quasimorphisms independent on a commuting pair is not quasi-isometric to $\mathbb{R}$.
- `PaperLib.Group.exists_discontinuous_homogeneousQuasimorphism_topGroup`,
  `PaperLib.Group.continuous_toAdd_multiplicative`,
  `PaperLib.Group.not_isQuasiIsometric_multiplicative_prod_real`,
  `PaperLib.Group.not_isHomogeneousQuasimorphism_abs_toAdd`:
  `[Nontrivial]` separating and sharpness witnesses.

## References

- M. Burger and N. Monod, *Continuous bounded cohomology and applications to rigidity theory*,
  Geom. Funct. Anal. **12** (2002), 219–280, `doi:10.1007/s00039-002-8245-9`.
- N. Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Math.
  **1758**, Springer-Verlag, Berlin (2001), `doi:10.1007/b80626`.
- R. Frigerio, *Bounded Cohomology of Discrete Groups*, Math. Surveys Monogr. **227**, AMS
  (2017), `doi:10.1090/surv/227`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology _root_.Group

namespace PaperLib.Group

/-! ### Shtern's Continuity Theorem for Homogeneous Quasimorphisms -/

section ShternContinuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Shtern's continuity criterion at $1$**: a homogeneous quasimorphism $\varphi \colon G \to
\mathbb{R}$ is continuous at $1 \in G$ if and only if $|\varphi|$ is bounded on some neighborhood
of $1 \in G$. -/
theorem IsHomogeneousQuasimorphism.continuousAt_one_iff_bounded_nhds_one {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) :
    ContinuousAt φ 1 ↔ ∃ U ∈ 𝓝 (1 : G), ∃ B : ℝ, ∀ g ∈ U, |φ g| ≤ B := by
  constructor
  · intro hcont
    have hmem : φ ⁻¹' Icc (-1) 1 ∈ 𝓝 (1 : G) := by
      refine hcont.preimage_mem_nhds ?_
      rw [hφ.2.map_one]
      exact Icc_mem_nhds (by norm_num) (by norm_num)
    exact ⟨φ ⁻¹' Icc (-1) 1, hmem, 1, fun g hg ↦ abs_le.mpr hg⟩
  · rintro ⟨U, hU, B, hB⟩
    have hB0 : 0 ≤ B := (abs_nonneg (φ 1)).trans (hB 1 (mem_of_mem_nhds hU))
    rw [Metric.continuousAt_iff', hφ.2.map_one]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (B / ε)
    have hm_pos : 0 < m := by
      by_contra hle
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos hle
      rw [hm0, Nat.cast_zero] at hm
      exact not_lt_of_ge (div_nonneg hB0 hε.le) hm
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hpow : ContinuousAt (fun x : G ↦ x ^ m) 1 := (continuous_pow m).continuousAt
    have hmem : (fun x : G ↦ x ^ m) ⁻¹' U ∈ 𝓝 (1 : G) := by
      refine hpow.preimage_mem_nhds ?_
      simpa only [one_pow] using hU
    filter_upwards [hmem] with x hx
    rw [Real.dist_eq, sub_zero]
    have hm_eq : (m : ℝ) * |φ x| = |φ (x ^ m)| := by
      rw [hφ.2.map_pow x m, abs_mul, abs_of_pos hm_real_pos]
    have hdiv_lt : B / (m : ℝ) < ε := (div_lt_iff₀' hm_real_pos).mpr <| by
      rw [← div_lt_iff₀ hε]
      exact hm
    calc
      |φ x| = |φ (x ^ m)| / (m : ℝ) := by
        rw [← hm_eq, mul_div_cancel_left₀ _ hm_real_pos.ne']
      _ ≤ B / (m : ℝ) := div_le_div_of_nonneg_right (hB (x ^ m) hx) hm_real_pos.le
      _ < ε := hdiv_lt

/-- **Shtern's global-from-local continuity**: a homogeneous quasimorphism $\varphi \colon G \to
\mathbb{R}$ on a topological group is continuous everywhere if and only if it is continuous at
$1 \in G$. -/
theorem IsHomogeneousQuasimorphism.continuous_iff_continuousAt_one {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) :
    Continuous φ ↔ ContinuousAt φ 1 := by
  refine ⟨fun h ↦ h.continuousAt, fun h1 ↦ continuous_iff_continuousAt.mpr fun g ↦ ?_⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * quasimorphismDefect φ / ε)
  have hm_pos : 0 < m := by
    by_contra hle
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hle
    rw [hm0, Nat.cast_zero] at hm
    exact not_lt_of_ge (div_nonneg (mul_nonneg zero_le_two (quasimorphismDefect_nonneg φ)) hε.le) hm
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hD_lt : quasimorphismDefect φ < (m : ℝ) * (ε / 2) := by
    have hm2 := (div_lt_iff₀ hε).mp hm
    linarith
  have hδ : 0 < (m : ℝ) * (ε / 2) := mul_pos hm_real_pos (half_pos hε)
  have hcont_at : ContinuousAt φ 1 := h1
  rw [Metric.continuousAt_iff', hφ.2.map_one] at hcont_at
  have h1_ball : ∀ᶠ x in 𝓝 (1 : G), |φ x| < (m : ℝ) * (ε / 2) := by
    filter_upwards [hcont_at ((m : ℝ) * (ε / 2)) hδ] with x hx
    simpa only [Real.dist_eq, sub_zero] using hx
  have hcont_map : ContinuousAt (fun y : G ↦ (g⁻¹) ^ m * y ^ m) g :=
    (continuous_const.mul (continuous_pow m)).continuousAt
  have hgm : (g⁻¹) ^ m * g ^ m = 1 := by simp [inv_pow]
  have hnhds : ∀ᶠ y in 𝓝 g, |φ ((g⁻¹) ^ m * y ^ m)| < (m : ℝ) * (ε / 2) := by
    have ht : Tendsto (fun y : G ↦ (g⁻¹) ^ m * y ^ m) (𝓝 g) (𝓝 1) := by
      simpa only [hgm] using hcont_map.tendsto
    exact ht.eventually h1_ball
  filter_upwards [hnhds] with y hy
  rw [Real.dist_eq]
  have hdef : |φ ((g⁻¹) ^ m * y ^ m) - φ ((g⁻¹) ^ m) - φ (y ^ m)| ≤ quasimorphismDefect φ :=
    hφ.1.abs_map_mul_sub_le ((g⁻¹) ^ m) (y ^ m)
  have hinv_gm : φ ((g⁻¹) ^ m) = -(m : ℝ) * φ g := by
    rw [inv_pow, hφ.2.map_inv, hφ.2.map_pow]; ring
  have hpow_y : φ (y ^ m) = (m : ℝ) * φ y :=
    hφ.2.map_pow y m
  have heq : (m : ℝ) * (φ y - φ g) =
      φ ((g⁻¹) ^ m * y ^ m) - (φ ((g⁻¹) ^ m * y ^ m) - φ ((g⁻¹) ^ m) - φ (y ^ m)) := by
    rw [hinv_gm, hpow_y]; ring
  have htri : |(m : ℝ) * (φ y - φ g)| ≤
      |φ ((g⁻¹) ^ m * y ^ m)| + |φ ((g⁻¹) ^ m * y ^ m) - φ ((g⁻¹) ^ m) - φ (y ^ m)| := by
    rw [heq]
    exact abs_sub _ _
  rw [abs_mul, abs_of_pos hm_real_pos] at htri
  have hmul_lt : (m : ℝ) * |φ y - φ g| < (m : ℝ) * ε := by
    linarith
  exact lt_of_mul_lt_mul_left hmul_lt hm_real_pos.le

/-- **Shtern's continuity theorem**: a homogeneous quasimorphism $\varphi \colon G \to \mathbb{R}$
on a topological group is continuous if and only if $|\varphi|$ is bounded on some neighborhood of
$1 \in G$. -/
theorem IsHomogeneousQuasimorphism.continuous_iff_bounded_nhds_one {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) :
    Continuous φ ↔ ∃ U ∈ 𝓝 (1 : G), ∃ B : ℝ, ∀ g ∈ U, |φ g| ≤ B :=
  (IsHomogeneousQuasimorphism.continuous_iff_continuousAt_one hφ).trans
    (IsHomogeneousQuasimorphism.continuousAt_one_iff_bounded_nhds_one hφ)

end ShternContinuity

/-! ### Quasi-Isometric Embeddings of $\mathbb{R}^2$ from Commuting Quasimorphisms -/

section QuasiIsometricPlane

variable {G : Type*} [Group G] [PseudoMetricSpace G]

private lemma dist_inv_one_of_leftInvariant
    (hleft : ∀ a b c : G, dist (a * b) (a * c) = dist b c) (g : G) :
    dist g⁻¹ 1 = dist g 1 := by
  calc
    dist g⁻¹ 1 = dist (g * g⁻¹) (g * 1) := (hleft g g⁻¹ 1).symm
    _ = dist 1 g := by simp
    _ = dist g 1 := dist_comm 1 g

private lemma dist_mul_one_le_of_leftInvariant
    (hleft : ∀ a b c : G, dist (a * b) (a * c) = dist b c) (g h : G) :
    dist (g * h) 1 ≤ dist g 1 + dist h 1 := by
  calc
    dist (g * h) 1 ≤ dist (g * h) (g * 1) + dist (g * 1) 1 := dist_triangle _ _ _
    _ = dist h 1 + dist g 1 := by rw [hleft g h 1, mul_one]
    _ = dist g 1 + dist h 1 := add_comm _ _

private lemma dist_pow_one_le_of_leftInvariant
    (hleft : ∀ a b c : G, dist (a * b) (a * c) = dist b c) (g : G) (n : ℕ) :
    dist (g ^ n) 1 ≤ (n : ℝ) * dist g 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_one_mul]
    exact (dist_mul_one_le_of_leftInvariant hleft (g ^ n) g).trans (add_le_add ih le_rfl)

private lemma dist_zpow_one_le_of_leftInvariant
    (hleft : ∀ a b c : G, dist (a * b) (a * c) = dist b c) (g : G) (k : ℤ) :
    dist (g ^ k) 1 ≤ (|k| : ℝ) * dist g 1 := by
  cases k with
  | ofNat n => simpa using dist_pow_one_le_of_leftInvariant hleft g n
  | negSucc n =>
    rw [zpow_negSucc, dist_inv_one_of_leftInvariant hleft]
    have habs : (|Int.negSucc n| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [hneg, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs]
    exact dist_pow_one_le_of_leftInvariant hleft g (n + 1)

private lemma abs_floor_sub_le_abs_sub_add_one (x y : ℝ) :
    |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| ≤ |y - x| + 1 := by
  have hdiff : |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) - (y - x)| ≤ 1 := by
    rw [abs_le]
    constructor <;> push_cast <;>
      linarith [Int.floor_le x, Int.lt_floor_add_one x, Int.floor_le y, Int.lt_floor_add_one y]
  calc
    |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)|
        = |(((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) - (y - x)) + (y - x)| := by ring_nf
    _ ≤ |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) - (y - x)| + |y - x| := abs_add_le _ _
    _ ≤ |y - x| + 1 := by linarith

private lemma abs_sub_le_abs_floor_sub_add_one (x y : ℝ) :
    |x - y| ≤ |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| + 1 := by
  have hdiff : |(y - x) - ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> push_cast <;>
      linarith [Int.floor_le x, Int.lt_floor_add_one x, Int.floor_le y, Int.lt_floor_add_one y]
  calc
    |x - y| = |y - x| := abs_sub_comm _ _
    _ = |((y - x) - ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)) + ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| := by ring_nf
    _ ≤ |(y - x) - ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| + |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| := abs_add_le _ _
    _ ≤ |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| + 1 := by linarith

private lemma max_abs_zpow_le_of_commute
    {φ₁ φ₂ : G → ℝ} (hφ₁ : IsHomogeneousQuasimorphism φ₁) (hφ₂ : IsHomogeneousQuasimorphism φ₂)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hLip₁ : ∀ g : G, |φ₁ g| ≤ K₁ * dist g 1) (hLip₂ : ∀ g : G, |φ₂ g| ≤ K₂ * dist g 1)
    {a b : G} (hcomm : Commute a b)
    (hdet : φ₁ a * φ₂ b - φ₁ b * φ₂ a ≠ 0) (m n : ℤ) :
    max |(m : ℝ)| |(n : ℝ)| ≤
      (max (|φ₁ a| + |φ₁ b|) (|φ₂ a| + |φ₂ b|) * (K₁ + K₂) /
        |φ₁ a * φ₂ b - φ₁ b * φ₂ a|) * dist (a ^ m * b ^ n) 1 := by
  let D : ℝ := φ₁ a * φ₂ b - φ₁ b * φ₂ a
  have hD_pos : 0 < |D| := abs_pos.mpr hdet
  have hcmn : Commute (a ^ m) (b ^ n) := (hcomm.zpow_left m).zpow_right n
  have hval₁ : φ₁ (a ^ m * b ^ n) = (m : ℝ) * φ₁ a + (n : ℝ) * φ₁ b := by
    rw [hφ₁.map_mul_of_commute hcmn, hφ₁.2 a m, hφ₁.2 b n]
  have hval₂ : φ₂ (a ^ m * b ^ n) = (m : ℝ) * φ₂ a + (n : ℝ) * φ₂ b := by
    rw [hφ₂.map_mul_of_commute hcmn, hφ₂.2 a m, hφ₂.2 b n]
  have hDm : D * (m : ℝ) = φ₂ b * φ₁ (a ^ m * b ^ n) - φ₁ b * φ₂ (a ^ m * b ^ n) := by
    rw [hval₁, hval₂]; dsimp only [D]; ring
  have hDn : D * (n : ℝ) = φ₁ a * φ₂ (a ^ m * b ^ n) - φ₂ a * φ₁ (a ^ m * b ^ n) := by
    rw [hval₁, hval₂]; dsimp only [D]; ring
  set P : ℝ := max (|φ₁ a| + |φ₁ b|) (|φ₂ a| + |φ₂ b|)
  have hm_bound : |D| * |(m : ℝ)| ≤ P * (K₁ + K₂) * dist (a ^ m * b ^ n) 1 := by
    rw [← abs_mul, hDm]
    have hP₁ : |φ₂ b| * K₁ + |φ₁ b| * K₂ ≤ P * (K₁ + K₂) := by
      have h1 : |φ₂ b| ≤ P := (le_add_of_nonneg_left (abs_nonneg _)).trans (le_max_right _ _)
      have h2 : |φ₁ b| ≤ P := (le_add_of_nonneg_left (abs_nonneg _)).trans (le_max_left _ _)
      nlinarith
    calc
      |φ₂ b * φ₁ (a ^ m * b ^ n) - φ₁ b * φ₂ (a ^ m * b ^ n)|
          ≤ |φ₂ b| * |φ₁ (a ^ m * b ^ n)| + |φ₁ b| * |φ₂ (a ^ m * b ^ n)| := by
            simpa only [abs_mul] using abs_sub (φ₂ b * φ₁ (a ^ m * b ^ n))
              (φ₁ b * φ₂ (a ^ m * b ^ n))
      _ ≤ |φ₂ b| * (K₁ * dist (a ^ m * b ^ n) 1) + |φ₁ b| * (K₂ * dist (a ^ m * b ^ n) 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hLip₁ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hLip₂ _) (abs_nonneg _))
      _ = (|φ₂ b| * K₁ + |φ₁ b| * K₂) * dist (a ^ m * b ^ n) 1 := by ring
      _ ≤ P * (K₁ + K₂) * dist (a ^ m * b ^ n) 1 := mul_le_mul_of_nonneg_right hP₁ dist_nonneg
  have hn_bound : |D| * |(n : ℝ)| ≤ P * (K₁ + K₂) * dist (a ^ m * b ^ n) 1 := by
    rw [← abs_mul, hDn]
    have hP₂ : |φ₁ a| * K₂ + |φ₂ a| * K₁ ≤ P * (K₁ + K₂) := by
      have h1 : |φ₁ a| ≤ P := (le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_left _ _)
      have h2 : |φ₂ a| ≤ P := (le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_right _ _)
      nlinarith
    calc
      |φ₁ a * φ₂ (a ^ m * b ^ n) - φ₂ a * φ₁ (a ^ m * b ^ n)|
          ≤ |φ₁ a| * |φ₂ (a ^ m * b ^ n)| + |φ₂ a| * |φ₁ (a ^ m * b ^ n)| := by
            simpa only [abs_mul] using abs_sub (φ₁ a * φ₂ (a ^ m * b ^ n))
              (φ₂ a * φ₁ (a ^ m * b ^ n))
      _ ≤ |φ₁ a| * (K₂ * dist (a ^ m * b ^ n) 1) + |φ₂ a| * (K₁ * dist (a ^ m * b ^ n) 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hLip₂ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hLip₁ _) (abs_nonneg _))
      _ = (|φ₁ a| * K₂ + |φ₂ a| * K₁) * dist (a ^ m * b ^ n) 1 := by ring
      _ ≤ P * (K₁ + K₂) * dist (a ^ m * b ^ n) 1 := mul_le_mul_of_nonneg_right hP₂ dist_nonneg
  rw [div_mul_eq_mul_div, le_div_iff₀' hD_pos, mul_max_of_nonneg _ _ hD_pos.le]
  exact max_le hm_bound hn_bound

/-- Given two homogeneous quasimorphisms $\varphi_1, \varphi_2 \colon G \to \mathbb{R}$ on a group
with a left-invariant pseudometric, bounded linearly by `dist · 1`, if $(a, b)$ is a commuting pair
with nonzero evaluation determinant $\varphi_1(a)\varphi_2(b) - \varphi_1(b)\varphi_2(a) \neq 0$,
then $(s, t) \mapsto a^{\lfloor s \rfloor} b^{\lfloor t \rfloor}$ is an $(L, C)$-quasi-isometric
embedding $\mathbb{R} \times \mathbb{R} \to G$. -/
theorem IsHomogeneousQuasimorphism.isQuasiIsometricEmbedding_prod_of_commute
    {φ₁ φ₂ : G → ℝ} (hφ₁ : IsHomogeneousQuasimorphism φ₁) (hφ₂ : IsHomogeneousQuasimorphism φ₂)
    (hleft : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hLip₁ : ∀ g : G, |φ₁ g| ≤ K₁ * dist g 1) (hLip₂ : ∀ g : G, |φ₂ g| ≤ K₂ * dist g 1)
    {a b : G} (hcomm : Commute a b)
    (hdet : φ₁ a * φ₂ b - φ₁ b * φ₂ a ≠ 0) :
    ∃ (L C : ℝ), Metric.IsQuasiIsometricEmbedding L C
      (fun p : ℝ × ℝ ↦ a ^ (⌊p.1⌋ : ℤ) * b ^ (⌊p.2⌋ : ℤ)) := by
  let D : ℝ := φ₁ a * φ₂ b - φ₁ b * φ₂ a
  let M : ℝ := max (|φ₁ a| + |φ₁ b|) (|φ₂ a| + |φ₂ b|) * (K₁ + K₂) / |D|
  let L : ℝ := max 1 (max (dist a 1 + dist b 1) M)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  let C : ℝ := max (dist a 1 + dist b 1) 1
  refine ⟨L, C, hL1, zero_le_one.trans (le_max_right _ _), fun p q ↦ ?_⟩
  set m : ℤ := ⌊q.1⌋ - ⌊p.1⌋
  set n : ℤ := ⌊q.2⌋ - ⌊p.2⌋
  have hcomm_pq : (a ^ ⌊p.1⌋ * b ^ ⌊p.2⌋)⁻¹ * (a ^ ⌊q.1⌋ * b ^ ⌊q.2⌋) = a ^ m * b ^ n := by
    have hc1 : Commute (a ^ (-⌊p.1⌋)) (b ^ (-⌊p.2⌋)) := (hcomm.zpow_left _).zpow_right _
    have hc2 : Commute (b ^ (-⌊p.2⌋)) (a ^ ⌊q.1⌋) := ((hcomm.zpow_left _).zpow_right _).symm
    have hza : a ^ (-⌊p.1⌋) * a ^ ⌊q.1⌋ = a ^ m := by
      rw [← zpow_add, show -⌊p.1⌋ + ⌊q.1⌋ = m by ring]
    have hzb : b ^ (-⌊p.2⌋) * b ^ ⌊q.2⌋ = b ^ n := by
      rw [← zpow_add, show -⌊p.2⌋ + ⌊q.2⌋ = n by ring]
    calc
      (a ^ ⌊p.1⌋ * b ^ ⌊p.2⌋)⁻¹ * (a ^ ⌊q.1⌋ * b ^ ⌊q.2⌋)
          = (b ^ (-⌊p.2⌋) * a ^ (-⌊p.1⌋)) * (a ^ ⌊q.1⌋ * b ^ ⌊q.2⌋) := by
              rw [mul_inv_rev, zpow_neg, zpow_neg]
      _ = (a ^ (-⌊p.1⌋) * b ^ (-⌊p.2⌋)) * (a ^ ⌊q.1⌋ * b ^ ⌊q.2⌋) := by rw [hc1.eq]
      _ = a ^ (-⌊p.1⌋) * (b ^ (-⌊p.2⌋) * a ^ ⌊q.1⌋) * b ^ ⌊q.2⌋ := by simp only [mul_assoc]
      _ = a ^ (-⌊p.1⌋) * (a ^ ⌊q.1⌋ * b ^ (-⌊p.2⌋)) * b ^ ⌊q.2⌋ := by rw [hc2.eq]
      _ = (a ^ (-⌊p.1⌋) * a ^ ⌊q.1⌋) * (b ^ (-⌊p.2⌋) * b ^ ⌊q.2⌋) := by simp only [mul_assoc]
      _ = a ^ m * b ^ n := by rw [hza, hzb]
  have hdist_eq :
      dist (a ^ ⌊p.1⌋ * b ^ ⌊p.2⌋) (a ^ ⌊q.1⌋ * b ^ ⌊q.2⌋) = dist (a ^ m * b ^ n) 1 := by
    rw [dist_comm, ← hleft (a ^ ⌊p.1⌋ * b ^ ⌊p.2⌋)⁻¹, hcomm_pq, inv_mul_cancel]
  have hdpq : dist p q = max |p.1 - q.1| |p.2 - q.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hupper : dist (a ^ m * b ^ n) 1 ≤ L * dist p q + C := by
    have hle1 : |(m : ℝ)| ≤ dist p q + 1 := by
      rw [hdpq]
      exact (abs_floor_sub_le_abs_sub_add_one p.1 q.1).trans
        (add_le_add ((abs_sub_comm q.1 p.1).symm ▸ le_max_left _ _) le_rfl)
    have hle2 : |(n : ℝ)| ≤ dist p q + 1 := by
      rw [hdpq]
      exact (abs_floor_sub_le_abs_sub_add_one p.2 q.2).trans
        (add_le_add ((abs_sub_comm q.2 p.2).symm ▸ le_max_right _ _) le_rfl)
    have hda : dist (a ^ m) 1 ≤ (dist p q + 1) * dist a 1 :=
      (dist_zpow_one_le_of_leftInvariant hleft a m).trans
        (mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using hle1) dist_nonneg)
    have hdb : dist (b ^ n) 1 ≤ (dist p q + 1) * dist b 1 :=
      (dist_zpow_one_le_of_leftInvariant hleft b n).trans
        (mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using hle2) dist_nonneg)
    have hL_ab : dist a 1 + dist b 1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : (dist a 1 + dist b 1) * dist p q ≤ L * dist p q :=
      mul_le_mul_of_nonneg_right hL_ab dist_nonneg
    linarith [dist_mul_one_le_of_leftInvariant hleft (a ^ m) (b ^ n),
      (le_max_left (dist a 1 + dist b 1) 1 : dist a 1 + dist b 1 ≤ C)]
  have hlower : L⁻¹ * dist p q - C ≤ dist (a ^ m * b ^ n) 1 := by
    have hmn_M : max |(m : ℝ)| |(n : ℝ)| ≤ M * dist (a ^ m * b ^ n) 1 :=
      max_abs_zpow_le_of_commute hφ₁ hφ₂ hK₁ hK₂ hLip₁ hLip₂ hcomm hdet m n
    have hmn_L : max |(m : ℝ)| |(n : ℝ)| ≤ L * dist (a ^ m * b ^ n) 1 :=
      hmn_M.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        dist_nonneg)
    have hdpq_L : dist p q ≤ L * dist (a ^ m * b ^ n) 1 + 1 := by
      rw [hdpq]
      exact max_le
        ((abs_sub_le_abs_floor_sub_add_one p.1 q.1).trans
          (add_le_add ((le_max_left _ _).trans hmn_L) le_rfl))
        ((abs_sub_le_abs_floor_sub_add_one p.2 q.2).trans
          (add_le_add ((le_max_right _ _).trans hmn_L) le_rfl))
    have hmul := mul_le_mul_of_nonneg_left hdpq_L (inv_nonneg.mpr hL_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul, mul_one] at hmul
    linarith [(inv_le_one_of_one_le₀ hL1).trans (le_max_right _ _ : 1 ≤ C)]
  rw [hdist_eq]
  exact ⟨hlower, hupper⟩

/-- Given two homogeneous quasimorphisms $\varphi_1, \varphi_2 \colon G \to \mathbb{R}$ on a group
with a left-invariant pseudometric, bounded linearly by `dist · 1`, if $(a, b)$ is a commuting pair
with nonzero evaluation determinant $\varphi_1(a)\varphi_2(b) - \varphi_1(b)\varphi_2(a) \neq 0$,
then `EuclideanSpace ℝ (Fin 2)` quasi-isometrically embeds into $G$. -/
theorem IsHomogeneousQuasimorphism.isQuasiIsometricEmbedding_euclideanTwo_of_commute
    {φ₁ φ₂ : G → ℝ} (hφ₁ : IsHomogeneousQuasimorphism φ₁) (hφ₂ : IsHomogeneousQuasimorphism φ₂)
    (hleft : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hLip₁ : ∀ g : G, |φ₁ g| ≤ K₁ * dist g 1) (hLip₂ : ∀ g : G, |φ₂ g| ≤ K₂ * dist g 1)
    {a b : G} (hcomm : Commute a b)
    (hdet : φ₁ a * φ₂ b - φ₁ b * φ₂ a ≠ 0) :
    ∃ (L C : ℝ) (f : EuclideanSpace ℝ (Fin 2) → G), Metric.IsQuasiIsometricEmbedding L C f := by
  obtain ⟨L₀, C₀, hf⟩ := IsHomogeneousQuasimorphism.isQuasiIsometricEmbedding_prod_of_commute
    hφ₁ hφ₂ hleft hK₁ hK₂ hLip₁ hLip₂ hcomm hdet
  let e : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (x 0, x 1)
  have he_bilip : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist (e x) (e y) ≤ dist x y ∧ dist x y ≤ 2 * dist (e x) (e y) := fun x y ↦ by
    have hx : dist (e x) (e y) = max |x 0 - y 0| |x 1 - y 1| := by
      simp [e, Prod.dist_eq, Real.dist_eq]
    have hxy : dist x y = √(|x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, sq_abs]
    rw [hx, hxy]
    have h0 : 0 ≤ |x 0 - y 0| := abs_nonneg _
    have h1 : 0 ≤ |x 1 - y 1| := abs_nonneg _
    constructor
    · rw [max_le_iff]
      constructor
      · exact (Real.sqrt_sq h0).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      · exact (Real.sqrt_sq h1).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
    · have hm : |x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2 ≤ (2 * max |x 0 - y 0| |x 1 - y 1|) ^ 2 := by
        have ha : |x 0 - y 0| ≤ max |x 0 - y 0| |x 1 - y 1| := le_max_left _ _
        have hb : |x 1 - y 1| ≤ max |x 0 - y 0| |x 1 - y 1| := le_max_right _ _
        nlinarith [sq_nonneg (max |x 0 - y 0| |x 1 - y 1|)]
      calc
        √(|x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2) ≤ √((2 * max |x 0 - y 0| |x 1 - y 1|) ^ 2) :=
          Real.sqrt_le_sqrt hm
        _ = 2 * max |x 0 - y 0| |x 1 - y 1| := Real.sqrt_sq (by positivity)
  have he_qi : Metric.IsQuasiIsometricEmbedding 2 0 e := by
    refine ⟨by norm_num, le_rfl, fun x y ↦ ?_⟩
    obtain ⟨hle, hge⟩ := he_bilip x y
    rw [sub_zero, add_zero]
    refine ⟨?_, hle.trans (by linarith [dist_nonneg (x := x) (y := y)])⟩
    linarith
  exact ⟨2 * L₀, L₀ * 0 + C₀, (fun p : ℝ × ℝ ↦ a ^ (⌊p.1⌋ : ℤ) * b ^ (⌊p.2⌋ : ℤ)) ∘ e,
    hf.comp he_qi⟩

end QuasiIsometricPlane

end PaperLib.Group

/-! ### Coarse Plane Non-Embeddability into $\mathbb{R}$ and Witnesses -/

namespace PaperLib.Metric

/-- The $\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$ admits no $(L, C)$-quasi-isometric
embedding into $\mathbb{R}$, by a pigeonhole grid-packing vs. interval-length count. -/
theorem not_isQuasiIsometricEmbedding_prod_real (L C : ℝ) (f : ℝ × ℝ → ℝ) :
    ¬ IsQuasiIsometricEmbedding L C f := by
  intro hf
  have hL1 : 1 ≤ L := hf.one_le
  have hL_pos : 0 < L := hf.pos
  have hC0 : 0 ≤ C := hf.nonneg
  let S : ℝ := L * (C + 1)
  have hS_pos : 0 < S := mul_pos hL_pos (by linarith)
  let N : ℕ := ⌈2 * L * (L * (C + 1)) + 2 * C + 2⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  -- Grid points `p (i, j) = (S * i, S * j)` for `0 ≤ i, j < N` have mutual distances `≥ S`,
  -- so their images in `ℝ` are pairwise at distance `≥ L⁻¹ * S - C = 1`.
  let p : Fin N × Fin N → ℝ × ℝ := fun ⟨i, j⟩ ↦ (S * (i : ℝ), S * (j : ℝ))
  have hp_sep : ∀ x y : Fin N × Fin N, x ≠ y → 1 ≤ dist (f (p x)) (f (p y)) := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    have hij : i₁ ≠ i₂ ∨ j₁ ≠ j₂ := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    have hdist_p : S ≤ dist (p (i₁, j₁)) (p (i₂, j₂)) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      rcases hij with hi | hj
      · refine (le_max_left _ _).trans' ?_
        have hne_r : ((i₁ : ℤ) - (i₂ : ℤ)) ≠ 0 := by
          intro h0
          exact hi (Fin.ext (by omega))
        have h1 : (1 : ℝ) ≤ |(i₁ : ℝ) - (i₂ : ℝ)| := by
          have : (1 : ℤ) ≤ |(i₁ : ℤ) - (i₂ : ℤ)| := Int.one_le_abs hne_r
          exact_mod_cast this
        calc
          S = S * 1 := (mul_one S).symm
          _ ≤ S * |(i₁ : ℝ) - (i₂ : ℝ)| := mul_le_mul_of_nonneg_left h1 hS_pos.le
          _ = |S * (i₁ : ℝ) - S * (i₂ : ℝ)| := by
              rw [← mul_sub, abs_mul, abs_of_pos hS_pos]
      · refine (le_max_right _ _).trans' ?_
        have hne_r : ((j₁ : ℤ) - (j₂ : ℤ)) ≠ 0 := by
          intro h0
          exact hj (Fin.ext (by omega))
        have h1 : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
          have : (1 : ℤ) ≤ |(j₁ : ℤ) - (j₂ : ℤ)| := Int.one_le_abs hne_r
          exact_mod_cast this
        calc
          S = S * 1 := (mul_one S).symm
          _ ≤ S * |(j₁ : ℝ) - (j₂ : ℝ)| := mul_le_mul_of_nonneg_left h1 hS_pos.le
          _ = |S * (j₁ : ℝ) - S * (j₂ : ℝ)| := by
              rw [← mul_sub, abs_mul, abs_of_pos hS_pos]
    have hlo := hf.le_dist (p (i₁, j₁)) (p (i₂, j₂))
    have hLS : L⁻¹ * S - C = 1 := by
      dsimp only [S]
      rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
      ring
    have hmul : L⁻¹ * S ≤ L⁻¹ * dist (p (i₁, j₁)) (p (i₂, j₂)) :=
      mul_le_mul_of_nonneg_left hdist_p (inv_nonneg.mpr hL_pos.le)
    linarith
  have hp_diam : ∀ x : Fin N × Fin N,
      dist (f (p x)) (f (p (⟨0, hN_pos⟩, ⟨0, hN_pos⟩))) ≤ L * (S * (N : ℝ)) + C := by
    intro ⟨i, j⟩
    refine (hf.dist_le _ _).trans ?_
    have hdx : dist (p (i, j)) (p (⟨0, hN_pos⟩, ⟨0, hN_pos⟩)) ≤ S * (N : ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · simp only [p, Nat.cast_zero, mul_zero, sub_zero, abs_of_nonneg
          (mul_nonneg hS_pos.le (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) hS_pos.le
      · simp only [p, Nat.cast_zero, mul_zero, sub_zero, abs_of_nonneg
          (mul_nonneg hS_pos.le (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt.le) hS_pos.le
    exact add_le_add (mul_le_mul_of_nonneg_left hdx hL_pos.le) le_rfl
  -- Map `x : Fin N × Fin N` to integer buckets `⌊f (p x) - f (p (0, 0)) + L * S * N + C⌋`
  let base : ℝ := f (p (⟨0, hN_pos⟩, ⟨0, hN_pos⟩))
  let B : ℝ := L * (S * (N : ℝ)) + C
  let bucket : Fin N × Fin N → ℤ := fun x ↦ ⌊f (p x) - base + B⌋
  have hbucket_inj : Injective bucket := by
    intro x y hxy
    by_contra hne
    have hsep := hp_sep x y hne
    rw [Real.dist_eq] at hsep
    have hxy_val : ⌊f (p x) - base + B⌋ = ⌊f (p y) - base + B⌋ := hxy
    have hx_le := Int.floor_le (f (p x) - base + B)
    have hx_lt := Int.lt_floor_add_one (f (p x) - base + B)
    have hy_le := Int.floor_le (f (p y) - base + B)
    have hy_lt := Int.lt_floor_add_one (f (p y) - base + B)
    rw [hxy_val] at hx_le hx_lt
    have hdiff : |f (p x) - f (p y)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  let M : ℕ := ⌈2 * B⌉₊ + 1
  have hbucket_range : ∀ x : Fin N × Fin N, bucket x ∈ Finset.Ico (0 : ℤ) (M : ℤ) := by
    intro x
    have hbd := hp_diam x
    rw [Real.dist_eq, abs_le] at hbd
    rw [Finset.mem_Ico]
    constructor
    · exact Int.floor_nonneg.mpr (by dsimp only [base, B]; linarith)
    · have hlt : f (p x) - base + B < (M : ℝ) := by
        have hceil := Nat.le_ceil (2 * B)
        have hM : (M : ℝ) = (⌈2 * B⌉₊ : ℝ) + 1 := by simp [M]
        dsimp only [base, B] at hbd ⊢
        linarith
      exact_mod_cast (Int.floor_lt.mpr hlt)
  have hcard : Fintype.card (Fin N × Fin N) ≤ (Finset.Ico (0 : ℤ) (M : ℤ)).card :=
    Finset.card_le_card_of_injOn bucket (fun x _ ↦ hbucket_range x) (fun x _ y _ h ↦ hbucket_inj h)
  simp only [Fintype.card_prod, Fintype.card_fin, Int.card_Ico, sub_zero, Int.toNat_natCast]
    at hcard
  have hN_M_real : (N : ℝ) * (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
  have hM_bound : (M : ℝ) ≤ 2 * (L * (S * (N : ℝ)) + C) + 2 := by
    have hceil : (⌈2 * B⌉₊ : ℝ) < 2 * B + 1 := Nat.ceil_lt_add_one (by dsimp only [B]; positivity)
    dsimp only [M, B]
    push_cast
    linarith
  have hN_ge : 2 * L * S + 2 * C + 2 < (N : ℝ) := by
    have hceil : 2 * L * S + 2 * C + 2 ≤ (⌈2 * L * S + 2 * C + 2⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [N, S]
    push_cast
    linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hcontr : (2 * L * S + 2 * C + 2) * (N : ℝ) < (N : ℝ) * (N : ℝ) :=
    mul_lt_mul_of_pos_right hN_ge (by positivity)
  have hbound2 : 2 * (L * (S * (N : ℝ)) + C) + 2 ≤ (2 * L * S + 2 * C + 2) * (N : ℝ) := by
    have hC_N : 2 * C ≤ 2 * C * (N : ℝ) := le_mul_of_one_le_right (by positivity) hN_ge1
    nlinarith
  linarith

/-- `EuclideanSpace ℝ (Fin 2)` admits no $(L, C)$-quasi-isometric embedding into $\mathbb{R}$. -/
theorem not_isQuasiIsometricEmbedding_euclideanTwo_real (L C : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsQuasiIsometricEmbedding L C f := by
  intro hf
  let ι : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[p.1, p.2]
  have hι : IsQuasiIsometricEmbedding 2 0 ι := by
    refine ⟨by norm_num, le_rfl, fun p q ↦ ?_⟩
    have hpq : dist p q = max |p.1 - q.1| |p.2 - q.2| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hdist : dist (ι p) (ι q) = √(|p.1 - q.1| ^ 2 + |p.2 - q.2| ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [ι, Real.dist_eq, sq_abs]
    rw [sub_zero, add_zero, hdist, hpq]
    have h0 : 0 ≤ |p.1 - q.1| := abs_nonneg _
    have h1 : 0 ≤ |p.2 - q.2| := abs_nonneg _
    constructor
    · have hmax : max |p.1 - q.1| |p.2 - q.2| ≤ √(|p.1 - q.1| ^ 2 + |p.2 - q.2| ^ 2) :=
        max_le
          ((Real.sqrt_sq h0).symm.trans_le
            (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
          ((Real.sqrt_sq h1).symm.trans_le
            (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))
      have hhalf : (2 : ℝ)⁻¹ * max |p.1 - q.1| |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := by
        linarith [le_max_left |p.1 - q.1| |p.2 - q.2|]
      exact hhalf.trans hmax
    · have hm : |p.1 - q.1| ^ 2 + |p.2 - q.2| ^ 2 ≤
          (2 * max |p.1 - q.1| |p.2 - q.2|) ^ 2 := by
        have ha := le_max_left |p.1 - q.1| |p.2 - q.2|
        have hb := le_max_right |p.1 - q.1| |p.2 - q.2|
        nlinarith [sq_nonneg (max |p.1 - q.1| |p.2 - q.2|)]
      exact (Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq (by positivity))
  exact not_isQuasiIsometricEmbedding_prod_real (2 * L) (L * 0 + C) (f ∘ ι) (hf.comp hι)

/-- `EuclideanSpace ℝ (Fin 2)` is not quasi-isometric to $\mathbb{R}$. -/
theorem not_isQuasiIsometric_euclideanTwo_real :
    ¬ IsQuasiIsometric (EuclideanSpace ℝ (Fin 2)) ℝ := by
  rintro ⟨L, C, f, hf⟩
  exact not_isQuasiIsometricEmbedding_euclideanTwo_real L C f hf.1

end PaperLib.Metric

namespace PaperLib.Group

section NonQuasiIsometricAndWitnesses

/-- Any group $G$ with a left-invariant pseudometric admitting two linearly bounded homogeneous
quasimorphisms nonsingular on a commuting pair $(a, b)$ is not quasi-isometric to $\mathbb{R}$. -/
theorem not_isQuasiIsometric_real_of_commute {G : Type*} [Group G] [PseudoMetricSpace G]
    {φ₁ φ₂ : G → ℝ} (hφ₁ : IsHomogeneousQuasimorphism φ₁) (hφ₂ : IsHomogeneousQuasimorphism φ₂)
    (hleft : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hLip₁ : ∀ g : G, |φ₁ g| ≤ K₁ * dist g 1) (hLip₂ : ∀ g : G, |φ₂ g| ≤ K₂ * dist g 1)
    {a b : G} (hcomm : Commute a b)
    (hdet : φ₁ a * φ₂ b - φ₁ b * φ₂ a ≠ 0) :
    ¬ Metric.IsQuasiIsometric G ℝ := by
  intro ⟨L₂, C₂, g, hg⟩
  obtain ⟨L₁, C₁, f, hf⟩ :=
    IsHomogeneousQuasimorphism.isQuasiIsometricEmbedding_euclideanTwo_of_commute
      hφ₁ hφ₂ hleft hK₁ hK₂ hLip₁ hLip₂ hcomm hdet
  exact PaperLib.Metric.not_isQuasiIsometricEmbedding_euclideanTwo_real _ _ (g ∘ f) (hg.1.comp hf)

/-- Separating witness for Shtern's theorem: equipping `Multiplicative ℝ` with the indiscrete
topology gives a topological group on which `Multiplicative.toAdd` is a homogeneous quasimorphism
that is bounded on no neighborhood of `1`, hence discontinuous at `1` and everywhere. -/
theorem exists_discontinuous_homogeneousQuasimorphism_topGroup :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (φ : G → ℝ), IsHomogeneousQuasimorphism φ ∧ ¬ Continuous φ ∧ ¬ ContinuousAt φ 1 := by
  let tG : TopologicalSpace (Multiplicative ℝ) := ⊤
  have hcm : @ContinuousMul (Multiplicative ℝ) tG _ :=
    @ContinuousMul.mk (Multiplicative ℝ) tG _ continuous_top
  have hci : @ContinuousInv (Multiplicative ℝ) tG _ :=
    @ContinuousInv.mk (Multiplicative ℝ) tG _ continuous_top
  have htop : @IsTopologicalGroup (Multiplicative ℝ) tG _ :=
    @IsTopologicalGroup.mk (Multiplicative ℝ) tG _ hcm hci
  let φ : Multiplicative ℝ → ℝ := Multiplicative.toAdd
  have hφ : IsHomogeneousQuasimorphism φ := by
    simpa only [_root_.Group.addMonoidHomOfMapMul_apply] using
      (_root_.Group.isHomogeneousQuasimorphism_of_addMonoidHom
        (_root_.Group.addMonoidHomOfMapMul φ (fun g h ↦ toAdd_mul g h))).1
  have hnot1 : ¬ @ContinuousAt (Multiplicative ℝ) ℝ tG _ φ 1 := by
    intro h1
    obtain ⟨U, hU, B, hB⟩ :=
      (@IsHomogeneousQuasimorphism.continuousAt_one_iff_bounded_nhds_one _ _ tG htop φ hφ).mp h1
    have hU_eq : U = Set.univ := by
      have hnt : @nhds (Multiplicative ℝ) tG 1 = ⊤ := nhds_top
      rw [hnt] at hU
      exact Filter.mem_top.mp hU
    subst hU_eq
    have hle := hB (Multiplicative.ofAdd (|B| + 1)) (Set.mem_univ _)
    simp only [φ, toAdd_ofAdd, abs_of_pos (by positivity : 0 < |B| + 1)] at hle
    linarith [le_abs_self B]
  refine ⟨Multiplicative ℝ, inferInstance, tG, htop, φ, hφ, ?_, hnot1⟩
  intro hc
  have h1 : @ContinuousAt (Multiplicative ℝ) ℝ tG _ φ 1 :=
    let _ : TopologicalSpace (Multiplicative ℝ) := tG
    hc.continuousAt
  exact hnot1 h1

/-- Continuous positive witness for Shtern's theorem on `Multiplicative ℝ`: `Multiplicative.toAdd`
is continuous, homogeneous, and satisfies the bounded-neighborhood criterion. -/
theorem continuous_toAdd_multiplicative :
    IsHomogeneousQuasimorphism (Multiplicative.toAdd : Multiplicative ℝ → ℝ) ∧
      Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := by
  refine ⟨?_, continuous_id⟩
  simpa only [_root_.Group.addMonoidHomOfMapMul_apply] using
    (_root_.Group.isHomogeneousQuasimorphism_of_addMonoidHom
      (_root_.Group.addMonoidHomOfMapMul (Multiplicative.toAdd : Multiplicative ℝ → ℝ)
        (fun g h ↦ toAdd_mul g h))).1

/-- Coarse plane positive witness on `Multiplicative (ℝ × ℝ)` equipped with the standard
$\ell^\infty$ pseudometric: the two coordinate projections witness
`isQuasiIsometricEmbedding_prod_of_commute` and `not_isQuasiIsometric_real_of_commute`. -/
theorem not_isQuasiIsometric_multiplicative_prod_real :
    ¬ Metric.IsQuasiIsometric (Multiplicative (ℝ × ℝ)) ℝ := by
  let φ₁ : Multiplicative (ℝ × ℝ) → ℝ := fun p ↦ (Multiplicative.toAdd p).1
  let φ₂ : Multiplicative (ℝ × ℝ) → ℝ := fun p ↦ (Multiplicative.toAdd p).2
  have hφ₁ : IsHomogeneousQuasimorphism φ₁ := by
    simpa only [_root_.Group.addMonoidHomOfMapMul_apply] using
      (_root_.Group.isHomogeneousQuasimorphism_of_addMonoidHom
        (_root_.Group.addMonoidHomOfMapMul φ₁ (fun g h ↦ by simp [φ₁]))).1
  have hφ₂ : IsHomogeneousQuasimorphism φ₂ := by
    simpa only [_root_.Group.addMonoidHomOfMapMul_apply] using
      (_root_.Group.isHomogeneousQuasimorphism_of_addMonoidHom
        (_root_.Group.addMonoidHomOfMapMul φ₂ (fun g h ↦ by simp [φ₂]))).1
  have hleft : ∀ a b c : Multiplicative (ℝ × ℝ), dist (a * b) (a * c) = dist b c := by
    intro a b c
    change dist (Multiplicative.toAdd a + Multiplicative.toAdd b)
      (Multiplicative.toAdd a + Multiplicative.toAdd c) =
      dist (Multiplicative.toAdd b) (Multiplicative.toAdd c)
    simp
  have hLip₁ : ∀ g : Multiplicative (ℝ × ℝ), |φ₁ g| ≤ 1 * dist g 1 := by
    intro g
    change |(Multiplicative.toAdd g).1| ≤ 1 * dist (Multiplicative.toAdd g) (0, 0)
    rw [one_mul, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact le_max_left _ _
  have hLip₂ : ∀ g : Multiplicative (ℝ × ℝ), |φ₂ g| ≤ 1 * dist g 1 := by
    intro g
    change |(Multiplicative.toAdd g).2| ≤ 1 * dist (Multiplicative.toAdd g) (0, 0)
    rw [one_mul, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact le_max_right _ _
  have hcomm : Commute (Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ)))
      (Multiplicative.ofAdd ((0 : ℝ), (1 : ℝ))) := by
    rw [Commute, SemiconjBy, ← ofAdd_add, ← ofAdd_add, add_comm]
  have hdet : φ₁ (Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ))) *
      φ₂ (Multiplicative.ofAdd ((0 : ℝ), (1 : ℝ))) -
      φ₁ (Multiplicative.ofAdd ((0 : ℝ), (1 : ℝ))) *
      φ₂ (Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ))) ≠ 0 := by
    simp [φ₁, φ₂]
  exact not_isQuasiIsometric_real_of_commute hφ₁ hφ₂ hleft zero_le_one zero_le_one
    hLip₁ hLip₂ hcomm hdet

/-- Sharpness witness for Shtern's theorem: `|·| : Multiplicative ℝ → ℝ` is continuous and bounded
on `(-1, 1)` around `1`, yet is not a homogeneous quasimorphism. -/
theorem not_isHomogeneousQuasimorphism_abs_toAdd :
    Continuous (fun g : Multiplicative ℝ ↦ |Multiplicative.toAdd g|) ∧
      ¬ IsHomogeneousQuasimorphism (fun g : Multiplicative ℝ ↦ |Multiplicative.toAdd g|) := by
  refine ⟨continuous_abs.comp continuous_id, fun h ↦ ?_⟩
  have h1 := h.2.map_inv (Multiplicative.ofAdd (1 : ℝ))
  simp [toAdd_inv] at h1
  norm_num at h1

end NonQuasiIsometricAndWitnesses

end PaperLib.Group
