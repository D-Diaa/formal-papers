module

public import PaperLib.Dynamics.Billiard.CollisionDifferential

/-!
# Dispersing Billiard Quadrant Cones, Slope Bounds, and Uniform Cone Transversality

This module develops invariant quadrant cones on $\mathbb{R} \times \mathbb{R}$, strict cone
invariance and unstable/stable slope bounds for the dispersing billiard collision differential and
its inverse, the normalized wedge-product angle sine $\sin\angle(u, v)$, slope-bounded unstable and
stable cones, and pointwise and global uniform cone transversality, following
Bunimovich–Sinai–Chernov, Chernov, and Chernov–Markarian.

## Main declarations

- `Dynamics.increasingCone`, `Dynamics.strictIncreasingCone`, `Dynamics.decreasingCone`,
  `Dynamics.strictDecreasingCone`: quadrant tangent cones and strict interiors on `ℝ × ℝ`, with
  inclusions, reflection symmetries, and non-vacuity/non-tautology witnesses.
- `Dynamics.billiardDiffMap_mem_increasingCone`,
  `Dynamics.billiardDiffInvMap_mem_decreasingCone`,
  `Dynamics.billiardDiffMap_mem_strictIncreasingCone`,
  `Dynamics.billiardDiffSignedMap_mem_strictIncreasingCone`,
  `Dynamics.billiardDiffWeightedMap_mem_strictIncreasingCone`,
  `Dynamics.billiardDiffInvMap_mem_strictDecreasingCone`: cone preservation and strict interior
  invariance of the dispersing billiard differential maps.
- `Dynamics.billiardDiffMap_fst_ne_zero`, `Dynamics.le_billiardDiffMap_slope`,
  `Dynamics.billiardDiffMap_slope_le`, `Dynamics.billiardDiffMap_slope_bounds`,
  `Dynamics.le_mul_billiardDiffMap_slope`, `Dynamics.mul_billiardDiffMap_slope_le_add_sq_div`,
  `Dynamics.mul_billiardDiffMap_slope_le_add_div`, `Dynamics.billiardDiffInvMap_fst_ne_zero`,
  `Dynamics.le_billiardDiffInvMap_slope`, `Dynamics.billiardDiffInvMap_slope_le`,
  `Dynamics.billiardDiffInvMap_slope_bounds`,
  `Dynamics.le_mul_billiardDiffInvMap_slope_sub_sq_div`,
  `Dynamics.mul_billiardDiffInvMap_slope_le`,
  `Dynamics.le_mul_billiardDiffInvMap_slope_sub_div`: unstable and stable slope and cosine-weighted
  slope bounds.
- `Dynamics.coneAngleSin`, `Dynamics.unstableSlopeCone`, `Dynamics.stableSlopeCone`,
  `Dynamics.planarNorm_le_sqrt_mul_abs_fst_of_mem_unstableSlopeCone`,
  `Dynamics.planarNorm_le_sqrt_mul_abs_fst_of_mem_stableSlopeCone`: sine of the angle between
  planar vectors, slope-bounded unstable/stable cones, and Euclidean norm comparison bounds.
- `Dynamics.planarDet_ne_zero_of_mem_strictIncreasingCone`,
  `Dynamics.coneAngleSin_pos_of_mem_strictIncreasingCone`,
  `Dynamics.two_mul_div_one_add_sq_le_coneAngleSin`,
  `Dynamics.billiardDiffMap_mem_unstableSlopeCone`,
  `Dynamics.billiardDiffInvMap_mem_stableSlopeCone`,
  `Dynamics.two_mul_div_one_add_sq_le_coneAngleSin_billiardDiffMap`: pointwise and uniform
  collision-map cone transversality.
-/

@[expose] public section

namespace Dynamics

/-! ### Quadrant cones and reflection symmetries -/

section QuadrantCones

/-- Increasing quadrant cone $\mathcal{C}_{\mathrm{inc}} = \{(\delta r, \delta\varphi) \in
\mathbb{R}^2 \mid \delta r \cdot \delta\varphi \ge 0\}$. -/
def increasingCone : Set (ℝ × ℝ) := {v : ℝ × ℝ | 0 ≤ v.1 * v.2}

/-- Definitional set formula for `Dynamics.increasingCone`. -/
lemma increasingCone_def : increasingCone = {v : ℝ × ℝ | 0 ≤ v.1 * v.2} := rfl

/-- Membership characterization for `Dynamics.increasingCone`. -/
@[simp, grind =]
lemma mem_increasingCone_iff {v : ℝ × ℝ} : v ∈ increasingCone ↔ 0 ≤ v.1 * v.2 := Iff.rfl

/-- Strict increasing quadrant cone $\mathcal{C}_{\mathrm{inc}}^{\circ} =
\{(\delta r, \delta\varphi) \in \mathbb{R}^2 \mid \delta r \cdot \delta\varphi > 0\}$. -/
def strictIncreasingCone : Set (ℝ × ℝ) := {v : ℝ × ℝ | 0 < v.1 * v.2}

/-- Definitional set formula for `Dynamics.strictIncreasingCone`. -/
lemma strictIncreasingCone_def : strictIncreasingCone = {v : ℝ × ℝ | 0 < v.1 * v.2} := rfl

/-- Membership characterization for `Dynamics.strictIncreasingCone`. -/
@[simp, grind =]
lemma mem_strictIncreasingCone_iff {v : ℝ × ℝ} : v ∈ strictIncreasingCone ↔ 0 < v.1 * v.2 :=
  Iff.rfl

/-- Decreasing quadrant cone $\mathcal{C}_{\mathrm{dec}} = \{(\delta r, \delta\varphi) \in
\mathbb{R}^2 \mid \delta r \cdot \delta\varphi \le 0\}$. -/
def decreasingCone : Set (ℝ × ℝ) := {v : ℝ × ℝ | v.1 * v.2 ≤ 0}

/-- Definitional set formula for `Dynamics.decreasingCone`. -/
lemma decreasingCone_def : decreasingCone = {v : ℝ × ℝ | v.1 * v.2 ≤ 0} := rfl

/-- Membership characterization for `Dynamics.decreasingCone`. -/
@[simp, grind =]
lemma mem_decreasingCone_iff {v : ℝ × ℝ} : v ∈ decreasingCone ↔ v.1 * v.2 ≤ 0 := Iff.rfl

/-- Strict decreasing quadrant cone $\mathcal{C}_{\mathrm{dec}}^{\circ} =
\{(\delta r, \delta\varphi) \in \mathbb{R}^2 \mid \delta r \cdot \delta\varphi < 0\}$. -/
def strictDecreasingCone : Set (ℝ × ℝ) := {v : ℝ × ℝ | v.1 * v.2 < 0}

/-- Definitional set formula for `Dynamics.strictDecreasingCone`. -/
lemma strictDecreasingCone_def : strictDecreasingCone = {v : ℝ × ℝ | v.1 * v.2 < 0} := rfl

/-- Membership characterization for `Dynamics.strictDecreasingCone`. -/
@[simp, grind =]
lemma mem_strictDecreasingCone_iff {v : ℝ × ℝ} : v ∈ strictDecreasingCone ↔ v.1 * v.2 < 0 :=
  Iff.rfl

/-- The origin belongs to `Dynamics.increasingCone`. -/
lemma zero_mem_increasingCone : (0 : ℝ × ℝ) ∈ increasingCone := by simp

/-- The origin belongs to `Dynamics.decreasingCone`. -/
lemma zero_mem_decreasingCone : (0 : ℝ × ℝ) ∈ decreasingCone := by simp

/-- The origin does not belong to `Dynamics.strictIncreasingCone`. -/
lemma zero_notMem_strictIncreasingCone : (0 : ℝ × ℝ) ∉ strictIncreasingCone := by simp

/-- The origin does not belong to `Dynamics.strictDecreasingCone`. -/
lemma zero_notMem_strictDecreasingCone : (0 : ℝ × ℝ) ∉ strictDecreasingCone := by simp

/-- Every vector in `Dynamics.strictIncreasingCone` is nonzero. -/
lemma ne_zero_of_mem_strictIncreasingCone {v : ℝ × ℝ} (hv : v ∈ strictIncreasingCone) : v ≠ 0 := by
  rintro rfl; exact zero_notMem_strictIncreasingCone hv

/-- Every vector in `Dynamics.strictDecreasingCone` is nonzero. -/
lemma ne_zero_of_mem_strictDecreasingCone {v : ℝ × ℝ} (hv : v ∈ strictDecreasingCone) : v ≠ 0 := by
  rintro rfl; exact zero_notMem_strictDecreasingCone hv

/-- The strict increasing cone $\mathcal{C}_{\mathrm{inc}}^{\circ}$ is contained in the closed
increasing cone $\mathcal{C}_{\mathrm{inc}}$. -/
theorem strictIncreasingCone_subset_increasingCone : strictIncreasingCone ⊆ increasingCone :=
  fun _ hv ↦ mem_increasingCone_iff.mpr (mem_strictIncreasingCone_iff.mp hv).le

/-- The strict decreasing cone $\mathcal{C}_{\mathrm{dec}}^{\circ}$ is contained in the closed
decreasing cone $\mathcal{C}_{\mathrm{dec}}$. -/
theorem strictDecreasingCone_subset_decreasingCone : strictDecreasingCone ⊆ decreasingCone :=
  fun _ hv ↦ mem_decreasingCone_iff.mpr (mem_strictDecreasingCone_iff.mp hv).le

/-- The strict increasing cone $\mathcal{C}_{\mathrm{inc}}^{\circ}$ is disjoint from the decreasing
cone $\mathcal{C}_{\mathrm{dec}}$. -/
theorem disjoint_strictIncreasingCone_decreasingCone :
    Disjoint strictIncreasingCone decreasingCone := by
  rw [Set.disjoint_left]
  intro v hinc hdec
  linarith [mem_strictIncreasingCone_iff.mp hinc, mem_decreasingCone_iff.mp hdec]

/-- The increasing cone $\mathcal{C}_{\mathrm{inc}}$ is disjoint from the strict decreasing cone
$\mathcal{C}_{\mathrm{dec}}^{\circ}$. -/
theorem disjoint_increasingCone_strictDecreasingCone :
    Disjoint increasingCone strictDecreasingCone := by
  rw [Set.disjoint_left]
  intro v hinc hdec
  linarith [mem_increasingCone_iff.mp hinc, mem_strictDecreasingCone_iff.mp hdec]

/-- Central negation preserves membership in `Dynamics.increasingCone`. -/
lemma neg_mem_increasingCone_iff {v : ℝ × ℝ} : -v ∈ increasingCone ↔ v ∈ increasingCone := by simp

/-- Central negation preserves membership in `Dynamics.strictIncreasingCone`. -/
lemma neg_mem_strictIncreasingCone_iff {v : ℝ × ℝ} :
    -v ∈ strictIncreasingCone ↔ v ∈ strictIncreasingCone := by simp

/-- Central negation preserves membership in `Dynamics.decreasingCone`. -/
lemma neg_mem_decreasingCone_iff {v : ℝ × ℝ} : -v ∈ decreasingCone ↔ v ∈ decreasingCone := by simp

/-- Central negation preserves membership in `Dynamics.strictDecreasingCone`. -/
lemma neg_mem_strictDecreasingCone_iff {v : ℝ × ℝ} :
    -v ∈ strictDecreasingCone ↔ v ∈ strictDecreasingCone := by simp

/-- Scalar invariance of `Dynamics.increasingCone`: $a \cdot v \in \mathcal{C}_{\mathrm{inc}}$ for
every $v \in \mathcal{C}_{\mathrm{inc}}$ and $a \in \mathbb{R}$. -/
lemma smul_mem_increasingCone {v : ℝ × ℝ} (hv : v ∈ increasingCone) (a : ℝ) :
    a • v ∈ increasingCone := by
  rw [mem_increasingCone_iff] at hv ⊢
  have heq : (a • v).1 * (a • v).2 = a ^ 2 * (v.1 * v.2) := by dsimp; ring
  rw [heq]
  exact mul_nonneg (sq_nonneg a) hv

/-- Scalar invariance of `Dynamics.decreasingCone`: $a \cdot v \in \mathcal{C}_{\mathrm{dec}}$ for
every $v \in \mathcal{C}_{\mathrm{dec}}$ and $a \in \mathbb{R}$. -/
lemma smul_mem_decreasingCone {v : ℝ × ℝ} (hv : v ∈ decreasingCone) (a : ℝ) :
    a • v ∈ decreasingCone := by
  rw [mem_decreasingCone_iff] at hv ⊢
  have heq : (a • v).1 * (a • v).2 = a ^ 2 * (v.1 * v.2) := by dsimp; ring
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hv

/-- Time-reversal reflection $(v_1, -v_2)$ maps $\mathcal{C}_{\mathrm{dec}}$ onto
$\mathcal{C}_{\mathrm{inc}}$. -/
lemma prod_neg_snd_mem_increasingCone_iff {v : ℝ × ℝ} :
    (v.1, -v.2) ∈ increasingCone ↔ v ∈ decreasingCone := by simp

/-- Time-reversal reflection $(v_1, -v_2)$ maps $\mathcal{C}_{\mathrm{dec}}^{\circ}$ onto
$\mathcal{C}_{\mathrm{inc}}^{\circ}$. -/
lemma prod_neg_snd_mem_strictIncreasingCone_iff {v : ℝ × ℝ} :
    (v.1, -v.2) ∈ strictIncreasingCone ↔ v ∈ strictDecreasingCone := by simp

/-- Time-reversal reflection $(v_1, -v_2)$ maps $\mathcal{C}_{\mathrm{inc}}$ onto
$\mathcal{C}_{\mathrm{dec}}$. -/
lemma prod_neg_snd_mem_decreasingCone_iff {v : ℝ × ℝ} :
    (v.1, -v.2) ∈ decreasingCone ↔ v ∈ increasingCone := by simp

/-- Time-reversal reflection $(v_1, -v_2)$ maps $\mathcal{C}_{\mathrm{inc}}^{\circ}$ onto
$\mathcal{C}_{\mathrm{dec}}^{\circ}$. -/
lemma prod_neg_snd_mem_strictDecreasingCone_iff {v : ℝ × ℝ} :
    (v.1, -v.2) ∈ strictDecreasingCone ↔ v ∈ strictIncreasingCone := by simp

/-- Non-vacuity witness for `Dynamics.strictIncreasingCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_mem_strictIncreasingCone : ∃ v : ℝ × ℝ, v ∈ strictIncreasingCone :=
  ⟨(1, 1), by norm_num⟩

/-- Non-vacuity witness for `Dynamics.increasingCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_mem_increasingCone : ∃ v : ℝ × ℝ, v ∈ increasingCone :=
  ⟨(1, 1), by norm_num⟩

/-- Non-tautology witness for `Dynamics.increasingCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_notMem_increasingCone : ∃ v : ℝ × ℝ, v ∉ increasingCone :=
  ⟨(1, -1), by norm_num⟩

/-- Non-tautology witness for `Dynamics.strictIncreasingCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_notMem_strictIncreasingCone : ∃ v : ℝ × ℝ, v ∉ strictIncreasingCone :=
  ⟨(1, -1), by norm_num⟩

/-- Non-vacuity witness for `Dynamics.strictDecreasingCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_mem_strictDecreasingCone : ∃ v : ℝ × ℝ, v ∈ strictDecreasingCone :=
  ⟨(1, -1), by norm_num⟩

/-- Non-vacuity witness for `Dynamics.decreasingCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_mem_decreasingCone : ∃ v : ℝ × ℝ, v ∈ decreasingCone :=
  ⟨(1, -1), by norm_num⟩

/-- Non-tautology witness for `Dynamics.decreasingCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_notMem_decreasingCone : ∃ v : ℝ × ℝ, v ∉ decreasingCone :=
  ⟨(1, 1), by norm_num⟩

/-- Non-tautology witness for `Dynamics.strictDecreasingCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_notMem_strictDecreasingCone : ∃ v : ℝ × ℝ, v ∉ strictDecreasingCone :=
  ⟨(1, 1), by norm_num⟩

end QuadrantCones

/-! ### Strict cone invariance and unstable/stable slope bounds -/

section ConeInvarianceAndSlopeBounds

private lemma sq_linear_comb_pos {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) {v : ℝ × ℝ}
    (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    0 < (a * v.1 + τ * v.2) ^ 2 := by
  rw [mem_increasingCone_iff] at hv
  have hsum : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hle
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv0 (Prod.ext h1 h2)
  have hexp :
      (a * v.1 + τ * v.2) ^ 2 =
        a ^ 2 * v.1 ^ 2 + τ ^ 2 * v.2 ^ 2 + 2 * (a * τ) * (v.1 * v.2) := by ring
  rw [hexp]
  have hcross : 0 ≤ 2 * (a * τ) * (v.1 * v.2) := by positivity
  rcases ne_or_eq v.1 0 with hv1 | hv1
  · have ha1 : 0 < a ^ 2 * v.1 ^ 2 := by positivity
    linarith [ show 0 ≤ τ ^ 2 * v.2 ^ 2 by positivity ]
  · have hv2 : 0 < v.2 ^ 2 := by nlinarith
    have hτ2 : 0 < τ ^ 2 * v.2 ^ 2 := mul_pos (sq_pos_of_pos hτ) hv2
    linarith [ show 0 ≤ a ^ 2 * v.1 ^ 2 by positivity ]

private lemma prod_neg_snd_ne_zero {w : ℝ × ℝ} (hw0 : w ≠ 0) : (w.1, -w.2) ≠ 0 := by
  simpa [Prod.ext_iff] using hw0

private lemma numerator_prod_identity (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    ((τ * κ + c) * v.1 + τ * v.2) *
        ((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) =
      κ' * ((τ * κ + c) * v.1 + τ * v.2) ^ 2 +
        c' * ((τ * κ + c) * κ * v.1 ^ 2 + τ * v.2 ^ 2 +
          (2 * τ * κ + c) * (v.1 * v.2)) := by
  ring

/-- Forward invariance of `Dynamics.increasingCone` under `Dynamics.billiardDiffMap` for
nonnegative parameters $\tau, \kappa, \kappa', c \ge 0$ and $c' > 0$. -/
theorem billiardDiffMap_mem_increasingCone {τ κ κ' c c' : ℝ} (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hc' : 0 < c') {v : ℝ × ℝ} (hv : v ∈ increasingCone) :
    billiardDiffMap τ κ κ' c c' v ∈ increasingCone := by
  rw [mem_increasingCone_iff] at hv ⊢
  rw [billiardDiffMap_fst, billiardDiffMap_snd, div_mul_div_comm, numerator_prod_identity]
  refine div_nonneg ?_ (by positivity)
  have h1 : 0 ≤ κ' * ((τ * κ + c) * v.1 + τ * v.2) ^ 2 := by positivity
  have h2 : 0 ≤ (τ * κ + c) * κ * v.1 ^ 2 + τ * v.2 ^ 2 + (2 * τ * κ + c) * (v.1 * v.2) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hv)
  exact add_nonneg h1 (mul_nonneg hc'.le h2)

/-- Backward invariance of `Dynamics.decreasingCone` under `Dynamics.billiardDiffInvMap` for
nonnegative parameters $\tau, \kappa, \kappa', c' \ge 0$ and $c > 0$. -/
theorem billiardDiffInvMap_mem_decreasingCone {τ κ κ' c c' : ℝ} (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hκ' : 0 ≤ κ') (hc : 0 < c) (hc' : 0 ≤ c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone) :
    billiardDiffInvMap τ κ κ' c c' w ∈ decreasingCone := by
  rw [billiardDiffInvMap_eq_billiardDiffMap_swap, prod_neg_snd_mem_decreasingCone_iff]
  exact billiardDiffMap_mem_increasingCone hτ hκ' hκ hc' hc
    (prod_neg_snd_mem_increasingCone_iff.mpr hw)

/-- Strict forward cone invariance: for $\tau, \kappa, \kappa', c, c' > 0$,
`Dynamics.billiardDiffMap` maps every nonzero $v \in \mathcal{C}_{\mathrm{inc}}$ into the strict
interior $\mathcal{C}_{\mathrm{inc}}^{\circ}$. -/
theorem billiardDiffMap_mem_strictIncreasingCone {τ κ κ' c c' : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hκ' : 0 < κ') (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ} (hv : v ∈ increasingCone)
    (hv0 : v ≠ 0) :
    billiardDiffMap τ κ κ' c c' v ∈ strictIncreasingCone := by
  rw [mem_strictIncreasingCone_iff, billiardDiffMap_fst, billiardDiffMap_snd, div_mul_div_comm,
    numerator_prod_identity]
  have hsq : 0 < ((τ * κ + c) * v.1 + τ * v.2) ^ 2 := sq_linear_comb_pos (by positivity) hτ hv hv0
  rw [mem_increasingCone_iff] at hv
  have h1 : 0 < κ' * ((τ * κ + c) * v.1 + τ * v.2) ^ 2 := mul_pos hκ' hsq
  have h2 : 0 ≤ (τ * κ + c) * κ * v.1 ^ 2 + τ * v.2 ^ 2 + (2 * τ * κ + c) * (v.1 * v.2) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hv)
  exact div_pos (add_pos_of_pos_of_nonneg h1 (mul_nonneg hc'.le h2)) (mul_pos hc' hc')

/-- Strict forward cone invariance for the signed reflection differential
`Dynamics.billiardDiffSignedMap` on $\mathcal{C}_{\mathrm{inc}} \setminus \{0\}$. -/
theorem billiardDiffSignedMap_mem_strictIncreasingCone {τ κ κ' c c' : ℝ} (hτ : 0 < τ)
    (hκ : 0 < κ) (hκ' : 0 < κ') (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ}
    (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    billiardDiffSignedMap τ κ κ' c c' v ∈ strictIncreasingCone := by
  rw [billiardDiffSignedMap_eq_neg, neg_mem_strictIncreasingCone_iff]
  exact billiardDiffMap_mem_strictIncreasingCone hτ hκ hκ' hc hc' hv hv0

/-- Strict forward cone invariance for the cosine-weighted collision differential
`Dynamics.billiardDiffWeightedMap` on $\mathcal{C}_{\mathrm{inc}} \setminus \{0\}$. -/
theorem billiardDiffWeightedMap_mem_strictIncreasingCone {τ κ κ' c c' : ℝ} (hτ : 0 < τ)
    (hκ : 0 < κ) (hκ' : 0 < κ') (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ}
    (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    billiardDiffWeightedMap τ κ κ' c c' v ∈ strictIncreasingCone := by
  have hstrict := billiardDiffMap_mem_strictIncreasingCone hτ hκ hκ' hc hc' hv hv0
  rw [mem_strictIncreasingCone_iff, billiardDiffMap_fst, billiardDiffMap_snd] at hstrict
  rw [mem_strictIncreasingCone_iff, billiardDiffWeightedMap_fst, billiardDiffWeightedMap_snd]
  have hc'0 : c' ≠ 0 := hc'.ne'
  have heq :
      (((τ * κ + c) * v.1 + τ * v.2) / c') *
          ((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) =
        c' * ((((τ * κ + c) * v.1 + τ * v.2) / c') *
          (((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c')) := by
    field_simp
  rw [heq]
  exact mul_pos hc' hstrict

/-- Strict backward cone invariance: for $\tau, \kappa, \kappa', c, c' > 0$,
`Dynamics.billiardDiffInvMap` maps every nonzero $w \in \mathcal{C}_{\mathrm{dec}}$ into the strict
interior $\mathcal{C}_{\mathrm{dec}}^{\circ}$. -/
theorem billiardDiffInvMap_mem_strictDecreasingCone {τ κ κ' c c' : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hκ' : 0 < κ') (hc : 0 < c) (hc' : 0 < c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone)
    (hw0 : w ≠ 0) :
    billiardDiffInvMap τ κ κ' c c' w ∈ strictDecreasingCone := by
  rw [billiardDiffInvMap_eq_billiardDiffMap_swap, prod_neg_snd_mem_strictDecreasingCone_iff]
  exact billiardDiffMap_mem_strictIncreasingCone hτ hκ' hκ hc' hc
    (prod_neg_snd_mem_increasingCone_iff.mpr hw) (prod_neg_snd_ne_zero hw0)

/-- For $\tau, \kappa, c, c' > 0$ and any $\kappa' \in \mathbb{R}$, every nonzero vector
$v \in \mathcal{C}_{\mathrm{inc}}$ has nonzero first image coordinate
$(\mathrm{d}F(v))_1 \ne 0$. -/
theorem billiardDiffMap_fst_ne_zero {τ κ : ℝ} (κ' : ℝ) {c c' : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    (billiardDiffMap τ κ κ' c c' v).1 ≠ 0 := by
  rw [billiardDiffMap_fst]
  have hsq : 0 < ((τ * κ + c) * v.1 + τ * v.2) ^ 2 := sq_linear_comb_pos (by positivity) hτ hv hv0
  have hnum : (τ * κ + c) * v.1 + τ * v.2 ≠ 0 := fun h0 ↦ by simp [h0] at hsq
  exact div_ne_zero hnum hc'.ne'

/-- Unstable slope lower bound: for $\tau, \kappa, c, c' > 0$, $\kappa' \in \mathbb{R}$, and
nonzero $v \in \mathcal{C}_{\mathrm{inc}}$, the image $(\delta r', \delta\varphi') = D v$ satisfies
$\kappa' \le \delta\varphi' / \delta r'$. -/
theorem le_billiardDiffMap_slope {τ κ : ℝ} (κ' : ℝ) {c c' : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    κ' ≤ (billiardDiffMap τ κ κ' c c' v).2 / (billiardDiffMap τ κ κ' c c' v).1 := by
  set N : ℝ := (τ * κ + c) * v.1 + τ * v.2
  have hsq : 0 < N ^ 2 := sq_linear_comb_pos (by positivity) hτ hv hv0
  have hnum : N ≠ 0 := fun h0 ↦ by simp [h0] at hsq
  have hc'0 : c' ≠ 0 := hc'.ne'
  rw [billiardDiffMap_fst, billiardDiffMap_snd]
  change κ' ≤ (((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c') / (N / c')
  have hdiff :
      (((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c') / (N / c') - κ' =
        c' * ((τ * κ + c) * κ * v.1 ^ 2 + τ * v.2 ^ 2 + (2 * τ * κ + c) * (v.1 * v.2)) /
          N ^ 2 := by
    field_simp
    dsimp [N]
    ring
  rw [mem_increasingCone_iff] at hv
  have hnonneg :
      0 ≤ c' * ((τ * κ + c) * κ * v.1 ^ 2 + τ * v.2 ^ 2 + (2 * τ * κ + c) * (v.1 * v.2)) /
          N ^ 2 :=
    div_nonneg (mul_nonneg hc'.le (add_nonneg (by positivity) (mul_nonneg (by positivity) hv)))
      hsq.le
  linarith

/-- Unstable slope upper bound: for $\tau, \kappa, c, c' > 0$, $\kappa' \in \mathbb{R}$, and
nonzero $v \in \mathcal{C}_{\mathrm{inc}}$, the image $(\delta r', \delta\varphi') = D v$ satisfies
$\delta\varphi' / \delta r' \le \kappa' + c' / \tau$. -/
theorem billiardDiffMap_slope_le {τ κ : ℝ} (κ' : ℝ) {c c' : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    (billiardDiffMap τ κ κ' c c' v).2 / (billiardDiffMap τ κ κ' c c' v).1 ≤ κ' + c' / τ := by
  set N : ℝ := (τ * κ + c) * v.1 + τ * v.2
  have hsq : 0 < N ^ 2 := sq_linear_comb_pos (by positivity) hτ hv hv0
  have hnum : N ≠ 0 := fun h0 ↦ by simp [h0] at hsq
  have hc'0 : c' ≠ 0 := hc'.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  rw [billiardDiffMap_fst, billiardDiffMap_snd]
  change (((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c') / (N / c') ≤
    κ' + c' / τ
  have hdiff :
      κ' + c' / τ -
          (((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c') / (N / c') =
        c' * c * ((τ * κ + c) * v.1 ^ 2 + τ * (v.1 * v.2)) / (τ * N ^ 2) := by
    field_simp
    dsimp [N]
    ring
  rw [mem_increasingCone_iff] at hv
  have hnonneg :
      0 ≤ c' * c * ((τ * κ + c) * v.1 ^ 2 + τ * (v.1 * v.2)) / (τ * N ^ 2) :=
    div_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hτ.le hv)))
      (mul_pos hτ hsq).le
  linarith

/-- Two-sided unstable slope bounds $\kappa' \le \delta\varphi' / \delta r' \le \kappa' + c'/\tau$
for `Dynamics.billiardDiffMap` on $\mathcal{C}_{\mathrm{inc}} \setminus \{0\}$. -/
theorem billiardDiffMap_slope_bounds {τ κ : ℝ} (κ' : ℝ) {c c' : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    κ' ≤ (billiardDiffMap τ κ κ' c c' v).2 / (billiardDiffMap τ κ κ' c c' v).1 ∧
      (billiardDiffMap τ κ κ' c c' v).2 / (billiardDiffMap τ κ κ' c c' v).1 ≤ κ' + c' / τ :=
  ⟨le_billiardDiffMap_slope κ' hτ hκ hc hc' hv hv0,
    billiardDiffMap_slope_le κ' hτ hκ hc hc' hv hv0⟩

/-- Cosine-weighted unstable slope bridge relating `Dynamics.billiardDiffWeightedMap` to
$c' (\mathrm{d}F(v))_2 / (\mathrm{d}F(v))_1$ when $c' \ne 0$. -/
lemma billiardDiffWeightedMap_slope_eq (τ κ κ' c : ℝ) {c' : ℝ} (hc' : c' ≠ 0) (v : ℝ × ℝ) :
    (billiardDiffWeightedMap τ κ κ' c c' v).2 / (billiardDiffWeightedMap τ κ κ' c c' v).1 =
      c' * (billiardDiffMap τ κ κ' c c' v).2 / (billiardDiffMap τ κ κ' c c' v).1 := by
  rw [billiardDiffWeightedMap_fst, billiardDiffWeightedMap_snd, billiardDiffMap_fst,
    billiardDiffMap_snd, mul_div_cancel₀ _ hc']

/-- Cosine-weighted unstable slope lower bound
$\kappa' c' \le c'\,\delta\varphi' / \delta r'$. -/
theorem le_mul_billiardDiffMap_slope {τ κ : ℝ} (κ' : ℝ) {c c' : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    κ' * c' ≤ c' * (billiardDiffMap τ κ κ' c c' v).2 / (billiardDiffMap τ κ κ' c c' v).1 := by
  have hm := mul_le_mul_of_nonneg_left (le_billiardDiffMap_slope κ' hτ hκ hc hc' hv hv0) hc'.le
  linarith [mul_div_assoc c' (billiardDiffMap τ κ κ' c c' v).2 (billiardDiffMap τ κ κ' c c' v).1]

/-- Cosine-weighted unstable slope upper bound
$c'\,\delta\varphi' / \delta r' \le \kappa' c' + (c')^2 / \tau$. -/
theorem mul_billiardDiffMap_slope_le_add_sq_div {τ κ : ℝ} (κ' : ℝ) {c c' : ℝ} (hτ : 0 < τ)
    (hκ : 0 < κ) (hc : 0 < c) (hc' : 0 < c') {v : ℝ × ℝ} (hv : v ∈ increasingCone)
    (hv0 : v ≠ 0) :
    c' * (billiardDiffMap τ κ κ' c c' v).2 / (billiardDiffMap τ κ κ' c c' v).1 ≤
      κ' * c' + c' ^ 2 / τ := by
  have hm := mul_le_mul_of_nonneg_left (billiardDiffMap_slope_le κ' hτ hκ hc hc' hv hv0) hc'.le
  have hrhs : c' * (κ' + c' / τ) = κ' * c' + c' ^ 2 / τ := by ring
  linarith [mul_div_assoc c' (billiardDiffMap τ κ κ' c c' v).2 (billiardDiffMap τ κ κ' c c' v).1,
    hrhs]

/-- Cosine-weighted unstable slope upper bound when $c' \le 1$:
$c'\,\delta\varphi' / \delta r' \le \kappa' c' + c' / \tau$. -/
theorem mul_billiardDiffMap_slope_le_add_div {τ κ : ℝ} (κ' : ℝ) {c c' : ℝ} (hτ : 0 < τ)
    (hκ : 0 < κ) (hc : 0 < c) (hc' : 0 < c') (hc'1 : c' ≤ 1) {v : ℝ × ℝ}
    (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    c' * (billiardDiffMap τ κ κ' c c' v).2 / (billiardDiffMap τ κ κ' c c' v).1 ≤
      κ' * c' + c' / τ := by
  refine (mul_billiardDiffMap_slope_le_add_sq_div κ' hτ hκ hc hc' hv hv0).trans ?_
  have hdiv : c' ^ 2 / τ ≤ c' / τ := div_le_div_of_nonneg_right (by nlinarith) hτ.le
  linarith

/-- For $\tau, \kappa', c, c' > 0$ and any $\kappa \in \mathbb{R}$, every nonzero vector
$w \in \mathcal{C}_{\mathrm{dec}}$ has nonzero first preimage coordinate
$(\mathrm{d}F^{-1}(w))_1 \ne 0$. -/
theorem billiardDiffInvMap_fst_ne_zero {τ : ℝ} (κ : ℝ) {κ' c c' : ℝ} (hτ : 0 < τ) (hκ' : 0 < κ')
    (hc : 0 < c) (hc' : 0 < c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone) (hw0 : w ≠ 0) :
    (billiardDiffInvMap τ κ κ' c c' w).1 ≠ 0 := by
  rw [billiardDiffInvMap_eq_billiardDiffMap_swap]
  exact billiardDiffMap_fst_ne_zero κ hτ hκ' hc' hc
    (prod_neg_snd_mem_increasingCone_iff.mpr hw) (prod_neg_snd_ne_zero hw0)

/-- Stable slope lower bound: for $\tau, \kappa', c, c' > 0$, $\kappa \in \mathbb{R}$, and nonzero
$w \in \mathcal{C}_{\mathrm{dec}}$, the preimage $(\delta r, \delta\varphi) = D^{-1} w$ satisfies
$-\kappa - c / \tau \le \delta\varphi / \delta r$. -/
theorem le_billiardDiffInvMap_slope {τ : ℝ} (κ : ℝ) {κ' c c' : ℝ} (hτ : 0 < τ) (hκ' : 0 < κ')
    (hc : 0 < c) (hc' : 0 < c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone) (hw0 : w ≠ 0) :
    -κ - c / τ ≤ (billiardDiffInvMap τ κ κ' c c' w).2 / (billiardDiffInvMap τ κ κ' c c' w).1 := by
  rw [billiardDiffInvMap_eq_billiardDiffMap_swap]
  dsimp only
  rw [neg_div]
  have hhi := billiardDiffMap_slope_le κ hτ hκ' hc' hc
    (prod_neg_snd_mem_increasingCone_iff.mpr hw) (prod_neg_snd_ne_zero hw0)
  linarith

/-- Stable slope upper bound: for $\tau, \kappa', c, c' > 0$, $\kappa \in \mathbb{R}$, and nonzero
$w \in \mathcal{C}_{\mathrm{dec}}$, the preimage $(\delta r, \delta\varphi) = D^{-1} w$ satisfies
$\delta\varphi / \delta r \le -\kappa$. -/
theorem billiardDiffInvMap_slope_le {τ : ℝ} (κ : ℝ) {κ' c c' : ℝ} (hτ : 0 < τ) (hκ' : 0 < κ')
    (hc : 0 < c) (hc' : 0 < c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone) (hw0 : w ≠ 0) :
    (billiardDiffInvMap τ κ κ' c c' w).2 / (billiardDiffInvMap τ κ κ' c c' w).1 ≤ -κ := by
  rw [billiardDiffInvMap_eq_billiardDiffMap_swap]
  dsimp only
  rw [neg_div]
  have hlo := le_billiardDiffMap_slope κ hτ hκ' hc' hc
    (prod_neg_snd_mem_increasingCone_iff.mpr hw) (prod_neg_snd_ne_zero hw0)
  linarith

/-- Two-sided stable slope bounds $-\kappa - c/\tau \le \delta\varphi / \delta r \le -\kappa$ for
`Dynamics.billiardDiffInvMap` on $\mathcal{C}_{\mathrm{dec}} \setminus \{0\}$. -/
theorem billiardDiffInvMap_slope_bounds {τ : ℝ} (κ : ℝ) {κ' c c' : ℝ} (hτ : 0 < τ) (hκ' : 0 < κ')
    (hc : 0 < c) (hc' : 0 < c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone) (hw0 : w ≠ 0) :
    -κ - c / τ ≤ (billiardDiffInvMap τ κ κ' c c' w).2 / (billiardDiffInvMap τ κ κ' c c' w).1 ∧
      (billiardDiffInvMap τ κ κ' c c' w).2 / (billiardDiffInvMap τ κ κ' c c' w).1 ≤ -κ :=
  ⟨le_billiardDiffInvMap_slope κ hτ hκ' hc hc' hw hw0,
    billiardDiffInvMap_slope_le κ hτ hκ' hc hc' hw hw0⟩

/-- Cosine-weighted stable slope lower bound
$-\kappa c - c^2 / \tau \le c\,\delta\varphi / \delta r$. -/
theorem le_mul_billiardDiffInvMap_slope_sub_sq_div {τ : ℝ} (κ : ℝ) {κ' c c' : ℝ} (hτ : 0 < τ)
    (hκ' : 0 < κ') (hc : 0 < c) (hc' : 0 < c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone)
    (hw0 : w ≠ 0) :
    -κ * c - c ^ 2 / τ ≤
      c * (billiardDiffInvMap τ κ κ' c c' w).2 / (billiardDiffInvMap τ κ κ' c c' w).1 := by
  have hm := mul_le_mul_of_nonneg_left (le_billiardDiffInvMap_slope κ hτ hκ' hc hc' hw hw0) hc.le
  have hlhs : c * (-κ - c / τ) = -κ * c - c ^ 2 / τ := by ring
  linarith [mul_div_assoc c (billiardDiffInvMap τ κ κ' c c' w).2
    (billiardDiffInvMap τ κ κ' c c' w).1, hlhs]

/-- Cosine-weighted stable slope upper bound
$c\,\delta\varphi / \delta r \le -\kappa c$. -/
theorem mul_billiardDiffInvMap_slope_le {τ : ℝ} (κ : ℝ) {κ' c c' : ℝ} (hτ : 0 < τ) (hκ' : 0 < κ')
    (hc : 0 < c) (hc' : 0 < c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone) (hw0 : w ≠ 0) :
    c * (billiardDiffInvMap τ κ κ' c c' w).2 / (billiardDiffInvMap τ κ κ' c c' w).1 ≤ -κ * c := by
  have hm := mul_le_mul_of_nonneg_left (billiardDiffInvMap_slope_le κ hτ hκ' hc hc' hw hw0) hc.le
  linarith [mul_div_assoc c (billiardDiffInvMap τ κ κ' c c' w).2
    (billiardDiffInvMap τ κ κ' c c' w).1]

/-- Cosine-weighted stable slope lower bound when $c \le 1$:
$-\kappa c - c / \tau \le c\,\delta\varphi / \delta r$. -/
theorem le_mul_billiardDiffInvMap_slope_sub_div {τ : ℝ} (κ : ℝ) {κ' c c' : ℝ} (hτ : 0 < τ)
    (hκ' : 0 < κ') (hc : 0 < c) (hc1 : c ≤ 1) (hc' : 0 < c') {w : ℝ × ℝ} (hw : w ∈ decreasingCone)
    (hw0 : w ≠ 0) :
    -κ * c - c / τ ≤
      c * (billiardDiffInvMap τ κ κ' c c' w).2 / (billiardDiffInvMap τ κ κ' c c' w).1 := by
  refine le_trans ?_ (le_mul_billiardDiffInvMap_slope_sub_sq_div κ hτ hκ' hc hc' hw hw0)
  have hdiv : c ^ 2 / τ ≤ c / τ := div_le_div_of_nonneg_right (by nlinarith) hτ.le
  linarith

end ConeInvarianceAndSlopeBounds

/-! ### Normalized wedge product and slope-bounded unstable and stable cones -/

section SlopeConesAndAngleSin

/-- Normalized wedge product $\sin\angle(u, v) = |\det_2(u, v)| / (\|u\|_2 \|v\|_2)$ measuring the
sine of the angle between planar vectors $u, v \in \mathbb{R}^2$ (vanishing when $u = 0$ or
$v = 0$). -/
noncomputable def coneAngleSin (u v : ℝ × ℝ) : ℝ :=
  |planarDet u v| / (planarNorm u * planarNorm v)

/-- Definitional formula for `Dynamics.coneAngleSin`. -/
@[simp, grind =]
lemma coneAngleSin_apply (u v : ℝ × ℝ) :
    coneAngleSin u v = |planarDet u v| / (planarNorm u * planarNorm v) := rfl

/-- Left zero evaluation of `Dynamics.coneAngleSin`. -/
lemma coneAngleSin_zero_left (v : ℝ × ℝ) : coneAngleSin 0 v = 0 := by simp

/-- Right zero evaluation of `Dynamics.coneAngleSin`. -/
lemma coneAngleSin_zero_right (u : ℝ × ℝ) : coneAngleSin u 0 = 0 := by simp

/-- Explicit zero-guard lemma when the first vector vanishes. -/
lemma coneAngleSin_eq_zero_of_left_eq_zero {u : ℝ × ℝ} (hu : u = 0) (v : ℝ × ℝ) :
    coneAngleSin u v = 0 := by subst hu; exact coneAngleSin_zero_left v

/-- Explicit zero-guard lemma when the second vector vanishes. -/
lemma coneAngleSin_eq_zero_of_right_eq_zero (u : ℝ × ℝ) {v : ℝ × ℝ} (hv : v = 0) :
    coneAngleSin u v = 0 := by subst hv; exact coneAngleSin_zero_right u

/-- The angle sine of a vector with itself vanishes. -/
lemma coneAngleSin_self (u : ℝ × ℝ) : coneAngleSin u u = 0 := by
  rw [coneAngleSin_apply, planarDet_self, abs_zero, zero_div]

/-- Symmetry of `Dynamics.coneAngleSin` in its two vector arguments. -/
lemma coneAngleSin_comm (u v : ℝ × ℝ) : coneAngleSin u v = coneAngleSin v u := by
  rw [coneAngleSin_apply, coneAngleSin_apply, planarDet_swap, abs_neg, mul_comm]

/-- Invariance of `Dynamics.coneAngleSin` under negation of the first vector. -/
lemma coneAngleSin_neg_left (u v : ℝ × ℝ) : coneAngleSin (-u) v = coneAngleSin u v := by
  rw [coneAngleSin_apply, coneAngleSin_apply, planarNorm_neg]
  have hdet : planarDet (-u) v = -planarDet u v := by
    simp only [planarDet_apply, Prod.fst_neg, Prod.snd_neg]; ring
  rw [hdet, abs_neg]

/-- Invariance of `Dynamics.coneAngleSin` under negation of the second vector. -/
lemma coneAngleSin_neg_right (u v : ℝ × ℝ) : coneAngleSin u (-v) = coneAngleSin u v := by
  rw [coneAngleSin_comm, coneAngleSin_neg_left, coneAngleSin_comm]

/-- The sine of the angle `Dynamics.coneAngleSin` is nonnegative for all $u, v \in \mathbb{R}^2$. -/
lemma coneAngleSin_nonneg (u v : ℝ × ℝ) : 0 ≤ coneAngleSin u v := by
  rw [coneAngleSin_apply]
  exact div_nonneg (abs_nonneg _) (mul_nonneg (planarNorm_nonneg u) (planarNorm_nonneg v))

/-- By Lagrange's identity, `Dynamics.coneAngleSin` never exceeds $1$. -/
theorem coneAngleSin_le_one (u v : ℝ × ℝ) : coneAngleSin u v ≤ 1 := by
  by_cases hu : u = 0
  · rw [coneAngleSin_eq_zero_of_left_eq_zero hu]; norm_num
  · by_cases hv : v = 0
    · rw [coneAngleSin_eq_zero_of_right_eq_zero u hv]; norm_num
    · rw [coneAngleSin_apply]
      have hpos : 0 < planarNorm u * planarNorm v :=
        mul_pos (planarNorm_pos_of_ne_zero hu) (planarNorm_pos_of_ne_zero hv)
      rw [div_le_one hpos]
      have hlag := planarDot_sq_add_planarDet_sq u v
      have hsq : |planarDet u v| ^ 2 ≤ (planarNorm u * planarNorm v) ^ 2 := by
        rw [sq_abs, mul_pow, sq_planarNorm, sq_planarNorm]
        rw [planarNormSq_apply, planarNormSq_apply] at hlag
        nlinarith [sq_nonneg (planarDot u v)]
      nlinarith [abs_nonneg (planarDet u v)]

/-- `Dynamics.coneAngleSin` vanishes if and only if $\det_2(u, v) = 0$. -/
theorem coneAngleSin_eq_zero_iff {u v : ℝ × ℝ} : coneAngleSin u v = 0 ↔ planarDet u v = 0 := by
  rw [coneAngleSin_apply, div_eq_zero_iff, abs_eq_zero, mul_eq_zero, planarNorm_eq_zero_iff,
    planarNorm_eq_zero_iff]
  refine ⟨?_, fun h ↦ Or.inl h⟩
  rintro (h | rfl | rfl)
  · exact h
  · exact planarDet_zero_left v
  · exact planarDet_zero_right u

/-- `Dynamics.coneAngleSin` is strictly positive if and only if $\det_2(u, v) \ne 0$. -/
theorem coneAngleSin_pos_iff {u v : ℝ × ℝ} : 0 < coneAngleSin u v ↔ planarDet u v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (coneAngleSin_nonneg u v), ne_comm, Ne,
    coneAngleSin_eq_zero_iff]

/-- Slope-bounded unstable cone
$\mathcal{C}^u(b_{\min}, b_{\max}) = \{(\delta r, \delta\varphi) \in \mathbb{R}^2 \mid
\delta r \ne 0 \text{ and } b_{\min} \le \delta\varphi / \delta r \le b_{\max}\}$. -/
def unstableSlopeCone (bMin bMax : ℝ) : Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | v.1 ≠ 0 ∧ bMin ≤ v.2 / v.1 ∧ v.2 / v.1 ≤ bMax}

/-- Definitional set formula for `Dynamics.unstableSlopeCone`. -/
lemma unstableSlopeCone_def (bMin bMax : ℝ) :
    unstableSlopeCone bMin bMax = {v : ℝ × ℝ | v.1 ≠ 0 ∧ bMin ≤ v.2 / v.1 ∧ v.2 / v.1 ≤ bMax} :=
  rfl

/-- Membership characterization for `Dynamics.unstableSlopeCone`. -/
@[simp, grind =]
lemma mem_unstableSlopeCone_iff {bMin bMax : ℝ} {v : ℝ × ℝ} :
    v ∈ unstableSlopeCone bMin bMax ↔ v.1 ≠ 0 ∧ bMin ≤ v.2 / v.1 ∧ v.2 / v.1 ≤ bMax := Iff.rfl

/-- Slope-bounded stable cone
$\mathcal{C}^s(b_{\min}, b_{\max}) = \{(\delta r, \delta\varphi) \in \mathbb{R}^2 \mid
\delta r \ne 0 \text{ and } -b_{\max} \le \delta\varphi / \delta r \le -b_{\min}\}$. -/
def stableSlopeCone (bMin bMax : ℝ) : Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | v.1 ≠ 0 ∧ -bMax ≤ v.2 / v.1 ∧ v.2 / v.1 ≤ -bMin}

/-- Definitional set formula for `Dynamics.stableSlopeCone`. -/
lemma stableSlopeCone_def (bMin bMax : ℝ) :
    stableSlopeCone bMin bMax = {v : ℝ × ℝ | v.1 ≠ 0 ∧ -bMax ≤ v.2 / v.1 ∧ v.2 / v.1 ≤ -bMin} :=
  rfl

/-- Membership characterization for `Dynamics.stableSlopeCone`. -/
@[simp, grind =]
lemma mem_stableSlopeCone_iff {bMin bMax : ℝ} {v : ℝ × ℝ} :
    v ∈ stableSlopeCone bMin bMax ↔ v.1 ≠ 0 ∧ -bMax ≤ v.2 / v.1 ∧ v.2 / v.1 ≤ -bMin := Iff.rfl

/-- The origin does not belong to `Dynamics.unstableSlopeCone`. -/
lemma zero_notMem_unstableSlopeCone (bMin bMax : ℝ) : (0 : ℝ × ℝ) ∉ unstableSlopeCone bMin bMax :=
  by simp

/-- The origin does not belong to `Dynamics.stableSlopeCone`. -/
lemma zero_notMem_stableSlopeCone (bMin bMax : ℝ) : (0 : ℝ × ℝ) ∉ stableSlopeCone bMin bMax :=
  by simp

/-- Every vector in `Dynamics.unstableSlopeCone` is nonzero. -/
lemma ne_zero_of_mem_unstableSlopeCone {bMin bMax : ℝ} {v : ℝ × ℝ}
    (hv : v ∈ unstableSlopeCone bMin bMax) : v ≠ 0 := by
  rintro rfl; exact zero_notMem_unstableSlopeCone bMin bMax hv

/-- Every vector in `Dynamics.stableSlopeCone` is nonzero. -/
lemma ne_zero_of_mem_stableSlopeCone {bMin bMax : ℝ} {v : ℝ × ℝ}
    (hv : v ∈ stableSlopeCone bMin bMax) : v ≠ 0 := by
  rintro rfl; exact zero_notMem_stableSlopeCone bMin bMax hv

/-- Monotonicity of `Dynamics.unstableSlopeCone` under widening the slope interval. -/
lemma unstableSlopeCone_mono {bMin bMax bMin' bMax' : ℝ} (hMin : bMin' ≤ bMin)
    (hMax : bMax ≤ bMax') :
    unstableSlopeCone bMin bMax ⊆ unstableSlopeCone bMin' bMax' :=
  fun _ h ↦
    have ⟨h1, hlo, hhi⟩ := mem_unstableSlopeCone_iff.mp h
    mem_unstableSlopeCone_iff.mpr ⟨h1, hMin.trans hlo, hhi.trans hMax⟩

/-- Monotonicity of `Dynamics.stableSlopeCone` under widening the slope interval. -/
lemma stableSlopeCone_mono {bMin bMax bMin' bMax' : ℝ} (hMin : bMin' ≤ bMin)
    (hMax : bMax ≤ bMax') :
    stableSlopeCone bMin bMax ⊆ stableSlopeCone bMin' bMax' :=
  fun _ h ↦
    have ⟨h1, hlo, hhi⟩ := mem_stableSlopeCone_iff.mp h
    mem_stableSlopeCone_iff.mpr ⟨h1, (neg_le_neg hMax).trans hlo, hhi.trans (neg_le_neg hMin)⟩

/-- Central negation preserves membership in `Dynamics.unstableSlopeCone`. -/
lemma neg_mem_unstableSlopeCone_iff {bMin bMax : ℝ} {v : ℝ × ℝ} :
    -v ∈ unstableSlopeCone bMin bMax ↔ v ∈ unstableSlopeCone bMin bMax := by simp [neg_div_neg_eq]

/-- Central negation preserves membership in `Dynamics.stableSlopeCone`. -/
lemma neg_mem_stableSlopeCone_iff {bMin bMax : ℝ} {v : ℝ × ℝ} :
    -v ∈ stableSlopeCone bMin bMax ↔ v ∈ stableSlopeCone bMin bMax := by simp [neg_div_neg_eq]

/-- Time-reversal reflection $(v_1, -v_2)$ exchanges `Dynamics.stableSlopeCone` and
`Dynamics.unstableSlopeCone`. -/
lemma prod_neg_snd_mem_unstableSlopeCone_iff {bMin bMax : ℝ} {v : ℝ × ℝ} :
    (v.1, -v.2) ∈ unstableSlopeCone bMin bMax ↔ v ∈ stableSlopeCone bMin bMax := by
  simp only [mem_unstableSlopeCone_iff, mem_stableSlopeCone_iff, neg_div]
  exact ⟨fun ⟨h1, hlo, hhi⟩ ↦ ⟨h1, by linarith, by linarith⟩,
    fun ⟨h1, hlo, hhi⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

/-- Time-reversal reflection $(v_1, -v_2)$ exchanges `Dynamics.unstableSlopeCone` and
`Dynamics.stableSlopeCone`. -/
lemma prod_neg_snd_mem_stableSlopeCone_iff {bMin bMax : ℝ} {v : ℝ × ℝ} :
    (v.1, -v.2) ∈ stableSlopeCone bMin bMax ↔ v ∈ unstableSlopeCone bMin bMax := by
  simp only [mem_stableSlopeCone_iff, mem_unstableSlopeCone_iff, neg_div]
  exact ⟨fun ⟨h1, hlo, hhi⟩ ↦ ⟨h1, by linarith, by linarith⟩,
    fun ⟨h1, hlo, hhi⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

/-- When $b_{\min} \ge 0$, every unstable slope cone $\mathcal{C}^u(b_{\min}, b_{\max})$ is
contained in the increasing cone $\mathcal{C}_{\mathrm{inc}}$. -/
theorem unstableSlopeCone_subset_increasingCone {bMin bMax : ℝ} (hb : 0 ≤ bMin) :
    unstableSlopeCone bMin bMax ⊆ increasingCone := by
  intro v hv
  rcases mem_unstableSlopeCone_iff.mp hv with ⟨hv1, hlo, _⟩
  rw [mem_increasingCone_iff]
  have heq : v.1 * v.2 = v.1 ^ 2 * (v.2 / v.1) := by field_simp
  rw [heq]
  exact mul_nonneg (sq_nonneg v.1) (hb.trans hlo)

/-- When $b_{\min} > 0$, every unstable slope cone $\mathcal{C}^u(b_{\min}, b_{\max})$ is contained
in the strict increasing cone $\mathcal{C}_{\mathrm{inc}}^{\circ}$. -/
theorem unstableSlopeCone_subset_strictIncreasingCone {bMin bMax : ℝ} (hb : 0 < bMin) :
    unstableSlopeCone bMin bMax ⊆ strictIncreasingCone := by
  intro v hv
  rcases mem_unstableSlopeCone_iff.mp hv with ⟨hv1, hlo, _⟩
  rw [mem_strictIncreasingCone_iff]
  have heq : v.1 * v.2 = v.1 ^ 2 * (v.2 / v.1) := by field_simp
  rw [heq]
  exact mul_pos (sq_pos_of_ne_zero hv1) (hb.trans_le hlo)

/-- When $b_{\min} \ge 0$, every stable slope cone $\mathcal{C}^s(b_{\min}, b_{\max})$ is contained
in the decreasing cone $\mathcal{C}_{\mathrm{dec}}$. -/
theorem stableSlopeCone_subset_decreasingCone {bMin bMax : ℝ} (hb : 0 ≤ bMin) :
    stableSlopeCone bMin bMax ⊆ decreasingCone := by
  intro v hv
  rw [← prod_neg_snd_mem_increasingCone_iff]
  exact unstableSlopeCone_subset_increasingCone hb (prod_neg_snd_mem_unstableSlopeCone_iff.mpr hv)

/-- When $b_{\min} > 0$, every stable slope cone $\mathcal{C}^s(b_{\min}, b_{\max})$ is contained in
the strict decreasing cone $\mathcal{C}_{\mathrm{dec}}^{\circ}$. -/
theorem stableSlopeCone_subset_strictDecreasingCone {bMin bMax : ℝ} (hb : 0 < bMin) :
    stableSlopeCone bMin bMax ⊆ strictDecreasingCone := by
  intro v hv
  rw [← prod_neg_snd_mem_strictIncreasingCone_iff]
  exact unstableSlopeCone_subset_strictIncreasingCone hb
    (prod_neg_snd_mem_unstableSlopeCone_iff.mpr hv)

/-- For $b_{\min} \ge 0$ and $u \in \mathcal{C}^u(b_{\min}, b_{\max})$, the Euclidean norm satisfies
$\|u\|_2 \le \sqrt{1 + b_{\max}^2}\,|u_1|$. -/
theorem planarNorm_le_sqrt_mul_abs_fst_of_mem_unstableSlopeCone {bMin bMax : ℝ} (hb : 0 ≤ bMin)
    {u : ℝ × ℝ} (hu : u ∈ unstableSlopeCone bMin bMax) :
    planarNorm u ≤ Real.sqrt (1 + bMax ^ 2) * |u.1| := by
  rcases mem_unstableSlopeCone_iff.mp hu with ⟨hu1, hlo, hhi⟩
  have hslope_nonneg : 0 ≤ u.2 / u.1 := hb.trans hlo
  have hsq_slope : (u.2 / u.1) ^ 2 ≤ bMax ^ 2 := by nlinarith
  have hu2 : u.2 = (u.2 / u.1) * u.1 := (div_mul_cancel₀ u.2 hu1).symm
  have hsum : u.1 ^ 2 + u.2 ^ 2 ≤ (1 + bMax ^ 2) * u.1 ^ 2 := by
    rw [hu2]
    nlinarith [sq_nonneg u.1]
  rw [planarNorm_apply, ← Real.sqrt_sq_eq_abs u.1, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hsum

/-- For $b_{\min} \ge 0$ and $v \in \mathcal{C}^s(b_{\min}, b_{\max})$, the Euclidean norm satisfies
$\|v\|_2 \le \sqrt{1 + b_{\max}^2}\,|v_1|$. -/
theorem planarNorm_le_sqrt_mul_abs_fst_of_mem_stableSlopeCone {bMin bMax : ℝ} (hb : 0 ≤ bMin)
    {v : ℝ × ℝ} (hv : v ∈ stableSlopeCone bMin bMax) :
    planarNorm v ≤ Real.sqrt (1 + bMax ^ 2) * |v.1| := by
  have hnorm : planarNorm v = planarNorm (v.1, -v.2) := by simp
  rw [hnorm]
  exact planarNorm_le_sqrt_mul_abs_fst_of_mem_unstableSlopeCone hb
    (prod_neg_snd_mem_unstableSlopeCone_iff.mpr hv)

/-- Non-vacuity witness for `Dynamics.unstableSlopeCone` whenever $b_{\min} \le b_{\max}$. -/
theorem exists_mem_unstableSlopeCone {bMin bMax : ℝ} (hb : bMin ≤ bMax) :
    ∃ v : ℝ × ℝ, v ∈ unstableSlopeCone bMin bMax :=
  ⟨(1, bMin), mem_unstableSlopeCone_iff.mpr ⟨one_ne_zero, by simp, by simpa using hb⟩⟩

/-- Non-tautology witness for `Dynamics.unstableSlopeCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_notMem_unstableSlopeCone (bMin bMax : ℝ) :
    ∃ v : ℝ × ℝ, v ∉ unstableSlopeCone bMin bMax :=
  ⟨(0, 1), by simp⟩

/-- Non-vacuity witness for `Dynamics.stableSlopeCone` whenever $b_{\min} \le b_{\max}$. -/
theorem exists_mem_stableSlopeCone {bMin bMax : ℝ} (hb : bMin ≤ bMax) :
    ∃ v : ℝ × ℝ, v ∈ stableSlopeCone bMin bMax :=
  ⟨(1, -bMin), mem_stableSlopeCone_iff.mpr ⟨one_ne_zero, by simpa using neg_le_neg hb, by simp⟩⟩

/-- Non-tautology witness for `Dynamics.stableSlopeCone` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_notMem_stableSlopeCone (bMin bMax : ℝ) :
    ∃ v : ℝ × ℝ, v ∉ stableSlopeCone bMin bMax :=
  ⟨(0, 1), by simp⟩

end SlopeConesAndAngleSin

/-! ### Pointwise and global uniform cone transversality -/

section ConeTransversality

/-- Across strict increasing and decreasing quadrant cones,
$u \in \mathcal{C}_{\mathrm{inc}}^{\circ}$ and $v \in \mathcal{C}_{\mathrm{dec}} \setminus \{0\}$
are linearly independent: $\det_2(u, v) \ne 0$. -/
theorem planarDet_ne_zero_of_mem_strictIncreasingCone {u v : ℝ × ℝ}
    (hu : u ∈ strictIncreasingCone) (hv : v ∈ decreasingCone) (hv0 : v ≠ 0) :
    planarDet u v ≠ 0 := by
  rw [mem_strictIncreasingCone_iff] at hu
  rw [mem_decreasingCone_iff] at hv
  have hu1 : u.1 ≠ 0 := fun h ↦ by simp [h] at hu
  have hu2 : u.2 ≠ 0 := fun h ↦ by simp [h] at hu
  have hsq :
      planarDet u v ^ 2 =
        u.1 ^ 2 * v.2 ^ 2 + u.2 ^ 2 * v.1 ^ 2 - 2 * (u.1 * u.2) * (v.1 * v.2) := by
    rw [planarDet_apply]; ring
  have hcross : 0 ≤ -2 * (u.1 * u.2) * (v.1 * v.2) := by nlinarith
  have hpos : 0 < u.1 ^ 2 * v.2 ^ 2 + u.2 ^ 2 * v.1 ^ 2 - 2 * (u.1 * u.2) * (v.1 * v.2) := by
    rcases ne_or_eq v.1 0 with hv1 | hv1
    · have hterm : 0 < u.2 ^ 2 * v.1 ^ 2 := mul_pos (sq_pos_of_ne_zero hu2) (sq_pos_of_ne_zero hv1)
      nlinarith [sq_nonneg (u.1 * v.2)]
    · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv0 (Prod.ext hv1 h2)
      have hterm : 0 < u.1 ^ 2 * v.2 ^ 2 := mul_pos (sq_pos_of_ne_zero hu1) (sq_pos_of_ne_zero hv2)
      nlinarith [sq_nonneg (u.2 * v.1)]
  rw [← hsq] at hpos
  exact fun h0 ↦ lt_irrefl (0 : ℝ) (by simpa only [h0, zero_pow two_ne_zero] using hpos)

/-- Pointwise strict transversality across quadrants: for $u \in \mathcal{C}_{\mathrm{inc}}^{\circ}$
and $v \in \mathcal{C}_{\mathrm{dec}} \setminus \{0\}$, $\sin\angle(u, v) > 0$. -/
theorem coneAngleSin_pos_of_mem_strictIncreasingCone {u v : ℝ × ℝ}
    (hu : u ∈ strictIncreasingCone) (hv : v ∈ decreasingCone) (hv0 : v ≠ 0) :
    0 < coneAngleSin u v :=
  coneAngleSin_pos_iff.mpr (planarDet_ne_zero_of_mem_strictIncreasingCone hu hv hv0)

/-- Symmetric linear independence across quadrants when $u \in \mathcal{C}_{\mathrm{inc}} \setminus
\{0\}$ and $v \in \mathcal{C}_{\mathrm{dec}}^{\circ}$. -/
theorem planarDet_ne_zero_of_mem_strictDecreasingCone {u v : ℝ × ℝ}
    (hu : u ∈ increasingCone) (hu0 : u ≠ 0) (hv : v ∈ strictDecreasingCone) :
    planarDet u v ≠ 0 := by
  have hdet : planarDet u v = planarDet (v.1, -v.2) (u.1, -u.2) := by
    simp only [planarDet_apply]; ring
  rw [hdet]
  exact planarDet_ne_zero_of_mem_strictIncreasingCone
    (prod_neg_snd_mem_strictIncreasingCone_iff.mpr hv)
    (prod_neg_snd_mem_decreasingCone_iff.mpr hu)
    (by simpa [Prod.ext_iff] using hu0)

/-- Symmetric strict angle-sine positivity when $u \in \mathcal{C}_{\mathrm{inc}} \setminus \{0\}$
and $v \in \mathcal{C}_{\mathrm{dec}}^{\circ}$. -/
theorem coneAngleSin_pos_of_mem_strictDecreasingCone {u v : ℝ × ℝ}
    (hu : u ∈ increasingCone) (hu0 : u ≠ 0) (hv : v ∈ strictDecreasingCone) :
    0 < coneAngleSin u v :=
  coneAngleSin_pos_iff.mpr (planarDet_ne_zero_of_mem_strictDecreasingCone hu hu0 hv)

/-- Global uniform slope-cone transversality lower bound: for $b_{\min} \ge 0$,
$u \in \mathcal{C}^u(b_{\min}, b_{\max})$, and $v \in \mathcal{C}^s(b_{\min}, b_{\max})$,
$\frac{2 b_{\min}}{1 + b_{\max}^2} \le \sin\angle(u, v)$. -/
theorem two_mul_div_one_add_sq_le_coneAngleSin {bMin bMax : ℝ} (hbMin : 0 ≤ bMin) {u v : ℝ × ℝ}
    (hu : u ∈ unstableSlopeCone bMin bMax) (hv : v ∈ stableSlopeCone bMin bMax) :
    2 * bMin / (1 + bMax ^ 2) ≤ coneAngleSin u v := by
  have hu0 : u ≠ 0 := ne_zero_of_mem_unstableSlopeCone hu
  have hv0 : v ≠ 0 := ne_zero_of_mem_stableSlopeCone hv
  have hu_norm := planarNorm_le_sqrt_mul_abs_fst_of_mem_unstableSlopeCone hbMin hu
  have hv_norm := planarNorm_le_sqrt_mul_abs_fst_of_mem_stableSlopeCone hbMin hv
  rcases mem_unstableSlopeCone_iff.mp hu with ⟨hu1, hu_lo, _⟩
  rcases mem_stableSlopeCone_iff.mp hv with ⟨hv1, _, hv_hi⟩
  have hdet_eq : planarDet u v = (v.2 / v.1 - u.2 / u.1) * (u.1 * v.1) := by
    rw [planarDet_apply]; field_simp
  have hgap : 2 * bMin ≤ |v.2 / v.1 - u.2 / u.1| := by
    rw [abs_sub_comm]
    exact (by linarith : 2 * bMin ≤ u.2 / u.1 - v.2 / v.1).trans (le_abs_self _)
  have hdet_ge : 2 * bMin * (|u.1| * |v.1|) ≤ |planarDet u v| := by
    rw [hdet_eq, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hgap (by positivity)
  have hprod_le : planarNorm u * planarNorm v ≤ (1 + bMax ^ 2) * (|u.1| * |v.1|) := by
    have hm := mul_le_mul hu_norm hv_norm (planarNorm_nonneg v) (by positivity)
    have hsq : Real.sqrt (1 + bMax ^ 2) * Real.sqrt (1 + bMax ^ 2) = 1 + bMax ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc
      planarNorm u * planarNorm v ≤
          (Real.sqrt (1 + bMax ^ 2) * |u.1|) * (Real.sqrt (1 + bMax ^ 2) * |v.1|) := hm
      _ = (Real.sqrt (1 + bMax ^ 2) * Real.sqrt (1 + bMax ^ 2)) * (|u.1| * |v.1|) := by ring
      _ = (1 + bMax ^ 2) * (|u.1| * |v.1|) := by rw [hsq]
  have hdenom_pos : 0 < planarNorm u * planarNorm v :=
    mul_pos (planarNorm_pos_of_ne_zero hu0) (planarNorm_pos_of_ne_zero hv0)
  have h1b : (1 : ℝ) + bMax ^ 2 ≠ 0 := by positivity
  rw [coneAngleSin_apply, le_div_iff₀ hdenom_pos]
  calc
    2 * bMin / (1 + bMax ^ 2) * (planarNorm u * planarNorm v) ≤
        2 * bMin / (1 + bMax ^ 2) * ((1 + bMax ^ 2) * (|u.1| * |v.1|)) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 2 * bMin * (|u.1| * |v.1|) := by field_simp
    _ ≤ |planarDet u v| := hdet_ge

/-- Strict uniform angle-sine positivity on slope-bounded unstable and stable cones when
$b_{\min} > 0$. -/
theorem coneAngleSin_pos_of_mem_slopeCones {bMin bMax : ℝ} (hbMin : 0 < bMin) {u v : ℝ × ℝ}
    (hu : u ∈ unstableSlopeCone bMin bMax) (hv : v ∈ stableSlopeCone bMin bMax) :
    0 < coneAngleSin u v :=
  (show 0 < 2 * bMin / (1 + bMax ^ 2) by positivity).trans_le
    (two_mul_div_one_add_sq_le_coneAngleSin hbMin.le hu hv)

/-- If $\tau_1, \kappa_1, c_1, c_1' > 0$ satisfy $b_{\min} \le \kappa_1'$ and
$\kappa_1' + c_1' / \tau_1 \le b_{\max}$, then `Dynamics.billiardDiffMap` maps every nonzero
$v \in \mathcal{C}_{\mathrm{inc}}$ into $\mathcal{C}^u(b_{\min}, b_{\max})$. -/
theorem billiardDiffMap_mem_unstableSlopeCone {bMin bMax τ₁ κ₁ κ₁' c₁ c₁' : ℝ} (hτ₁ : 0 < τ₁)
    (hκ₁ : 0 < κ₁) (hc₁ : 0 < c₁) (hc₁' : 0 < c₁') (hbMin : bMin ≤ κ₁')
    (hbMax : κ₁' + c₁' / τ₁ ≤ bMax) {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    billiardDiffMap τ₁ κ₁ κ₁' c₁ c₁' v ∈ unstableSlopeCone bMin bMax :=
  mem_unstableSlopeCone_iff.mpr
    ⟨billiardDiffMap_fst_ne_zero κ₁' hτ₁ hκ₁ hc₁ hc₁' hv hv0,
      hbMin.trans (le_billiardDiffMap_slope κ₁' hτ₁ hκ₁ hc₁ hc₁' hv hv0),
      (billiardDiffMap_slope_le κ₁' hτ₁ hκ₁ hc₁ hc₁' hv hv0).trans hbMax⟩

/-- If $\tau_2, \kappa_2', c_2, c_2' > 0$ satisfy $b_{\min} \le \kappa_2$ and
$\kappa_2 + c_2 / \tau_2 \le b_{\max}$, then `Dynamics.billiardDiffInvMap` maps every nonzero
$w \in \mathcal{C}_{\mathrm{dec}}$ into $\mathcal{C}^s(b_{\min}, b_{\max})$. -/
theorem billiardDiffInvMap_mem_stableSlopeCone {bMin bMax τ₂ κ₂ κ₂' c₂ c₂' : ℝ} (hτ₂ : 0 < τ₂)
    (hκ₂' : 0 < κ₂') (hc₂ : 0 < c₂) (hc₂' : 0 < c₂') (hbMin : bMin ≤ κ₂)
    (hbMax : κ₂ + c₂ / τ₂ ≤ bMax) {w : ℝ × ℝ} (hw : w ∈ decreasingCone) (hw0 : w ≠ 0) :
    billiardDiffInvMap τ₂ κ₂ κ₂' c₂ c₂' w ∈ stableSlopeCone bMin bMax :=
  mem_stableSlopeCone_iff.mpr
    ⟨billiardDiffInvMap_fst_ne_zero κ₂ hτ₂ hκ₂' hc₂ hc₂' hw hw0,
      (by linarith : -bMax ≤ -κ₂ - c₂ / τ₂).trans
        (le_billiardDiffInvMap_slope κ₂ hτ₂ hκ₂' hc₂ hc₂' hw hw0),
      (billiardDiffInvMap_slope_le κ₂ hτ₂ hκ₂' hc₂ hc₂' hw hw0).trans (neg_le_neg hbMin)⟩

/-- Collision-map cone transversality: under uniform curvature and free-flight bounds placing the
forward image in $\mathcal{C}^u(b_{\min}, b_{\max})$ and the backward preimage in
$\mathcal{C}^s(b_{\min}, b_{\max})$ ($b_{\min} \ge 0$), every nonzero
$v \in \mathcal{C}_{\mathrm{inc}}$ and nonzero $w \in \mathcal{C}_{\mathrm{dec}}$ satisfy
$\frac{2 b_{\min}}{1 + b_{\max}^2} \le \sin\angle(D_1 v, D_2^{-1} w)$. -/
theorem two_mul_div_one_add_sq_le_coneAngleSin_billiardDiffMap {bMin bMax : ℝ} (hbMin : 0 ≤ bMin)
    {τ₁ κ₁ κ₁' c₁ c₁' τ₂ κ₂ κ₂' c₂ c₂' : ℝ} (hτ₁ : 0 < τ₁) (hκ₁ : 0 < κ₁) (hc₁ : 0 < c₁)
    (hc₁' : 0 < c₁') (hlo₁ : bMin ≤ κ₁') (hhi₁ : κ₁' + c₁' / τ₁ ≤ bMax) (hτ₂ : 0 < τ₂)
    (hκ₂' : 0 < κ₂') (hc₂ : 0 < c₂) (hc₂' : 0 < c₂') (hlo₂ : bMin ≤ κ₂)
    (hhi₂ : κ₂ + c₂ / τ₂ ≤ bMax) {v w : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0)
    (hw : w ∈ decreasingCone) (hw0 : w ≠ 0) :
    2 * bMin / (1 + bMax ^ 2) ≤
      coneAngleSin (billiardDiffMap τ₁ κ₁ κ₁' c₁ c₁' v)
        (billiardDiffInvMap τ₂ κ₂ κ₂' c₂ c₂' w) :=
  two_mul_div_one_add_sq_le_coneAngleSin hbMin
    (billiardDiffMap_mem_unstableSlopeCone hτ₁ hκ₁ hc₁ hc₁' hlo₁ hhi₁ hv hv0)
    (billiardDiffInvMap_mem_stableSlopeCone hτ₂ hκ₂' hc₂ hc₂' hlo₂ hhi₂ hw hw0)

/-- Strict collision-map cone transversality $\sin\angle(D_1 v, D_2^{-1} w) > 0$ when
$b_{\min} > 0$. -/
theorem coneAngleSin_billiardDiffMap_pos {bMin bMax : ℝ} (hbMin : 0 < bMin)
    {τ₁ κ₁ κ₁' c₁ c₁' τ₂ κ₂ κ₂' c₂ c₂' : ℝ} (hτ₁ : 0 < τ₁) (hκ₁ : 0 < κ₁) (hc₁ : 0 < c₁)
    (hc₁' : 0 < c₁') (hlo₁ : bMin ≤ κ₁') (hhi₁ : κ₁' + c₁' / τ₁ ≤ bMax) (hτ₂ : 0 < τ₂)
    (hκ₂' : 0 < κ₂') (hc₂ : 0 < c₂) (hc₂' : 0 < c₂') (hlo₂ : bMin ≤ κ₂)
    (hhi₂ : κ₂ + c₂ / τ₂ ≤ bMax) {v w : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0)
    (hw : w ∈ decreasingCone) (hw0 : w ≠ 0) :
    0 < coneAngleSin (billiardDiffMap τ₁ κ₁ κ₁' c₁ c₁' v)
        (billiardDiffInvMap τ₂ κ₂ κ₂' c₂ c₂' w) :=
  coneAngleSin_pos_of_mem_slopeCones hbMin
    (billiardDiffMap_mem_unstableSlopeCone hτ₁ hκ₁ hc₁ hc₁' hlo₁ hhi₁ hv hv0)
    (billiardDiffInvMap_mem_stableSlopeCone hτ₂ hκ₂' hc₂ hc₂' hlo₂ hhi₂ hw hw0)

/-- Active non-vacuity witness for collision-map transversality at unit dispersing parameters
$(\tau, \kappa, \kappa', c, c') = (1, 1, 1, 1, 1)$ and slope bounds $(b_{\min}, b_{\max}) =
(1, 2)$. -/
theorem exists_coneAngleSin_billiardDiffMap_ge :
    ∃ v w : ℝ × ℝ, v ∈ increasingCone ∧ v ≠ 0 ∧ w ∈ decreasingCone ∧ w ≠ 0 ∧
      (2 : ℝ) / 5 ≤
        coneAngleSin (billiardDiffMap 1 1 1 1 1 v) (billiardDiffInvMap 1 1 1 1 1 w) := by
  refine ⟨(1, 1), (1, -1), by norm_num, by simp, by norm_num, by simp, ?_⟩
  have h := two_mul_div_one_add_sq_le_coneAngleSin_billiardDiffMap (bMin := 1) (bMax := 2)
    (by norm_num) (τ₁ := 1) (κ₁ := 1) (κ₁' := 1) (c₁ := 1) (c₁' := 1)
    (τ₂ := 1) (κ₂ := 1) (κ₂' := 1) (c₂ := 1) (c₂' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (v := (1, 1)) (w := (1, -1)) (by norm_num) (by simp) (by norm_num) (by simp)
  exact le_trans (by norm_num) h

end ConeTransversality

end Dynamics
