module

public import PaperLib.Analysis.FunctionalEquation.CauchyStability

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local and Multivariate Stability of Biadditive Functional Equations

Local and multivariate Hyers–Skof–Kominek stability theory for biadditive and symmetric biadditive
functional equations with values in real Banach spaces, following Skof (1987), Hyers–Isac–Rassias
(1998), and the multivariate box and $\ell_1$-ball reductions.

## Main declarations

- `Analysis.IsThetaBiadditiveOn`, `Analysis.isThetaBiadditiveOn_def`,
  `Analysis.isThetaBiadditiveOn_iff`, `Analysis.IsThetaBiadditiveOn.fst`,
  `Analysis.IsThetaBiadditiveOn.snd`, `Analysis.IsThetaBiadditiveOn.mono`,
  `Analysis.IsThetaBiadditiveOn.mono_bound`, `Analysis.IsSymmOn`, `Analysis.isSymmOn_def`,
  `Analysis.isSymmOn_iff`, `Analysis.IsSymmOn.eq`, `Analysis.IsSymmOn.mono`:
  $\theta$-biadditivity and symmetry predicates on a subset `E` and API.
- `Analysis.skof_biadditive_stability_Ico`,
  `Analysis.skof_biadditive_stability_Ico_of_continuousAt`,
  `Analysis.skof_biadditive_stability_Icc`, `Analysis.biadditive_stability_univ`: Skof's local
  biadditive stability on `[-T, T) × [-T, T)` (`6 * θ`), symmetry, `ℝ`-bilinear upgrade,
  closed-square extension, and global uniqueness.
- `Analysis.multivariate_biadditive_stability_box`,
  `Analysis.multivariate_biadditive_stability_closed_l1Ball`,
  `Analysis.multivariate_biadditive_stability_l1Ball`,
  `EuclideanSpace.multivariate_biadditive_stability_box`,
  `EuclideanSpace.multivariate_biadditive_stability_closed_l1Ball`,
  `EuclideanSpace.multivariate_biadditive_stability_l1Ball`: multivariate symmetric biadditive
  stability on boxes `[-T, T)^d` and open/closed $\ell_1$-balls (`(7 * d ^ 2 - 1) * θ`, `0 < d`).
- `Analysis.multivariate_biadditive_stability_witness`,
  `Analysis.not_multivariate_biadditive_bound_zero_dim`,
  `Analysis.exists_nonSymm_biadditive_not_symm`,
  `Analysis.exists_zero_biadditive_not_bdd_from_continuousBilinear`:
  positive witness and `d = 0`, non-symmetry, and Hamel discontinuity sharpness witnesses.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Analysis

section Predicates

/-- A map `g : V → V → X` is `θ`-biadditive on `E : Set V` if `x ↦ g x y` and `y ↦ g x y` are
both `θ`-additive on `E` for every parameter in `E`. -/
def IsThetaBiadditiveOn {V X : Type*} [Add V] [NormedAddCommGroup X]
    (θ : ℝ) (E : Set V) (g : V → V → X) : Prop :=
  (∀ y ∈ E, ∀ x₁ ∈ E, ∀ x₂ ∈ E, x₁ + x₂ ∈ E → ‖g (x₁ + x₂) y - g x₁ y - g x₂ y‖ ≤ θ) ∧
    (∀ x ∈ E, ∀ y₁ ∈ E, ∀ y₂ ∈ E, y₁ + y₂ ∈ E → ‖g x (y₁ + y₂) - g x y₁ - g x y₂‖ ≤ θ)

/-- Definitional unfolding of `Analysis.IsThetaBiadditiveOn`. -/
theorem isThetaBiadditiveOn_def {V X : Type*} [Add V] [NormedAddCommGroup X]
    (θ : ℝ) (E : Set V) (g : V → V → X) :
    IsThetaBiadditiveOn θ E g =
      ((∀ y ∈ E, ∀ x₁ ∈ E, ∀ x₂ ∈ E, x₁ + x₂ ∈ E → ‖g (x₁ + x₂) y - g x₁ y - g x₂ y‖ ≤ θ) ∧
        (∀ x ∈ E, ∀ y₁ ∈ E, ∀ y₂ ∈ E, y₁ + y₂ ∈ E →
          ‖g x (y₁ + y₂) - g x y₁ - g x y₂‖ ≤ θ)) :=
  rfl

/-- Characterization of `Analysis.IsThetaBiadditiveOn` by coordinatewise `θ`-additivity defects on
`E`. -/
@[simp, grind =]
theorem isThetaBiadditiveOn_iff {V X : Type*} [Add V] [NormedAddCommGroup X]
    (θ : ℝ) (E : Set V) (g : V → V → X) :
    IsThetaBiadditiveOn θ E g ↔
      ((∀ y ∈ E, ∀ x₁ ∈ E, ∀ x₂ ∈ E, x₁ + x₂ ∈ E → ‖g (x₁ + x₂) y - g x₁ y - g x₂ y‖ ≤ θ) ∧
        (∀ x ∈ E, ∀ y₁ ∈ E, ∀ y₂ ∈ E, y₁ + y₂ ∈ E →
          ‖g x (y₁ + y₂) - g x y₁ - g x y₂‖ ≤ θ)) :=
  Iff.rfl

/-- A `θ`-biadditive map on `E` is `θ`-additive in its first argument for every `y ∈ E`. -/
theorem IsThetaBiadditiveOn.fst {V X : Type*} [Add V] [NormedAddCommGroup X]
    {θ : ℝ} {E : Set V} {g : V → V → X} (h : IsThetaBiadditiveOn θ E g) {y : V} (hy : y ∈ E) :
    IsThetaAdditiveOn θ E (fun x ↦ g x y) :=
  h.1 y hy

/-- A `θ`-biadditive map on `E` is `θ`-additive in its second argument for every `x ∈ E`. -/
theorem IsThetaBiadditiveOn.snd {V X : Type*} [Add V] [NormedAddCommGroup X]
    {θ : ℝ} {E : Set V} {g : V → V → X} (h : IsThetaBiadditiveOn θ E g) {x : V} (hx : x ∈ E) :
    IsThetaAdditiveOn θ E (fun y ↦ g x y) :=
  h.2 x hx

/-- Restricting the domain preserves `Analysis.IsThetaBiadditiveOn`. -/
theorem IsThetaBiadditiveOn.mono {V X : Type*} [Add V] [NormedAddCommGroup X]
    {θ : ℝ} {E₁ E₂ : Set V} {g : V → V → X} (h : IsThetaBiadditiveOn θ E₂ g) (hsub : E₁ ⊆ E₂) :
    IsThetaBiadditiveOn θ E₁ g :=
  ⟨fun _ hy ↦ (h.fst (hsub hy)).mono hsub, fun _ hx ↦ (h.snd (hsub hx)).mono hsub⟩

/-- Increasing the defect bound preserves `Analysis.IsThetaBiadditiveOn`. -/
theorem IsThetaBiadditiveOn.mono_bound {V X : Type*} [Add V] [NormedAddCommGroup X]
    {θ₁ θ₂ : ℝ} {E : Set V} {g : V → V → X} (h : IsThetaBiadditiveOn θ₁ E g) (hle : θ₁ ≤ θ₂) :
    IsThetaBiadditiveOn θ₂ E g :=
  ⟨fun _ hy ↦ (h.fst hy).mono_bound hle, fun _ hx ↦ (h.snd hx).mono_bound hle⟩

/-- A map `g : V → V → X` is symmetric on `E : Set V` if `g x y = g y x` for all `x, y ∈ E`. -/
def IsSymmOn {V X : Type*} (E : Set V) (g : V → V → X) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, g x y = g y x

/-- Definitional unfolding of `Analysis.IsSymmOn`. -/
theorem isSymmOn_def {V X : Type*} (E : Set V) (g : V → V → X) :
    IsSymmOn E g = ∀ x ∈ E, ∀ y ∈ E, g x y = g y x :=
  rfl

/-- Characterization of `Analysis.IsSymmOn` by pairwise equality on `E`. -/
@[simp, grind =]
theorem isSymmOn_iff {V X : Type*} (E : Set V) (g : V → V → X) :
    IsSymmOn E g ↔ ∀ x ∈ E, ∀ y ∈ E, g x y = g y x :=
  Iff.rfl

/-- Applying symmetry on `E` at a pair of points `x, y ∈ E`. -/
theorem IsSymmOn.eq {V X : Type*} {E : Set V} {g : V → V → X} (h : IsSymmOn E g)
    {x y : V} (hx : x ∈ E) (hy : y ∈ E) : g x y = g y x :=
  h x hx y hy

/-- Restricting the domain preserves `Analysis.IsSymmOn`. -/
theorem IsSymmOn.mono {V X : Type*} {E₁ E₂ : Set V} {g : V → V → X}
    (h : IsSymmOn E₂ g) (hsub : E₁ ⊆ E₂) : IsSymmOn E₁ g :=
  fun x hx y hy ↦ h x (hsub hx) y (hsub hy)

end Predicates

section SkofBiadditive

private lemma floor_div_rem_mem_Ico' {T : ℝ} (hT : 0 < T) (x : ℝ) :
    x - (⌊x / T⌋ : ℝ) * T ∈ Set.Ico 0 T := by
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x / T)) hT.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / T)) hT
  rw [div_mul_cancel₀ _ hT.ne'] at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma tendsto_half_pow_mul_floor_div {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (⌊2 ^ n * x / T⌋ : ℝ)) atTop (𝓝 (x / T)) := by
  have hrem_lim : Tendsto (fun n : ℕ ↦
      (2 : ℝ)⁻¹ ^ n * ((2 ^ n * x - (⌊2 ^ n * x / T⌋ : ℝ) * T) / T)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    have hr := floor_div_rem_mem_Ico' hT (2 ^ n * x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (div_nonneg hr.1 hT.le)]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hT).mpr hr.2.le)
  have heq : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (⌊2 ^ n * x / T⌋ : ℝ)) =
      fun n : ℕ ↦ x / T - (2 : ℝ)⁻¹ ^ n * ((2 ^ n * x - (⌊2 ^ n * x / T⌋ : ℝ) * T) / T) := by
    funext n
    have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    field_simp [hT.ne']; linear_combination x * h2
  rw [heq]; simpa only [sub_zero] using tendsto_const_nhds.sub hrem_lim

private lemma div_nat_mem_Ioo {T : ℝ} (hT : 0 < T) (y : ℝ) :
    ∃ n : ℕ, 0 < n ∧ y / (n : ℝ) ∈ Set.Ioo (-T) T := by
  obtain ⟨m, hm⟩ := exists_nat_gt (|y| / T)
  refine ⟨max m 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1), ?_⟩
  have hn_pos : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  have hdiv_lt : |y / ((max m 1 : ℕ) : ℝ)| < T := by
    rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    exact ((div_lt_iff₀ hT).mp (hm.trans_le (by exact_mod_cast le_max_left m 1))).trans_eq
      (mul_comm _ _)
  exact abs_lt.mp hdiv_lt

private lemma biadditive_fst_eq_smul_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : ℝ →+ ℝ →+ X} {r : ℝ} (hr : 0 < r)
    (hloc : ∀ y ∈ Set.Ioo (-r) r, ∀ x : ℝ, G x y = x • G 1 y) (x y : ℝ) :
    G x y = x • G 1 y := by
  obtain ⟨n, hn_pos, hyn_mem⟩ := div_nat_mem_Ioo hr y
  have hnsmul_id : n • (y / (n : ℝ)) = y := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn_pos.ne')]
  calc
    G x y = G x (n • (y / (n : ℝ))) := by rw [hnsmul_id]
    _ = n • (x • G 1 (y / (n : ℝ))) := by rw [map_nsmul, hloc _ hyn_mem x]
    _ = x • G 1 y := by rw [smul_comm, ← map_nsmul (G 1), hnsmul_id]

private lemma biadditive_eq_mul_smul_of_bdd_Ioo {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {G : ℝ →+ ℝ →+ X} {a b c d M : ℝ} (hab : a < b) (hcd : c < d)
    (hrect : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo c d, ‖G x y‖ ≤ M) (x y : ℝ) :
    G x y = (x * y) • G 1 1 := by
  let y₀ : ℝ := (c + d) / 2
  let r : ℝ := (d - c) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hlin_x : ∀ y ∈ Set.Ioo c d, ∀ t : ℝ, G t y = t • G 1 y := fun y hy t ↦ by
    let φ : ℝ →+ X :=
      { toFun := fun u ↦ G u y
        map_zero' := by simp
        map_add' := fun u₁ u₂ ↦ by simp [map_add] }
    exact eq_smul_one_of_bddAbove_norm_Ioo hab (G := φ) (fun u hu ↦ hrect u hu y hy) t
  have hlin_x_small : ∀ z ∈ Set.Ioo (-r) r, ∀ t : ℝ, G t z = t • G 1 z := by
    intro z hz t
    have hy0_mem : y₀ ∈ Set.Ioo c d := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
    have hyz_mem : y₀ + z ∈ Set.Ioo c d :=
      ⟨by dsimp [y₀, r] at *; linarith [hz.1], by dsimp [y₀, r] at *; linarith [hz.2]⟩
    calc
      G t z = G t (y₀ + z) - G t y₀ := by rw [map_add, add_sub_cancel_left]
      _ = t • G 1 z := by
          rw [hlin_x _ hyz_mem t, hlin_x _ hy0_mem t, ← smul_sub, map_add, add_sub_cancel_left]
  have hlin_x_all : ∀ t u : ℝ, G t u = t • G 1 u := biadditive_fst_eq_smul_one hr_pos hlin_x_small
  let mid : ℝ := (a + b) / 2
  let x₁ : ℝ := if mid = 0 then mid + (b - a) / 4 else mid
  have hx₁_mem : x₁ ∈ Set.Ioo a b := by dsimp [x₁, mid]; split_ifs <;> constructor <;> linarith
  have hx₁_ne : x₁ ≠ 0 := by dsimp [x₁, mid]; split_ifs with h <;> [linarith; exact h]
  have hGx₁_eq : ∀ u : ℝ, G x₁ u = u • G x₁ 1 := fun u ↦
    eq_smul_one_of_bddAbove_norm_Ioo hcd (fun t ht ↦ hrect x₁ hx₁_mem t ht) u
  have hG1_eq : ∀ u : ℝ, G 1 u = u • G 1 1 := fun u ↦ by
    have hL : x₁ • G 1 u = G x₁ u := (hlin_x_all x₁ u).symm
    have hR : G x₁ u = x₁ • (u • G 1 1) := by
      rw [hGx₁_eq u, hlin_x_all x₁ 1, smul_comm x₁ u (G 1 1)]
    exact smul_right_injective X hx₁_ne (hL.trans hR)
  rw [hlin_x_all x y, hG1_eq y, smul_smul]

private lemma bilinear_of_biadditive_near_Ioo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} (B : ℝ) (hT : 0 < T) {G : ℝ →+ ℝ →+ X} {g : ℝ → ℝ → X}
    (hbd : ∀ x ∈ Set.Ioo (-T) T, ∀ y ∈ Set.Ioo (-T) T, ‖g x y - G x y‖ ≤ B)
    (hx_cont : ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T, ContinuousAt (fun x ↦ g x y) x₀)
    (hy_cont : ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T, ContinuousAt (fun y ↦ g x y) y₀) :
    ∃ G_bilin : ℝ →L[ℝ] ℝ →L[ℝ] X, ∀ x y : ℝ, G x y = G_bilin x y := by
  have hlin_x : ∀ y ∈ Set.Ioo (-T) T, ∀ x : ℝ, G x y = x • G 1 y := by
    intro y hy x
    obtain ⟨x₀, hx₀, hct⟩ := hx_cont y hy
    let δ : ℝ := min (x₀ + T) (T - x₀)
    have hδ : 0 < δ := lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2])
    let φ : ℝ →+ X :=
      { toFun := fun t ↦ G t y
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [map_add] }
    obtain ⟨L, hL⟩ := continuousLinearMap_of_addMonoidHom_near_continuousAt B hct (G := φ)
      ⟨δ, hδ, fun t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
        have ht_mem : t ∈ Set.Ioo (-T) T :=
          ⟨by linarith [ht.2, min_le_left (x₀ + T) (T - x₀)],
            by linarith [ht.1, min_le_right (x₀ + T) (T - x₀)]⟩
        exact hbd t ht_mem y hy⟩
    change φ x = x • φ 1
    rw [hL x, hL 1]
    simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  have hlin_x_all : ∀ x y : ℝ, G x y = x • G 1 y := biadditive_fst_eq_smul_one hT hlin_x
  let x₁ : ℝ := T / 2
  have hx₁_mem : x₁ ∈ Set.Ioo (-T) T := by dsimp [x₁]; exact ⟨by linarith, by linarith⟩
  have hx₁_ne : x₁ ≠ 0 := by dsimp [x₁]; linarith
  obtain ⟨y₀, hy₀, hct_y⟩ := hy_cont x₁ hx₁_mem
  let δy : ℝ := min (y₀ + T) (T - y₀)
  have hδy : 0 < δy := lt_min (by linarith [hy₀.1]) (by linarith [hy₀.2])
  obtain ⟨Ly, hLy⟩ := continuousLinearMap_of_addMonoidHom_near_continuousAt B hct_y (G := G x₁)
    ⟨δy, hδy, fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
      have ht_mem : t ∈ Set.Ioo (-T) T :=
        ⟨by linarith [ht.2, min_le_left (y₀ + T) (T - y₀)],
          by linarith [ht.1, min_le_right (y₀ + T) (T - y₀)]⟩
      exact hbd x₁ hx₁_mem t ht_mem⟩
  have hGx₁_eq : ∀ y : ℝ, G x₁ y = y • G x₁ 1 := fun y ↦ by
    rw [hLy y, hLy 1]
    simpa only [smul_eq_mul, mul_one] using Ly.map_smul y (1 : ℝ)
  have hG1_eq : ∀ y : ℝ, G 1 y = y • G 1 1 := fun y ↦ by
    have hL : x₁ • G 1 y = G x₁ y := (hlin_x_all x₁ y).symm
    have hR : G x₁ y = x₁ • (y • G 1 1) := by
      rw [hGx₁_eq y, hlin_x_all x₁ 1, smul_comm x₁ y (G 1 1)]
    exact smul_right_injective X hx₁_ne (hL.trans hR)
  let G_bilin : ℝ →L[ℝ] ℝ →L[ℝ] X :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((ContinuousLinearMap.id ℝ ℝ).smulRight (G 1 1))
  refine ⟨G_bilin, fun x y ↦ ?_⟩
  rw [hlin_x_all x y, hG1_eq y]
  simp [G_bilin]

/-- **Skof's Local Biadditive Stability Theorem on `[-T, T) × [-T, T)`.** If `T > 0`, `0 ≤ θ`, and
`g : ℝ → ℝ → X` is `θ`-biadditive on `Set.Ico (-T) T` with values in a real Banach space `X`,
then there exists a global biadditive map `G : ℝ →+ ℝ →+ X` such that `‖g x y - G x y‖ ≤ 6 * θ`
for all `x, y ∈ Set.Ico (-T) T`. Moreover, `G` preserves symmetry (`IsSymmOn (Set.Ico (-T) T) g →
∀ x y, G x y = G y x`), and if `g` is continuous at at least one point in `(-T, T)` in each
argument, then `G` extends to a continuous `ℝ`-bilinear map `ℝ →L[ℝ] ℝ →L[ℝ] X`. -/
theorem skof_biadditive_stability_Ico {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ) {g : ℝ → ℝ → X}
    (hg : IsThetaBiadditiveOn θ (Set.Ico (-T) T) g) :
    ∃ G : ℝ →+ ℝ →+ X,
      (∀ x ∈ Set.Ico (-T) T, ∀ y ∈ Set.Ico (-T) T, ‖g x y - G x y‖ ≤ 6 * θ) ∧
      (IsSymmOn (Set.Ico (-T) T) g → ∀ x y : ℝ, G x y = G y x) ∧
      ((∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T, ContinuousAt (fun x ↦ g x y) x₀) →
        (∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T, ContinuousAt (fun y ↦ g x y) y₀) →
        ∃ G_bilin : ℝ →L[ℝ] ℝ →L[ℝ] X, ∀ x y : ℝ, G x y = G_bilin x y) := by
  classical
  have hhyers_x : ∀ y ∈ Set.Ico (-T) T, ∃ Gy : ℝ →+ X,
      (∀ x : ℝ, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n •
          skofExtension T (fun z ↦ g z y) (2 ^ n * x)) atTop (𝓝 (Gy x))) ∧
      (∀ x : ℝ, ‖skofExtension T (fun z ↦ g z y) x - Gy x‖ ≤ 2 * θ) := fun y hy ↦ by
    obtain ⟨Gy, hlim, herr, -, _⟩ :=
      hyers_additive_stability_real (by linarith : 0 ≤ 2 * θ)
        (skofExtension_isThetaAdditiveOn hT (hg.fst hy))
    exact ⟨Gy, hlim, herr⟩
  let G_star : ℝ → ℝ →+ X := fun y ↦
    if hy : y ∈ Set.Ico (-T) T then Classical.choose (hhyers_x y hy) else 0
  have hG_star_lim : ∀ y ∈ Set.Ico (-T) T, ∀ x : ℝ,
      Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n • skofExtension T (fun z ↦ g z y) (2 ^ n * x))
        atTop (𝓝 (G_star y x)) := fun y hy x ↦ by
    simp only [G_star, hy, ↓reduceDIte]
    exact (Classical.choose_spec (hhyers_x y hy)).1 x
  have hG_star_bd : ∀ y ∈ Set.Ico (-T) T, ∀ x ∈ Set.Ico (-T) T, ‖g x y - G_star y x‖ ≤ 3 * θ := by
    intro y hy x hx
    have h1 := norm_sub_skofExtension_le hT hθ (hg.fst hy) hx
    have h2 : ‖skofExtension T (fun z ↦ g z y) x - G_star y x‖ ≤ 2 * θ := by
      simp only [G_star, hy, ↓reduceDIte]
      exact (Classical.choose_spec (hhyers_x y hy)).2 x
    have htri := norm_add_le (g x y - skofExtension T (fun z ↦ g z y) x)
      (skofExtension T (fun z ↦ g z y) x - G_star y x)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hG_star_add_y : ∀ x : ℝ, IsThetaAdditiveOn (|x / T| * θ) (Set.Ico (-T) T)
      (fun y ↦ G_star y x) := by
    intro x y₁ hy₁ y₂ hy₂ hy₁₂
    let A : ℕ → X := fun n ↦ (2 : ℝ)⁻¹ ^ n •
      (skofExtension T (fun z ↦ g z (y₁ + y₂)) (2 ^ n * x) -
        skofExtension T (fun z ↦ g z y₁) (2 ^ n * x) -
        skofExtension T (fun z ↦ g z y₂) (2 ^ n * x))
    have hA_lim : Tendsto A atTop (𝓝 (G_star (y₁ + y₂) x - G_star y₁ x - G_star y₂ x)) := by
      have heq : A = fun n : ℕ ↦
          (2 : ℝ)⁻¹ ^ n • skofExtension T (fun z ↦ g z (y₁ + y₂)) (2 ^ n * x) -
            (2 : ℝ)⁻¹ ^ n • skofExtension T (fun z ↦ g z y₁) (2 ^ n * x) -
            (2 : ℝ)⁻¹ ^ n • skofExtension T (fun z ↦ g z y₂) (2 ^ n * x) := by
        funext n; simp only [A, smul_sub]
      rw [heq]
      exact ((hG_star_lim (y₁ + y₂) hy₁₂ x).sub (hG_star_lim y₁ hy₁ x)).sub
        (hG_star_lim y₂ hy₂ x)
    let k : ℕ → ℤ := fun n ↦ ⌊2 ^ n * x / T⌋
    let r : ℕ → ℝ := fun n ↦ 2 ^ n * x - (k n : ℝ) * T
    have hr_mem : ∀ n : ℕ, r n ∈ Set.Ico (-T) T := fun n ↦
      ⟨by linarith [(floor_div_rem_mem_Ico' hT (2 ^ n * x)).1],
        (floor_div_rem_mem_Ico' hT (2 ^ n * x)).2⟩
    have hnegT : (-T : ℝ) ∈ Set.Ico (-T) T := ⟨le_rfl, by linarith⟩
    have hA_bound : ∀ n : ℕ,
        ‖A n‖ ≤ |(2 : ℝ)⁻¹ ^ n * (k n : ℝ)| * θ + (2 : ℝ)⁻¹ ^ n * θ := fun n ↦ by
      have hsplit : A n =
          (-((2 : ℝ)⁻¹ ^ n * (k n : ℝ))) • (g (-T) (y₁ + y₂) - g (-T) y₁ - g (-T) y₂) +
            (2 : ℝ)⁻¹ ^ n • (g (r n) (y₁ + y₂) - g (r n) y₁ - g (r n) y₂) := by
        dsimp only [A, k, r]; simp only [skofExtension_apply, smul_sub, smul_add, smul_smul]; module
      rw [hsplit]
      have h1 := hg.snd hnegT y₁ hy₁ y₂ hy₂ hy₁₂
      have h2 := hg.snd (hr_mem n) y₁ hy₁ y₂ hy₂ hy₁₂
      dsimp only at h1 h2
      have htri := norm_add_le
        ((-((2 : ℝ)⁻¹ ^ n * (k n : ℝ))) • (g (-T) (y₁ + y₂) - g (-T) y₁ - g (-T) y₂))
        ((2 : ℝ)⁻¹ ^ n • (g (r n) (y₁ + y₂) - g (r n) y₁ - g (r n) y₂))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)] at htri
      have hm1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ((2 : ℝ)⁻¹ ^ n * (k n : ℝ)))
      have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
      linarith
    have hrhs_lim : Tendsto (fun n : ℕ ↦ |(2 : ℝ)⁻¹ ^ n * (k n : ℝ)| * θ + (2 : ℝ)⁻¹ ^ n * θ)
        atTop (𝓝 (|x / T| * θ)) := by
      have hk_lim := ((tendsto_half_pow_mul_floor_div hT x).abs).mul_const θ
      have hθ_lim : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * θ) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
            (by norm_num)).mul_const θ
      simpa only [add_zero] using hk_lim.add hθ_lim
    exact le_of_tendsto_of_tendsto hA_lim.norm hrhs_lim (Eventually.of_forall hA_bound)
  have hhyers_y : ∀ x : ℝ, ∃ Gx : ℝ →+ X,
      (∀ y : ℝ, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n •
          skofExtension T (fun z ↦ G_star z x) (2 ^ n * y)) atTop (𝓝 (Gx y))) ∧
      (∀ y : ℝ, ‖skofExtension T (fun z ↦ G_star z x) y - Gx y‖ ≤ 2 * (|x / T| * θ)) := fun x ↦ by
    obtain ⟨Gx, hlim, herr, -, _⟩ := hyers_additive_stability_real
      (by positivity : 0 ≤ 2 * (|x / T| * θ))
      (skofExtension_isThetaAdditiveOn hT (hG_star_add_y x))
    exact ⟨Gx, hlim, herr⟩
  let G_row : ℝ → ℝ →+ X := fun x ↦ Classical.choose (hhyers_y x)
  have hG_row_lim : ∀ x y : ℝ,
      Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n • skofExtension T (fun z ↦ G_star z x) (2 ^ n * y))
        atTop (𝓝 (G_row x y)) := fun x y ↦ (Classical.choose_spec (hhyers_y x)).1 y
  have hG_row_bd : ∀ x ∈ Set.Ico (-T) T, ∀ y ∈ Set.Ico (-T) T,
      ‖G_star y x - G_row x y‖ ≤ 3 * θ := fun x hx y hy ↦ by
    have h1 := norm_sub_skofExtension_le hT (by positivity : 0 ≤ |x / T| * θ)
      (hG_star_add_y x) hy
    have h2 : ‖skofExtension T (fun z ↦ G_star z x) y - G_row x y‖ ≤ 2 * (|x / T| * θ) :=
      (Classical.choose_spec (hhyers_y x)).2 y
    have hxθ : |x / T| * θ ≤ θ := mul_le_of_le_one_left hθ
      (by rw [abs_div, abs_of_pos hT, div_le_one hT]; exact abs_le.mpr ⟨hx.1, hx.2.le⟩)
    have htri := norm_add_le (G_star y x - skofExtension T (fun z ↦ G_star z x) y)
      (skofExtension T (fun z ↦ G_star z x) y - G_row x y)
    rw [sub_add_sub_cancel] at htri; linarith
  have hG_row_add_x : ∀ x₁ x₂ y : ℝ, G_row (x₁ + x₂) y = G_row x₁ y + G_row x₂ y := by
    intro x₁ x₂ y
    have hseq : ∀ n : ℕ,
        (2 : ℝ)⁻¹ ^ n • skofExtension T (fun z ↦ G_star z (x₁ + x₂)) (2 ^ n * y) =
          (2 : ℝ)⁻¹ ^ n • skofExtension T (fun z ↦ G_star z x₁) (2 ^ n * y) +
            (2 : ℝ)⁻¹ ^ n • skofExtension T (fun z ↦ G_star z x₂) (2 ^ n * y) := fun n ↦ by
      simp only [skofExtension_apply, map_add, smul_add]; abel
    exact tendsto_nhds_unique (hG_row_lim (x₁ + x₂) y)
      (by simpa only [hseq] using (hG_row_lim x₁ y).add (hG_row_lim x₂ y))
  have hG_row_zero_x : ∀ y : ℝ, G_row 0 y = 0 := fun y ↦ by
    have h0 := hG_row_add_x 0 0 y; rw [zero_add] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  let G : ℝ →+ ℝ →+ X :=
    { toFun := G_row
      map_zero' := AddMonoidHom.ext hG_row_zero_x
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext (hG_row_add_x x₁ x₂) }
  have hG_bound : ∀ x ∈ Set.Ico (-T) T, ∀ y ∈ Set.Ico (-T) T, ‖g x y - G x y‖ ≤ 6 * θ :=
    fun x hx y hy ↦ by
      have htri := norm_add_le (g x y - G_star y x) (G_star y x - G_row x y)
      rw [sub_add_sub_cancel] at htri; change ‖g x y - G_row x y‖ ≤ 6 * θ
      linarith [hG_star_bd y hy x hx, hG_row_bd x hx y hy]
  refine ⟨G, hG_bound, fun hsymm ↦ ?_, fun hx_cont hy_cont ↦
    bilinear_of_biadditive_near_Ioo (6 * θ) hT
      (fun x hx y hy ↦ hG_bound x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩) hx_cont hy_cont⟩
  have hsymm_Ico : ∀ y ∈ Set.Ico (-T) T, ∀ x : ℝ, G x y = G y x := by
    intro y hy x
    by_cases hy0 : y = 0
    · subst hy0; simp
    let dy : ℝ →+ X :=
      { toFun := fun t ↦ G t y - G y t
        map_zero' := by simp
        map_add' := fun a b ↦ by simp only [map_add, AddMonoidHom.add_apply]; abel }
    have hdy_bdd : ∀ t ∈ Set.Ioo (-T) T, ‖dy t‖ ≤ 12 * θ := fun t ht ↦ by
      have ht_ico : t ∈ Set.Ico (-T) T := ⟨ht.1.le, ht.2⟩
      have h1 := hG_bound t ht_ico y hy; have h2 := hG_bound y hy t ht_ico
      have htri := norm_sub_le (G t y - g t y) (G y t - g y t)
      rw [hsymm t ht_ico y hy] at htri
      have heq : (G t y - g y t) - (G y t - g y t) = dy t := by dsimp [dy]; abel
      rw [heq, norm_sub_rev (G t y) (g y t), norm_sub_rev (G y t) (g y t)] at htri
      rw [hsymm t ht_ico y hy] at h1; linarith
    have hdy_lin := eq_smul_one_of_bddAbove_norm_Ioo (by linarith : -T < T) hdy_bdd
    have hdy_1 : dy 1 = 0 := smul_right_injective X hy0 (by simpa [dy] using (hdy_lin y).symm)
    refine sub_eq_zero.mp ?_
    change dy x = 0
    rw [hdy_lin x, hdy_1, smul_zero]
  intro x y
  obtain ⟨n, hn_pos, hyn_mem_oo⟩ := div_nat_mem_Ioo hT y
  have hnsmul_id : n • (y / (n : ℝ)) = y := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn_pos.ne')]
  calc
    G x y = G x (n • (y / (n : ℝ))) := by rw [hnsmul_id]
    _ = n • G x (y / (n : ℝ)) := map_nsmul (G x) n _
    _ = n • G (y / (n : ℝ)) x := by rw [hsymm_Ico _ ⟨hyn_mem_oo.1.le, hyn_mem_oo.2⟩ x]
    _ = G (n • (y / (n : ℝ))) x := by rw [map_nsmul G, AddMonoidHom.nsmul_apply]
    _ = G y x := by rw [hnsmul_id]

/-- Single-point joint continuity variant of `Analysis.skof_biadditive_stability_Ico`: if `g` is
continuous at a single interior point `(x₀, y₀) ∈ (-T, T) × (-T, T)`, the approximating biadditive
map `G` extends to a continuous `ℝ`-bilinear map `ℝ →L[ℝ] ℝ →L[ℝ] X`. -/
theorem skof_biadditive_stability_Ico_of_continuousAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ) {g : ℝ → ℝ → X}
    (hg : IsThetaBiadditiveOn θ (Set.Ico (-T) T) g)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-T) T) (hy₀ : y₀ ∈ Set.Ioo (-T) T)
    (hcont : ContinuousAt (Function.uncurry g) (x₀, y₀)) :
    ∃ G : ℝ →L[ℝ] ℝ →L[ℝ] X,
      (∀ x ∈ Set.Ico (-T) T, ∀ y ∈ Set.Ico (-T) T, ‖g x y - G x y‖ ≤ 6 * θ) := by
  obtain ⟨G, hbd, _, _⟩ := skof_biadditive_stability_Ico hT hθ hg
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let r : ℝ := min η (min (min (x₀ + T) (T - x₀)) (min (y₀ + T) (T - y₀)))
  have hr_pos : 0 < r :=
    lt_min hη_pos (lt_min (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
      (lt_min (by linarith [hy₀.1]) (by linarith [hy₀.2])))
  have hrect : ∀ x ∈ Set.Ioo (x₀ - r) (x₀ + r), ∀ y ∈ Set.Ioo (y₀ - r) (y₀ + r),
      ‖G x y‖ ≤ ‖g x₀ y₀‖ + 1 + 6 * θ := by
    intro x hx y hy
    have hrx : |x - x₀| < r := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hry : |y - y₀| < r := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hdist : dist (x, y) (x₀, y₀) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact (max_lt hrx hry).trans_le (min_le_left _ _)
    have hg_dist : ‖g x y - g x₀ y₀‖ < 1 := by
      simpa only [Function.uncurry_apply_pair, dist_eq_norm] using hη hdist
    have hr1 : r ≤ x₀ + T := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr2 : r ≤ T - x₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hr3 : r ≤ y₀ + T := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr4 : r ≤ T - y₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hx_mem : x ∈ Set.Ico (-T) T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy_mem : y ∈ Set.Ico (-T) T := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 : ‖g x y‖ ≤ ‖g x₀ y₀‖ + 1 := by
      have htri := norm_add_le (g x y - g x₀ y₀) (g x₀ y₀); rw [sub_add_cancel] at htri; linarith
    have h2 : ‖G x y‖ ≤ ‖g x y‖ + ‖g x y - G x y‖ := by
      have htri := norm_add_le (g x y) (-(g x y - G x y))
      rw [norm_neg, show g x y + -(g x y - G x y) = G x y by abel] at htri; exact htri
    linarith [hbd x hx_mem y hy_mem]
  let G_bilin : ℝ →L[ℝ] ℝ →L[ℝ] X :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((ContinuousLinearMap.id ℝ ℝ).smulRight (G 1 1))
  refine ⟨G_bilin, fun x hx y hy ↦ ?_⟩
  have heq : G x y = G_bilin x y := by
    rw [biadditive_eq_mul_smul_of_bdd_Ioo (by linarith : x₀ - r < x₀ + r)
      (by linarith : y₀ - r < y₀ + r) hrect x y]
    simp [G_bilin, smul_smul]
  rw [← heq]; exact hbd x hx y hy

/-- **Closed-Square Extension of Skof's Biadditive Stability Theorem.** If `g : ℝ → ℝ → X` is
`θ`-biadditive and jointly continuous on `Set.Icc (-T) T ×ˢ Set.Icc (-T) T` (`T > 0`, `0 ≤ θ`),
then there exists a continuous `ℝ`-bilinear map `G : ℝ →L[ℝ] ℝ →L[ℝ] X` satisfying
`‖g x y - G x y‖ ≤ 6 * θ` for all `x, y ∈ Set.Icc (-T) T`. -/
theorem skof_biadditive_stability_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ) {g : ℝ → ℝ → X}
    (hg : IsThetaBiadditiveOn θ (Set.Icc (-T) T) g)
    (hcont : ContinuousOn (Function.uncurry g) (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)) :
    ∃ G : ℝ →L[ℝ] ℝ →L[ℝ] X,
      ∀ x ∈ Set.Icc (-T) T, ∀ y ∈ Set.Icc (-T) T, ‖g x y - G x y‖ ≤ 6 * θ := by
  have hg_ico : IsThetaBiadditiveOn θ (Set.Ico (-T) T) g := hg.mono Set.Ico_subset_Icc_self
  have hcont0 : ContinuousAt (Function.uncurry g) (0, 0) :=
    hcont.continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, hT⟩, ⟨by linarith, hT⟩⟩)
      fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩)
  obtain ⟨G, hbd⟩ := skof_biadditive_stability_Ico_of_continuousAt hT hθ hg_ico
    ⟨by linarith, hT⟩ ⟨by linarith, hT⟩ hcont0
  refine ⟨G, fun x hx y hy ↦ ?_⟩
  have hlim_g : Tendsto (fun t : ℝ ↦ g (t * x) (t * y)) (𝓝[<] 1) (𝓝 (g x y)) := by
    have hcw : ContinuousWithinAt (Function.uncurry g)
        (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) (x, y) := hcont (x, y) ⟨hx, hy⟩
    have hpair : Tendsto (fun t : ℝ ↦ (t * x, t * y)) (𝓝[<] 1)
        (𝓝[Set.Icc (-T) T ×ˢ Set.Icc (-T) T] (x, y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : ContinuousAt (fun t : ℝ ↦ (t * x, t * y)) 1 := by fun_prop
        simpa only [one_mul] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)), by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ⟨⟨by nlinarith [ht.1, ht.2, hx.1, hx.2], by nlinarith [ht.1, ht.2, hx.1, hx.2]⟩,
          ⟨by nlinarith [ht.1, ht.2, hy.1, hy.2], by nlinarith [ht.1, ht.2, hy.1, hy.2]⟩⟩⟩
    exact hcw.tendsto.comp hpair
  have hlim_G : Tendsto (fun t : ℝ ↦ G (t * x) (t * y)) (𝓝[<] 1) (𝓝 (G x y)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ G (t * x) (t * y)) 1 := by
      have hG : (fun t : ℝ ↦ G (t * x) (t * y)) = fun t : ℝ ↦ (t * t) • G x y := by
        funext t
        rw [show t * x = t • x from rfl, show t * y = t • y from rfl, G.map_smul,
          smul_apply, ContinuousLinearMap.map_smul, smul_smul]
      rw [hG]; fun_prop
    simpa only [one_smul, one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (hlim_g.sub hlim_G).norm ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact hbd (t * x) ⟨by nlinarith [ht.1, ht.2, hx.1, hx.2], by nlinarith [ht.1, ht.2, hx.1, hx.2]⟩
    (t * y) ⟨by nlinarith [ht.1, ht.2, hy.1, hy.2], by nlinarith [ht.1, ht.2, hy.1, hy.2]⟩

/-- Global uniqueness of biadditive approximations: any two global biadditive maps
`G₁, G₂ : V →+ V →+ X` at uniformly bounded pointwise distance on `V × V` must coincide. -/
theorem biadditive_stability_univ {V X : Type*} [AddCommMonoid V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {G₁ G₂ : V →+ V →+ X} {B : ℝ}
    (hB : ∀ x y : V, ‖G₁ x y - G₂ x y‖ ≤ B) : G₁ = G₂ := by
  ext x y
  have hpow : ∀ n : ℕ, ‖G₁ x y - G₂ x y‖ ≤ (2 : ℝ)⁻¹ ^ n * max B 0 := fun n ↦ by
    have hsmul : ∀ (G : V →+ V →+ X), (2 : ℝ) ^ n • G x y = G ((2 ^ n : ℕ) • x) y := fun G ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, two_smul, ← AddMonoidHom.add_apply, ← map_add, ← two_nsmul,
          ← mul_smul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
    have hle : ‖(2 : ℝ) ^ n • (G₁ x y - G₂ x y)‖ ≤ max B 0 := by
      rw [smul_sub, hsmul G₁, hsmul G₂]; exact (hB _ _).trans (le_max_left B 0)
    rw [norm_smul, norm_pow, Real.norm_ofNat] at hle
    exact ((le_div_iff₀' (by positivity)).mpr hle).trans_eq (by rw [div_eq_inv_mul, inv_pow])
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * max B 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (max B 0)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hpow)))

end SkofBiadditive

section MultivariateBiadditive

private lemma multivariate_biadditive_from_domain {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hd : 0 < d) {T θ : ℝ} {E : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → (Fin d → ℝ) → X} (hg : IsThetaBiadditiveOn θ E g) (hsymm : IsSymmOn E g)
    (hsingle : ∀ x ∈ E, ∀ i : Fin d, Pi.single i (x i) ∈ E)
    (hprefix : ∀ x ∈ E, ∀ k : ℕ, k ≤ d →
      (fun j : Fin d ↦ if (j : ℕ) < k then x j else 0) ∈ E)
    (hcoord : ∀ x ∈ E, ∀ i : Fin d, x i ∈ Set.Ico (-T) T)
    (G_coord : Fin d → Fin d → ℝ →+ ℝ →+ X)
    (hG_bound : ∀ i j : Fin d, ∀ s ∈ Set.Ico (-T) T, ∀ t ∈ Set.Ico (-T) T,
      ‖g (Pi.single i s) (Pi.single j t) - G_coord i j s t‖ ≤ 6 * θ) :
    ∃ G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X,
      (∀ x y : Fin d → ℝ, G x y = G y x) ∧
      (∀ x ∈ E, ∀ y ∈ E, ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) := by
  let G_fun : (Fin d → ℝ) → (Fin d → ℝ) → X := fun x y ↦
    ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) • (G_coord i j (x i) (y j) + G_coord j i (y j) (x i))
  let G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X :=
    { toFun := fun x ↦
        { toFun := fun y ↦ G_fun x y
          map_zero' := by simp [G_fun]
          map_add' := fun y₁ y₂ ↦ by
            simp only [G_fun, Pi.add_apply, map_add, AddMonoidHom.add_apply, smul_add,
              Finset.sum_add_distrib]
            abel }
      map_zero' := AddMonoidHom.ext fun y ↦ by simp [G_fun]
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ by
        change G_fun (x₁ + x₂) y = G_fun x₁ y + G_fun x₂ y
        simp only [G_fun, Pi.add_apply, map_add, AddMonoidHom.add_apply, smul_add,
          Finset.sum_add_distrib]
        abel }
  have hG_symm : ∀ x y : Fin d → ℝ, G x y = G y x := fun x y ↦ by
    change G_fun x y = G_fun y x; dsimp [G_fun]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
  refine ⟨G, hG_symm, fun x hx y hy ↦ ?_⟩
  let gsum : X := ∑ i : Fin d, ∑ j : Fin d, g (Pi.single i (x i)) (Pi.single j (y j))
  have h1 : ‖G x y - gsum‖ ≤ 6 * (d : ℝ) ^ 2 * θ := by
    have hdiff : G x y - gsum = ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) •
        ((G_coord i j (x i) (y j) - g (Pi.single i (x i)) (Pi.single j (y j))) +
          (G_coord j i (y j) (x i) - g (Pi.single j (y j)) (Pi.single i (x i)))) := by
      dsimp [G, G_fun, gsum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm.eq (hsingle x hx i) (hsingle y hy j)]
      module
    rw [hdiff]
    have hterm : ∀ i j : Fin d,
        ‖(1 / 2 : ℝ) •
            ((G_coord i j (x i) (y j) - g (Pi.single i (x i)) (Pi.single j (y j))) +
              (G_coord j i (y j) (x i) - g (Pi.single j (y j)) (Pi.single i (x i))))‖ ≤
          6 * θ := fun i j ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have htri := norm_add_le
        (G_coord i j (x i) (y j) - g (Pi.single i (x i)) (Pi.single j (y j)))
        (G_coord j i (y j) (x i) - g (Pi.single j (y j)) (Pi.single i (x i)))
      rw [norm_sub_rev (G_coord i j (x i) (y j)) _,
        norm_sub_rev (G_coord j i (y j) (x i)) _] at htri
      linarith [hG_bound i j (x i) (hcoord x hx i) (y j) (hcoord y hy j),
        hG_bound j i (y j) (hcoord y hy j) (x i) (hcoord x hx i)]
    calc
      ‖∑ i : Fin d, ∑ j : Fin d, _‖
          ≤ ∑ i : Fin d, ∑ j : Fin d, ‖_‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ 6 * (d : ℝ) ^ 2 * θ :=
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have h2 : ‖gsum - ∑ j : Fin d, g x (Pi.single j (y j))‖ ≤ (d : ℝ) * ((d : ℝ) - 1) * θ := by
    have hswap : gsum - ∑ j : Fin d, g x (Pi.single j (y j)) =
        ∑ j : Fin d, ((∑ i : Fin d, g (Pi.single i (x i)) (Pi.single j (y j))) -
          g x (Pi.single j (y j))) := by
      dsimp [gsum]; rw [Finset.sum_comm, Finset.sum_sub_distrib]
    rw [hswap]
    exact (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦
        norm_sum_single_sub_le hd (hg.fst (hsingle y hy j)) hsingle hprefix hx).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have h3 := norm_sum_single_sub_le hd (hg.snd hx) hsingle hprefix hy
  have htri1 := norm_add_le (G x y - gsum) (gsum - ∑ j : Fin d, g x (Pi.single j (y j)))
  have htri2 := norm_add_le (G x y - ∑ j : Fin d, g x (Pi.single j (y j)))
    ((∑ j : Fin d, g x (Pi.single j (y j))) - g x y)
  rw [sub_add_sub_cancel] at htri1 htri2
  rw [norm_sub_rev (g x y) (G x y)]
  linarith

private lemma addMonoidHom_sum_apply {V X : Type*} [AddCommMonoid V] [AddCommMonoid X]
    {ι : Type*} (s : Finset ι) (f : ι → V →+ X) (y : V) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma bilinear_of_coordinate_slices {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} (B : ℝ) (hT : 0 < T)
    {G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X} {g : (Fin d → ℝ) → (Fin d → ℝ) → X}
    (hbd : ∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∀ y ∈ Set.Ioo (-T) T,
      ‖g (Pi.single i x) (Pi.single j y) - G (Pi.single i x) (Pi.single j y)‖ ≤ B)
    (hx_cont : ∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
      ContinuousAt (fun x ↦ g (Pi.single i x) (Pi.single j y)) x₀)
    (hy_cont : ∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
      ContinuousAt (fun y ↦ g (Pi.single i x) (Pi.single j y)) y₀) :
    ∃ G_bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X,
      ∀ x y : Fin d → ℝ, G x y = G_bilin x y := by
  have hslice : ∀ i j : Fin d, ∃ Bij : ℝ →L[ℝ] ℝ →L[ℝ] X,
      ∀ s t : ℝ, G (Pi.single i s) (Pi.single j t) = Bij s t := by
    intro i j
    let Gij : ℝ →+ ℝ →+ X :=
      { toFun := fun s ↦ (G (Pi.single i s)).comp (AddMonoidHom.single (fun _ : Fin d ↦ ℝ) j)
        map_zero' := by ext t; simp
        map_add' := fun s₁ s₂ ↦ by ext t; simp [Pi.single_add, map_add] }
    exact bilinear_of_biadditive_near_Ioo B hT (G := Gij) (g := fun s t ↦ g (Pi.single i s)
      (Pi.single j t)) (hbd i j) (hx_cont i j) (hy_cont i j)
  choose B_mat hB using hslice
  let G_bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X :=
    ∑ i : Fin d, ∑ j : Fin d, (ContinuousLinearMap.proj i).smulRight
      ((ContinuousLinearMap.proj j).smulRight (B_mat i j 1 1))
  refine ⟨G_bilin, fun x y ↦ ?_⟩
  have hB_eq : ∀ i j : Fin d, ∀ s t : ℝ, B_mat i j s t = (s * t) • B_mat i j 1 1 :=
    fun i j s t ↦ by
      rw [show s = s • (1 : ℝ) by simp, show t = t • (1 : ℝ) by simp,
        (B_mat i j).map_smul, smul_apply, ContinuousLinearMap.map_smul, smul_smul]
      simp only [smul_eq_mul, mul_one]
  have hx_sum : x = ∑ i : Fin d, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  have hy_sum : y = ∑ j : Fin d, Pi.single j (y j) := (Finset.univ_sum_single y).symm
  calc
    G x y = G (∑ i : Fin d, Pi.single i (x i)) (∑ j : Fin d, Pi.single j (y j)) := by
      conv_lhs => rw [hx_sum, hy_sum]
    _ = ∑ i : Fin d, ∑ j : Fin d, G (Pi.single i (x i)) (Pi.single j (y j)) := by
      rw [map_sum G, addMonoidHom_sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ map_sum _ _ _
    _ = ∑ i : Fin d, ∑ j : Fin d, (x i * y j) • B_mat i j 1 1 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hB i j (x i) (y j), hB_eq i j (x i) (y j)]
    _ = G_bilin x y := by simp [G_bilin, smul_smul]

private lemma l1Norm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (t : ℝ) :
    Convex.l1Norm (Pi.single i t) = |t| := by
  rw [Convex.l1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma abs_apply_le_l1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ Convex.l1Norm x :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

private lemma l1Norm_prefix_le {d : ℕ} (x : Fin d → ℝ) (k : ℕ) :
    Convex.l1Norm (fun j : Fin d ↦ if (j : ℕ) < k then x j else 0) ≤ Convex.l1Norm x :=
  Finset.sum_le_sum fun j _ ↦ by dsimp only; split_ifs <;> [exact le_rfl; simp [abs_nonneg]]

private lemma isOpen_l1Ball {d : ℕ} (T : ℝ) :
    IsOpen {x : Fin d → ℝ | Convex.l1Norm x < T} :=
  isOpen_lt (by change Continuous (fun x : Fin d → ℝ ↦ ∑ j : Fin d, |x j|); fun_prop)
    continuous_const

private lemma continuousOn_closed_l1Ball_slices {d : ℕ} {X : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) {g : (Fin d → ℝ) → (Fin d → ℝ) → X}
    (hcont : ContinuousOn (Function.uncurry g)
      ({x | Convex.l1Norm x ≤ T} ×ˢ {x | Convex.l1Norm x ≤ T})) :
    (∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
        ContinuousAt (fun x ↦ g (Pi.single i x) (Pi.single j y)) x₀) ∧
      (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
        ContinuousAt (fun y ↦ g (Pi.single i x) (Pi.single j y)) y₀) := by
  have hsingle_cont :
      ∀ i : Fin d, Continuous (fun t : ℝ ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) i t) :=
    fun i ↦ continuous_pi fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simpa only [Pi.single_eq_same] using continuous_id'
      · simp only [Pi.single_eq_of_ne hji]; exact continuous_const
  have hnhds : ∀ u ∈ Set.Ioo (-T) T, ∀ k : Fin d,
      {z : Fin d → ℝ | Convex.l1Norm z ≤ T} ∈ 𝓝 (Pi.single k u) := fun u hu k ↦
    Filter.mem_of_superset
      ((isOpen_l1Ball T).mem_nhds <| by
        simpa only [Set.mem_ofPred_eq, l1Norm_single] using abs_lt.mpr hu)
      fun z (hz : Convex.l1Norm z < T) ↦ le_of_lt hz
  refine ⟨fun i j y hy ↦ ⟨0, ⟨by linarith, hT⟩, ?_⟩,
      fun i j x hx ↦ ⟨0, ⟨by linarith, hT⟩, ?_⟩⟩
  · have hg0y : ContinuousAt (Function.uncurry g)
        (Pi.single (M := fun _ : Fin d ↦ ℝ) i 0, Pi.single (M := fun _ : Fin d ↦ ℝ) j y) :=
      hcont.continuousAt (prod_mem_nhds (hnhds 0 ⟨by linarith, hT⟩ i) (hnhds y hy j))
    have hf : Continuous (fun t : ℝ ↦ (Pi.single (M := fun _ : Fin d ↦ ℝ) i t,
        Pi.single (M := fun _ : Fin d ↦ ℝ) j y)) := (hsingle_cont i).prodMk continuous_const
    exact hg0y.tendsto.comp
      (by simpa only [Pi.single_zero] using (hf.continuousAt (x := (0 : ℝ))).tendsto)
  · have hgx0 : ContinuousAt (Function.uncurry g)
        (Pi.single (M := fun _ : Fin d ↦ ℝ) i x, Pi.single (M := fun _ : Fin d ↦ ℝ) j 0) :=
      hcont.continuousAt (prod_mem_nhds (hnhds x hx i) (hnhds 0 ⟨by linarith, hT⟩ j))
    have hf : Continuous (fun t : ℝ ↦ (Pi.single (M := fun _ : Fin d ↦ ℝ) i x,
        Pi.single (M := fun _ : Fin d ↦ ℝ) j t)) := continuous_const.prodMk (hsingle_cont j)
    exact hgx0.tendsto.comp
      (by simpa only [Pi.single_zero] using (hf.continuousAt (x := (0 : ℝ))).tendsto)

private lemma skof_biadditive_coord_slices {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    {E : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → (Fin d → ℝ) → X}
    (hg : IsThetaBiadditiveOn θ E g)
    (hsingle_Ico : ∀ i : Fin d, ∀ t ∈ Set.Ico (-T) T, Pi.single i t ∈ E) :
    ∃ G_coord : Fin d → Fin d → ℝ →+ ℝ →+ X,
      ∀ i j : Fin d, ∀ s ∈ Set.Ico (-T) T, ∀ t ∈ Set.Ico (-T) T,
        ‖g (Pi.single i s) (Pi.single j t) - G_coord i j s t‖ ≤ 6 * θ := by
  have hcoord : ∀ i j : Fin d, ∃ Gij : ℝ →+ ℝ →+ X,
      ∀ s ∈ Set.Ico (-T) T, ∀ t ∈ Set.Ico (-T) T,
        ‖g (Pi.single i s) (Pi.single j t) - Gij s t‖ ≤ 6 * θ := fun i j ↦ by
    have hgij : IsThetaBiadditiveOn θ (Set.Ico (-T) T)
        (fun s t ↦ g (Pi.single i s) (Pi.single j t)) :=
      ⟨fun t ht s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
        have ha : Pi.single (M := fun _ : Fin d ↦ ℝ) i s₁ + Pi.single i s₂ ∈ E := by
          rw [← Pi.single_add]; exact hsingle_Ico i (s₁ + s₂) hs₁₂
        simpa only [Pi.single_add] using
          hg.fst (hsingle_Ico j t ht) _ (hsingle_Ico i s₁ hs₁) _ (hsingle_Ico i s₂ hs₂) ha,
       fun s hs t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
        have ha : Pi.single (M := fun _ : Fin d ↦ ℝ) j t₁ + Pi.single j t₂ ∈ E := by
          rw [← Pi.single_add]; exact hsingle_Ico j (t₁ + t₂) ht₁₂
        simpa only [Pi.single_add] using
          hg.snd (hsingle_Ico i s hs) _ (hsingle_Ico j t₁ ht₁) _ (hsingle_Ico j t₂ ht₂) ha⟩
    obtain ⟨Gij, hbd, -, -⟩ := skof_biadditive_stability_Ico hT hθ hgij; exact ⟨Gij, hbd⟩
  choose G_coord hG_bound using hcoord; exact ⟨G_coord, hG_bound⟩

/-- **Multivariate Symmetric Biadditive Stability on the Box `[-T, T)^d`.** For `d > 0`, `T > 0`,
and `0 ≤ θ`, any symmetric `θ`-biadditive map `g : (Fin d → ℝ) → (Fin d → ℝ) → X` on `[-T, T)^d`
into a real Banach space `X` admits a symmetric biadditive map `G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X`
such that `‖g x y - G x y‖ ≤ (7 * d ^ 2 - 1) * θ` on `[-T, T)^d × [-T, T)^d`. Moreover, if the
coordinate slices of `g` each have a continuity point in `(-T, T)` in both arguments, `G` extends
to a continuous `ℝ`-bilinear map `(Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X`. -/
theorem multivariate_biadditive_stability_box {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    {g : (Fin d → ℝ) → (Fin d → ℝ) → X}
    (hg : IsThetaBiadditiveOn θ {x | ∀ i, x i ∈ Set.Ico (-T) T} g)
    (hsymm : IsSymmOn {x | ∀ i, x i ∈ Set.Ico (-T) T} g) :
    ∃ G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X,
      (∀ x y : Fin d → ℝ, G x y = G y x) ∧
      (∀ x, (∀ i, x i ∈ Set.Ico (-T) T) → ∀ y, (∀ i, y i ∈ Set.Ico (-T) T) →
        ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) ∧
      ((∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun x ↦ g (Pi.single i x) (Pi.single j y)) x₀) →
        (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun y ↦ g (Pi.single i x) (Pi.single j y)) y₀) →
        ∃ G_bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X,
          ∀ x y : Fin d → ℝ, G x y = G_bilin x y) := by
  have hsingle_box : ∀ i : Fin d, ∀ t ∈ Set.Ico (-T) T,
      ∀ j : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ) i t j ∈ Set.Ico (-T) T := by
    intro i t ht j
    rcases eq_or_ne j i with rfl | hji
    · simpa using ht
    · rw [Pi.single_eq_of_ne hji]; exact ⟨by linarith, hT⟩
  obtain ⟨G_coord, hG_bound⟩ := skof_biadditive_coord_slices hT hθ hg hsingle_box
  obtain ⟨G, hG_symm, hG_bd⟩ := multivariate_biadditive_from_domain hd hg hsymm
    (fun x hx i ↦ hsingle_box i (x i) (hx i))
    (fun x hx k _ j ↦ by dsimp only; split_ifs; exacts [hx j, ⟨by linarith, hT⟩])
    (fun _ hx i ↦ hx i) G_coord hG_bound
  refine ⟨G, hG_symm, hG_bd, fun hx_cont hy_cont ↦ ?_⟩
  exact bilinear_of_coordinate_slices ((7 * (d : ℝ) ^ 2 - 1) * θ) hT
    (fun i j x hx y hy ↦ hG_bd _ (hsingle_box i x ⟨hx.1.le, hx.2⟩) _
      (hsingle_box j y ⟨hy.1.le, hy.2⟩))
    hx_cont hy_cont

/-- **Multivariate Symmetric Biadditive Stability on the Closed $\ell_1$-Ball** (valid in arbitrary
real Banach spaces `X`). If `g` (`0 < d`, `0 < T`, `0 ≤ θ`) is symmetric and `θ`-biadditive on
`{x | Convex.l1Norm x ≤ T}`, then there exists symmetric biadditive
`G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X` satisfying `‖g x y - G x y‖ ≤ (7 * d ^ 2 - 1) * θ`
whenever `Convex.l1Norm x < T` and `Convex.l1Norm y < T` (and for `Convex.l1Norm x ≤ T`,
`Convex.l1Norm y ≤ T` when `g` is jointly continuous on the closed $\ell_1$-ball). -/
theorem multivariate_biadditive_stability_closed_l1Ball {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (hd : 0 < d) {T θ : ℝ}
    (hT : 0 < T) (hθ : 0 ≤ θ) {g : (Fin d → ℝ) → (Fin d → ℝ) → X}
    (hg : IsThetaBiadditiveOn θ {x | Convex.l1Norm x ≤ T} g)
    (hsymm : IsSymmOn {x | Convex.l1Norm x ≤ T} g) :
    ∃ G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X,
      (∀ x y : Fin d → ℝ, G x y = G y x) ∧
      (∀ x, Convex.l1Norm x < T → ∀ y, Convex.l1Norm y < T →
        ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) ∧
      ((∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun x ↦ g (Pi.single i x) (Pi.single j y)) x₀) →
        (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun y ↦ g (Pi.single i x) (Pi.single j y)) y₀) →
        ∃ G_bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X,
          ∀ x y : Fin d → ℝ, G x y = G_bilin x y) ∧
      (ContinuousOn (Function.uncurry g) ({x | Convex.l1Norm x ≤ T} ×ˢ {x | Convex.l1Norm x ≤ T}) →
        ∃ G_bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X,
          (∀ x y : Fin d → ℝ, G x y = G_bilin x y) ∧
            ∀ x, Convex.l1Norm x ≤ T → ∀ y, Convex.l1Norm y ≤ T →
              ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) := by
  have hsingle_closed : ∀ i : Fin d, ∀ t ∈ Set.Ico (-T) T,
      Convex.l1Norm (Pi.single i t) ≤ T := by
    intro i t ht
    rw [l1Norm_single]
    exact abs_le.mpr ⟨ht.1, ht.2.le⟩
  obtain ⟨G_coord, hG_bound⟩ := skof_biadditive_coord_slices hT hθ hg hsingle_closed
  have hsingle_open : ∀ x : Fin d → ℝ, Convex.l1Norm x < T →
      ∀ i : Fin d, Convex.l1Norm (Pi.single i (x i)) < T :=
    fun x hx i ↦ by rw [l1Norm_single]; exact (abs_apply_le_l1Norm x i).trans_lt hx
  have hprefix_open : ∀ x : Fin d → ℝ, Convex.l1Norm x < T → ∀ k : ℕ, k ≤ d →
      Convex.l1Norm (fun j : Fin d ↦ if (j : ℕ) < k then x j else 0) < T :=
    fun x hx k _ ↦ (l1Norm_prefix_le x k).trans_lt hx
  have hcoord_Ico : ∀ x : Fin d → ℝ, Convex.l1Norm x < T →
      ∀ i : Fin d, x i ∈ Set.Ico (-T) T := by
    intro x hx i
    have hle := (abs_apply_le_l1Norm x i).trans_lt hx
    exact ⟨(abs_lt.mp hle).1.le, (abs_lt.mp hle).2⟩
  have hsub_l1 : {x : Fin d → ℝ | Convex.l1Norm x < T} ⊆ {x : Fin d → ℝ | Convex.l1Norm x ≤ T} :=
    fun x hx ↦ show Convex.l1Norm x ≤ T from le_of_lt (show Convex.l1Norm x < T from hx)
  obtain ⟨G, hG_symm, hG_bd⟩ := multivariate_biadditive_from_domain hd
    (hg.mono hsub_l1) (hsymm.mono hsub_l1) hsingle_open hprefix_open hcoord_Ico G_coord hG_bound
  have hbilin_fn :
      (∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun x ↦ g (Pi.single i x) (Pi.single j y)) x₀) →
      (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun y ↦ g (Pi.single i x) (Pi.single j y)) y₀) →
      ∃ G_bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X,
        ∀ x y : Fin d → ℝ, G x y = G_bilin x y := by
    intro hx_cont hy_cont
    refine bilinear_of_coordinate_slices ((7 * (d : ℝ) ^ 2 - 1) * θ) hT
      (fun i j x hx y hy ↦ hG_bd _
        (by change Convex.l1Norm (Pi.single i x) < T; rw [l1Norm_single]; exact abs_lt.mpr hx) _
        (by change Convex.l1Norm (Pi.single j y) < T; rw [l1Norm_single]; exact abs_lt.mpr hy))
      hx_cont hy_cont
  refine ⟨G, hG_symm, hG_bd, hbilin_fn, fun hcont ↦ ?_⟩
  obtain ⟨hx_slice, hy_slice⟩ := continuousOn_closed_l1Ball_slices hT hcont
  obtain ⟨G_bilin, hG_eq⟩ := hbilin_fn hx_slice hy_slice
  refine ⟨G_bilin, hG_eq, fun x hx y hy ↦ ?_⟩
  have hlim_g : Tendsto (fun t : ℝ ↦ g (t • x) (t • y)) (𝓝[<] 1) (𝓝 (g x y)) := by
    have hcw : ContinuousWithinAt (Function.uncurry g)
        ({z : Fin d → ℝ | Convex.l1Norm z ≤ T} ×ˢ {z : Fin d → ℝ | Convex.l1Norm z ≤ T}) (x, y) :=
      hcont (x, y) ⟨hx, hy⟩
    exact hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : ContinuousAt (fun t : ℝ ↦ (t • x, t • y)) 1 := by fun_prop
      simpa only [one_smul] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)), by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      refine ⟨?_, ?_⟩
      · change Convex.l1Norm (t • x) ≤ T; rw [Convex.l1Norm_smul, abs_of_pos ht.1]
        nlinarith [ht.1, ht.2, Convex.l1Norm_nonneg x]
      · change Convex.l1Norm (t • y) ≤ T; rw [Convex.l1Norm_smul, abs_of_pos ht.1]
        nlinarith [ht.1, ht.2, Convex.l1Norm_nonneg y]⟩)
  have hlim_G : Tendsto (fun t : ℝ ↦ G_bilin (t • x) (t • y)) (𝓝[<] 1) (𝓝 (G_bilin x y)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ G_bilin (t • x) (t • y)) 1 := by
      have hG : (fun t : ℝ ↦ G_bilin (t • x) (t • y)) = fun t : ℝ ↦ (t * t) • G_bilin x y := by
        funext t; rw [G_bilin.map_smul, smul_apply, ContinuousLinearMap.map_smul, smul_smul]
      rw [hG]; fun_prop
    simpa only [one_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hG_eq x y]
  refine le_of_tendsto (hlim_g.sub hlim_G).norm ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hlt : ∀ z : Fin d → ℝ, Convex.l1Norm z ≤ T → Convex.l1Norm (t • z) < T := fun z hz ↦ by
    rw [Convex.l1Norm_smul, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left hz ht.1.le).trans_lt (by nlinarith [ht.2])
  simpa only [hG_eq (t • x) (t • y)] using hG_bd (t • x) (hlt x hx) (t • y) (hlt y hy)

private lemma tendsto_ratio_succ_add_two (T : ℝ) :
    Tendsto (fun n : ℕ ↦ T * ((n + 1 : ℝ) / (n + 2 : ℝ))) atTop (𝓝 T) := by
  have heq : (fun n : ℕ ↦ T * ((n + 1 : ℝ) / (n + 2 : ℝ))) =
      fun n : ℕ ↦ T * (1 - 1 / ((n : ℝ) + 2)) := by
    funext n; have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn2]; ring
  rw [heq]
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp [add_assoc]; norm_num
  simpa only [sub_zero, mul_one] using
    (tendsto_const_nhds (x := T)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)

/-- **Multivariate Symmetric Biadditive Stability on the Open $\ell_1$-Ball** (under
`[ProperSpace X]`, covering `ℝ`, `ℂ`, and all finite-dimensional targets). If `g` (`0 < d`, `0 < T`,
`0 ≤ θ`) is symmetric and `θ`-biadditive on `{x | Convex.l1Norm x < T}`, then there exists
symmetric biadditive `G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X` satisfying
`‖g x y - G x y‖ ≤ (7 * d ^ 2 - 1) * θ` whenever `Convex.l1Norm x < T` and `Convex.l1Norm y < T`,
upgrading to a continuous `ℝ`-bilinear map when coordinate slices have continuity points in
`(-T, T)`. -/
theorem multivariate_biadditive_stability_l1Ball {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [ProperSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T)
    (hθ : 0 ≤ θ) {g : (Fin d → ℝ) → (Fin d → ℝ) → X}
    (hg : IsThetaBiadditiveOn θ {x | Convex.l1Norm x < T} g)
    (hsymm : IsSymmOn {x | Convex.l1Norm x < T} g) :
    ∃ G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X,
      (∀ x y : Fin d → ℝ, G x y = G y x) ∧
      (∀ x, Convex.l1Norm x < T → ∀ y, Convex.l1Norm y < T →
        ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) ∧
      ((∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun x ↦ g (Pi.single i x) (Pi.single j y)) x₀) →
        (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun y ↦ g (Pi.single i x) (Pi.single j y)) y₀) →
        ∃ G_bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X,
          ∀ x y : Fin d → ℝ, G x y = G_bilin x y) := by
  let r : ℕ → ℝ := fun n ↦ T * ((n + 1 : ℝ) / (n + 2 : ℝ))
  have hr_pos : ∀ n, 0 < r n := fun n ↦ mul_pos hT (by positivity)
  have hr_lt : ∀ n, r n < T := fun n ↦
    mul_lt_of_lt_one_right hT ((div_lt_one (by positivity)).mpr (by linarith))
  have hsub : ∀ n : ℕ, ∃ G_n : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X,
      (∀ x y : Fin d → ℝ, G_n x y = G_n y x) ∧
      (∀ x, Convex.l1Norm x < r n → ∀ y, Convex.l1Norm y < r n →
        ‖g x y - G_n x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) := fun n ↦ by
    have hsub_n : {x : Fin d → ℝ | Convex.l1Norm x ≤ r n} ⊆
        {x : Fin d → ℝ | Convex.l1Norm x < T} :=
      fun _ hx ↦ hx.trans_lt (hr_lt n)
    obtain ⟨G_n, hs_n, hbd_n, -, -⟩ := multivariate_biadditive_stability_closed_l1Ball hd (hr_pos n)
      hθ (hg.mono hsub_n) (hsymm.mono hsub_n)
    exact ⟨G_n, hs_n, hbd_n⟩
  choose G_seq hG_symm hG_bd using hsub
  let r₀ : ℝ := r 0
  have hr₀_pos : 0 < r₀ := hr_pos 0
  have hr₀_le : ∀ n : ℕ, r₀ ≤ r n := fun n ↦ mul_le_mul_of_nonneg_left (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]) hT.le
  have hdiff_bdd : ∀ n : ℕ, ∀ x y : Fin d → ℝ, Convex.l1Norm x < r₀ → Convex.l1Norm y < r₀ →
      ‖G_seq n x y - G_seq 0 x y‖ ≤ 2 * (7 * (d : ℝ) ^ 2 - 1) * θ := fun n x y hx hy ↦ by
    have htri := norm_add_le (G_seq n x y - g x y) (g x y - G_seq 0 x y)
    rw [sub_add_sub_cancel] at htri
    have h1 : ‖G_seq n x y - g x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ := by
      rw [norm_sub_rev]; exact hG_bd n x (hx.trans_le (hr₀_le n)) y (hy.trans_le (hr₀_le n))
    linarith [hG_bd 0 x hx y hy]
  have hdiff_lin : ∀ n : ℕ, ∀ x y : Fin d → ℝ,
      G_seq n x y - G_seq 0 x y = ∑ i : Fin d, ∑ j : Fin d, (x i * y j) •
        (G_seq n (Pi.single i 1) (Pi.single j 1) - G_seq 0 (Pi.single i 1) (Pi.single j 1)) := by
    intro n x y
    have hslice : ∀ i j : Fin d, ∀ s t : ℝ,
        G_seq n (Pi.single i s) (Pi.single j t) - G_seq 0 (Pi.single i s) (Pi.single j t) =
          (s * t) • (G_seq n (Pi.single i 1) (Pi.single j 1) -
            G_seq 0 (Pi.single i 1) (Pi.single j 1)) := fun i j s t ↦ by
      let D : ℝ →+ ℝ →+ X :=
        { toFun := fun u ↦
            { toFun := fun v ↦
                G_seq n (Pi.single i u) (Pi.single j v) - G_seq 0 (Pi.single i u) (Pi.single j v)
              map_zero' := by simp
              map_add' := fun v₁ v₂ ↦ by simp only [Pi.single_add, map_add]; abel }
          map_zero' := by ext v; simp
          map_add' := fun u₁ u₂ ↦ by
            ext v; simp only [Pi.single_add, map_add, AddMonoidHom.add_apply,
              AddMonoidHom.coe_mk, ZeroHom.coe_mk]; abel }
      exact biadditive_eq_mul_smul_of_bdd_Ioo (G := D) (by linarith : -r₀ < r₀)
        (by linarith : -r₀ < r₀) (fun u hu v hv ↦ hdiff_bdd n _ _
          (by rw [l1Norm_single]; exact abs_lt.mpr hu)
          (by rw [l1Norm_single]; exact abs_lt.mpr hv)) s t
    have hx_sum : x = ∑ i : Fin d, Pi.single i (x i) := (Finset.univ_sum_single x).symm
    have hy_sum : y = ∑ j : Fin d, Pi.single j (y j) := (Finset.univ_sum_single y).symm
    calc
      G_seq n x y - G_seq 0 x y
          = G_seq n (∑ i : Fin d, Pi.single i (x i)) (∑ j : Fin d, Pi.single j (y j)) -
              G_seq 0 (∑ i : Fin d, Pi.single i (x i)) (∑ j : Fin d, Pi.single j (y j)) := by
            conv_lhs => rw [hx_sum, hy_sum]
      _ = ∑ i : Fin d, ∑ j : Fin d, (G_seq n (Pi.single i (x i)) (Pi.single j (y j)) -
            G_seq 0 (Pi.single i (x i)) (Pi.single j (y j))) := by
          rw [map_sum (G_seq n), map_sum (G_seq 0)]
          simp only [addMonoidHom_sum_apply, map_sum, Finset.sum_sub_distrib]
          rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j i ↦ G_seq 0 (Pi.single i (x i)) (Pi.single j (y j)))]
      _ = ∑ i : Fin d, ∑ j : Fin d, (x i * y j) •
            (G_seq n (Pi.single i 1) (Pi.single j 1) - G_seq 0 (Pi.single i 1) (Pi.single j 1)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hslice i j (x i) (y j)
  let R : ℝ := (4 / r₀ ^ 2) * (2 * (7 * (d : ℝ) ^ 2 - 1) * θ)
  have hmat_bdd : ∀ n : ℕ, ∀ i j : Fin d,
      ‖G_seq n (Pi.single i 1) (Pi.single j 1) - G_seq 0 (Pi.single i 1) (Pi.single j 1)‖ ≤ R := by
    intro n i j
    have h_half : ∀ k : Fin d,
        Convex.l1Norm (Pi.single (M := fun _ : Fin d ↦ ℝ) k (r₀ / 2)) < r₀ :=
      fun k ↦ by rw [l1Norm_single, abs_of_pos (by linarith)]; linarith
    have h1 := hdiff_bdd n _ _ (h_half i) (h_half j)
    have hlin := hdiff_lin n (Pi.single i (r₀ / 2)) (Pi.single j (r₀ / 2))
    have hsum_eq : (∑ a : Fin d, ∑ b : Fin d,
        ((Pi.single (M := fun _ : Fin d ↦ ℝ) i (r₀ / 2)) a *
          (Pi.single (M := fun _ : Fin d ↦ ℝ) j (r₀ / 2)) b) •
          (G_seq n (Pi.single a 1) (Pi.single b 1) - G_seq 0 (Pi.single a 1) (Pi.single b 1))) =
        (r₀ / 2 * (r₀ / 2)) •
          (G_seq n (Pi.single i 1) (Pi.single j 1) - G_seq 0 (Pi.single i 1) (Pi.single j 1)) := by
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a _ hai; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [Pi.single_eq_of_ne hai]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hlin, hsum_eq, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    calc
      ‖G_seq n (Pi.single i 1) (Pi.single j 1) - G_seq 0 (Pi.single i 1) (Pi.single j 1)‖
          = (4 / r₀ ^ 2) * ((r₀ / 2 * (r₀ / 2)) *
              ‖G_seq n (Pi.single i 1) (Pi.single j 1) -
                G_seq 0 (Pi.single i 1) (Pi.single j 1)‖) := by field_simp [hr₀_pos.ne']; ring
      _ ≤ (4 / r₀ ^ 2) * (2 * (7 * (d : ℝ) ^ 2 - 1) * θ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  let W : ℕ → (Fin d → Fin d → X) := fun n i j ↦
    G_seq n (Pi.single i 1) (Pi.single j 1) - G_seq 0 (Pi.single i 1) (Pi.single j 1)
  have hR_nonneg : 0 ≤ R := by
    have : (0 : ℝ) ≤ 7 * (d : ℝ) ^ 2 - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    dsimp [R]; positivity
  have hW_mem : ∀ n : ℕ, W n ∈ Metric.closedBall (0 : Fin d → Fin d → X) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    intro i; rw [pi_norm_le_iff_of_nonneg hR_nonneg]; exact hmat_bdd n i
  obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Fin d → Fin d → X) R).tendsto_subseq hW_mem
  let G_fun : (Fin d → ℝ) → (Fin d → ℝ) → X := fun x y ↦
    G_seq 0 x y + ∑ i : Fin d, ∑ j : Fin d, (x i * y j) • w i j
  let G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X :=
    { toFun := fun x ↦
        { toFun := fun y ↦ G_fun x y
          map_zero' := by simp [G_fun]
          map_add' := fun y₁ y₂ ↦ by
            simp only [G_fun, map_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
            abel }
      map_zero' := AddMonoidHom.ext fun y ↦ by simp [G_fun]
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ by
        change G_fun (x₁ + x₂) y = G_fun x₁ y + G_fun x₂ y
        simp only [G_fun, map_add, AddMonoidHom.add_apply, Pi.add_apply, add_mul, add_smul,
          Finset.sum_add_distrib]
        abel }
  have hG_lim : ∀ x y : Fin d → ℝ,
      Tendsto (fun n : ℕ ↦ G_seq (φ n) x y) atTop (𝓝 (G x y)) := fun x y ↦ by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ i : Fin d, ∑ j : Fin d, (x i * y j) • W (φ n) i j)
        atTop (𝓝 (∑ i : Fin d, ∑ j : Fin d, (x i * y j) • w i j)) :=
      (show Continuous (fun v : Fin d → Fin d → X ↦
          ∑ i : Fin d, ∑ j : Fin d, (x i * y j) • v i j) by fun_prop).continuousAt.tendsto.comp
        hφ_lim
    have heq : (fun n : ℕ ↦ G_seq (φ n) x y) =
        fun n : ℕ ↦ G_seq 0 x y + ∑ i : Fin d, ∑ j : Fin d, (x i * y j) • W (φ n) i j := by
      funext n; rw [← hdiff_lin (φ n) x y]; abel
    rw [heq]; exact tendsto_const_nhds.add hsum_lim
  have hG_symm_all : ∀ x y : Fin d → ℝ, G x y = G y x := fun x y ↦ by
    have heq : (fun n : ℕ ↦ G_seq (φ n) x y) = fun n : ℕ ↦ G_seq (φ n) y x :=
      funext fun n ↦ hG_symm (φ n) x y
    exact tendsto_nhds_unique (hG_lim x y) (by rw [heq]; exact hG_lim y x)
  have hG_bd_all : ∀ x, Convex.l1Norm x < T → ∀ y, Convex.l1Norm y < T →
      ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ := fun x hx y hy ↦ by
    refine le_of_tendsto (tendsto_const_nhds.sub (hG_lim x y)).norm ?_
    filter_upwards [((tendsto_ratio_succ_add_two T).comp hφ_mono.tendsto_atTop).eventually
      (Filter.inter_mem (Ioi_mem_nhds hx) (Ioi_mem_nhds hy))] with n ⟨hnx, hny⟩
    exact hG_bd (φ n) x hnx y hny
  refine ⟨G, hG_symm_all, hG_bd_all, fun hx_cont hy_cont ↦ ?_⟩
  exact bilinear_of_coordinate_slices ((7 * (d : ℝ) ^ 2 - 1) * θ) hT
    (fun i j x hx y hy ↦ hG_bd_all _ (by rw [l1Norm_single]; exact abs_lt.mpr hx) _
      (by rw [l1Norm_single]; exact abs_lt.mpr hy))
    hx_cont hy_cont

end MultivariateBiadditive

end Analysis

namespace EuclideanSpace

open Analysis

private lemma equiv_symm_single {d : ℕ} (i : Fin d) (t : ℝ) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single i t) = EuclideanSpace.single i t := by
  ext j
  simp [PiLp.single_apply]

private noncomputable def bilinLift {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] X :=
  ((B.comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap).flip.comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap).flip

private noncomputable def biaddLift {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    (G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X) :
    EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin d) →+ X :=
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toAddMonoidHom
  { toFun := fun x ↦ (G (e x)).comp e
    map_zero' := by ext y; simp
    map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add] }

private lemma euclidean_biadditive_transfer {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T θ B : ℝ} {E : Set (Fin d → ℝ)}
    {E' : Set (EuclideanSpace ℝ (Fin d))}
    (hequiv : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ E' ↔ EuclideanSpace.equiv (Fin d) ℝ x ∈ E)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → X}
    (hg : IsThetaBiadditiveOn θ E' g) (hsymm : IsSymmOn E' g)
    (hmain : IsThetaBiadditiveOn θ E (fun x y ↦ g ((EuclideanSpace.equiv (Fin d) ℝ).symm x)
        ((EuclideanSpace.equiv (Fin d) ℝ).symm y)) →
      IsSymmOn E (fun x y ↦ g ((EuclideanSpace.equiv (Fin d) ℝ).symm x)
        ((EuclideanSpace.equiv (Fin d) ℝ).symm y)) →
      ∃ G : (Fin d → ℝ) →+ (Fin d → ℝ) →+ X,
        (∀ x y, G x y = G y x) ∧
        (∀ x ∈ E, ∀ y ∈ E,
          ‖g ((EuclideanSpace.equiv (Fin d) ℝ).symm x) ((EuclideanSpace.equiv (Fin d) ℝ).symm y) -
            G x y‖ ≤ B) ∧
        ((∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
            ContinuousAt (fun x ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) x₀) →
          (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
            ContinuousAt (fun y ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) y₀) →
          ∃ G_bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] X,
            ∀ x y, G x y = G_bilin x y)) :
    ∃ G : EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin d) →+ X,
      (∀ x y, G x y = G y x) ∧
      (∀ x ∈ E', ∀ y ∈ E', ‖g x y - G x y‖ ≤ B) ∧
      ((∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun x ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) x₀) →
        (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun y ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) y₀) →
        ∃ G_bilin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] X,
          ∀ x y, G x y = G_bilin x y) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hmem : ∀ {x : Fin d → ℝ}, x ∈ E → e.symm x ∈ E' := fun {x} hx ↦ by
    rw [hequiv]; change e (e.symm x) ∈ E; rw [e.apply_symm_apply]; exact hx
  have hg_pi : IsThetaBiadditiveOn θ E (fun x y ↦ g (e.symm x) (e.symm y)) :=
    ⟨fun y hy x₁ hx₁ x₂ hx₂ hx₁₂ ↦ by
      simpa only [← e.symm.map_add] using hg.fst (hmem hy) _ (hmem hx₁) _ (hmem hx₂) (hmem hx₁₂),
     fun x hx y₁ hy₁ y₂ hy₂ hy₁₂ ↦ by
      simpa only [← e.symm.map_add] using hg.snd (hmem hx) _ (hmem hy₁) _ (hmem hy₂) (hmem hy₁₂)⟩
  have hsymm_pi : IsSymmOn E (fun x y ↦ g (e.symm x) (e.symm y)) :=
    fun x hx y hy ↦ hsymm.eq (hmem hx) (hmem hy)
  obtain ⟨G_pi, hsymm_G, hbd, hbilin⟩ := hmain hg_pi hsymm_pi
  refine ⟨biaddLift G_pi, fun x y ↦ hsymm_G (e x) (e y), fun x hx y hy ↦ ?_,
    fun hx_cont hy_cont ↦ ?_⟩
  · have h := hbd (e x) ((hequiv x).mp hx) (e y) ((hequiv y).mp hy)
    dsimp only [e] at h ⊢
    rwa [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  · obtain ⟨B_pi, hB⟩ := hbilin hx_cont hy_cont
    exact ⟨bilinLift B_pi, fun x y ↦ hB (e x) (e y)⟩

/-- **Multivariate Symmetric Biadditive Stability on `EuclideanSpace ℝ (Fin d)` (Box
`[-T, T)^d`).** -/
theorem multivariate_biadditive_stability_box {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → X}
    (hg : IsThetaBiadditiveOn θ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (-T) T} g)
    (hsymm : IsSymmOn {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (-T) T} g) :
    ∃ G : EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin d) →+ X,
      (∀ x y, G x y = G y x) ∧
      (∀ x, (∀ i, x i ∈ Set.Ico (-T) T) → ∀ y, (∀ i, y i ∈ Set.Ico (-T) T) →
        ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) ∧
      ((∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun x ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) x₀) →
        (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun y ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) y₀) →
        ∃ G_bilin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] X,
          ∀ x y, G x y = G_bilin x y) :=
  euclidean_biadditive_transfer (T := T) (θ := θ) (B := (7 * (d : ℝ) ^ 2 - 1) * θ)
    (E := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ico (-T) T}) (fun _ ↦ Iff.rfl) hg hsymm
    fun hg_pi hsymm_pi ↦ by
      obtain ⟨G_pi, hs, hbd, hbilin⟩ :=
        Analysis.multivariate_biadditive_stability_box hd hT hθ hg_pi hsymm_pi
      refine ⟨G_pi, hs, fun x hx y hy ↦ hbd x hx y hy, fun hx_c hy_c ↦ hbilin
        (fun i j y hy ↦ by simpa only [equiv_symm_single] using hx_c i j y hy)
        (fun i j x hx ↦ by simpa only [equiv_symm_single] using hy_c i j x hx)⟩

private lemma l1Norm_eq_convex {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x.l1Norm = Convex.l1Norm (WithLp.ofLp x) := rfl

/-- **Multivariate Symmetric Biadditive Stability on the Closed $\ell_1$-Ball in
`EuclideanSpace ℝ (Fin d)`.** -/
theorem multivariate_biadditive_stability_closed_l1Ball {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (hd : 0 < d) {T θ : ℝ}
    (hT : 0 < T) (hθ : 0 ≤ θ) {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → X}
    (hg : IsThetaBiadditiveOn θ {x : EuclideanSpace ℝ (Fin d) | x.l1Norm ≤ T} g)
    (hsymm : IsSymmOn {x : EuclideanSpace ℝ (Fin d) | x.l1Norm ≤ T} g) :
    ∃ G : EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin d) →+ X,
      (∀ x y, G x y = G y x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), x.l1Norm < T →
        ∀ y : EuclideanSpace ℝ (Fin d), y.l1Norm < T →
        ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) ∧
      ((∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun x ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) x₀) →
        (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun y ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) y₀) →
        ∃ G_bilin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] X,
          ∀ x y, G x y = G_bilin x y) ∧
      (ContinuousOn (Function.uncurry g)
          ({x : EuclideanSpace ℝ (Fin d) | x.l1Norm ≤ T} ×ˢ
            {x : EuclideanSpace ℝ (Fin d) | x.l1Norm ≤ T}) →
        ∃ G_bilin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] X,
          (∀ x y, G x y = G_bilin x y) ∧
            ∀ x : EuclideanSpace ℝ (Fin d), x.l1Norm ≤ T →
              ∀ y : EuclideanSpace ℝ (Fin d), y.l1Norm ≤ T →
                ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let g_pi : (Fin d → ℝ) → (Fin d → ℝ) → X := fun x y ↦ g (e.symm x) (e.symm y)
  have hmem : ∀ {x : Fin d → ℝ}, Convex.l1Norm x ≤ T → (e.symm x).l1Norm ≤ T := fun hx ↦ by
    rw [l1Norm_eq_convex]; exact hx
  have hg_pi : IsThetaBiadditiveOn θ {x : Fin d → ℝ | Convex.l1Norm x ≤ T} g_pi :=
    ⟨fun y hy x₁ hx₁ x₂ hx₂ hx₁₂ ↦ by
      simpa only [g_pi, e.symm.map_add] using
        hg.fst (hmem hy) _ (hmem hx₁) _ (hmem hx₂) (hmem hx₁₂),
     fun x hx y₁ hy₁ y₂ hy₂ hy₁₂ ↦ by
      simpa only [g_pi, e.symm.map_add] using
        hg.snd (hmem hx) _ (hmem hy₁) _ (hmem hy₂) (hmem hy₁₂)⟩
  have hsymm_pi : IsSymmOn {x : Fin d → ℝ | Convex.l1Norm x ≤ T} g_pi :=
    fun x hx y hy ↦ hsymm.eq (hmem hx) (hmem hy)
  obtain ⟨G_pi, hsymm_G, hbd, hbilin, hcont_ext⟩ :=
    Analysis.multivariate_biadditive_stability_closed_l1Ball hd hT hθ hg_pi hsymm_pi
  refine ⟨biaddLift G_pi, fun x y ↦ hsymm_G (e x) (e y), fun x hx y hy ↦ ?_,
    fun hx_cont hy_cont ↦ ?_, fun hcont ↦ ?_⟩
  · change ‖g x y - G_pi (e x) (e y)‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ
    simpa only [g_pi, e.symm_apply_apply] using
      hbd (e x) (l1Norm_eq_convex x ▸ hx) (e y) (l1Norm_eq_convex y ▸ hy)
  · obtain ⟨B, hB⟩ := hbilin
      (fun i j y hy ↦ by simpa only [g_pi, e, equiv_symm_single] using hx_cont i j y hy)
      (fun i j x hx ↦ by simpa only [g_pi, e, equiv_symm_single] using hy_cont i j x hx)
    exact ⟨bilinLift B, fun x y ↦ hB (e x) (e y)⟩
  · have hcont_pi : ContinuousOn (Function.uncurry g_pi)
        ({x : Fin d → ℝ | Convex.l1Norm x ≤ T} ×ˢ {x : Fin d → ℝ | Convex.l1Norm x ≤ T}) :=
      hcont.comp (e.symm.continuous.prodMap e.symm.continuous).continuousOn
        fun p hp ↦ ⟨hmem hp.1, hmem hp.2⟩
    obtain ⟨B, hB, hbd_closed⟩ := hcont_ext hcont_pi
    refine ⟨bilinLift B, fun x y ↦ hB (e x) (e y), fun x hx y hy ↦ ?_⟩
    change ‖g x y - G_pi (e x) (e y)‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ
    simpa only [g_pi, e.symm_apply_apply] using
      hbd_closed (e x) (l1Norm_eq_convex x ▸ hx) (e y) (l1Norm_eq_convex y ▸ hy)

/-- **Multivariate Symmetric Biadditive Stability on the Open $\ell_1$-Ball in
`EuclideanSpace ℝ (Fin d)`** (under `[ProperSpace X]`). -/
theorem multivariate_biadditive_stability_l1Ball {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [ProperSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T)
    (hθ : 0 ≤ θ) {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → X}
    (hg : IsThetaBiadditiveOn θ {x : EuclideanSpace ℝ (Fin d) | x.l1Norm < T} g)
    (hsymm : IsSymmOn {x : EuclideanSpace ℝ (Fin d) | x.l1Norm < T} g) :
    ∃ G : EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin d) →+ X,
      (∀ x y, G x y = G y x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), x.l1Norm < T →
        ∀ y : EuclideanSpace ℝ (Fin d), y.l1Norm < T →
        ‖g x y - G x y‖ ≤ (7 * (d : ℝ) ^ 2 - 1) * θ) ∧
      ((∀ i j : Fin d, ∀ y ∈ Set.Ioo (-T) T, ∃ x₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun x ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) x₀) →
        (∀ i j : Fin d, ∀ x ∈ Set.Ioo (-T) T, ∃ y₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun y ↦ g (EuclideanSpace.single i x) (EuclideanSpace.single j y)) y₀) →
        ∃ G_bilin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] X,
          ∀ x y, G x y = G_bilin x y) :=
  euclidean_biadditive_transfer (T := T) (θ := θ) (B := (7 * (d : ℝ) ^ 2 - 1) * θ)
    (E := {x : Fin d → ℝ | Convex.l1Norm x < T})
    (fun x ↦ by simp only [Set.mem_ofPred_eq, l1Norm_eq_convex]; rfl)
    hg hsymm fun hg_pi hsymm_pi ↦ by
      obtain ⟨G_pi, hs, hbd, hbilin⟩ :=
        Analysis.multivariate_biadditive_stability_l1Ball hd hT hθ hg_pi hsymm_pi
      refine ⟨G_pi, hs, fun x hx y hy ↦ hbd x hx y hy, fun hx_c hy_c ↦ hbilin
        (fun i j y hy ↦ by simpa only [equiv_symm_single] using hx_c i j y hy)
        (fun i j x hx ↦ by simpa only [equiv_symm_single] using hy_c i j x hx)⟩

end EuclideanSpace

namespace Analysis

section Witnesses

/-- **Positive Witness for Multivariate Symmetric Biadditive Stability.** The symmetric continuous
map `g x y = (x 0 * y 0 + x 1 * y 1 : ℂ) + ((1 / 3) * sin (x 0) * sin (y 0)) * I` on
`EuclideanSpace ℝ (Fin 2)` is symmetric and `1`-biadditive on `[-1, 1)^2` (in fact globally),
fails exact biadditivity, and is approximated within `(7 * 2 ^ 2 - 1) * 1` by the continuous
`ℝ`-bilinear map `G x y = (x 0 * y 0 + x 1 * y 1 : ℂ)`. -/
theorem multivariate_biadditive_stability_witness :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun x y ↦
      ((x 0 * y 0 + x 1 * y 1 : ℝ) : ℂ) +
        (((1 / 3 : ℝ) * Real.sin (x 0) * Real.sin (y 0) : ℝ) : ℂ) * Complex.I
    let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      (EuclideanSpace.proj 0).smulRight (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
        (EuclideanSpace.proj 1).smulRight (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))
    IsThetaBiadditiveOn 1 {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ico (-1 : ℝ) 1} g ∧
      IsSymmOn {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ico (-1 : ℝ) 1} g ∧
      (¬ IsThetaBiadditiveOn 0 Set.univ g) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, x i ∈ Set.Ico (-1 : ℝ) 1) →
        ∀ y : EuclideanSpace ℝ (Fin 2), (∀ i, y i ∈ Set.Ico (-1 : ℝ) 1) →
          ‖g x y - G x y‖ ≤ (7 * ((2 : ℕ) : ℝ) ^ 2 - 1) * 1) := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun x y ↦
    ((x 0 * y 0 + x 1 * y 1 : ℝ) : ℂ) +
      (((1 / 3 : ℝ) * Real.sin (x 0) * Real.sin (y 0) : ℝ) : ℂ) * Complex.I
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (EuclideanSpace.proj 0).smulRight (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
      (EuclideanSpace.proj 1).smulRight (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))
  have hsin_tri : ∀ a b : ℝ, |Real.sin (a + b) - Real.sin a - Real.sin b| ≤ 3 := fun a b ↦ by
    have h1 := abs_sub (Real.sin (a + b) - Real.sin a) (Real.sin b)
    have h2 := abs_sub (Real.sin (a + b)) (Real.sin a)
    linarith [Real.abs_sin_le_one (a + b), Real.abs_sin_le_one a, Real.abs_sin_le_one b]
  refine ⟨⟨fun y _ x₁ _ x₂ _ _ ↦ ?_, fun x _ y₁ _ y₂ _ _ ↦ ?_⟩, fun x _ y _ ↦ ?_, ?_,
      fun x _ y _ ↦ ?_⟩
  · have hdiff : g (x₁ + x₂) y - g x₁ y - g x₂ y = (((1 / 3 : ℝ) *
        (Real.sin (x₁ 0 + x₂ 0) - Real.sin (x₁ 0) - Real.sin (x₂ 0)) *
        Real.sin (y 0) : ℝ) : ℂ) * Complex.I := by simp only [g, PiLp.add_apply]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    nlinarith [hsin_tri (x₁ 0) (x₂ 0), Real.abs_sin_le_one (y 0),
      abs_nonneg (Real.sin (x₁ 0 + x₂ 0) - Real.sin (x₁ 0) - Real.sin (x₂ 0)),
      abs_nonneg (Real.sin (y 0))]
  · have hdiff : g x (y₁ + y₂) - g x y₁ - g x y₂ = (((1 / 3 : ℝ) * Real.sin (x 0) *
        (Real.sin (y₁ 0 + y₂ 0) - Real.sin (y₁ 0) - Real.sin (y₂ 0)) : ℝ) : ℂ) *
        Complex.I := by simp only [g, PiLp.add_apply]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    nlinarith [Real.abs_sin_le_one (x 0), hsin_tri (y₁ 0) (y₂ 0),
      abs_nonneg (Real.sin (x 0)),
      abs_nonneg (Real.sin (y₁ 0 + y₂ 0) - Real.sin (y₁ 0) - Real.sin (y₂ 0))]
  · simp only; push_cast; ring
  · intro h0
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.pi / 2)
    have h := h0.fst (Set.mem_univ p) p (Set.mem_univ p) p (Set.mem_univ p) (Set.mem_univ _)
    have hdiff : g (p + p) p - g p p - g p p = ((-(2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I := by
      simp only [g, p, PiLp.add_apply, PiLp.single_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        add_zero, mul_zero, show Real.sin (Real.pi / 2 + Real.pi / 2) = 0 from by
          rw [add_halves, Real.sin_pi], Real.sin_pi_div_two]
      push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    norm_num at h
  · have hG : (G x y : ℂ) = ((x 0 * y 0 + x 1 * y 1 : ℝ) : ℂ) := by
      simp only [G, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, EuclideanSpace.coe_proj,
        Complex.real_smul]
      push_cast; ring
    have hdiff : g x y - G x y = (((1 / 3 : ℝ) * Real.sin (x 0) * Real.sin (y 0) : ℝ) : ℂ) *
        Complex.I := by rw [hG]; simp only [g]; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    nlinarith [Real.abs_sin_le_one (x 0), Real.abs_sin_le_one (y 0),
      abs_nonneg (Real.sin (x 0)), abs_nonneg (Real.sin (y 0))]

/-- **Dimension-Positivity Sharpness Witness (`d = 0`).** At dimension `d = 0`, the zero map
is symmetric and `1`-biadditive on `[-1, 1)^0`, yet no biadditive map can satisfy
`‖g x y - G x y‖ ≤ (7 * 0 ^ 2 - 1) * 1 = -1`. Hence `0 < d` is sharp. -/
theorem not_multivariate_biadditive_bound_zero_dim :
    IsThetaBiadditiveOn 1 {x : Fin 0 → ℝ | ∀ i, x i ∈ Set.Ico (-1 : ℝ) 1}
        (fun _ _ ↦ (0 : ℝ)) ∧
      IsSymmOn {x : Fin 0 → ℝ | ∀ i, x i ∈ Set.Ico (-1 : ℝ) 1} (fun _ _ ↦ (0 : ℝ)) ∧
      ¬ ∃ G : (Fin 0 → ℝ) →+ (Fin 0 → ℝ) →+ ℝ,
        ∀ x : Fin 0 → ℝ, (∀ i, x i ∈ Set.Ico (-1 : ℝ) 1) →
          ∀ y : Fin 0 → ℝ, (∀ i, y i ∈ Set.Ico (-1 : ℝ) 1) →
            ‖(0 : ℝ) - G x y‖ ≤ (7 * ((0 : ℕ) : ℝ) ^ 2 - 1) * 1 := by
  refine ⟨⟨fun _ _ _ _ _ _ _ ↦ by norm_num, fun _ _ _ _ _ _ _ ↦ by norm_num⟩,
    fun _ _ _ _ ↦ rfl, ?_⟩
  rintro ⟨G, hG⟩; have h0 := hG 0 (fun i ↦ Fin.elim0 i) 0 (fun i ↦ Fin.elim0 i); norm_num at h0

/-- **Symmetry-Hypothesis Sharpness Witness.** The bilinear map `g x y = x 0 * y 1` on
`Fin 2 → ℝ` is `0`-biadditive on `[-1, 1)^2`, yet fails symmetry and admits no symmetric
approximation `G` within `(7 * 2 ^ 2 - 1) * 0 = 0`. -/
theorem exists_nonSymm_biadditive_not_symm :
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y ↦ x 0 * y 1
    IsThetaBiadditiveOn 0 {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ico (-1 : ℝ) 1} g ∧
      ¬ ∃ G : (Fin 2 → ℝ) →+ (Fin 2 → ℝ) →+ ℝ,
        (∀ x y, G x y = G y x) ∧
        ∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Ico (-1 : ℝ) 1) →
          ∀ y : Fin 2 → ℝ, (∀ i, y i ∈ Set.Ico (-1 : ℝ) 1) →
            ‖g x y - G x y‖ ≤ (7 * ((2 : ℕ) : ℝ) ^ 2 - 1) * 0 := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y ↦ x 0 * y 1
  refine ⟨⟨fun y _ x₁ _ x₂ _ _ ↦ by simp [add_mul], fun x _ y₁ _ y₂ _ _ ↦ by simp [mul_add]⟩, ?_⟩
  rintro ⟨G, hsymm, hbd⟩
  let u : Fin 2 → ℝ := Pi.single 0 (1 / 2)
  let v : Fin 2 → ℝ := Pi.single 1 (1 / 2)
  have hu : ∀ i, u i ∈ Set.Ico (-1 : ℝ) 1 := fun i ↦ by fin_cases i <;> simp [u]; norm_num
  have hv : ∀ i, v i ∈ Set.Ico (-1 : ℝ) 1 := fun i ↦ by fin_cases i <;> simp [v]; norm_num
  have huv := hbd u hu v hv; have hvu := hbd v hv u hu; norm_num at huv hvu
  have heq : g u v = g v u := by
    rw [← show G u v = g u v from by linarith [sub_eq_zero.mp huv],
      ← show G v u = g v u from by linarith [sub_eq_zero.mp hvu], hsymm u v]
  simp [g, u, v] at heq

/-- **Continuity-Point Sharpness Witness for Biadditive Stability.** For every `d > 0` and
`T > 0`, there exists a symmetric `0`-biadditive map `g : (Fin d → ℝ) → (Fin d → ℝ) → ℝ` that is
not within any finite bound of any continuous `ℝ`-bilinear map on either `[-T, T)^d` or the open
$\ell_1$-ball `{x | Convex.l1Norm x < T}`. -/
theorem exists_zero_biadditive_not_bdd_from_continuousBilinear {d : ℕ} (hd : 0 < d) {T : ℝ}
    (hT : 0 < T) :
    ∃ g : (Fin d → ℝ) → (Fin d → ℝ) → ℝ,
      IsThetaBiadditiveOn 0 Set.univ g ∧
      IsSymmOn Set.univ g ∧
      (∀ B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ, ∀ M : ℝ,
        ¬ ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Ico (-T) T) →
          ∀ y : Fin d → ℝ, (∀ i, y i ∈ Set.Ico (-T) T) → ‖g x y - B x y‖ ≤ M) ∧
      (∀ B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ, ∀ M : ℝ,
        ¬ ∀ x : Fin d → ℝ, Convex.l1Norm x < T →
          ∀ y : Fin d → ℝ, Convex.l1Norm y < T → ‖g x y - B x y‖ ≤ M) := by
  obtain ⟨f, hf1, hfsqrt⟩ := Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  let idx₀ : Fin d := ⟨0, hd⟩
  let g : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y ↦ f (x idx₀) * f (y idx₀)
  have hg0 : IsThetaBiadditiveOn 0 Set.univ g :=
    ⟨fun y _ x₁ _ x₂ _ _ ↦ by simp [g, map_add, add_mul],
     fun x _ y₁ _ y₂ _ _ ↦ by simp [g, map_add, mul_add]⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (√2 / T)
  let k : ℕ := max m 1
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  let s₀ : ℝ := √2 / (k : ℝ)
  have hs₀_pos : 0 < s₀ := div_pos (by positivity) hkR_pos
  have hs₀_lt : s₀ < T := (div_lt_iff₀ hkR_pos).mpr
    (((div_lt_iff₀ hT).mp (hm.trans_le (by exact_mod_cast le_max_left m 1))).trans_eq
      (mul_comm _ _))
  let y₀ : Fin d → ℝ := Pi.single idx₀ s₀
  have hfy₀ : f s₀ = 1 / (k : ℝ) := eq_one_div_of_mul_eq_one_right <| by
    rw [← nsmul_eq_mul, ← map_nsmul f k s₀, nsmul_eq_mul,
      show (k : ℝ) * s₀ = √2 from by dsimp [s₀]; rw [mul_div_cancel₀ _ hkR_pos.ne'], hfsqrt]
  have hno_bilin : ∀ B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ, ∀ M : ℝ,
      (∀ t ∈ Set.Ioo (-T) T, ‖g (Pi.single idx₀ t) y₀ - B (Pi.single idx₀ t) y₀‖ ≤ M) →
        False := fun B M hM ↦ by
    let c : ℝ := B (Pi.single idx₀ 1) y₀
    let φ : ℝ →+ ℝ :=
      { toFun := fun t ↦ (1 / (k : ℝ)) * f t - t * c
        map_zero' := by simp [map_zero]
        map_add' := fun a b ↦ by simp only [map_add, mul_add, add_mul]; ring }
    have hbdd : ∀ t ∈ Set.Ioo (-T) T, φ t ≤ M := fun t ht ↦ by
      have hsingle_smul : Pi.single (M := fun _ : Fin d ↦ ℝ) idx₀ t =
          t • Pi.single (M := fun _ : Fin d ↦ ℝ) idx₀ 1 := by
        ext j; rcases eq_or_ne j idx₀ with rfl | hj <;> [simp; simp [Pi.single_eq_of_ne hj]]
      have hBeq : B (Pi.single idx₀ t) y₀ = t * c := by
        rw [hsingle_smul, B.map_smul, smul_apply, smul_eq_mul]
      have hgeq : g (Pi.single idx₀ t) y₀ = (1 / (k : ℝ)) * f t := by simp [g, y₀, hfy₀, mul_comm]
      exact (le_abs_self _).trans <| by
        simpa only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hgeq, hBeq, Real.norm_eq_abs] using
          hM t ht
    have hsqrt := Real.eq_mul_one_of_bddAbove_Ioo (by linarith : -T < T) hbdd (√2)
    have h1 : φ 1 = -c := by simp [φ, hf1]
    have h2 : φ (√2) = 1 / (k : ℝ) - √2 * c := by simp [φ, hfsqrt]
    rw [h1, h2] at hsqrt; exact one_div_ne_zero hkR_pos.ne' (by linarith)
  refine ⟨g, hg0, fun x _ y _ ↦ mul_comm _ _,
    fun B M hM ↦ hno_bilin B M fun t ht ↦ hM _ (fun j ↦ ?_) y₀ (fun j ↦ ?_),
    fun B M hM ↦ hno_bilin B M fun t ht ↦ hM _ ?_ y₀ ?_⟩
  · rcases eq_or_ne j idx₀ with rfl | hj
    · exact ⟨ht.1.le, ht.2⟩
    · rw [Pi.single_eq_of_ne hj]; exact ⟨by linarith, hT⟩
  · rcases eq_or_ne j idx₀ with rfl | hj
    · simp only [y₀, Pi.single_eq_same]; exact ⟨by linarith [hs₀_pos], hs₀_lt⟩
    · simp only [y₀, Pi.single_eq_of_ne hj]; exact ⟨by linarith, hT⟩
  · rw [l1Norm_single]; exact abs_lt.mpr ht
  · dsimp [y₀]; rw [l1Norm_single, abs_of_pos hs₀_pos]; exact hs₀_lt

end Witnesses

end Analysis
