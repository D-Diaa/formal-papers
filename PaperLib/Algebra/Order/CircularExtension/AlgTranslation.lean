module

public import PaperLib.Algebra.Order.CircularExtension.Basic
public import PaperLib.Algebra.Order.DynamicalOrderIso
public import PaperLib.Dynamics.Circle.TranslationQuasimorphism

import Mathlib.Topology.Order.IntermediateValue

/-!
# Algebraic Translation and Rotation Numbers, Conjugacy to Shift, and Induced Left Orders

This file develops the algebraic--dynamical correspondence for left-ordered groups with a central
positive cofinal element, conjugacy of fixed-point-free homeomorphisms of `ℝ` to integer shift,
and representation-induced left orderings:

1. **Algebraic translation and rotation numbers**: given a central positive cofinal element `z` in a
   left-ordered group `G`, homogenizing `Group.cofinalFloor z` yields the conjugation-invariant
   homogeneous quasimorphism `Group.algTranslationNumber z : G → ℝ`. Passing modulo `ℤ` defines
   `Order.Circular.algRotationNumber f : G → ℝ` for an inhomogeneous circular ordering `f`.
2. **Conjugacy of fixed-point-free real actions and stabilizer-order criterion**: any
   fixed-point-free `f : ℝ ≃o ℝ` is conjugate (up to orientation reversal) to unit translation
   `OrderIso.addRight 1`, lifting centralizer actions into `Units CircleDeg1Lift`. Moreover, any
   action `G →* (ℝ ≃o ℝ)` without a global fixed point acts fixed-point-freely via every
   universally cofinal element.
3. **Representation-induced left orders**: lifting a faithful representation
   `ρ : G →* Units CircleDeg1Lift` produces a lexicographic left ordering `Group.repLeftOrder`
   whose algebraic translation number coincides with `CircleDeg1Lift.unitTranslationNumber ∘ ρ`.

## Main declarations

- `Group.algTranslationNumber`, `Group.algTranslationNumber_tendsto`,
  `Group.algTranslationNumber_zpow_mul`, `Group.algTranslationNumber_conj`,
  `Group.algTranslationNumber_bounds_of_zpow_le_lt`,
  `Group.algTranslationNumber_eq_of_mulEquiv_orderIso`.
- `Order.Circular.algRotationNumber`, `Order.Circular.algRotationNumber_eq_int_fract_any`,
  `Order.Circular.algRotationNumber_conj`.
- `OrderIso.exists_conj_addRight_one_of_forall_lt`,
  `OrderIso.exists_lift_circleDeg1Lift_of_mem_center`,
  `OrderIso.forall_ne_of_no_global_fixed_point_of_cofinal`.
- `Group.repLeftOrder`, `Group.mulLeftMono_repLeftOrder`,
  `Group.unitTranslationNumber_eq_algTranslationNumber_of_rep`.
-/

@[expose] public section

open Filter Function
open scoped Topology

/-! ### Algebraic translation and rotation numbers -/

namespace Group

section AlgTranslationNumber

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]

/-- The **algebraic translation number** of `g : G` relative to `z : G` in a linearly ordered
group `G`, defined as the homogenization of `Group.cofinalFloor z`. -/
noncomputable def algTranslationNumber (z g : G) : ℝ :=
  homogenizeQuasimorphism (fun x : G ↦ (cofinalFloor z x : ℝ)) g

/-- Definitional unfolding of `Group.algTranslationNumber`. -/
theorem algTranslationNumber_def (z g : G) :
    algTranslationNumber z g =
      homogenizeQuasimorphism (fun x : G ↦ (cofinalFloor z x : ℝ)) g := rfl

private lemma cofinalFloor_one_uncond (z : G) : cofinalFloor z 1 = 0 := by
  by_cases h : 1 < z ∧ IsCofinal z
  · exact cofinalFloor_one h.1 h.2
  · simp [cofinalFloor_def, h]

/-- The algebraic translation number of `1` is `0`. -/
@[simp, grind =] theorem algTranslationNumber_one (z : G) :
    algTranslationNumber z 1 = 0 := by
  rw [algTranslationNumber_def]
  by_cases hq : IsQuasimorphism (fun x : G ↦ (cofinalFloor z x : ℝ))
  · refine tendsto_nhds_unique (hq.tendsto_homogenizeQuasimorphism 1) ?_
    have hconst : (fun n : ℕ ↦ ((cofinalFloor z ((1 : G) ^ n) : ℤ) : ℝ) / (n : ℝ)) =
        fun _ ↦ 0 := funext fun n ↦ by
      rw [one_pow, cofinalFloor_one_uncond, Int.cast_zero, zero_div]
    rw [hconst]; exact tendsto_const_nhds
  · rw [homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism hq]

/-- For a central positive cofinal element `z`, `g ↦ (cofinalFloor z g : ℝ)` is a
`1`-quasimorphism. -/
theorem isQuasimorphismWith_cofinalFloor {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) : IsQuasimorphismWith 1 (fun x : G ↦ (cofinalFloor z x : ℝ)) := by
  refine ⟨zero_le_one, fun g h ↦ ?_⟩
  rcases cofinalFloor_mul_sub_eq_zero_or_one hz hz1 hzc g h with h0 | h1
  · have hr : (cofinalFloor z (g * h) : ℝ) - (cofinalFloor z g : ℝ) -
        (cofinalFloor z h : ℝ) = 0 := by exact_mod_cast h0
    rw [hr, abs_zero]; exact zero_le_one
  · have hr : (cofinalFloor z (g * h) : ℝ) - (cofinalFloor z g : ℝ) -
        (cofinalFloor z h : ℝ) = 1 := by exact_mod_cast h1
    rw [hr, abs_one]

/-- For a central positive cofinal element `z`, `g ↦ (cofinalFloor z g : ℝ)` is a
quasimorphism. -/
theorem isQuasimorphism_cofinalFloor {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) : IsQuasimorphism (fun x : G ↦ (cofinalFloor z x : ℝ)) :=
  (isQuasimorphismWith_cofinalFloor hz hz1 hzc).isQuasimorphism

/-- For a central positive cofinal element `z`, `algTranslationNumber z` is a homogeneous
quasimorphism on `G`. -/
theorem isHomogeneousQuasimorphism_algTranslationNumber {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) : IsHomogeneousQuasimorphism (algTranslationNumber z) :=
  (isQuasimorphism_cofinalFloor hz hz1 hzc).isHomogeneousQuasimorphism_homogenizeQuasimorphism

/-- Limit formula: `[g ^ n]_< / n → algTranslationNumber z g` as `n → ∞`. -/
theorem algTranslationNumber_tendsto {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (g : G) :
    Tendsto (fun n : ℕ ↦ (cofinalFloor z (g ^ n) : ℝ) / (n : ℝ)) atTop
      (𝓝 (algTranslationNumber z g)) :=
  (isQuasimorphism_cofinalFloor hz hz1 hzc).tendsto_homogenizeQuasimorphism g

/-- Uniform floor approximation: `|algTranslationNumber z g - cofinalFloor z g| ≤ 1`. -/
theorem abs_algTranslationNumber_sub_cofinalFloor_le {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) (g : G) :
    |algTranslationNumber z g - (cofinalFloor z g : ℝ)| ≤ 1 :=
  ((isQuasimorphism_cofinalFloor hz hz1 hzc).abs_homogenizeQuasimorphism_sub_le g).trans
    (((isQuasimorphism_cofinalFloor hz hz1 hzc).quasimorphismDefect_le_iff zero_le_one).mpr
      (isQuasimorphismWith_cofinalFloor hz hz1 hzc))

/-- Algebraic translation number on integer powers of `z`: `algTranslationNumber z (z ^ k) = k`. -/
@[simp, grind =] theorem algTranslationNumber_zpow {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) (k : ℤ) :
    algTranslationNumber z (z ^ k) = (k : ℝ) := by
  refine tendsto_nhds_unique (algTranslationNumber_tendsto hz hz1 hzc (z ^ k)) ?_
  have hev : (fun n : ℕ ↦ (cofinalFloor z ((z ^ k) ^ n) : ℝ) / (n : ℝ)) =ᶠ[atTop]
      fun _ ↦ (k : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp only
      rw [← zpow_natCast, ← zpow_mul, cofinalFloor_zpow hz1 hzc]
      push_cast
      exact mul_div_cancel_right₀ (k : ℝ) (Nat.cast_ne_zero.mpr hn.ne')
  exact tendsto_const_nhds.congr' hev.symm

/-- Normalization on the cofinal generator: `algTranslationNumber z z = 1`. -/
@[simp, grind =] theorem algTranslationNumber_self {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) : algTranslationNumber z z = 1 := by
  simpa using algTranslationNumber_zpow hz hz1 hzc 1

/-- Natural-power homogeneity: `algTranslationNumber z (g ^ m) = m * algTranslationNumber z g`. -/
theorem algTranslationNumber_pow {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (g : G) (m : ℕ) :
    algTranslationNumber z (g ^ m) = (m : ℝ) * algTranslationNumber z g :=
  (isHomogeneousQuasimorphism_algTranslationNumber hz hz1 hzc).2.map_pow g m

/-- Integer-power homogeneity: `algTranslationNumber z (g ^ k) = k * algTranslationNumber z g`. -/
theorem algTranslationNumber_zpow_arg {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (g : G) (k : ℤ) :
    algTranslationNumber z (g ^ k) = (k : ℝ) * algTranslationNumber z g :=
  (isHomogeneousQuasimorphism_algTranslationNumber hz hz1 hzc).2 g k

/-- Inversion formula: `algTranslationNumber z g⁻¹ = -algTranslationNumber z g`. -/
@[simp, grind =] theorem algTranslationNumber_inv {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) (g : G) :
    algTranslationNumber z g⁻¹ = -algTranslationNumber z g :=
  (isHomogeneousQuasimorphism_algTranslationNumber hz hz1 hzc).2.map_inv g

/-- Additivity of `algTranslationNumber z` on commuting elements. -/
theorem algTranslationNumber_mul_of_commute {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) {x y : G} (hxy : Commute x y) :
    algTranslationNumber z (x * y) = algTranslationNumber z x + algTranslationNumber z y :=
  (isHomogeneousQuasimorphism_algTranslationNumber hz hz1 hzc).map_mul_of_commute hxy

/-- Left translation equivariance:
`algTranslationNumber z (z ^ k * g) = k + algTranslationNumber z g`. -/
@[simp, grind =] theorem algTranslationNumber_zpow_mul {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) (k : ℤ) (g : G) :
    algTranslationNumber z (z ^ k * g) = (k : ℝ) + algTranslationNumber z g := by
  have hcomm : Commute (z ^ k) g :=
    (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center G) hz k) g).symm
  rw [algTranslationNumber_mul_of_commute hz hz1 hzc hcomm, algTranslationNumber_zpow hz hz1 hzc]

/-- Right translation equivariance:
`algTranslationNumber z (g * z ^ k) = algTranslationNumber z g + k`. -/
@[simp, grind =] theorem algTranslationNumber_mul_zpow {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) (g : G) (k : ℤ) :
    algTranslationNumber z (g * z ^ k) = algTranslationNumber z g + (k : ℝ) := by
  rw [Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center G) hz k) g,
    algTranslationNumber_zpow_mul hz hz1 hzc, add_comm]

/-- **Conjugacy Invariance of Algebraic Translation Number**:
`algTranslationNumber z (h * g * h⁻¹) = algTranslationNumber z g`. -/
theorem algTranslationNumber_conj {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (h g : G) :
    algTranslationNumber z (h * g * h⁻¹) = algTranslationNumber z g :=
  (isHomogeneousQuasimorphism_algTranslationNumber hz hz1 hzc).map_conj h g

private lemma zpow_mul_nat_le_pow {z : G} (hz : z ∈ Subgroup.center G) {g : G} {k : ℤ}
    (h : z ^ k ≤ g) (n : ℕ) : z ^ ((n : ℤ) * k) ≤ g ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc z ^ (((m + 1 : ℕ) : ℤ) * k) = z ^ k * z ^ ((m : ℤ) * k) := by
          rw [← zpow_add]; congr 1; push_cast; ring
      _ ≤ z ^ k * g ^ m := (mul_le_mul_iff_left _).mpr ih
      _ = g ^ m * z ^ k :=
          (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center G) hz k) (g ^ m)).symm
      _ ≤ g ^ m * g := (mul_le_mul_iff_left _).mpr h
      _ = g ^ (m + 1) := (pow_succ g m).symm

private lemma pow_le_zpow_mul_nat {z : G} (hz : z ∈ Subgroup.center G) {g : G} {l : ℤ}
    (h : g ≤ z ^ l) (n : ℕ) : g ^ n ≤ z ^ ((n : ℤ) * l) := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc g ^ (m + 1) = g ^ m * g := pow_succ g m
      _ ≤ g ^ m * z ^ l := (mul_le_mul_iff_left _).mpr h
      _ = z ^ l * g ^ m :=
          Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center G) hz l) (g ^ m)
      _ ≤ z ^ l * z ^ ((m : ℤ) * l) := (mul_le_mul_iff_left _).mpr ih
      _ = z ^ (((m + 1 : ℕ) : ℤ) * l) := by rw [← zpow_add]; congr 1; push_cast; ring

/-- If `z ^ k ≤ g`, then `k ≤ algTranslationNumber z g`. -/
theorem le_algTranslationNumber_of_zpow_le {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) {g : G} {k : ℤ} (h : z ^ k ≤ g) :
    (k : ℝ) ≤ algTranslationNumber z g := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (algTranslationNumber_tendsto hz hz1 hzc g)
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hfl : (n : ℤ) * k ≤ cofinalFloor z (g ^ n) := by
    have h0 := cofinalFloor_mono hz1 hzc (zpow_mul_nat_le_pow hz h n)
    rwa [cofinalFloor_zpow hz1 hzc] at h0
  have hflR : (n : ℝ) * (k : ℝ) ≤ (cofinalFloor z (g ^ n) : ℝ) := by exact_mod_cast hfl
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)

/-- If `g ≤ z ^ l`, then `algTranslationNumber z g ≤ l`. -/
theorem algTranslationNumber_le_of_le_zpow {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) {g : G} {l : ℤ} (h : g ≤ z ^ l) :
    algTranslationNumber z g ≤ (l : ℝ) := by
  refine le_of_tendsto_of_tendsto (algTranslationNumber_tendsto hz hz1 hzc g) tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hfl : cofinalFloor z (g ^ n) ≤ (n : ℤ) * l := by
    have h0 := cofinalFloor_mono hz1 hzc (pow_le_zpow_mul_nat hz h n)
    rwa [cofinalFloor_zpow hz1 hzc] at h0
  have hflR : (cofinalFloor z (g ^ n) : ℝ) ≤ (n : ℝ) * (l : ℝ) := by exact_mod_cast hfl
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)

/-- Lower rational bound: if `0 < m` and `z ^ k ≤ g ^ m`, then
`k / m ≤ algTranslationNumber z g`. -/
theorem div_le_algTranslationNumber_of_zpow_le_pow {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) {g : G} {k : ℤ} {m : ℕ} (hm : 0 < m)
    (h : z ^ k ≤ g ^ m) : (k : ℝ) / (m : ℝ) ≤ algTranslationNumber z g := by
  have hle := le_algTranslationNumber_of_zpow_le hz hz1 hzc h
  rw [algTranslationNumber_pow hz hz1 hzc] at hle
  exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by linarith)

/-- Upper rational bound: if `0 < m` and `g ^ m ≤ z ^ l`, then
`algTranslationNumber z g ≤ l / m`. -/
theorem algTranslationNumber_le_div_of_pow_le_zpow {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) {g : G} {l : ℤ} {m : ℕ} (hm : 0 < m)
    (h : g ^ m ≤ z ^ l) : algTranslationNumber z g ≤ (l : ℝ) / (m : ℝ) := by
  have hle := algTranslationNumber_le_of_le_zpow hz hz1 hzc h
  rw [algTranslationNumber_pow hz hz1 hzc] at hle
  exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr (by linarith)

/-- Two-sided rational interval bound: if `0 < m` and `z ^ k ≤ g ^ m < z ^ l`, then
`k / m ≤ algTranslationNumber z g ≤ l / m`. -/
theorem algTranslationNumber_bounds_of_zpow_le_lt {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) {g : G} {k l : ℤ} {m : ℕ} (hm : 0 < m)
    (hk : z ^ k ≤ g ^ m) (hl : g ^ m < z ^ l) :
    (k : ℝ) / (m : ℝ) ≤ algTranslationNumber z g ∧
      algTranslationNumber z g ≤ (l : ℝ) / (m : ℝ) :=
  ⟨div_le_algTranslationNumber_of_zpow_le_pow hz hz1 hzc hm hk,
    algTranslationNumber_le_div_of_pow_le_zpow hz hz1 hzc hm hl.le⟩

/-- **Isomorphism Invariance of Algebraic Translation Number**: an order-preserving group
isomorphism `e : G ≃* H` preserves `algTranslationNumber`. -/
theorem algTranslationNumber_eq_of_mulEquiv_orderIso {H : Type*} [Group H] [LinearOrder H]
    [MulLeftMono H] (e : G ≃* H) (he : ∀ a b : G, a ≤ b ↔ e a ≤ e b) (z g : G) :
    algTranslationNumber (e z) (e g) = algTranslationNumber z g := by
  have he_lt : ∀ a b : G, a < b ↔ e a < e b := fun a b ↦ by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, he a b, he b a]
  have hfl : ∀ x : G, cofinalFloor (e z) (e x) = cofinalFloor z x := fun x ↦ by
    by_cases h1 : 1 < z ∧ IsCofinal z
    · have h2 : 1 < e z ∧ IsCofinal (e z) := by
        refine ⟨by simpa only [map_one] using (he_lt 1 z).mp h1.1, fun y ↦ ?_⟩
        obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, ha, hb⟩ := h1.2 (e.symm y)
        exact ⟨e (z ^ a), ⟨a, (map_zpow e z a).symm⟩, e (z ^ b), ⟨b, (map_zpow e z b).symm⟩,
          ⟨by simpa using (he_lt (z ^ a) (e.symm y)).mp ha,
            by simpa using (he_lt (e.symm y) (z ^ b)).mp hb⟩⟩
      refine (cofinalFloor_eq_iff h2.1 h2.2).mpr ⟨?_, ?_⟩
      · rw [← map_zpow, ← he]; exact zpow_cofinalFloor_le h1.1 h1.2 x
      · rw [← map_zpow, ← he_lt]; exact lt_zpow_cofinalFloor_add_one h1.1 h1.2 x
    · have h2 : ¬ (1 < e z ∧ IsCofinal (e z)) := fun h ↦ h1 ⟨by
        have h1ez : e 1 < e z := by simpa only [map_one] using h.1
        exact (he_lt 1 z).mpr h1ez, fun a ↦ by
        obtain ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, hm, hn⟩ := h.2 (e a)
        exact ⟨z ^ m, ⟨m, rfl⟩, z ^ n, ⟨n, rfl⟩,
          (he_lt _ _).mpr (by simpa [map_zpow] using hm),
          (he_lt _ _).mpr (by simpa [map_zpow] using hn)⟩⟩
      simp [cofinalFloor_def, h1, h2]
  have hqm : IsQuasimorphism (fun x : G ↦ (cofinalFloor z x : ℝ)) ↔
      IsQuasimorphism (fun y : H ↦ (cofinalFloor (e z) y : ℝ)) :=
    ⟨fun ⟨D, hD0, hD⟩ ↦ ⟨D, hD0, fun y₁ y₂ ↦ by
        have h := hD (e.symm y₁) (e.symm y₂)
        dsimp only at h ⊢
        rwa [← map_mul, ← hfl (e.symm (y₁ * y₂)), e.apply_symm_apply, ← hfl (e.symm y₁),
          e.apply_symm_apply, ← hfl (e.symm y₂), e.apply_symm_apply] at h⟩,
      fun ⟨D, hD0, hD⟩ ↦ ⟨D, hD0, fun x₁ x₂ ↦ by
        have h := hD (e x₁) (e x₂); dsimp only at h ⊢; rwa [← map_mul, hfl, hfl, hfl] at h⟩⟩
  by_cases q1 : IsQuasimorphism (fun x : G ↦ (cofinalFloor z x : ℝ))
  · refine tendsto_nhds_unique ((hqm.mp q1).tendsto_homogenizeQuasimorphism (e g)) ?_
    have h1 := q1.tendsto_homogenizeQuasimorphism g
    change Tendsto (fun n : ℕ ↦ (cofinalFloor z (g ^ n) : ℝ) / (n : ℝ)) atTop
      (𝓝 (algTranslationNumber z g)) at h1
    simpa only [← map_pow, hfl] using h1
  · have q2 : ¬ IsQuasimorphism (fun y : H ↦ (cofinalFloor (e z) y : ℝ)) := fun h ↦ q1 (hqm.mpr h)
    rw [algTranslationNumber_def, algTranslationNumber_def,
      homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism q2,
      homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism q1]

end AlgTranslationNumber

end Group

namespace Order.Circular

section AlgRotationNumber

variable {G : Type*} [Group G]

/-- The **algebraic rotation number** of `g : G` with respect to an inhomogeneous circular ordering
`f : G → G → ℤ`, valued in `[0, 1)`. -/
noncomputable def algRotationNumber (f : G → G → ℤ) [hf : IsInhomCircularOrder f] (g : G) : ℝ :=
  Int.fract (Group.algTranslationNumber (CircularExtension.centralGen f) ⟨0, g⟩)

/-- Definitional unfolding of `Order.Circular.algRotationNumber`. -/
theorem algRotationNumber_def (f : G → G → ℤ) [hf : IsInhomCircularOrder f] (g : G) :
    algRotationNumber f g =
      Int.fract (Group.algTranslationNumber (CircularExtension.centralGen f) ⟨0, g⟩) := rfl

/-- Nonnegativity of `algRotationNumber`. -/
theorem algRotationNumber_nonneg (f : G → G → ℤ) [hf : IsInhomCircularOrder f] (g : G) :
    0 ≤ algRotationNumber f g := Int.fract_nonneg _

/-- Strict upper bound `algRotationNumber f g < 1`. -/
theorem algRotationNumber_lt_one (f : G → G → ℤ) [hf : IsInhomCircularOrder f] (g : G) :
    algRotationNumber f g < 1 := Int.fract_lt_one _

/-- `algRotationNumber f g` lies in `[0, 1)`. -/
theorem algRotationNumber_mem_Ico (f : G → G → ℤ) [hf : IsInhomCircularOrder f] (g : G) :
    algRotationNumber f g ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨algRotationNumber_nonneg f g, algRotationNumber_lt_one f g⟩

/-- The algebraic rotation number of `1` is `0`. -/
@[simp, grind =] theorem algRotationNumber_one (f : G → G → ℤ) [hf : IsInhomCircularOrder f] :
    algRotationNumber f 1 = 0 := by
  change Int.fract (Group.algTranslationNumber (CircularExtension.centralGen f) 1) = 0
  rw [Group.algTranslationNumber_one, Int.fract_zero]

/-- Independence of lift level:
`algRotationNumber f g = Int.fract (algTranslationNumber z_f ⟨k, g⟩)` for every `k : ℤ`. -/
theorem algRotationNumber_eq_int_fract_any {f : G → G → ℤ} [hf : IsInhomCircularOrder f]
    (k : ℤ) (g : G) :
    algRotationNumber f g =
      Int.fract (Group.algTranslationNumber (CircularExtension.centralGen f) ⟨k, g⟩) := by
  have hmul : (⟨k, g⟩ : CircularExtension f) = (CircularExtension.centralGen f) ^ k * ⟨0, g⟩ := by
    rw [CircularExtension.centralGen_zpow]; ext <;> simp [hf.one_left]
  rw [hmul, Group.algTranslationNumber_zpow_mul CircularExtension.centralGen_mem_center
    CircularExtension.one_lt_centralGen CircularExtension.isCofinal_centralGen,
    add_comm, Int.fract_add_intCast, algRotationNumber_def]

/-- **Conjugacy Invariance of Algebraic Rotation Number**:
`algRotationNumber f (h * g * h⁻¹) = algRotationNumber f g`. -/
theorem algRotationNumber_conj {f : G → G → ℤ} [hf : IsInhomCircularOrder f] (h g : G) :
    algRotationNumber f (h * g * h⁻¹) = algRotationNumber f g := by
  let p : CircularExtension f := ⟨0, h⟩ * ⟨0, g⟩ * ⟨0, h⟩⁻¹
  have hp_eq : p = ⟨p.z, h * g * h⁻¹⟩ := CircularExtension.ext rfl rfl
  rw [algRotationNumber_eq_int_fract_any p.z (h * g * h⁻¹), ← hp_eq,
    Group.algTranslationNumber_conj CircularExtension.centralGen_mem_center
      CircularExtension.one_lt_centralGen CircularExtension.isCofinal_centralGen ⟨0, h⟩ ⟨0, g⟩,
    algRotationNumber_def]

end AlgRotationNumber

end Order.Circular

/-! ### Conjugacy of fixed-point-free real actions and stabilizer-order criterion -/

namespace OrderIso

section ConjugacyToShift

private lemma strictMono_zpow_apply (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (x₀ : ℝ) :
    StrictMono (fun k : ℤ ↦ (f ^ k) x₀) := by
  refine strictMono_int_of_lt_succ fun k ↦ ?_
  rw [show k + 1 = 1 + k by omega, zpow_add, zpow_one, RelIso.mul_apply]
  exact hf ((f ^ k) x₀)

private lemma bddAbove_false_pow_apply (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (x₀ : ℝ) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ (f ^ n) x₀) := by
  rintro ⟨M, hM⟩
  set u : ℕ → ℝ := fun n ↦ (f ^ n) x₀
  have hu_mono : Monotone u := fun m n hmn ↦ by
    simpa only [u, zpow_natCast] using
      (strictMono_zpow_apply f hf x₀).monotone (Int.ofNat_le.mpr hmn)
  set L : ℝ := sSup (Set.range u)
  have htend : Tendsto u atTop (𝓝 L) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ :=
      exists_lt_of_lt_csSup (s := Set.range u) ⟨u 0, ⟨0, rfl⟩⟩ (sub_lt_self L hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_le : u n ≤ L := le_csSup ⟨M, hM⟩ ⟨n, rfl⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu_mono hn], by linarith⟩
  have hf_tend : Tendsto (fun n : ℕ ↦ f (u n)) atTop (𝓝 (f L)) :=
    ((f.monotone.continuous_of_surjective f.surjective).tendsto L).comp htend
  have hshift : (fun n : ℕ ↦ f (u n)) = fun n : ℕ ↦ u (n + 1) := funext fun n ↦ by
    change f ((f ^ n) x₀) = (f ^ (n + 1)) x₀; rw [pow_succ', RelIso.mul_apply]
  rw [hshift] at hf_tend
  exact (hf L).ne' (tendsto_nhds_unique hf_tend ((tendsto_add_atTop_iff_nat 1).mpr htend))

private lemma bddBelow_false_zpow_apply (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (x₀ : ℝ) :
    ¬ BddBelow (Set.range fun n : ℕ ↦ (f ^ (-(n : ℤ))) x₀) := by
  let g : ℝ ≃o ℝ :=
    { toFun := fun x ↦ -(f.symm (-x))
      invFun := fun y ↦ -(f (-y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_rel_iff' := fun {_ _} ↦ by simp }
  have hg : ∀ x : ℝ, x < g x := fun x ↦ by
    have hlt := hf (f.symm (-x)); rw [f.apply_symm_apply (-x)] at hlt
    change x < -(f.symm (-x)); linarith
  have hpow_g : ∀ n : ℕ, (g ^ n) (-x₀) = -((f ^ (-(n : ℤ))) x₀) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', RelIso.mul_apply, ih]
      change -(f.symm (-(-((f ^ (-(m : ℤ))) x₀)))) = -((f ^ (-((m + 1 : ℕ) : ℤ))) x₀)
      rw [neg_neg, show (-((m + 1 : ℕ) : ℤ)) = -1 + (-(m : ℤ)) by omega, zpow_add,
        RelIso.mul_apply, zpow_neg_one]
      rfl
  rintro ⟨m, hm⟩
  refine bddAbove_false_pow_apply g hg (-x₀) ⟨-m, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [hpow_g n]
  exact neg_le_neg (hm ⟨n, rfl⟩)

/-- For `f : ℝ ≃o ℝ` with `∀ x, x < f x` and basepoint `x₀`, every `y : ℝ` lies in a unique
half-open fundamental domain `[(f ^ k) x₀, (f ^ (k + 1)) x₀)`. -/
theorem exists_zpow_le_lt_of_forall_lt (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (x₀ y : ℝ) :
    ∃! k : ℤ, (f ^ k) x₀ ≤ y ∧ y < (f ^ (k + 1)) x₀ := by
  have hmono := strictMono_zpow_apply f hf x₀
  obtain ⟨M, hM⟩ : ∃ M : ℕ, y < (f ^ (M : ℤ)) x₀ := by
    by_contra! hle
    exact bddAbove_false_pow_apply f hf x₀ ⟨y, by rintro _ ⟨n, rfl⟩; simpa using hle n⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (f ^ (-(N : ℤ))) x₀ < y := by
    by_contra! hle
    exact bddBelow_false_zpow_apply f hf x₀ ⟨y, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k : ℤ ↦ (f ^ k) x₀ ≤ y)
    ⟨M, fun k hk ↦ by by_contra! hMk; exact (hk.trans_lt hM).not_ge (hmono.monotone hMk.le)⟩
    ⟨-(N : ℤ), hN.le⟩
  have hlt1 : y < (f ^ (k + 1)) x₀ := not_le.mp fun hle ↦ by linarith [hmax (k + 1) hle]
  refine ⟨k, ⟨hk, hlt1⟩, fun l ⟨hl1, hl2⟩ ↦ ?_⟩
  have h1 := hmono.lt_iff_lt.mp (hl1.trans_lt hlt1)
  have h2 := hmono.lt_iff_lt.mp (hk.trans_lt hl2)
  omega

private noncomputable def shiftConjIndex (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (y : ℝ) : ℤ :=
  Classical.choose (exists_zpow_le_lt_of_forall_lt f hf 0 y).exists

private lemma shiftConjIndex_spec (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (y : ℝ) :
    (f ^ shiftConjIndex f hf y) 0 ≤ y ∧ y < (f ^ (shiftConjIndex f hf y + 1)) 0 :=
  Classical.choose_spec (exists_zpow_le_lt_of_forall_lt f hf 0 y).exists

private lemma shiftConjIndex_eq_iff (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (y : ℝ) (k : ℤ) :
    shiftConjIndex f hf y = k ↔ (f ^ k) 0 ≤ y ∧ y < (f ^ (k + 1)) 0 :=
  ⟨by rintro rfl; exact shiftConjIndex_spec f hf y,
    fun hk ↦ (exists_zpow_le_lt_of_forall_lt f hf 0 y).unique (shiftConjIndex_spec f hf y) hk⟩

private noncomputable def shiftConjFun (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (y : ℝ) : ℝ :=
  (shiftConjIndex f hf y : ℝ) + (f ^ (-shiftConjIndex f hf y)) y / f 0

private noncomputable def shiftConjInvFun (f : ℝ ≃o ℝ) (s : ℝ) : ℝ :=
  (f ^ ⌊s⌋) (Int.fract s * f 0)

private lemma strictMono_shiftConjInvFun (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) :
    StrictMono (shiftConjInvFun f) := by
  have hf0 : 0 < f 0 := hf 0
  intro s₁ s₂ hs
  dsimp only [shiftConjInvFun]
  rcases eq_or_lt_of_le (Int.floor_mono hs.le) with heq | hlt
  · have hfr : Int.fract s₁ < Int.fract s₂ := by
      have h1 := Int.fract_add_floor s₁; have h2 := Int.fract_add_floor s₂
      have hc : (⌊s₁⌋ : ℝ) = ⌊s₂⌋ := congrArg Int.cast heq; linarith
    rw [heq]; exact (f ^ ⌊s₂⌋).strictMono (mul_lt_mul_of_pos_right hfr hf0)
  · calc (f ^ ⌊s₁⌋) (Int.fract s₁ * f 0)
        < (f ^ ⌊s₁⌋) (f 0) := (f ^ ⌊s₁⌋).strictMono
          ((mul_lt_mul_of_pos_right (Int.fract_lt_one s₁) hf0).trans_eq (one_mul (f 0)))
      _ = (f ^ (⌊s₁⌋ + 1)) 0 := by rw [zpow_add, zpow_one, RelIso.mul_apply]
      _ ≤ (f ^ ⌊s₂⌋) 0 := (strictMono_zpow_apply f hf 0).monotone (by omega)
      _ ≤ (f ^ ⌊s₂⌋) (Int.fract s₂ * f 0) :=
          (f ^ ⌊s₂⌋).monotone (mul_nonneg (Int.fract_nonneg s₂) hf0.le)

private lemma shiftConjInvFun_shiftConjFun (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (y : ℝ) :
    shiftConjInvFun f (shiftConjFun f hf y) = y := by
  have hf0 : 0 < f 0 := hf 0
  set k := shiftConjIndex f hf y
  have hspec := shiftConjIndex_spec f hf y
  have hu_ge : 0 ≤ (f ^ (-k)) y := by
    have h := (f ^ (-k)).monotone hspec.1
    rwa [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.coe_one, id_eq] at h
  have hu_lt : (f ^ (-k)) y < f 0 := by
    have h := (f ^ (-k)).strictMono hspec.2
    rwa [← RelIso.mul_apply, ← zpow_add, show -k + (k + 1) = 1 by omega, zpow_one] at h
  have hmem : (f ^ (-k)) y / f 0 ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hu_ge hf0.le, (div_lt_one hf0).mpr hu_lt⟩
  have hfl : ⌊shiftConjFun f hf y⌋ = k := by
    dsimp only [shiftConjFun]
    rw [add_comm (k : ℝ), Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hmem, zero_add]
  have hfr : Int.fract (shiftConjFun f hf y) = (f ^ (-k)) y / f 0 := by
    dsimp only [shiftConjFun]
    rw [add_comm (k : ℝ), Int.fract_add_intCast, Int.fract_eq_self.mpr hmem]
  dsimp only [shiftConjInvFun]
  rw [hfl, hfr, div_mul_cancel₀ _ hf0.ne', ← RelIso.mul_apply, ← zpow_add, add_neg_cancel,
    zpow_zero, RelIso.coe_one, id_eq]

private lemma shiftConjFun_shiftConjInvFun (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (s : ℝ) :
    shiftConjFun f hf (shiftConjInvFun f s) = s := by
  have hf0 : 0 < f 0 := hf 0
  set k := ⌊s⌋
  have hge : (f ^ k) 0 ≤ shiftConjInvFun f s :=
    (f ^ k).monotone (mul_nonneg (Int.fract_nonneg s) hf0.le)
  have hlt : shiftConjInvFun f s < (f ^ (k + 1)) 0 := by
    have hmul : (f ^ k) (Int.fract s * f 0) < (f ^ k) (f 0) := (f ^ k).strictMono
      ((mul_lt_mul_of_pos_right (Int.fract_lt_one s) hf0).trans_eq (one_mul (f 0)))
    rwa [← RelIso.mul_apply, ← zpow_add_one] at hmul
  have hidx : shiftConjIndex f hf (shiftConjInvFun f s) = k :=
    (shiftConjIndex_eq_iff f hf _ k).mpr ⟨hge, hlt⟩
  dsimp only [shiftConjFun]
  rw [hidx]; dsimp only [shiftConjInvFun]
  rw [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.coe_one, id_eq,
    mul_div_cancel_right₀ _ hf0.ne', add_comm (k : ℝ)]
  exact Int.fract_add_floor s

/-- **Fixed-Point-Free Real Homeomorphism Conjugacy**: any `f : ℝ ≃o ℝ` satisfying `∀ x, x < f x`
is conjugate in `ℝ ≃o ℝ` to `OrderIso.addRight (1 : ℝ)` via an order automorphism `φ` with
`φ 0 = 0`. -/
theorem exists_conj_addRight_one_of_forall_lt (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) :
    ∃ φ : ℝ ≃o ℝ, φ 0 = 0 ∧ φ * f * φ⁻¹ = OrderIso.addRight (1 : ℝ) := by
  have hstrict : StrictMono (shiftConjFun f hf) := fun x y hxy ↦ by
    by_contra! hyx
    have hinv := (strictMono_shiftConjInvFun f hf).monotone hyx
    rw [shiftConjInvFun_shiftConjFun, shiftConjInvFun_shiftConjFun] at hinv
    exact hxy.not_ge hinv
  let φ : ℝ ≃o ℝ :=
    { toFun := shiftConjFun f hf
      invFun := shiftConjInvFun f
      left_inv := shiftConjInvFun_shiftConjFun f hf
      right_inv := shiftConjFun_shiftConjInvFun f hf
      map_rel_iff' := fun {_ _} ↦ hstrict.le_iff_le }
  have hidx0 : shiftConjIndex f hf 0 = 0 :=
    (shiftConjIndex_eq_iff f hf 0 0).mpr ⟨by simp, by simpa using hf 0⟩
  have hφ0 : φ 0 = 0 := by change shiftConjFun f hf 0 = 0; simp [shiftConjFun, hidx0]
  have hconj : φ * f * φ⁻¹ = OrderIso.addRight (1 : ℝ) := by
    ext s; change φ (f (φ.symm s)) = s + 1
    set y := φ.symm s
    have hidx : shiftConjIndex f hf (f y) = shiftConjIndex f hf y + 1 := by
      refine (shiftConjIndex_eq_iff f hf (f y) _).mpr ⟨?_, ?_⟩
      · rw [add_comm (shiftConjIndex f hf y) 1, zpow_add, zpow_one, RelIso.mul_apply]
        exact f.monotone (shiftConjIndex_spec f hf y).1
      · rw [add_comm (shiftConjIndex f hf y + 1) 1, zpow_add, zpow_one, RelIso.mul_apply]
        exact f.strictMono (shiftConjIndex_spec f hf y).2
    have hfn : shiftConjFun f hf (f y) = shiftConjFun f hf y + 1 := by
      dsimp only [shiftConjFun]
      rw [hidx, neg_add, zpow_add, RelIso.mul_apply, zpow_neg_one]
      have hsym : (f⁻¹ : ℝ ≃o ℝ) (f y) = y := f.symm_apply_apply y
      rw [hsym]; push_cast; ring
    have hφy : shiftConjFun f hf y = s := φ.apply_symm_apply s
    change shiftConjFun f hf (f y) = s + 1; linarith
  exact ⟨φ, hφ0, hconj⟩

/-- Conjugation by `x ↦ -x` on `ℝ ≃o ℝ`, sending `f` to `x ↦ -f (-x)`. -/
def reverseRealOrderIso (f : ℝ ≃o ℝ) : ℝ ≃o ℝ where
  toFun x := -(f (-x))
  invFun y := -(f.symm (-y))
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' := by simp

/-- Evaluation of `OrderIso.reverseRealOrderIso`. -/
@[simp, grind =] theorem reverseRealOrderIso_apply (f : ℝ ≃o ℝ) (x : ℝ) :
    reverseRealOrderIso f x = -(f (-x)) := rfl

/-- Evaluation of `(OrderIso.reverseRealOrderIso f).symm`. -/
@[simp, grind =] theorem reverseRealOrderIso_symm_apply (f : ℝ ≃o ℝ) (y : ℝ) :
    (reverseRealOrderIso f).symm y = -(f.symm (-y)) := rfl

/-- Conjugating an action `ρ : G →* (ℝ ≃o ℝ)` by the orientation-reversing involution `x ↦ -x`. -/
def reverseRealAction {G : Type*} [Group G] (ρ : G →* (ℝ ≃o ℝ)) : G →* (ℝ ≃o ℝ) where
  toFun g := reverseRealOrderIso (ρ g)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [RelIso.mul_apply]

/-- Pointwise evaluation of `OrderIso.reverseRealAction`. -/
@[simp, grind =] theorem reverseRealAction_apply {G : Type*} [Group G] (ρ : G →* (ℝ ≃o ℝ))
    (g : G) (x : ℝ) : reverseRealAction ρ g x = -(ρ g (-x)) := rfl

/-- `reverseRealAction ρ` preserves injectivity of `ρ`. -/
theorem reverseRealAction_injective {G : Type*} [Group G] {ρ : G →* (ℝ ≃o ℝ)}
    (hρ : Function.Injective ρ) : Function.Injective (reverseRealAction ρ) := fun _ _ hgh ↦ hρ <| by
  ext x
  have hx := DFunLike.congr_fun hgh (-x)
  simp only [reverseRealAction_apply, neg_neg] at hx
  exact neg_inj.mp hx

/-- A fixed-point-free `f : ℝ ≃o ℝ` either moves every point strictly up or every point strictly
down. -/
theorem forall_lt_or_forall_gt_of_ne (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, f x ≠ x) :
    (∀ x : ℝ, x < f x) ∨ (∀ x : ℝ, f x < x) := by
  by_contra! hnot
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hnot
  obtain ⟨c, hc⟩ :=
    intermediate_value_univ₂ (f.monotone.continuous_of_surjective f.surjective) continuous_id ha hb
  exact hf c hc

/-- Bundling an order automorphism `h : ℝ ≃o ℝ` commuting with `x ↦ x + 1` into
`Units CircleDeg1Lift`. -/
def unitCircleDeg1LiftOfOrderIso (h : ℝ ≃o ℝ) (hh : ∀ x : ℝ, h (x + 1) = h x + 1) :
    Units CircleDeg1Lift where
  val := ⟨⟨h, h.monotone⟩, hh⟩
  inv := ⟨⟨h.symm, h.symm.monotone⟩, fun y ↦ h.injective (by simp [hh (h.symm y)])⟩
  val_inv := by ext x; simp
  inv_val := by ext x; simp

/-- Pointwise evaluation of `OrderIso.unitCircleDeg1LiftOfOrderIso`. -/
@[simp, grind =] theorem unitCircleDeg1LiftOfOrderIso_apply (h : ℝ ≃o ℝ)
    (hh : ∀ x : ℝ, h (x + 1) = h x + 1) (x : ℝ) :
    ((unitCircleDeg1LiftOfOrderIso h hh : CircleDeg1Lift) : ℝ → ℝ) x = h x := rfl

private theorem lift_center_aux {G : Type*} [Group G] (σ : G →* (ℝ ≃o ℝ)) {z : G}
    (hz : z ∈ Subgroup.center G) (hsz : ∀ x : ℝ, x < σ z x) :
    ∃ (φ : ℝ ≃o ℝ) (ρ' : G →* Units CircleDeg1Lift),
      φ 0 = 0 ∧
      ρ' z = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) ∧
      (∀ g x, ((ρ' g : CircleDeg1Lift) : ℝ → ℝ) x = (φ * σ g * φ⁻¹) x) ∧
      (Function.Injective σ → Function.Injective ρ') := by
  obtain ⟨φ, hφ0, hconj⟩ := exists_conj_addRight_one_of_forall_lt (σ z) hsz
  have hcomm_one : ∀ g : G, ∀ x : ℝ, (φ * σ g * φ⁻¹) (x + 1) = (φ * σ g * φ⁻¹) x + 1 := fun g x ↦ by
    have hcg : σ g * σ z = σ z * σ g := by
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g]
    have hconj_comm : (φ * σ g * φ⁻¹) * (φ * σ z * φ⁻¹) =
        (φ * σ z * φ⁻¹) * (φ * σ g * φ⁻¹) := by
      calc (φ * σ g * φ⁻¹) * (φ * σ z * φ⁻¹) = φ * (σ g * (φ⁻¹ * φ) * σ z) * φ⁻¹ := by
            simp only [mul_assoc]
        _ = φ * (σ g * σ z) * φ⁻¹ := by simp
        _ = φ * (σ z * σ g) * φ⁻¹ := by rw [hcg]
        _ = φ * (σ z * (φ⁻¹ * φ) * σ g) * φ⁻¹ := by simp
        _ = (φ * σ z * φ⁻¹) * (φ * σ g * φ⁻¹) := by simp only [mul_assoc]
    rw [hconj] at hconj_comm
    simpa [RelIso.mul_apply, OrderIso.addRight_apply, add_comm] using
      DFunLike.congr_fun hconj_comm x
  let ρ' : G →* Units CircleDeg1Lift :=
    { toFun := fun g ↦ unitCircleDeg1LiftOfOrderIso (φ * σ g * φ⁻¹) (hcomm_one g)
      map_one' := by apply Units.ext; ext x; simp
      map_mul' := fun g h ↦ by
        apply Units.ext; ext x; simp [CircleDeg1Lift.coe_mul, RelIso.mul_apply] }
  refine ⟨φ, ρ', hφ0, ?_, fun _ _ ↦ rfl, ?_⟩
  · apply Units.ext; ext x
    rw [CircleDeg1Lift.intShiftHom_apply]
    change (φ * σ z * φ⁻¹) x = (1 : ℤ) + x
    rw [hconj, OrderIso.addRight_apply]; ring
  · intro hσ g h hgh
    apply hσ; ext x
    have hx :=
      congrArg (fun u : Units CircleDeg1Lift ↦ ((u : CircleDeg1Lift) : ℝ → ℝ) (φ x)) hgh
    change (φ * σ g * φ⁻¹) (φ x) = (φ * σ h * φ⁻¹) (φ x) at hx
    simp only [RelIso.mul_apply] at hx
    exact φ.injective (by simpa using hx)

/-- **Centralizer Lift to `Units CircleDeg1Lift`**: if `ρ : G →* (ℝ ≃o ℝ)` sends a central element
`z ∈ Subgroup.center G` to a fixed-point-free homeomorphism of `ℝ`, then up to orientation
reversal `ρ` conjugates into `Units CircleDeg1Lift` sending `z` to unit translation. -/
theorem exists_lift_circleDeg1Lift_of_mem_center {G : Type*} [Group G] (ρ : G →* (ℝ ≃o ℝ))
    {z : G} (hz : z ∈ Subgroup.center G) (hnf : ∀ x : ℝ, ρ z x ≠ x) :
    ∃ (φ : ℝ ≃o ℝ) (ρ' : G →* Units CircleDeg1Lift),
      φ 0 = 0 ∧
      ρ' z = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) ∧
      ((∀ g x, ((ρ' g : CircleDeg1Lift) : ℝ → ℝ) x = (φ * ρ g * φ⁻¹) x) ∨
        (∀ g x, ((ρ' g : CircleDeg1Lift) : ℝ → ℝ) x = (φ * reverseRealAction ρ g * φ⁻¹) x)) ∧
      (Function.Injective ρ → Function.Injective ρ') := by
  rcases forall_lt_or_forall_gt_of_ne (ρ z) hnf with hlt | hgt
  · obtain ⟨φ, ρ', hφ0, hz1, heq, hinj⟩ := lift_center_aux ρ hz hlt
    exact ⟨φ, ρ', hφ0, hz1, Or.inl heq, hinj⟩
  · have hrev : ∀ x : ℝ, x < reverseRealAction ρ z x := fun x ↦ by
      rw [reverseRealAction_apply]; linarith [hgt (-x)]
    obtain ⟨φ, ρ', hφ0, hz1, heq, hinj⟩ := lift_center_aux (reverseRealAction ρ) hz hrev
    exact ⟨φ, ρ', hφ0, hz1, Or.inr heq, fun hρ ↦ hinj (reverseRealAction_injective hρ)⟩

@[instance_reducible]
private noncomputable def stabLexOrder {G : Type*} [Group G] (l₀ : LinearOrder G)
    (ρ : G →* (ℝ ≃o ℝ)) (x₀ : ℝ) : LinearOrder G :=
  let _ := l₀
  LinearOrder.lift' (fun g : G ↦ toLex (ρ g x₀, g))
    fun _ _ h ↦ congrArg (fun p : ℝ ×ₗ G ↦ (ofLex p).2) h

/-- **Stabilizer-Order Fixed-Point-Freeness Criterion**: if `ρ : G →* (ℝ ≃o ℝ)` has no global fixed
point, `G` is left-orderable, and `z : G` is cofinal in every left ordering of `G`, then `ρ z` has
no fixed points on `ℝ`. -/
theorem forall_ne_of_no_global_fixed_point_of_cofinal {G : Type*} [Group G] (ρ : G →* (ℝ ≃o ℝ))
    (hnf : ∀ x : ℝ, ∃ g : G, ρ g x ≠ x) (hlo : Group.IsLeftOrderable G) {z : G}
    (hzc : ∀ (inst : LinearOrder G) [MulLeftMono G], @Group.IsCofinal G _ inst z) :
    ∀ x : ℝ, ρ z x ≠ x := by
  intro x₀ hx₀
  obtain ⟨l₀, hL₀⟩ := Group.isLeftOrderable_iff_exists_mulLeftMono.mp hlo
  let l : LinearOrder G := stabLexOrder l₀ ρ x₀
  have hle_iff : ∀ a b : G, @LE.le G l.toLE a b ↔
      let _ := l₀; toLex (ρ a x₀, a) ≤ toLex (ρ b x₀, b) := fun _ _ ↦ Iff.rfl
  have hlt_iff : ∀ a b : G, @LT.lt G l.toLT a b ↔
      let _ := l₀; toLex (ρ a x₀, a) < toLex (ρ b x₀, b) := fun _ _ ↦ Iff.rfl
  have hL : @MulLeftMono G _ l.toLE := ⟨fun f a b hab ↦ by
    let _ := l₀; have _ := hL₀
    have hab' := (hle_iff a b).mp hab
    rw [Prod.Lex.le_iff] at hab'
    refine (hle_iff (f * a) (f * b)).mpr ?_
    rw [Prod.Lex.le_iff, map_mul, RelIso.mul_apply, map_mul, RelIso.mul_apply]
    rcases hab' with hlt | ⟨heq, hle⟩
    · exact Or.inl ((ρ f).strictMono hlt)
    · exact Or.inr ⟨congrArg (ρ f) heq, mul_le_mul_right hle f⟩⟩
  have hfix : ∀ k : ℤ, ρ (z ^ k) x₀ = x₀ := fun k ↦ by
    rw [map_zpow]
    have hnat : ∀ n : ℕ, ((ρ z) ^ n) x₀ = x₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ m ih => rw [pow_succ', RelIso.mul_apply, ih, hx₀]
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [zpow_negSucc]
      exact (ρ z ^ (n + 1)).injective (by simpa using (hnat (n + 1)).symm)
  have hlt_orbit : ∀ {g : G}, x₀ < ρ g x₀ → False := fun {g} hg ↦ by
    obtain ⟨_, _, _, ⟨k, rfl⟩, _, hk⟩ := @hzc l hL g
    have hk' := (hlt_iff g (z ^ k)).mp hk
    let _ := l₀
    rw [Prod.Lex.lt_iff, hfix k] at hk'
    rcases hk' with hlt | ⟨heq, _⟩
    · exact (hg.trans hlt).false
    · exact hg.ne heq.symm
  obtain ⟨g, hg⟩ := hnf x₀
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · have hginv : x₀ < ρ g⁻¹ x₀ := by
      have h := (ρ g⁻¹).strictMono hlt
      rwa [← RelIso.mul_apply, ← map_mul, inv_mul_cancel, map_one, RelIso.coe_one, id_eq] at h
    exact hlt_orbit hginv
  · exact hlt_orbit hgt

end ConjugacyToShift

end OrderIso

/-! ### Representation-induced left orders -/

namespace Group

section RepToLeftOrder

variable {G : Type*} [Group G]

/-- Lexicographic left ordering on `G` induced by a homomorphism
`ρ : G →* Units CircleDeg1Lift` via evaluation at `0` with tie-breaking left order `l₀`. -/
@[instance_reducible]
noncomputable def repLeftOrder (l₀ : LinearOrder G) (ρ : G →* Units CircleDeg1Lift) :
    LinearOrder G :=
  LinearOrder.lift' (fun g : G ↦ toLex ((ρ g : CircleDeg1Lift) 0, g))
    fun _ _ h ↦ congrArg (fun p : ℝ ×ₗ G ↦ (ofLex p).2) h

/-- Strict order characterization for `Group.repLeftOrder`. -/
theorem repLeftOrder_lt_iff (l₀ : LinearOrder G) (ρ : G →* Units CircleDeg1Lift) (g h : G) :
    @LT.lt G (repLeftOrder l₀ ρ).toLT g h ↔
      (ρ g : CircleDeg1Lift) 0 < (ρ h : CircleDeg1Lift) 0 ∨
        ((ρ g : CircleDeg1Lift) 0 = (ρ h : CircleDeg1Lift) 0 ∧ @LT.lt G l₀.toLT g h) := by
  let _ := l₀
  change toLex ((ρ g : CircleDeg1Lift) 0, g) < toLex ((ρ h : CircleDeg1Lift) 0, h) ↔ _
  exact Prod.Lex.lt_iff

/-- Non-strict order characterization for `Group.repLeftOrder`. -/
theorem repLeftOrder_le_iff (l₀ : LinearOrder G) (ρ : G →* Units CircleDeg1Lift) (g h : G) :
    @LE.le G (repLeftOrder l₀ ρ).toLE g h ↔
      (ρ g : CircleDeg1Lift) 0 < (ρ h : CircleDeg1Lift) 0 ∨
        ((ρ g : CircleDeg1Lift) 0 = (ρ h : CircleDeg1Lift) 0 ∧ @LE.le G l₀.toLE g h) := by
  let _ := l₀
  change toLex ((ρ g : CircleDeg1Lift) 0, g) ≤ toLex ((ρ h : CircleDeg1Lift) 0, h) ↔ _
  exact Prod.Lex.le_iff

/-- `Group.repLeftOrder` is left-multiplication monotone whenever `l₀` is. -/
theorem mulLeftMono_repLeftOrder (l₀ : LinearOrder G) (hL₀ : @MulLeftMono G _ l₀.toLE)
    (ρ : G →* Units CircleDeg1Lift) :
    @MulLeftMono G _ (repLeftOrder l₀ ρ).toLE :=
  ⟨fun f a b hab ↦ by
    let _ := l₀; have _ := hL₀
    rw [repLeftOrder_le_iff] at hab ⊢
    simp only [map_mul, Units.val_mul, CircleDeg1Lift.mul_apply]
    rcases hab with hlt | ⟨heq, hle⟩
    · exact Or.inl ((CircleDeg1Lift.toOrderIso (ρ f)).strictMono hlt)
    · exact Or.inr ⟨congrArg (ρ f : CircleDeg1Lift) heq, mul_le_mul_right hle f⟩⟩

private lemma rep_zpow_evalZero (ρ : G →* Units CircleDeg1Lift) {z : G}
    (hz : ρ z = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)) (k : ℤ) :
    (ρ (z ^ k) : CircleDeg1Lift) 0 = (k : ℝ) := by
  rw [map_zpow, hz]
  have h1 : CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (1 : ℤ)) ^ k =
      CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd k) := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [h1, CircleDeg1Lift.intShiftHom_apply, add_zero]

/-- In `Group.repLeftOrder`, the unit-translation generator `z` is strictly positive (`1 < z`). -/
theorem one_lt_of_repLeftOrder (l₀ : LinearOrder G) (ρ : G →* Units CircleDeg1Lift) {z : G}
    (hz : ρ z = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)) :
    @LT.lt G (repLeftOrder l₀ ρ).toLT 1 z := by
  rw [repLeftOrder_lt_iff]; left
  have h1 : (ρ 1 : CircleDeg1Lift) 0 = 0 := by simp
  have hz1 : (ρ z : CircleDeg1Lift) 0 = 1 := by simpa using rep_zpow_evalZero ρ hz 1
  linarith

/-- In `Group.repLeftOrder`, the unit-translation generator `z` is cofinal. -/
theorem isCofinal_of_repLeftOrder (l₀ : LinearOrder G) (hL₀ : @MulLeftMono G _ l₀.toLE)
    (ρ : G →* Units CircleDeg1Lift) {z : G}
    (hz : ρ z = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)) :
    @Group.IsCofinal G _ (repLeftOrder l₀ ρ) z := by
  let _ := repLeftOrder l₀ ρ
  have _ := mulLeftMono_repLeftOrder l₀ hL₀ ρ
  refine (isCofinal_iff_exists_zpow_le_lt (one_lt_of_repLeftOrder l₀ ρ hz)).mpr fun g ↦ ?_
  set x : ℝ := (ρ g : CircleDeg1Lift) 0
  rcases eq_or_lt_of_le (Int.floor_le x) with heq | hlt
  · by_cases hle_tie : @LE.le G l₀.toLE (z ^ ⌊x⌋) g
    · refine ⟨⌊x⌋, (repLeftOrder_le_iff l₀ ρ _ _).mpr
        (Or.inr ⟨(rep_zpow_evalZero ρ hz ⌊x⌋).trans heq, hle_tie⟩),
        (repLeftOrder_lt_iff l₀ ρ _ _).mpr
          (Or.inl (by rw [rep_zpow_evalZero ρ hz]; push_cast; exact Int.lt_floor_add_one x))⟩
    · have hgt_tie : @LT.lt G l₀.toLT g (z ^ ⌊x⌋) := (@not_le G l₀ _ _).mp hle_tie
      refine ⟨⌊x⌋ - 1, (repLeftOrder_le_iff l₀ ρ _ _).mpr
        (Or.inl (by rw [rep_zpow_evalZero ρ hz]; push_cast; linarith)),
        (repLeftOrder_lt_iff l₀ ρ _ _).mpr (by
          rw [show ⌊x⌋ - 1 + 1 = ⌊x⌋ by omega]
          exact Or.inr ⟨heq.symm.trans (rep_zpow_evalZero ρ hz ⌊x⌋).symm, hgt_tie⟩)⟩
  · exact ⟨⌊x⌋, (repLeftOrder_le_iff l₀ ρ _ _).mpr (Or.inl (by rwa [rep_zpow_evalZero ρ hz])),
      (repLeftOrder_lt_iff l₀ ρ _ _).mpr
        (Or.inl (by rw [rep_zpow_evalZero ρ hz]; push_cast; exact Int.lt_floor_add_one x))⟩

/-- Tight sandwich bound between `[g]_<` and `ρ g 0` in `Group.repLeftOrder`:
`([g]_< : ℝ) ≤ (ρ g) 0 ≤ ([g]_< : ℝ) + 1`. -/
theorem coe_cofinalFloor_repLeftOrder_bounds (l₀ : LinearOrder G) (hL₀ : @MulLeftMono G _ l₀.toLE)
    (ρ : G →* Units CircleDeg1Lift) {z : G}
    (hz : ρ z = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)) (g : G) :
    ((@cofinalFloor G _ (repLeftOrder l₀ ρ) (mulLeftMono_repLeftOrder l₀ hL₀ ρ) z g : ℤ) :
        ℝ) ≤ (ρ g : CircleDeg1Lift) 0 ∧
      (ρ g : CircleDeg1Lift) 0 ≤
        ((@cofinalFloor G _ (repLeftOrder l₀ ρ) (mulLeftMono_repLeftOrder l₀ hL₀ ρ) z g : ℤ) :
          ℝ) + 1 := by
  let _ := repLeftOrder l₀ ρ
  have _ := mulLeftMono_repLeftOrder l₀ hL₀ ρ
  have hz1 := one_lt_of_repLeftOrder l₀ ρ hz
  have hzc := isCofinal_of_repLeftOrder l₀ hL₀ ρ hz
  have hlow := zpow_cofinalFloor_le hz1 hzc g
  have hhigh := lt_zpow_cofinalFloor_add_one hz1 hzc g
  rw [repLeftOrder_le_iff, rep_zpow_evalZero ρ hz] at hlow
  rw [repLeftOrder_lt_iff, rep_zpow_evalZero ρ hz] at hhigh
  push_cast at hhigh
  exact ⟨hlow.elim le_of_lt fun ⟨h, _⟩ ↦ h.le, hhigh.elim le_of_lt fun ⟨h, _⟩ ↦ h.le⟩

/-- Integer floor interval bound in `Group.repLeftOrder`:
`⌊(ρ g) 0⌋ - 1 ≤ [g]_< ≤ ⌊(ρ g) 0⌋`. -/
theorem cofinalFloor_repLeftOrder_bounds (l₀ : LinearOrder G) (hL₀ : @MulLeftMono G _ l₀.toLE)
    (ρ : G →* Units CircleDeg1Lift) {z : G}
    (hz : ρ z = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)) (g : G) :
    ⌊(ρ g : CircleDeg1Lift) 0⌋ - 1 ≤
        @cofinalFloor G _ (repLeftOrder l₀ ρ) (mulLeftMono_repLeftOrder l₀ hL₀ ρ) z g ∧
      @cofinalFloor G _ (repLeftOrder l₀ ρ) (mulLeftMono_repLeftOrder l₀ hL₀ ρ) z g ≤
        ⌊(ρ g : CircleDeg1Lift) 0⌋ := by
  obtain ⟨h1, h2⟩ := coe_cofinalFloor_repLeftOrder_bounds l₀ hL₀ ρ hz g
  set c := @cofinalFloor G _ (repLeftOrder l₀ ρ) (mulLeftMono_repLeftOrder l₀ hL₀ ρ) z g
  have hfl : (⌊(ρ g : CircleDeg1Lift) 0⌋ : ℝ) ≤ (ρ g : CircleDeg1Lift) 0 := Int.floor_le _
  have hlt_int : ⌊(ρ g : CircleDeg1Lift) 0⌋ - 1 < c + 1 := by
    exact_mod_cast (by linarith : (⌊(ρ g : CircleDeg1Lift) 0⌋ : ℝ) - 1 < (c : ℝ) + 1)
  exact ⟨by omega, Int.le_floor.mpr h1⟩

/-- **Dynamical vs Algebraic Translation Number in `repLeftOrder`**: for every `g : G`,
`unitTranslationNumber (ρ g) = algTranslationNumber z g`. -/
theorem unitTranslationNumber_eq_algTranslationNumber_of_rep (l₀ : LinearOrder G)
    (hL₀ : @MulLeftMono G _ l₀.toLE) (ρ : G →* Units CircleDeg1Lift) {z : G}
    (hzc : z ∈ Subgroup.center G)
    (hz : ρ z = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)) (g : G) :
    CircleDeg1Lift.unitTranslationNumber (ρ g) =
      @algTranslationNumber G _ (repLeftOrder l₀ ρ) (mulLeftMono_repLeftOrder l₀ hL₀ ρ) z
        g := by
  let _ := repLeftOrder l₀ ρ
  have _ := mulLeftMono_repLeftOrder l₀ hL₀ ρ
  have h1 := algTranslationNumber_tendsto hzc (one_lt_of_repLeftOrder l₀ ρ hz)
    (isCofinal_of_repLeftOrder l₀ hL₀ ρ hz) g
  have h2 : Tendsto (fun n : ℕ ↦ ((ρ (g ^ n) : CircleDeg1Lift) 0) / (n : ℝ)) atTop
      (𝓝 (CircleDeg1Lift.unitTranslationNumber (ρ g))) := by
    simpa only [map_pow, Units.val_pow_eq_pow_val, CircleDeg1Lift.unitTranslationNumber_apply] using
      (ρ g : CircleDeg1Lift).tendsto_translation_number₀
  have hdiff : Tendsto (fun n : ℕ ↦ ((ρ (g ^ n) : CircleDeg1Lift) 0) / (n : ℝ) -
      (cofinalFloor z (g ^ n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    obtain ⟨ha, hb⟩ := coe_cofinalFloor_repLeftOrder_bounds l₀ hL₀ ρ hz (g ^ n)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn_pos.le
  linarith [tendsto_nhds_unique (h2.sub h1) hdiff]

end RepToLeftOrder

end Group
