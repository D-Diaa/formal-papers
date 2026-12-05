module

public import PaperLib.Combinatorics.PlanarIncidence.DotProductSet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Unit-Circle Parametrization and Equally Spaced Circle Configurations

Defines unit-circle angle vectors `unitCircleVec` and orthogonal actions in
`EuclideanSpace ℝ (Fin 2)` together with equally spaced circle configurations
`IsEquallySpacedOnOriginCircle`, proving the linear dot-product lower bound `|C| ≤ 2 |D(C)|` on
origin-centered planar circles and the exact formula `|D(C)| = ⌊|C| / 2⌋ + 1` for equally spaced
configurations. All results are proved under standard Lean axioms.

## Main declarations

- **Unit circle and planar orthogonal maps**: `PlanarDotProducts.unitCircleVec`,
  `PlanarDotProducts.unitCircleVec_def`, `PlanarDotProducts.unitCircleVec_apply_zero`,
  `PlanarDotProducts.unitCircleVec_apply_one`, `PlanarDotProducts.norm_unitCircleVec`,
  `PlanarDotProducts.unitCircleVec_ne_zero`, `PlanarDotProducts.inner_unitCircleVec`,
  `PlanarDotProducts.unitCircleVec_add_two_pi`, `PlanarDotProducts.unitCircleVec_add_pi`,
  `PlanarDotProducts.exists_unitCircleVec_eq_of_norm_eq_one`,
  `PlanarDotProducts.exists_linearIsometryEquiv_map_eq_e0`,
  `PlanarDotProducts.linearIsometryEquiv_unitCircleVec`.
- **Equally spaced circle configurations and circle bounds**:
  `PlanarDotProducts.IsEquallySpacedOnOriginCircle`,
  `PlanarDotProducts.isEquallySpacedOnOriginCircle_def`,
  `PlanarDotProducts.isEquallySpacedOnOriginCircle_iff`,
  `PlanarDotProducts.isEquallySpacedOnOriginCircle_empty`,
  `PlanarDotProducts.isEquallySpacedOnOriginCircle_singleton`,
  `PlanarDotProducts.card_supportingCircles_le_one_of_isEquallySpacedOnOriginCircle`,
  `PlanarDotProducts.IsEquallySpacedOnOriginCircle.image_linearIsometryEquiv`,
  `PlanarDotProducts.IsEquallySpacedOnOriginCircle.image_smul`,
  `PlanarDotProducts.card_le_two_mul_card_dotProductSet_of_subset_sphere`,
  `PlanarDotProducts.card_dotProductSet_of_isEquallySpacedOnOriginCircle`,
  `PlanarDotProducts.isEquallySpacedOnOriginCircle_unitSquare_witness`.
-/

public section

namespace PlanarDotProducts

open scoped RealInnerProductSpace

/-! ### 1. Unit-Circle Parametrization and Planar Orthogonal Maps -/

section UnitCircleAndOrthogonal

/-- The unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional expansion of `PlanarDotProducts.unitCircleVec`. -/
theorem unitCircleVec_def (θ : ℝ) :
    unitCircleVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

/-- First coordinate of `unitCircleVec θ`. -/
@[simp, grind =]
theorem unitCircleVec_apply_zero (θ : ℝ) : unitCircleVec θ 0 = Real.cos θ := by rfl

/-- Second coordinate of `unitCircleVec θ`. -/
@[simp, grind =]
theorem unitCircleVec_apply_one (θ : ℝ) : unitCircleVec θ 1 = Real.sin θ := by rfl

/-- Every `unitCircleVec θ` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_unitCircleVec (θ : ℝ) : ‖unitCircleVec θ‖ = 1 := by
  have hsq : ‖unitCircleVec θ‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Every `unitCircleVec θ` is nonzero. -/
theorem unitCircleVec_ne_zero (θ : ℝ) : unitCircleVec θ ≠ 0 := by
  intro h; have h1 := norm_unitCircleVec θ; rw [h, norm_zero] at h1; norm_num at h1

/-- Inner product of two unit-circle vectors `unitCircleVec θ₁` and `unitCircleVec θ₂`. -/
@[simp, grind =]
theorem inner_unitCircleVec (θ₁ θ₂ : ℝ) :
    ⟪unitCircleVec θ₁, unitCircleVec θ₂⟫ = Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [Real.cos_sub, mul_comm]

/-- Periodicity `unitCircleVec (θ + 2π) = unitCircleVec θ`. -/
theorem unitCircleVec_add_two_pi (θ : ℝ) : unitCircleVec (θ + 2 * Real.pi) = unitCircleVec θ := by
  ext i; fin_cases i <;> simp

/-- Half-turn negation `unitCircleVec (θ + π) = -unitCircleVec θ`. -/
theorem unitCircleVec_add_pi (θ : ℝ) : unitCircleVec (θ + Real.pi) = -unitCircleVec θ := by
  ext i; fin_cases i <;> simp

/-- Every unit vector `u` in `EuclideanSpace ℝ (Fin 2)` has the form `unitCircleVec θ`. -/
theorem exists_unitCircleVec_eq_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, unitCircleVec θ = u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hn : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
  have ha_sq : u 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
  have ha_mem : u 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨θ, _, hcos⟩ := Real.surjOn_cos ha_mem
  have hsin_sq : Real.sin θ ^ 2 = u 1 ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ; rw [hcos] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin | hsin
  · exact ⟨θ, by ext i; fin_cases i <;> simp [hcos, hsin]⟩
  · exact ⟨-θ, by ext i; fin_cases i <;> simp [hcos, hsin]⟩

private noncomputable def rotToE0Equiv (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, -b * v 0 + a * v 1]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 - b * v 1, b * v 0 + a * v 1]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hTS : T.comp S = LinearMap.id := by
    ext v i; fin_cases i
    · change a * (a * v 0 - b * v 1) + b * (b * v 0 + a * v 1) = v 0
      linear_combination (v 0) * hab
    · change -b * (a * v 0 - b * v 1) + a * (b * v 0 + a * v 1) = v 1
      linear_combination (v 1) * hab
  have hST : S.comp T = LinearMap.id := by
    ext v i; fin_cases i
    · change a * (a * v 0 + b * v 1) - b * (-b * v 0 + a * v 1) = v 0
      linear_combination (v 0) * hab
    · change b * (a * v 0 + b * v 1) + a * (-b * v 0 + a * v 1) = v 1
      linear_combination (v 1) * hab
  { toLinearEquiv := LinearEquiv.ofLinearMap T S hTS hST
    norm_map' := fun v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change (a * v 0 + b * v 1) ^ 2 + (-b * v 0 + a * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hab }

/-- Any unit vector `u` in `EuclideanSpace ℝ (Fin 2)` can be mapped to
`EuclideanSpace.single 0 (1 : ℝ)` by a planar linear isometry equivalence. -/
theorem exists_linearIsometryEquiv_map_eq_e0 (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      Φ u = EuclideanSpace.single 0 (1 : ℝ) := by
  have hab : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hn : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
  refine ⟨rotToE0Equiv (u 0) (u 1) hab, ?_⟩
  ext i; fin_cases i
  · change u 0 * u 0 + u 1 * u 1 = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
    rw [PiLp.single_apply]; simp; linear_combination hab
  · change -u 1 * u 0 + u 0 * u 1 = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1
    rw [PiLp.single_apply]; simp; ring

private lemma ortho_solve {a b c d : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hcd : c ^ 2 + d ^ 2 = 1)
    (horth : a * c + b * d = 0) : (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  have hdet_sq : (a * d - b * c) ^ 2 = 1 := by
    calc (a * d - b * c) ^ 2 = (a * d - b * c) ^ 2 + (a * c + b * d) ^ 2 := by rw [horth]; ring
      _ = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
      _ = 1 := by rw [hab, hcd, mul_one]
  rcases sq_eq_one_iff.mp hdet_sq with hdet | hdet
  · refine Or.inl ⟨?_, ?_⟩
    · calc c = (a ^ 2 + b ^ 2) * c := by rw [hab, one_mul]
        _ = a * (a * c + b * d) - b * (a * d - b * c) := by ring
        _ = -b := by rw [horth, hdet]; ring
    · calc d = (a ^ 2 + b ^ 2) * d := by rw [hab, one_mul]
        _ = b * (a * c + b * d) + a * (a * d - b * c) := by ring
        _ = a := by rw [horth, hdet]; ring
  · refine Or.inr ⟨?_, ?_⟩
    · calc c = (a ^ 2 + b ^ 2) * c := by rw [hab, one_mul]
        _ = a * (a * c + b * d) - b * (a * d - b * c) := by ring
        _ = b := by rw [horth, hdet]; ring
    · calc d = (a ^ 2 + b ^ 2) * d := by rw [hab, one_mul]
        _ = b * (a * c + b * d) + a * (a * d - b * c) := by ring
        _ = -a := by rw [horth, hdet]; ring

/-- Every planar linear isometry equivalence acts on `unitCircleVec` either by rotation
`θ ↦ unitCircleVec (α + θ)` or by reflection `θ ↦ unitCircleVec (α - θ)`. -/
theorem linearIsometryEquiv_unitCircleVec
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ α : ℝ, (∀ θ : ℝ, Φ (unitCircleVec θ) = unitCircleVec (α + θ)) ∨
      (∀ θ : ℝ, Φ (unitCircleVec θ) = unitCircleVec (α - θ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hnorm0 : ‖Φ e₀‖ = 1 := by simp [e₀]
  have hnorm1 : ‖Φ e₁‖ = 1 := by simp [e₁]
  obtain ⟨α, hα⟩ := exists_unitCircleVec_eq_of_norm_eq_one hnorm0
  have hunit_decomp : ∀ θ : ℝ, unitCircleVec θ = Real.cos θ • e₀ + Real.sin θ • e₁ := fun θ ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hab : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hcd : (Φ e₁) 0 ^ 2 + (Φ e₁) 1 ^ 2 = 1 := by
    have hn : ‖Φ e₁‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
  have horth : Real.cos α * (Φ e₁) 0 + Real.sin α * (Φ e₁) 1 = 0 := by
    have hinner : ⟪Φ e₀, Φ e₁⟫ = 0 := by
      rw [Φ.inner_map_map, PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
    rw [← hα, PiLp.inner_apply, Fin.sum_univ_two] at hinner
    simpa [mul_comm] using hinner
  refine ⟨α, ?_⟩
  rcases ortho_solve hab hcd horth with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · left; intro θ; rw [hunit_decomp θ, map_add, map_smul, map_smul, ← hα]
    ext i; fin_cases i <;> simp [hc, hd, Real.cos_add, Real.sin_add] <;> ring
  · right; intro θ; rw [hunit_decomp θ, map_add, map_smul, map_smul, ← hα]
    ext i; fin_cases i <;> simp [hc, hd, Real.cos_sub, Real.sin_sub] <;> ring

end UnitCircleAndOrthogonal

/-! ### 2. Equally Spaced Circle Configurations and Circle Bounds -/

section CircleConfigurations

/-- Predicate stating that `C` consists of `C.card` equally spaced points on an origin-centered
circle of radius `r ≥ 0` starting at angle `θ₀`. -/
def IsEquallySpacedOnOriginCircle (C : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ r θ₀ : ℝ, 0 ≤ r ∧
    C = (Finset.range C.card).image fun j : ℕ ↦
      r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ))

/-- Definitional expansion of `PlanarDotProducts.IsEquallySpacedOnOriginCircle`. -/
theorem isEquallySpacedOnOriginCircle_def (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsEquallySpacedOnOriginCircle C =
      (∃ r θ₀ : ℝ, 0 ≤ r ∧
        C = (Finset.range C.card).image fun j : ℕ ↦
          r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ))) := by rfl

/-- Characterization equivalence for `PlanarDotProducts.IsEquallySpacedOnOriginCircle`. -/
@[simp, grind =]
theorem isEquallySpacedOnOriginCircle_iff {C : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsEquallySpacedOnOriginCircle C ↔
      ∃ r θ₀ : ℝ, 0 ≤ r ∧
        C = (Finset.range C.card).image fun j : ℕ ↦
          r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ)) := by rfl

/-- The empty point set is trivially equally spaced on an origin-centered circle. -/
theorem isEquallySpacedOnOriginCircle_empty :
    IsEquallySpacedOnOriginCircle (∅ : Finset (EuclideanSpace ℝ (Fin 2))) :=
  ⟨0, 0, le_rfl, by simp⟩

/-- Every singleton `{p}` is equally spaced on the origin-centered circle of radius `‖p‖`. -/
theorem isEquallySpacedOnOriginCircle_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    IsEquallySpacedOnOriginCircle ({p} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  by_cases hp : p = 0
  · subst hp; exact ⟨0, 0, le_rfl, by simp⟩
  · have hnorm : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hu : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
    obtain ⟨θ₀, hθ₀⟩ := exists_unitCircleVec_eq_of_norm_eq_one hu
    refine ⟨‖p‖, θ₀, norm_nonneg p, ?_⟩
    have hp_eq : ‖p‖ • unitCircleVec θ₀ = p := by
      rw [hθ₀, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
    simp [hp_eq]

/-- Every configuration equally spaced on an origin circle spans at most `1` supporting circle. -/
theorem card_supportingCircles_le_one_of_isEquallySpacedOnOriginCircle
    {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsEquallySpacedOnOriginCircle C) :
    (supportingCircles C).card ≤ 1 := by
  classical
  obtain ⟨r, θ₀, hr, hCeq⟩ := hC
  have hsub : supportingCircles C ⊆ {Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r} := by
    intro S hS; obtain ⟨p, hp, rfl⟩ := mem_supportingCircles_iff.mp hS; rw [hCeq] at hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    have hnorm : ‖r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ))‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr, norm_unitCircleVec, mul_one]
    rw [hnorm, Finset.mem_singleton]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Orthogonal symmetries preserve `IsEquallySpacedOnOriginCircle`. -/
theorem IsEquallySpacedOnOriginCircle.image_linearIsometryEquiv
    {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsEquallySpacedOnOriginCircle C)
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsEquallySpacedOnOriginCircle (C.image Φ) := by
  classical
  by_cases hC0 : C.card = 0
  · rw [Finset.card_eq_zero.mp hC0, Finset.image_empty]; exact isEquallySpacedOnOriginCircle_empty
  have hcard : (C.image Φ).card = C.card := Finset.card_image_of_injective C Φ.injective
  obtain ⟨r, θ₀, hr, hCeq⟩ := hC
  obtain ⟨α, hrot | hrefl⟩ := linearIsometryEquiv_unitCircleVec Φ
  · refine ⟨r, α + θ₀, hr, ?_⟩
    rw [hcard]; conv_lhs => rw [hCeq]
    ext x; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; refine ⟨j, hj, ?_⟩; rw [Φ.map_smul, hrot, add_assoc]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ)), ⟨j, hj, rfl⟩, ?_⟩
      rw [Φ.map_smul, hrot, add_assoc]
  · let θ₁ := α - θ₀ - 2 * Real.pi * ((C.card - 1 : ℕ) : ℝ) / (C.card : ℝ)
    refine ⟨r, θ₁, hr, ?_⟩
    rw [hcard]
    have hk : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC0
    have hangle : ∀ j : ℕ, j < C.card →
        θ₁ + 2 * Real.pi * ((C.card - 1 - j : ℕ) : ℝ) / (C.card : ℝ) =
          α - (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ)) := fun j hj ↦ by
      rw [Nat.cast_sub (by omega)]; simp only [θ₁]; field_simp [hk]; ring
    ext x; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩; rw [hCeq] at hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨C.card - 1 - j, by omega, ?_⟩
      rw [Φ.map_smul, hrefl, hangle j (Finset.mem_range.mp hj)]
    · rintro ⟨j', hj', rfl⟩
      have hj : C.card - 1 - j' < C.card := by omega
      have hjj' : C.card - 1 - (C.card - 1 - j') = j' := by omega
      have hmem0 : r • unitCircleVec
          (θ₀ + 2 * Real.pi * ((C.card - 1 - j' : ℕ) : ℝ) / (C.card : ℝ)) ∈
          (Finset.range C.card).image fun j : ℕ ↦
            r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ)) :=
        Finset.mem_image.mpr ⟨C.card - 1 - j', Finset.mem_range.mpr hj, rfl⟩
      rw [← hCeq] at hmem0
      exact ⟨_, hmem0, by rw [Φ.map_smul, hrefl, ← hangle (C.card - 1 - j') hj, hjj']⟩

/-- Scalar dilations (for every `c : ℝ`) preserve `IsEquallySpacedOnOriginCircle`. -/
theorem IsEquallySpacedOnOriginCircle.image_smul [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsEquallySpacedOnOriginCircle C) (c : ℝ) :
    IsEquallySpacedOnOriginCircle (C.image (c • ·)) := by
  by_cases hc : c = 0
  · subst hc; by_cases hCne : C.Nonempty
    · have himg : C.image ((0 : ℝ) • ·) = {0} := by
        ext x; simp only [Finset.mem_image, zero_smul, Finset.mem_singleton]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨y, hy⟩ := hCne; ⟨y, hy, h.symm⟩⟩
      rw [himg]; exact isEquallySpacedOnOriginCircle_singleton 0
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne, Finset.image_empty]
      exact isEquallySpacedOnOriginCircle_empty
  · have hcard : (C.image (c • ·)).card = C.card :=
      Finset.card_image_of_injective C (smul_right_injective _ hc)
    obtain ⟨r, θ₀, hr, hCeq⟩ := hC
    rcases le_or_gt 0 c with hc0 | hc0
    · refine ⟨c * r, θ₀, mul_nonneg hc0 hr, ?_⟩
      rw [hcard]; conv_lhs => rw [hCeq]
      ext x; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨j, hj, (smul_smul c r _).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ)), ⟨j, hj, rfl⟩,
          smul_smul c r _⟩
    · refine ⟨(-c) * r, θ₀ + Real.pi, mul_nonneg (neg_nonneg.mpr hc0.le) hr, ?_⟩
      rw [hcard]; conv_lhs => rw [hCeq]
      have hstep : ∀ j : ℕ,
          c • (r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ))) =
            ((-c) * r) • unitCircleVec
              (θ₀ + Real.pi + 2 * Real.pi * (j : ℝ) / (C.card : ℝ)) := fun j ↦ by
        have hang : θ₀ + Real.pi + 2 * Real.pi * (j : ℝ) / (C.card : ℝ) =
            (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ)) + Real.pi := by ring
        rw [hang, unitCircleVec_add_pi, smul_neg, smul_smul, ← neg_smul]; ring_nf
      ext x; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨j, hj, (hstep j).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (C.card : ℝ)), ⟨j, hj, rfl⟩,
          hstep j⟩

/-- Every finite subset `C` of an origin-centered circle `Metric.sphere 0 r` (`0 ≤ r`) satisfies
`C.card ≤ 2 * (dotProductSet C).card`. -/
theorem card_le_two_mul_card_dotProductSet_of_subset_sphere {r : ℝ} (hr : 0 ≤ r)
    {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hC : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) :
    C.card ≤ 2 * (dotProductSet C).card := by
  classical
  rcases hr.eq_or_lt with rfl | hr_pos
  · by_cases hCne : C.Nonempty
    · have hsub : C ⊆ {0} := fun p hp ↦ by
        have hmem : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 0 := hC hp
        rw [Metric.mem_sphere, dist_zero_right, norm_eq_zero] at hmem
        exact Finset.mem_singleton.mpr hmem
      have hC1 : C.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      have hD1 : 1 ≤ (dotProductSet C).card :=
        Finset.card_pos.mpr (dotProductSet_nonempty_iff.mpr hCne)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne]; simp
  · by_cases hCne : C.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hCne
      let p₀perp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-p₀ 1, p₀ 0]
      have hnorm_p₀ : p₀ 0 ^ 2 + p₀ 1 ^ 2 = r ^ 2 := by
        have hmem : p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := hC hp₀
        rw [Metric.mem_sphere, dist_zero_right] at hmem
        have hsq : ‖p₀‖ ^ 2 = r ^ 2 := by rw [hmem]
        rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
      have hq_norm : ∀ q ∈ C, q 0 ^ 2 + q 1 ^ 2 = r ^ 2 := fun q hq ↦ by
        have hmem : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := hC hq
        rw [Metric.mem_sphere, dist_zero_right] at hmem
        have hsq : ‖q‖ ^ 2 = r ^ 2 := by rw [hmem]
        rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
      have hperp_inner : ∀ q : EuclideanSpace ℝ (Fin 2),
          ⟪p₀perp, q⟫ = -p₀ 1 * q 0 + p₀ 0 * q 1 := fun q ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀perp, mul_comm]
      have hp0_inner : ∀ q : EuclideanSpace ℝ (Fin 2),
          ⟪p₀, q⟫ = p₀ 0 * q 0 + p₀ 1 * q 1 := fun q ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
      have hpyth : ∀ q ∈ C, ⟪p₀, q⟫ ^ 2 + ⟪p₀perp, q⟫ ^ 2 = r ^ 4 := fun q hq ↦ by
        have hq2 := hq_norm q hq
        rw [hp0_inner q, hperp_inner q]
        calc (p₀ 0 * q 0 + p₀ 1 * q 1) ^ 2 + (-p₀ 1 * q 0 + p₀ 0 * q 1) ^ 2
            = (p₀ 0 ^ 2 + p₀ 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2) := by ring
          _ = r ^ 2 * r ^ 2 := by rw [hnorm_p₀, hq2]
          _ = r ^ 4 := by ring
      have hdecomp : ∀ q : EuclideanSpace ℝ (Fin 2),
          (r ^ 2) • q = ⟪p₀, q⟫ • p₀ + ⟪p₀perp, q⟫ • p₀perp := fun q ↦ by
        ext i; fin_cases i
        · change r ^ 2 * q 0 = ⟪p₀, q⟫ * p₀ 0 + ⟪p₀perp, q⟫ * (-p₀ 1)
          rw [hp0_inner q, hperp_inner q]
          linear_combination -(q 0) * hnorm_p₀
        · change r ^ 2 * q 1 = ⟪p₀, q⟫ * p₀ 1 + ⟪p₀perp, q⟫ * p₀ 0
          rw [hp0_inner q, hperp_inner q]
          linear_combination -(q 1) * hnorm_p₀
      let D₀ : Finset ℝ := C.image (⟪p₀, ·⟫)
      have hfib : C.card = ∑ d ∈ D₀, (C.filter fun q ↦ ⟪p₀, q⟫ = d).card :=
        Finset.card_eq_sum_card_fiberwise fun q hq ↦ Finset.mem_image_of_mem _ hq
      have hfib_le : ∀ d ∈ D₀, (C.filter fun q ↦ ⟪p₀, q⟫ = d).card ≤ 2 := fun d _ ↦ by
        let F := C.filter fun q ↦ ⟪p₀, q⟫ = d
        let s : ℝ := Real.sqrt (r ^ 4 - d ^ 2)
        have hinj : Set.InjOn (⟪p₀perp, ·⟫) (F : Set (EuclideanSpace ℝ (Fin 2))) := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only at heq
          have hd₁ : ⟪p₀, q₁⟫ = d := (Finset.mem_filter.mp hq₁).2
          have hd₂ : ⟪p₀, q₂⟫ = d := (Finset.mem_filter.mp hq₂).2
          have hsmul : (r ^ 2) • q₁ = (r ^ 2) • q₂ := by
            rw [hdecomp q₁, hdecomp q₂, hd₁, hd₂, heq]
          exact smul_right_injective _ hr2_ne hsmul
        have hsub : F.image (⟪p₀perp, ·⟫) ⊆ {s, -s} := fun y hy ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
          have hqC : q ∈ C := (Finset.mem_filter.mp hq).1
          have hqd : ⟪p₀, q⟫ = d := (Finset.mem_filter.mp hq).2
          have hpy := hpyth q hqC; rw [hqd] at hpy
          have hsq : ⟪p₀perp, q⟫ ^ 2 = r ^ 4 - d ^ 2 := by linarith
          have hnonneg : 0 ≤ r ^ 4 - d ^ 2 := hsq ▸ sq_nonneg _
          have hs_sq : s ^ 2 = ⟪p₀perp, q⟫ ^ 2 := by rw [Real.sq_sqrt hnonneg, hsq]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq.symm with h | h <;> simp [h]
        calc F.card = (F.image (⟪p₀perp, ·⟫)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({s, -s} : Finset ℝ).card := Finset.card_le_card hsub
          _ ≤ 2 := (Finset.card_insert_le s {-s}).trans (by simp)
      have hD₀ : C.card ≤ 2 * D₀.card := by
        calc C.card = ∑ d ∈ D₀, (C.filter fun q ↦ ⟪p₀, q⟫ = d).card := hfib
          _ ≤ ∑ _ ∈ D₀, 2 := Finset.sum_le_sum hfib_le
          _ = 2 * D₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact hD₀.trans (Nat.mul_le_mul_left 2 (card_image_inner_le_card_dotProductSet hp₀))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne]; simp

/-- Every nonempty equally spaced circle configuration `C` satisfies
`(dotProductSet C).card = C.card / 2 + 1`. -/
theorem card_dotProductSet_of_isEquallySpacedOnOriginCircle
    {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hC : IsEquallySpacedOnOriginCircle C) (hCne : C.Nonempty) :
    (dotProductSet C).card = C.card / 2 + 1 := by
  classical
  obtain ⟨r, θ₀, hr, hCeq⟩ := isEquallySpacedOnOriginCircle_iff.mp hC
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hsub : C ⊆ {0} := fun p hp ↦ by
      rw [hCeq] at hp; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; simp
    have hC0 : C = {0} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (by
      obtain ⟨p, hp⟩ := hCne
      have hp0 := Finset.mem_singleton.mp (hsub hp)
      rwa [← hp0]))
    rw [hC0, dotProductSet_singleton]; simp
  · let m := C.card
    have hm_pos : 1 ≤ m := hCne.card_pos
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let c : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦
      r • unitCircleVec (θ₀ + 2 * Real.pi * (j : ℝ) / (m : ℝ))
    have hinner_cc : ∀ j k : ℕ,
        ⟪c j, c k⟫ = r ^ 2 * Real.cos (2 * Real.pi * ((j : ℝ) - (k : ℝ)) / (m : ℝ)) :=
      fun j k ↦ by
        simp only [c, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
          inner_unitCircleVec]
        have hang : (θ₀ + 2 * Real.pi * (j : ℝ) / (m : ℝ)) -
            (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ)) =
            2 * Real.pi * ((j : ℝ) - (k : ℝ)) / (m : ℝ) := by ring
        rw [hang]; ring
    let g : ℕ → ℝ := fun s ↦ r ^ 2 * Real.cos (2 * Real.pi * (s : ℝ) / (m : ℝ))
    have hset : dotProductSet C = (Finset.range (m / 2 + 1)).image g := by
      ext x; simp only [mem_dotProductSet_iff, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨p, hp, q, hq, rfl⟩
        rw [hCeq] at hp hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_range] at hj hk
        let d := if k ≤ j then j - k else k - j
        have hd_lt : d < m := by dsimp [d]; split_ifs <;> omega
        have hinner_d : ⟪c j, c k⟫ = g d := by
          dsimp [d, g]
          split_ifs with hkj
          · rw [hinner_cc j k, Nat.cast_sub hkj]
          · rw [real_inner_comm, hinner_cc k j, Nat.cast_sub (le_of_not_ge hkj)]
        rw [hinner_d]
        by_cases hdm : d ≤ m / 2
        · exact ⟨d, by omega, rfl⟩
        · refine ⟨m - d, by omega, ?_⟩
          dsimp [g]
          have harg : 2 * Real.pi * ((m - d : ℕ) : ℝ) / (m : ℝ) =
              2 * Real.pi - 2 * Real.pi * (d : ℝ) / (m : ℝ) := by
            rw [Nat.cast_sub hd_lt.le]; field_simp [hm_ne]
          rw [harg, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      · rintro ⟨s, hs, rfl⟩
        have hsm : s < m := by omega
        have h0m : 0 < m := hm_pos
        refine ⟨c s, ?_, c 0, ?_, ?_⟩
        · rw [hCeq]; exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hsm, rfl⟩
        · rw [hCeq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr h0m, rfl⟩
        · rw [hinner_cc s 0]; simp [g]
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    have hinj : Set.InjOn g (Finset.range (m / 2 + 1) : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
      have hcos : Real.cos (2 * Real.pi * (s₁ : ℝ) / (m : ℝ)) =
          Real.cos (2 * Real.pi * (s₂ : ℝ) / (m : ℝ)) := mul_left_cancel₀ hr2_ne heq
      have hmem : ∀ s : ℕ, s < m / 2 + 1 →
          2 * Real.pi * (s : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := fun s hs ↦ by
        refine ⟨by positivity, ?_⟩
        have h2s : (2 * (s : ℝ)) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ m)
        have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        rw [div_le_iff₀ hm_pos']
        nlinarith [Real.pi_pos]
      have harg_eq := Real.strictAntiOn_cos.injOn (hmem s₁ hs₁) (hmem s₂ hs₂) hcos
      have heq_real : (s₁ : ℝ) = (s₂ : ℝ) := by
        have h1 : 2 * Real.pi * (s₁ : ℝ) = 2 * Real.pi * (s₂ : ℝ) := by
          have := congrArg (· * (m : ℝ)) harg_eq
          simpa [div_mul_cancel₀ _ hm_ne] using this
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h1
      exact Nat.cast_injective heq_real
    rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]

end CircleConfigurations

/-! ### 3. Concrete Circle Configuration Witness -/

section CircleWitness

private noncomputable def e0Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def e1Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private lemma e0Vec_ne_e1Vec : e0Vec ≠ e1Vec := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e0Vec, e1Vec] at h0

private lemma e0Vec_ne_zero : e0Vec ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e0Vec] at h0

private lemma e1Vec_ne_zero : e1Vec ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp [e1Vec] at h1

private lemma inner_e0Vec_e0Vec : ⟪e0Vec, e0Vec⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0Vec]

private lemma inner_e1Vec_e1Vec : ⟪e1Vec, e1Vec⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e1Vec]

private lemma inner_e0Vec_e1Vec : ⟪e0Vec, e1Vec⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0Vec, e1Vec]

private lemma inner_e1Vec_e0Vec : ⟪e1Vec, e0Vec⟫ = 0 := by
  rw [real_inner_comm, inner_e0Vec_e1Vec]

private lemma span_e0_ne_span_e1 : Submodule.span ℝ {e0Vec} ≠ Submodule.span ℝ {e1Vec} := fun h ↦ by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self e1Vec)
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ht; simp [e0Vec, e1Vec] at h1

/-- Concrete benchmark for `IsEquallySpacedOnOriginCircle`: the rotated unit square
`{e₀, e₁, -e₀, -e₁}` has `4` points, lies on `1` supporting circle, spans `2` supporting lines,
and generates `3` dot products `{-1, 0, 1}`. -/
theorem isEquallySpacedOnOriginCircle_unitSquare_witness :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)),
      C.card = 4 ∧ IsEquallySpacedOnOriginCircle C ∧
        (supportingCircles C).card = 1 ∧ (supportingLines C).card = 2 ∧
        (dotProductSet C).card = 3 := by
  classical
  let C : Finset (EuclideanSpace ℝ (Fin 2)) := {e0Vec, e1Vec, -e0Vec, -e1Vec}
  have he0_ne0 : e0Vec ≠ -e0Vec := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e0Vec] at h0; linarith
  have he0_ne1 : e0Vec ≠ -e1Vec := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e0Vec, e1Vec] at h0
  have he1_ne0 : e1Vec ≠ -e0Vec := fun h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp [e0Vec, e1Vec] at h1
  have he1_ne1 : e1Vec ≠ -e1Vec := fun h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp [e1Vec] at h1; linarith
  have hCcard : C.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (fun h ↦ e0Vec_ne_e1Vec (neg_inj.mp h))]
    · simp [he1_ne0, he1_ne1]
    · simp [e0Vec_ne_e1Vec, he0_ne0, he0_ne1]
  have heq_sp : IsEquallySpacedOnOriginCircle C := by
    refine ⟨1, 0, zero_le_one, ?_⟩; rw [hCcard]; ext x
    simp only [C, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range,
      one_smul, zero_add]
    have h0 : unitCircleVec (2 * Real.pi * ((0 : ℕ) : ℝ) / 4) = e0Vec := by
      ext i; fin_cases i <;> simp [e0Vec]
    have h1 : unitCircleVec (2 * Real.pi * ((1 : ℕ) : ℝ) / 4) = e1Vec := by
      rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 4 = Real.pi / 2 by ring]
      ext i; fin_cases i <;> simp [e1Vec]
    have h2 : unitCircleVec (2 * Real.pi * ((2 : ℕ) : ℝ) / 4) = -e0Vec := by
      rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 4 = Real.pi by ring]
      ext i; fin_cases i <;> simp [e0Vec]
    have h3 : unitCircleVec (2 * Real.pi * ((3 : ℕ) : ℝ) / 4) = -e1Vec := by
      rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi / 2 + Real.pi by ring]
      ext i; fin_cases i <;> simp [e1Vec]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by norm_num, h0⟩
      · exact ⟨1, by norm_num, h1⟩
      · exact ⟨2, by norm_num, h2⟩
      · exact ⟨3, by norm_num, h3⟩
    · rintro ⟨j, hj, rfl⟩
      interval_cases j <;> [exact Or.inl h0; exact Or.inr (Or.inl h1);
        exact Or.inr (Or.inr (Or.inl h2)); exact Or.inr (Or.inr (Or.inr h3))]
  have hcircles_card : (supportingCircles C).card = 1 :=
    le_antisymm (card_supportingCircles_le_one_of_isEquallySpacedOnOriginCircle heq_sp)
      (Finset.card_pos.mpr ⟨Metric.sphere 0 ‖e0Vec‖,
        mem_supportingCircles_iff.mpr ⟨e0Vec, by simp [C], rfl⟩⟩)
  have hlines_eq : supportingLines C =
      {Submodule.span ℝ {e0Vec}, Submodule.span ℝ {e1Vec}} := by
    ext ℓ; simp only [mem_supportingLines_iff, C, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl (by rw [show -e0Vec = (-1 : ℝ) • e0Vec by simp,
          Submodule.span_singleton_smul_eq (neg_ne_zero.mpr one_ne_zero).isUnit e0Vec])
      · exact Or.inr (by rw [show -e1Vec = (-1 : ℝ) • e1Vec by simp,
          Submodule.span_singleton_smul_eq (neg_ne_zero.mpr one_ne_zero).isUnit e1Vec])
    · rintro (rfl | rfl)
      · exact ⟨e0Vec, Or.inl rfl, e0Vec_ne_zero, rfl⟩
      · exact ⟨e1Vec, Or.inr (Or.inl rfl), e1Vec_ne_zero, rfl⟩
  have hdots_eq : dotProductSet C = {-1, 0, 1} := by
    ext x; simp only [mem_dotProductSet_iff, C, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, q, rfl | rfl | rfl | rfl, rfl⟩ <;>
        simp only [inner_neg_left, inner_neg_right, neg_neg, inner_e0Vec_e0Vec,
          inner_e1Vec_e1Vec, inner_e0Vec_e1Vec, inner_e1Vec_e0Vec, neg_zero] <;>
        simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨e0Vec, Or.inl rfl, -e0Vec, Or.inr (Or.inr (Or.inl rfl)),
          by rw [inner_neg_right, inner_e0Vec_e0Vec]⟩
      · exact ⟨e0Vec, Or.inl rfl, e1Vec, Or.inr (Or.inl rfl), inner_e0Vec_e1Vec⟩
      · exact ⟨e0Vec, Or.inl rfl, e0Vec, Or.inl rfl, inner_e0Vec_e0Vec⟩
  exact ⟨C, hCcard, heq_sp, hcircles_card, by rw [hlines_eq, Finset.card_pair span_e0_ne_span_e1],
    by rw [hdots_eq, Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]⟩

end CircleWitness

end PlanarDotProducts
