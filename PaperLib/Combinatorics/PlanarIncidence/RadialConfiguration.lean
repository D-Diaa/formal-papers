module

public import PaperLib.Combinatorics.PlanarIncidence.DotProductSet

/-!
# Radial Geometric Progressions and Line–Circle Dot-Product Bounds

Defines geometric progressions along origin lines `IsGeomProgOnOriginLine` in real inner product
spaces, proves the linear lower bound `|L| ≤ |D(L)|` on `1`-dimensional subspaces and the exact
formula `|D(L)| = 2 |L| - 1` for radial geometric progressions of ratio `r ∉ {0, 1, -1}`, and
establishes the radial line–circle intersection bounds `|P ∩ ℓ| ≤ 2 |supportingCircles P|` and
`|P| ≤ 2 |supportingLines P| |supportingCircles P|`. All results are proved under standard Lean
axioms.

## Main declarations

- **Radial geometric progressions**:
  `PlanarDotProducts.IsGeomProgOnOriginLine`, `PlanarDotProducts.isGeomProgOnOriginLine_def`,
  `PlanarDotProducts.isGeomProgOnOriginLine_iff`,
  `PlanarDotProducts.isGeomProgOnOriginLine_empty`,
  `PlanarDotProducts.isGeomProgOnOriginLine_singleton`,
  `PlanarDotProducts.card_supportingLines_le_one_of_isGeomProgOnOriginLine`,
  `PlanarDotProducts.IsGeomProgOnOriginLine.image_linearIsometryEquiv`,
  `PlanarDotProducts.IsGeomProgOnOriginLine.image_smul`.
- **Line dot-product bounds and radial line–circle intersections**:
  `PlanarDotProducts.card_image_inner_eq_card_of_subset_line`,
  `PlanarDotProducts.card_le_card_dotProductSet_of_subset_line`,
  `PlanarDotProducts.card_dotProductSet_of_isGeomProgOnOriginLine_ne`,
  `PlanarDotProducts.card_dotProductSet_of_isGeomProgOnOriginLine`,
  `PlanarDotProducts.card_filter_mem_line_le_two_mul_card_supportingCircles`,
  `PlanarDotProducts.card_le_two_mul_card_supportingLines_mul_card_supportingCircles`,
  `PlanarDotProducts.isGeomProgOnOriginLine_powTwo_witness`.
-/

public section

namespace PlanarDotProducts

open scoped RealInnerProductSpace

/-! ### 1. Radial Geometric Progressions, Line Bounds, and Line–Circle Intersections -/

section LineConfigurations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eq_span_singleton_of_mem_of_finrank_eq_one {ℓ : Submodule ℝ E}
    (hℓ : Module.finrank ℝ ℓ = 1) {v : E} (hvℓ : v ∈ ℓ) (hv0 : v ≠ 0) :
    Submodule.span ℝ {v} = ℓ := by
  have hle : Submodule.span ℝ {v} ≤ ℓ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvℓ)
  have hfin : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
  have hfd : FiniteDimensional ℝ ℓ := Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hℓ.symm)

private lemma exists_unit_dir_of_finrank_eq_one {ℓ : Submodule ℝ E}
    (hℓ : Module.finrank ℝ ℓ = 1) :
    ∃ u : E, u ∈ ℓ ∧ ‖u‖ = 1 ∧ u ≠ 0 ∧ ∀ x ∈ ℓ, ∃ t : ℝ, t • u = x := by
  obtain ⟨v, hv0, _⟩ := (finrank_eq_one_iff' (K := ℝ) (V := ℓ)).mp hℓ
  have hv_ne : (v : E) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hnorm_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hv_ne
  let u : E := ‖(v : E)‖⁻¹ • (v : E)
  have huℓ : u ∈ ℓ := ℓ.smul_mem _ v.2
  have hunorm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hunorm; norm_num at hunorm
  have hspan : Submodule.span ℝ {u} = ℓ :=
    eq_span_singleton_of_mem_of_finrank_eq_one hℓ huℓ hu0
  refine ⟨u, huℓ, hunorm, hu0, fun x hx ↦ ?_⟩
  rw [← hspan] at hx
  exact Submodule.mem_span_singleton.mp hx

/-- Predicate stating that `L` forms a geometric progression `(r ^ j) • v` (`0 ≤ j < L.card`)
for some nonzero direction vector `v ≠ 0` in `E`. -/
def IsGeomProgOnOriginLine (r : ℝ) (L : Finset E) : Prop :=
  ∃ v : E, v ≠ 0 ∧
    L = @Finset.image _ _ (Classical.decEq E) (fun j : ℕ ↦ (r ^ j) • v) (Finset.range L.card)

/-- Definitional expansion of `PlanarDotProducts.IsGeomProgOnOriginLine`. -/
theorem isGeomProgOnOriginLine_def [DecidableEq E] (r : ℝ) (L : Finset E) :
    IsGeomProgOnOriginLine r L ↔
      ∃ v : E, v ≠ 0 ∧ L = (Finset.range L.card).image fun j : ℕ ↦ (r ^ j) • v := by
  unfold IsGeomProgOnOriginLine
  constructor
  · rintro ⟨v, hv0, hL⟩
    refine ⟨v, hv0, ?_⟩
    ext x
    have hx := congrArg (x ∈ ·) hL
    simpa only [Finset.mem_image] using hx.to_iff
  · rintro ⟨v, hv0, hL⟩
    refine ⟨v, hv0, ?_⟩
    ext x
    have hx := congrArg (x ∈ ·) hL
    simpa only [Finset.mem_image] using hx.to_iff

/-- Characterization equivalence for `PlanarDotProducts.IsGeomProgOnOriginLine`. -/
@[simp, grind =]
theorem isGeomProgOnOriginLine_iff [DecidableEq E] {r : ℝ} {L : Finset E} :
    IsGeomProgOnOriginLine r L ↔
      ∃ v : E, v ≠ 0 ∧ L = (Finset.range L.card).image fun j : ℕ ↦ (r ^ j) • v :=
  isGeomProgOnOriginLine_def r L

/-- In a nontrivial space, the empty point set is trivially a geometric progression on an origin
line. -/
theorem isGeomProgOnOriginLine_empty [Nontrivial E] (r : ℝ) :
    IsGeomProgOnOriginLine r (∅ : Finset E) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact isGeomProgOnOriginLine_iff.mpr ⟨v, hv, by simp⟩

/-- A nonzero singleton `{p}` is a geometric progression of length `1` on an origin line. -/
theorem isGeomProgOnOriginLine_singleton (r : ℝ) {p : E} (hp : p ≠ 0) :
    IsGeomProgOnOriginLine r ({p} : Finset E) := by
  classical exact isGeomProgOnOriginLine_iff.mpr ⟨p, hp, by simp⟩

/-- Every geometric progression on an origin line spans at most `1` supporting line. -/
theorem card_supportingLines_le_one_of_isGeomProgOnOriginLine {r : ℝ} {L : Finset E}
    (hL : IsGeomProgOnOriginLine r L) : (supportingLines L).card ≤ 1 := by
  classical
  obtain ⟨v, _, hLeq⟩ := isGeomProgOnOriginLine_iff.mp hL
  have hsub : supportingLines L ⊆ {Submodule.span ℝ {v}} := by
    intro ℓ hℓ; obtain ⟨p, hp, hp0, rfl⟩ := mem_supportingLines_iff.mp hℓ; rw [hLeq] at hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    have hrj : r ^ j ≠ 0 := fun h0 ↦ hp0 (by simp [h0])
    rw [Submodule.span_singleton_smul_eq hrj.isUnit v, Finset.mem_singleton]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Linear isometry equivalences preserve `IsGeomProgOnOriginLine r`. -/
theorem IsGeomProgOnOriginLine.image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [DecidableEq F] {r : ℝ} {L : Finset E}
    (hL : IsGeomProgOnOriginLine r L) (Φ : E ≃ₗᵢ[ℝ] F) :
    IsGeomProgOnOriginLine r (L.image Φ) := by
  classical
  obtain ⟨v, hv0, hLeq⟩ := isGeomProgOnOriginLine_iff.mp hL
  refine isGeomProgOnOriginLine_iff.mpr ⟨Φ v, fun h ↦ hv0 (Φ.injective (by simpa using h)), ?_⟩
  have hcard : (L.image Φ).card = L.card := Finset.card_image_of_injective L Φ.injective
  ext y; simp only [Finset.mem_image, Finset.mem_range, hcard]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [hLeq] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j, Finset.mem_range.mp hj, (Φ.map_smul (r ^ j) v).symm⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(r ^ j) • v, ?_, Φ.map_smul (r ^ j) v⟩
    rw [hLeq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

/-- Nonzero scalar dilations preserve `IsGeomProgOnOriginLine r`. -/
theorem IsGeomProgOnOriginLine.image_smul [DecidableEq E] {r : ℝ} {L : Finset E}
    (hL : IsGeomProgOnOriginLine r L) {c : ℝ} (hc : c ≠ 0) :
    IsGeomProgOnOriginLine r (L.image (c • ·)) := by
  obtain ⟨v, hv0, hLeq⟩ := isGeomProgOnOriginLine_iff.mp hL
  refine isGeomProgOnOriginLine_iff.mpr ⟨c • v, smul_ne_zero hc hv0, ?_⟩
  rw [Finset.card_image_of_injective L (smul_right_injective _ hc)]; conv_lhs => rw [hLeq]
  rw [Finset.image_image]; exact Finset.image_congr fun j _ ↦ smul_comm c (r ^ j) v

/-- Fixing a nonzero point `p₀` in a finite subset `L` of a `1`-dimensional linear subspace `ℓ`,
the pinned dot-product map `q ↦ ⟪p₀, q⟫` is injective on `L`, so `(L.image (⟪p₀, ·⟫)).card =
L.card`. -/
theorem card_image_inner_eq_card_of_subset_line [DecidableEq ℝ] {ℓ : Submodule ℝ E}
    (hℓ : Module.finrank ℝ ℓ = 1) {L : Finset E} (hL : (L : Set E) ⊆ ℓ) {p₀ : E}
    (hp₀ : p₀ ∈ L) (hp₀_ne : p₀ ≠ 0) : (L.image (⟪p₀, ·⟫)).card = L.card := by
  have hspan : Submodule.span ℝ {p₀} = ℓ :=
    eq_span_singleton_of_mem_of_finrank_eq_one hℓ (hL hp₀) hp₀_ne
  have hnorm : ‖p₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₀_ne)
  refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
  have hq₁_span : q₁ ∈ Submodule.span ℝ {p₀} := hspan ▸ hL hq₁
  have hq₂_span : q₂ ∈ Submodule.span ℝ {p₀} := hspan ▸ hL hq₂
  obtain ⟨t₁, ht₁⟩ := Submodule.mem_span_singleton.mp hq₁_span
  obtain ⟨t₂, ht₂⟩ := Submodule.mem_span_singleton.mp hq₂_span
  have heq' : t₁ * ‖p₀‖ ^ 2 = t₂ * ‖p₀‖ ^ 2 := by
    rw [← ht₁, ← ht₂, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at heq
    exact heq
  have ht : t₁ = t₂ := mul_right_cancel₀ hnorm heq'
  rw [← ht₁, ← ht₂, ht]

/-- Every finite subset `L` of a `1`-dimensional linear subspace `ℓ` satisfies
`L.card ≤ (dotProductSet L).card`. -/
theorem card_le_card_dotProductSet_of_subset_line {ℓ : Submodule ℝ E}
    (hℓ : Module.finrank ℝ ℓ = 1) {L : Finset E} (hL : (L : Set E) ⊆ ℓ) :
    L.card ≤ (dotProductSet L).card := by
  classical
  by_cases hne : ∃ p₀ ∈ L, p₀ ≠ 0
  · obtain ⟨p₀, hp₀, hp₀_ne⟩ := hne
    exact (card_image_inner_eq_card_of_subset_line hℓ hL hp₀ hp₀_ne).symm.trans_le
      (card_image_inner_le_card_dotProductSet hp₀)
  · push Not at hne
    by_cases hLne : L.Nonempty
    · have hsub : L ⊆ {0} := fun p hp ↦ Finset.mem_singleton.mpr (hne p hp)
      have hL1 : L.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      have hD1 : 1 ≤ (dotProductSet L).card :=
        Finset.card_pos.mpr (dotProductSet_nonempty_iff.mpr hLne)
      exact hL1.trans hD1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hLne]; simp

/-- A nonempty geometric progression `L` of ratio `r ∉ {0, 1, -1}` on a line through the origin
determines exactly `2 * L.card - 1` distinct dot products (including negative ratios `r < 0`,
`r ≠ -1`). -/
theorem card_dotProductSet_of_isGeomProgOnOriginLine_ne {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hr_neg1 : r ≠ -1) {L : Finset E} (hL : IsGeomProgOnOriginLine r L) (hLne : L.Nonempty) :
    (dotProductSet L).card = 2 * L.card - 1 := by
  classical
  obtain ⟨v, hv0, hLeq⟩ := isGeomProgOnOriginLine_iff.mp hL
  have hpos : 0 < L.card := hLne.card_pos
  have hvnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
  have hset : dotProductSet L =
      (Finset.range (2 * L.card - 1)).image fun m : ℕ ↦ (r ^ m) * ‖v‖ ^ 2 := by
    ext x; simp only [mem_dotProductSet_iff, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩; rw [hLeq] at hp hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_range] at hi hj
      refine ⟨i + j, by omega, ?_⟩
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, pow_add]; ring
    · rintro ⟨m, hm, rfl⟩
      have hex : ∃ i < L.card, ∃ j < L.card, i + j = m := by
        by_cases hml : m < L.card
        · exact ⟨m, hml, 0, hpos, Nat.add_zero m⟩
        · exact ⟨L.card - 1, by omega, m - (L.card - 1), by omega, by omega⟩
      obtain ⟨i, hi, j, hj, rfl⟩ := hex
      refine ⟨(r ^ i) • v, ?_, (r ^ j) • v, ?_, ?_⟩
      · rw [hLeq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · rw [hLeq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq, pow_add]; ring
  have habs_pos : 0 < |r| := abs_pos.mpr hr0
  have habs_ne : |r| ≠ 1 := fun h ↦ by
    rcases (abs_eq zero_le_one).mp h with rfl | rfl
    · exact hr1 rfl
    · exact hr_neg1 rfl
  have hinj : Function.Injective (fun m : ℕ ↦ (r ^ m) * ‖v‖ ^ 2) := fun m₁ m₂ hm ↦ by
    have hpow : r ^ m₁ = r ^ m₂ := mul_right_cancel₀ hvnorm hm
    have habs_pow : |r| ^ m₁ = |r| ^ m₂ := by rw [← abs_pow, ← abs_pow, hpow]
    rcases lt_or_gt_of_ne habs_ne with hlt | hgt
    · exact (pow_right_strictAnti₀ habs_pos hlt).injective habs_pow
    · exact (pow_right_strictMono₀ hgt).injective habs_pow
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Positive-ratio specialization: a nonempty geometric progression `L` of ratio `r > 0`, `r ≠ 1`
on a line through the origin determines `2 * L.card - 1` distinct dot products. -/
theorem card_dotProductSet_of_isGeomProgOnOriginLine {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1)
    {L : Finset E} (hL : IsGeomProgOnOriginLine r L) (hLne : L.Nonempty) :
    (dotProductSet L).card = 2 * L.card - 1 :=
  card_dotProductSet_of_isGeomProgOnOriginLine_ne hr0.ne' hr1 (by linarith) hL hLne

/-- Any collinear subset `L ⊆ P` contained in a `1`-dimensional linear subspace `ℓ` has size at
most `2 * (supportingCircles P).card`. -/
theorem card_filter_mem_line_le_two_mul_card_supportingCircles {ℓ : Submodule ℝ E}
    (hℓ : Module.finrank ℝ ℓ = 1) {L P : Finset E} (hLP : L ⊆ P) (hLℓ : (L : Set E) ⊆ ℓ) :
    L.card ≤ 2 * (supportingCircles P).card := by
  classical
  obtain ⟨u, _, hunorm, hu0, hu_span⟩ := exists_unit_dir_of_finrank_eq_one hℓ
  have hnt : Nontrivial E := ⟨⟨u, 0, hu0⟩⟩
  let f : E → Set E := fun p ↦ Metric.sphere (0 : E) ‖p‖
  have hmaps : ∀ p ∈ L, f p ∈ supportingCircles P := fun p hp ↦
    mem_supportingCircles_iff.mpr ⟨p, hLP hp, rfl⟩
  have hfib : L.card = ∑ S ∈ supportingCircles P, (L.filter fun p ↦ f p = S).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfib_le : ∀ S ∈ supportingCircles P, (L.filter fun p ↦ f p = S).card ≤ 2 := fun S hS ↦ by
    obtain ⟨p₀, _, rfl⟩ := mem_supportingCircles_iff.mp hS
    let r := ‖p₀‖
    have hsub : L.filter (fun p ↦ f p = Metric.sphere (0 : E) r) ⊆ {r • u, (-r) • u} :=
      fun p hp ↦ by
        have hpL : p ∈ L := (Finset.mem_filter.mp hp).1
        have hfp : f p = Metric.sphere (0 : E) r := (Finset.mem_filter.mp hp).2
        have hp_norm : ‖p‖ = r :=
          (@sphere_zero_eq_iff_of_nonneg E _ _ hnt _ _ (norm_nonneg p)).mp hfp
        obtain ⟨t, rfl⟩ := hu_span p (hLℓ hpL)
        have ht_abs : |t| = r := by
          simpa [norm_smul, Real.norm_eq_abs, hunorm, mul_one] using hp_norm
        rcases (abs_eq (norm_nonneg p₀)).mp ht_abs with ht | ht
        · rw [ht]; exact Finset.mem_insert_self _ _
        · rw [ht]; exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le (r • u) {(-r) • u}).trans (by simp))
  calc L.card = ∑ S ∈ supportingCircles P, (L.filter fun p ↦ f p = S).card := hfib
    _ ≤ ∑ _ ∈ supportingCircles P, 2 := Finset.sum_le_sum hfib_le
    _ = 2 * (supportingCircles P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For every finite point set `P` with `2 ≤ P.card`,
`P.card ≤ 2 * (supportingLines P).card * (supportingCircles P).card`. -/
theorem card_le_two_mul_card_supportingLines_mul_card_supportingCircles {P : Finset E}
    (hP : 2 ≤ P.card) : P.card ≤ 2 * (supportingLines P).card * (supportingCircles P).card := by
  obtain ⟨ℓ, hℓ, L, hL_iff, hpop⟩ := exists_popular_supportingLine_card hP
  have hline : L.card ≤ 2 * (supportingCircles P).card :=
    card_filter_mem_line_le_two_mul_card_supportingCircles
      (finrank_eq_one_of_mem_supportingLines hℓ)
      (fun _ hx ↦ ((hL_iff _).mp hx).1)
      (fun _ hx ↦ ((hL_iff _).mp hx).2)
  calc P.card ≤ L.card * (supportingLines P).card := hpop
    _ ≤ (2 * (supportingCircles P).card) * (supportingLines P).card :=
        Nat.mul_le_mul_right _ hline
    _ = 2 * (supportingLines P).card * (supportingCircles P).card := by ring

end LineConfigurations

/-! ### 2. Concrete Radial Progression Witness -/

section RadialWitness

private noncomputable def e0Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private lemma e0Vec_ne_zero : e0Vec ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e0Vec] at h0

private lemma smul_e0Vec_ne {a b : ℝ} (hab : a ≠ b) : a • e0Vec ≠ b • e0Vec := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  dsimp [e0Vec] at h0; rw [Pi.single_eq_same, mul_one, mul_one] at h0; exact hab h0

/-- Concrete benchmark for `IsGeomProgOnOriginLine`: `{e₀, 2 • e₀, 4 • e₀, 8 • e₀}` has `4`
points, spans `1` supporting line, `4` supporting circles, and `7` distinct dot products. -/
theorem isGeomProgOnOriginLine_powTwo_witness :
    ∃ L : Finset (EuclideanSpace ℝ (Fin 2)),
      L.card = 4 ∧ IsGeomProgOnOriginLine (2 : ℝ) L ∧
        (supportingLines L).card = 1 ∧ (supportingCircles L).card = 4 ∧
        (dotProductSet L).card = 7 := by
  classical
  let L : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {e0Vec, (2 : ℝ) • e0Vec, (4 : ℝ) • e0Vec, (8 : ℝ) • e0Vec}
  have hLcard : L.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (smul_e0Vec_ne (by norm_num))]
    · simp [smul_e0Vec_ne (by norm_num : (2 : ℝ) ≠ 4), smul_e0Vec_ne (by norm_num : (2 : ℝ) ≠ 8)]
    · have h12 : e0Vec ≠ (2 : ℝ) • e0Vec :=
        by simpa using smul_e0Vec_ne (by norm_num : (1 : ℝ) ≠ 2)
      have h14 : e0Vec ≠ (4 : ℝ) • e0Vec :=
        by simpa using smul_e0Vec_ne (by norm_num : (1 : ℝ) ≠ 4)
      have h18 : e0Vec ≠ (8 : ℝ) • e0Vec :=
        by simpa using smul_e0Vec_ne (by norm_num : (1 : ℝ) ≠ 8)
      simp [h12, h14, h18]
  have hgeom : IsGeomProgOnOriginLine (2 : ℝ) L := by
    refine isGeomProgOnOriginLine_iff.mpr ⟨e0Vec, e0Vec_ne_zero, ?_⟩
    rw [hLcard]; ext x
    simp only [L, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num⟩
    · rintro ⟨j, hj, rfl⟩
      interval_cases j
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Or.inl (by norm_num)))
      · exact Or.inr (Or.inr (Or.inr (by norm_num)))
  have hlines_card : (supportingLines L).card = 1 :=
    le_antisymm (card_supportingLines_le_one_of_isGeomProgOnOriginLine hgeom)
      (Finset.card_pos.mpr ⟨Submodule.span ℝ {e0Vec},
        mem_supportingLines_of_mem_ne_zero (by simp [L]) e0Vec_ne_zero⟩)
  have hnorm0 : ‖e0Vec‖ = 1 := by simp [e0Vec]
  have hsm : ∀ c : ℝ, 0 ≤ c → ‖c • e0Vec‖ = c := fun c hc ↦ by
    rw [norm_smul, Real.norm_of_nonneg hc, hnorm0, mul_one]
  have hradii_eq : supportingRadii L = {1, 2, 4, 8} := by
    ext r; simp only [mem_supportingRadii_iff, L, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl hnorm0
      · exact Or.inr (Or.inl (hsm 2 (by norm_num)))
      · exact Or.inr (Or.inr (Or.inl (hsm 4 (by norm_num))))
      · exact Or.inr (Or.inr (Or.inr (hsm 8 (by norm_num))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨e0Vec, Or.inl rfl, hnorm0⟩
      · exact ⟨(2 : ℝ) • e0Vec, Or.inr (Or.inl rfl), hsm 2 (by norm_num)⟩
      · exact ⟨(4 : ℝ) • e0Vec, Or.inr (Or.inr (Or.inl rfl)), hsm 4 (by norm_num)⟩
      · exact ⟨(8 : ℝ) • e0Vec, Or.inr (Or.inr (Or.inr rfl)), hsm 8 (by norm_num)⟩
  have hcircles_card : (supportingCircles L).card = 4 := by
    rw [card_supportingCircles_eq_card_supportingRadii, hradii_eq,
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_pair (by norm_num)]
  have hdots_card : (dotProductSet L).card = 7 := by
    have h := card_dotProductSet_of_isGeomProgOnOriginLine (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1) hgeom ⟨e0Vec, by simp [L]⟩
    rwa [hLcard] at h
  exact ⟨L, hLcard, hgeom, hlines_card, hcircles_card, hdots_card⟩

end RadialWitness

end PlanarDotProducts
