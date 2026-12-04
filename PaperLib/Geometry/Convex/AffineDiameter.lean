module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Affine Diameters, Hammer's Segment Theorem, and Planar Normalization

This module develops the theory of affine diameters of compact convex sets in real inner product
spaces, culminating in Hammer's affine diameter theorem (Hammer 1951, 1963; Soltan 2005, Fact 3.3)
and the planar affine-diameter normalization corollary:

- **Affine diameters** (`Convex.IsAffineDiameter`): ordered pairs `(a, b)` of points in `K`
  separated by two parallel supporting hyperplanes with normal `u ≠ 0` satisfying
  `⟪a, u⟫ ≤ ⟪x, u⟫ ≤ ⟪b, u⟫` for all `x ∈ K` and `⟪a, u⟫ < ⟪b, u⟫`, together with definitional
  unfolding, symmetry, distinctness of endpoints, translation invariance, and linear-equivalence
  transfer.
- **Hammer's theorem for origin-interior bodies**
  (`Convex.exists_isAffineDiameter_mem_segment_of_zero_mem_interior`): for a compact convex body
  `K` with `0 ∈ interior K` in a nontrivial finite-dimensional real inner product space, minimizing
  `p ↦ gauge K (-p)` on `frontier K` yields an affine diameter containing `0` in its segment.
- **Hammer's affine diameter theorem** (`Convex.exists_isAffineDiameter_mem_segment`): for any
  compact convex set `K` with nonempty interior in a nontrivial finite-dimensional real inner
  product space, every point `x₀ ∈ K` lies on at least one affine diameter of `K`.
- **Planar affine-diameter normalization** (`Convex.exists_linearEquiv_proj_eq_inter_e2Perp`): on
  `EuclideanSpace ℝ (Fin 2)`, any compact convex set `K` with nonempty interior and `0 ∈ K` admits
  a linear automorphism `T` such that projection onto the first coordinate axis leaves `T '' K`
  invariant and `T '' K ∩ {y | y 1 = 0}` is a nondegenerate closed interval
  `{y | y 0 ∈ Icc (-c) d ∧ y 1 = 0}` with `0 ≤ c`, `0 ≤ d`, and `0 < c + d`.
- **Witnesses**: antipodal diameter on the planar unit disk
  (`Convex.isAffineDiameter_closedBall_two`) and nonexistence of affine diameters for singletons
  (`Convex.not_isAffineDiameter_singleton`, `Convex.not_isAffineDiameter_singleton_zero_two`).

## Main declarations

- `Convex.IsAffineDiameter`, `Convex.isAffineDiameter_def`, `Convex.isAffineDiameter_iff`,
  `Convex.IsAffineDiameter.symm`, `Convex.isAffineDiameter_comm`, `Convex.IsAffineDiameter.ne`,
  `Convex.IsAffineDiameter.mem_left`, `Convex.IsAffineDiameter.mem_right`,
  `Convex.IsAffineDiameter.vadd`, `Convex.IsAffineDiameter.image_linearEquiv`,
  `Convex.isAffineDiameter_image_linearEquiv`.
- `Convex.exists_isAffineDiameter_mem_segment_of_zero_mem_interior`: origin-interior Hammer lemma.
- `Convex.exists_isAffineDiameter_mem_segment`: Hammer's affine diameter theorem.
- `Convex.exists_linearEquiv_proj_eq_inter_e2Perp`: planar affine-diameter normalization.
- `Convex.isAffineDiameter_closedBall_two`, `Convex.not_isAffineDiameter_singleton`,
  `Convex.not_isAffineDiameter_singleton_zero_two`: concrete positive and sharpness witnesses.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Definition and basic invariants of affine diameters -/

section AffineDiameterDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An ordered pair `(a, b)` of points in `E` is an **affine diameter** of `K : Set E` if
`a ∈ K`, `b ∈ K`, and there exists `u ≠ 0` such that `⟪a, u⟫ ≤ ⟪x, u⟫ ≤ ⟪b, u⟫` for all
`x ∈ K` and `⟪a, u⟫ < ⟪b, u⟫`. -/
def IsAffineDiameter (K : Set E) (a b : E) : Prop :=
  a ∈ K ∧ b ∈ K ∧ ∃ u : E, u ≠ 0 ∧ (∀ x ∈ K, ⟪x, u⟫ ≤ ⟪b, u⟫) ∧
    (∀ x ∈ K, ⟪a, u⟫ ≤ ⟪x, u⟫) ∧ ⟪a, u⟫ < ⟪b, u⟫

/-- Definitional unfolding of `Convex.IsAffineDiameter`. -/
theorem isAffineDiameter_def (K : Set E) (a b : E) :
    IsAffineDiameter K a b =
      (a ∈ K ∧ b ∈ K ∧ ∃ u : E, u ≠ 0 ∧ (∀ x ∈ K, ⟪x, u⟫ ≤ ⟪b, u⟫) ∧
        (∀ x ∈ K, ⟪a, u⟫ ≤ ⟪x, u⟫) ∧ ⟪a, u⟫ < ⟪b, u⟫) :=
  rfl

/-- Characterization of `Convex.IsAffineDiameter`. -/
@[simp, grind =]
theorem isAffineDiameter_iff {K : Set E} {a b : E} :
    IsAffineDiameter K a b ↔
      a ∈ K ∧ b ∈ K ∧ ∃ u : E, u ≠ 0 ∧ (∀ x ∈ K, ⟪x, u⟫ ≤ ⟪b, u⟫) ∧
        (∀ x ∈ K, ⟪a, u⟫ ≤ ⟪x, u⟫) ∧ ⟪a, u⟫ < ⟪b, u⟫ :=
  Iff.rfl

/-- Symmetry of `Convex.IsAffineDiameter` in its endpoints. -/
@[symm]
theorem IsAffineDiameter.symm {K : Set E} {a b : E} (h : IsAffineDiameter K a b) :
    IsAffineDiameter K b a := by
  rcases h with ⟨ha, hb, u, hu, hmax, hmin, hlt⟩
  refine ⟨hb, ha, -u, neg_ne_zero.mpr hu, ?_, ?_, ?_⟩
  · intro x hx
    simpa [inner_neg_right] using neg_le_neg (hmin x hx)
  · intro x hx
    simpa [inner_neg_right] using neg_le_neg (hmax x hx)
  · simpa [inner_neg_right] using neg_lt_neg hlt

/-- Commutativity of `Convex.IsAffineDiameter` in its endpoints. -/
theorem isAffineDiameter_comm {K : Set E} {a b : E} :
    IsAffineDiameter K a b ↔ IsAffineDiameter K b a :=
  ⟨IsAffineDiameter.symm, IsAffineDiameter.symm⟩

/-- Endpoints of an affine diameter belong to the set (left endpoint). -/
theorem IsAffineDiameter.mem_left {K : Set E} {a b : E} (h : IsAffineDiameter K a b) : a ∈ K :=
  h.1

/-- Endpoints of an affine diameter belong to the set (right endpoint). -/
theorem IsAffineDiameter.mem_right {K : Set E} {a b : E} (h : IsAffineDiameter K a b) : b ∈ K :=
  h.2.1

/-- The endpoints of an affine diameter are distinct. -/
theorem IsAffineDiameter.ne {K : Set E} {a b : E} (h : IsAffineDiameter K a b) : a ≠ b := by
  rintro rfl
  rcases h with ⟨_, _, u, _, _, _, hlt⟩
  exact lt_irrefl _ hlt

/-- Translation equivariance of `Convex.IsAffineDiameter`. -/
theorem IsAffineDiameter.vadd {K : Set E} {a b : E} (h : IsAffineDiameter K a b) (v : E) :
    IsAffineDiameter (v +ᵥ K) (v + a) (v + b) := by
  rcases h with ⟨ha, hb, u, hu, hmax, hmin, hlt⟩
  refine ⟨Set.vadd_mem_vadd_set ha, Set.vadd_mem_vadd_set hb, u, hu, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa [vadd_eq_add, inner_add_left] using add_le_add_right (hmax x hx) ⟪v, u⟫
  · rintro _ ⟨x, hx, rfl⟩
    simpa [vadd_eq_add, inner_add_left] using add_le_add_right (hmin x hx) ⟪v, u⟫
  · simpa [inner_add_left] using add_lt_add_right hlt ⟪v, u⟫

/-- Linear-equivalence equivariance of `Convex.IsAffineDiameter` between finite-dimensional real
inner product spaces. -/
theorem IsAffineDiameter.image_linearEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {K : Set E}
    {a b : E} (h : IsAffineDiameter K a b) (T : E ≃ₗ[ℝ] F) :
    IsAffineDiameter (T '' K) (T a) (T b) := by
  rcases h with ⟨ha, hb, u, hu, hmax, hmin, hlt⟩
  let w : F := LinearMap.adjoint T.symm.toLinearMap u
  have hinner : ∀ x : E, ⟪T x, w⟫ = ⟪x, u⟫ := fun x ↦ by
    dsimp [w]
    rw [LinearMap.adjoint_inner_right, LinearEquiv.coe_coe, T.symm_apply_apply]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h0 : ⟪u, u⟫ = 0 := by
      have h := hinner u
      rw [hw0, inner_zero_right] at h
      exact h.symm
    exact hu (inner_self_eq_zero.mp h0)
  refine ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, w, hw_ne, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa [hinner] using hmax x hx
  · rintro _ ⟨x, hx, rfl⟩
    simpa [hinner] using hmin x hx
  · simpa [hinner] using hlt

/-- Linear equivalences between finite-dimensional real inner product spaces preserve and reflect
affine diameters. -/
theorem isAffineDiameter_image_linearEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {K : Set E}
    {a b : E} (T : E ≃ₗ[ℝ] F) :
    IsAffineDiameter (T '' K) (T a) (T b) ↔ IsAffineDiameter K a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_linearEquiv T⟩
  have hback := h.image_linearEquiv T.symm
  have himg : T.symm '' (T '' K) = K := by
    ext x
    simp
  simpa [himg] using hback

end AffineDiameterDefs

/-! ### Hammer's affine diameter theorem -/

section HammerTheorem

/-- **Hammer's theorem (origin-interior case)**: if `K` is a compact convex set with
`0 ∈ interior K` in a nontrivial finite-dimensional real inner product space `E`, then `K` admits
an affine diameter `(a, b)` with `0 ∈ segment ℝ a b`. -/
theorem exists_isAffineDiameter_mem_segment_of_zero_mem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) :
    ∃ a b : E, IsAffineDiameter K a b ∧ (0 : E) ∈ segment ℝ a b := by
  have hK_nhds : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hK_abs : Absorbent ℝ K := absorbent_nhds_zero hK_nhds
  have hK_bdd : Bornology.IsVonNBounded ℝ K :=
    (NormedSpace.isVonNBounded_iff ℝ).2 hK_cpt.isBounded
  have hK_closed : IsClosed K := hK_cpt.isClosed
  have h_gauge_pos : ∀ {x : E}, x ≠ 0 → 0 < gauge K x := fun hx ↦
    (gauge_pos hK_abs hK_bdd).mpr hx
  have h_gauge_cont : Continuous (gauge K) := continuous_gauge hK_conv hK_nhds
  have h_gauge_fr : ∀ {x : E}, gauge K x = 1 ↔ x ∈ frontier K :=
    gauge_eq_one_iff_mem_frontier hK_conv hK_nhds
  have h_mem_iff_gauge : ∀ {x : E}, x ∈ K ↔ gauge K x ≤ 1 := fun {x} ↦ by
    simpa [hK_closed.closure_eq] using (gauge_le_one_iff_mem_closure hK_conv hK_nhds).symm
  have hS_cpt : IsCompact (frontier K) :=
    hK_cpt.of_isClosed_subset isClosed_frontier hK_closed.frontier_subset
  have hS_ne : (frontier K).Nonempty := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hge : 0 < gauge K e := h_gauge_pos he
    refine ⟨(gauge K e)⁻¹ • e, h_gauge_fr.mp ?_⟩
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hge.le), smul_eq_mul, inv_mul_cancel₀ hge.ne']
  have hg_cont : Continuous (fun p : E ↦ gauge K (-p)) := h_gauge_cont.comp continuous_neg
  obtain ⟨p₀, hp₀_fr, hp₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hg_cont.continuousOn
  have hp₀_ne : p₀ ≠ 0 := fun hzero ↦ hp₀_fr.2 (hzero ▸ h0)
  set m : ℝ := gauge K (-p₀)
  have hm_pos : 0 < m := h_gauge_pos (neg_ne_zero.mpr hp₀_ne)
  have hp₀_mem : p₀ ∈ K := hK_closed.frontier_subset hp₀_fr
  let q₀ : E := (-m⁻¹) • p₀
  have hq₀_eq : q₀ = m⁻¹ • (-p₀) := by simp [q₀, neg_smul, smul_neg]
  have hq₀_fr : q₀ ∈ frontier K := by
    rw [← h_gauge_fr, hq₀_eq, gauge_smul_of_nonneg (inv_nonneg.mpr hm_pos.le), smul_eq_mul]
    exact inv_mul_cancel₀ hm_pos.ne'
  have hq₀_mem : q₀ ∈ K := hK_closed.frontier_subset hq₀_fr
  have h0_seg : (0 : E) ∈ segment ℝ q₀ p₀ := by
    rw [segment_eq_image']
    refine ⟨(1 + m)⁻¹, ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
    have hm1 : (1 + m) ≠ 0 := by positivity
    have hdiff : p₀ - q₀ = (1 + m⁻¹) • p₀ := by
      dsimp only [q₀]
      rw [sub_eq_add_neg, neg_smul, neg_neg, add_smul, one_smul]
    calc
      q₀ + (1 + m)⁻¹ • (p₀ - q₀)
          = (-m⁻¹) • p₀ + (1 + m)⁻¹ • ((1 + m⁻¹) • p₀) := by rw [hdiff]
      _ = (-m⁻¹ + (1 + m)⁻¹ * (1 + m⁻¹)) • p₀ := by rw [smul_smul, ← add_smul]
      _ = (0 : ℝ) • p₀ := by
            congr 1
            field_simp [hm_pos.ne', hm1]
            ring
      _ = 0 := zero_smul ℝ p₀
  have hneg_m_mem : ∀ y ∈ K, (-m) • y ∈ K := by
    intro y hy
    by_cases hy0 : y = 0
    · simpa [hy0] using interior_subset h0
    · have hny_pos : 0 < gauge K (-y) := h_gauge_pos (neg_ne_zero.mpr hy0)
      let p' : E := (gauge K (-y))⁻¹ • (-y)
      have hp'_fr : p' ∈ frontier K := by
        rw [← h_gauge_fr, gauge_smul_of_nonneg (inv_nonneg.mpr hny_pos.le), smul_eq_mul]
        exact inv_mul_cancel₀ hny_pos.ne'
      have hmin_p' : m ≤ gauge K (-p') := hp₀_min hp'_fr
      have hnp' : -p' = (gauge K (-y))⁻¹ • y := by simp [p', smul_neg]
      rw [hnp', gauge_smul_of_nonneg (inv_nonneg.mpr hny_pos.le), smul_eq_mul] at hmin_p'
      have hmul : m * gauge K (-y) ≤ gauge K y := by
        calc
          m * gauge K (-y) ≤ ((gauge K (-y))⁻¹ * gauge K y) * gauge K (-y) :=
            mul_le_mul_of_nonneg_right hmin_p' hny_pos.le
          _ = gauge K y := by
            rw [mul_assoc, mul_comm (gauge K y), ← mul_assoc, inv_mul_cancel₀ hny_pos.ne', one_mul]
      have hgauge_my : gauge K ((-m) • y) ≤ 1 := by
        rw [show (-m) • y = m • (-y) by simp [neg_smul, smul_neg],
          gauge_smul_of_nonneg hm_pos.le, smul_eq_mul]
        exact hmul.trans (h_mem_iff_gauge.mp hy)
      exact h_mem_iff_gauge.mpr hgauge_my
  obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hp₀_fr.2
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfu : ∀ x : E, f x = ⟪x, u⟫ := fun x ↦ by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      LinearIsometryEquiv.apply_symm_apply]
  have hp₀_pos : 0 < ⟪p₀, u⟫ := by
    have h0_lt := hf_lt 0 h0
    simpa [hfu] using h0_lt
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, inner_zero_right] at hp₀_pos
    exact lt_irrefl 0 hp₀_pos
  have hmax : ∀ x ∈ K, ⟪x, u⟫ ≤ ⟪p₀, u⟫ := by
    intro x hx
    have hx_cl : x ∈ closure (interior K) := by
      rwa [hK_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩,
        hK_closed.closure_eq]
    have hle_on : ∀ z ∈ interior K, ⟪z, u⟫ ≤ ⟪p₀, u⟫ := fun z hz ↦ by
      simpa [hfu] using (hf_lt z hz).le
    exact le_on_closure hle_on (continuous_id.inner continuous_const).continuousOn
      continuousOn_const hx_cl
  have hmin : ∀ y ∈ K, ⟪q₀, u⟫ ≤ ⟪y, u⟫ := by
    intro y hy
    have hmy := hmax ((-m) • y) (hneg_m_mem y hy)
    have hmq₀ : (-m) • q₀ = p₀ := by
      dsimp [q₀]
      rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hm_pos.ne', one_smul]
    rw [← hmq₀, real_inner_smul_left, real_inner_smul_left] at hmy
    have hpos_mul : m * ⟪q₀, u⟫ ≤ m * ⟪y, u⟫ := by linarith
    exact le_of_mul_le_mul_left hpos_mul hm_pos
  have hq₀_lt : ⟪q₀, u⟫ < ⟪p₀, u⟫ := by
    have hneg_q₀ : ⟪q₀, u⟫ < 0 := by
      dsimp [q₀]
      rw [real_inner_smul_left]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hm_pos)) hp₀_pos
    exact hneg_q₀.trans hp₀_pos
  exact ⟨q₀, p₀, ⟨hq₀_mem, hp₀_mem, u, hu_ne, hmax, hmin, hq₀_lt⟩, h0_seg⟩

/-- **Hammer's affine diameter theorem** (Hammer 1951, 1963; Soltan 2005, Fact 3.3): if `K` is a
compact convex set with nonempty interior in a nontrivial finite-dimensional real inner product
space `E`, then every point `x₀ ∈ K` belongs to the segment `[a, b]` of some affine diameter
`(a, b)` of `K`. -/
theorem exists_isAffineDiameter_mem_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {K : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ a b : E, IsAffineDiameter K a b ∧ x₀ ∈ segment ℝ a b := by
  obtain ⟨p_int, hp_int⟩ := hK_int
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p_int hp_int
  let α : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let x : ℕ → E := fun n ↦ α n • p_int + (1 - α n) • x₀
  have hα_pos : ∀ n : ℕ, 0 < α n := fun n ↦ inv_pos.mpr (by positivity)
  have hα_lt_one : ∀ n : ℕ, α n < 1 := fun n ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hx_int : ∀ n : ℕ, x n ∈ interior K := fun n ↦ by
    refine hK_conv.openSegment_interior_self_subset_interior hp_int hx₀ ?_
    exact ⟨α n, 1 - α n, hα_pos n, sub_pos.mpr (hα_lt_one n), add_sub_cancel _ _, rfl⟩
  have hα_lim : Tendsto α atTop (𝓝 (0 : ℝ)) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hadd
  have hx_lim : Tendsto x atTop (𝓝 x₀) := by
    have h1 := (hα_lim.smul_const p_int).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hα_lim).smul_const x₀)
    simpa [x] using h1
  have h_step : ∀ n : ℕ, ∃ a b u : E, ∃ t : ℝ,
      a ∈ K ∧ b ∈ K ∧ u ∈ Metric.sphere (0 : E) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      a + t • (b - a) = x n ∧ (∀ y ∈ K, ⟪y, u⟫ ≤ ⟪b, u⟫) ∧
      (∀ y ∈ K, ⟪a, u⟫ ≤ ⟪y, u⟫) := by
    intro n
    let Kn : Set E := (-x n) +ᵥ K
    have hKn_cpt : IsCompact Kn := hK_cpt.vadd (-x n)
    have hKn_conv : Convex ℝ Kn := hK_conv.vadd (-x n)
    have h0_Kn : (0 : E) ∈ interior Kn := by
      rw [interior_vadd]
      refine ⟨x n, hx_int n, ?_⟩
      simp [vadd_eq_add]
    obtain ⟨a', b', hdiam', h0_seg'⟩ :=
      exists_isAffineDiameter_mem_segment_of_zero_mem_interior hKn_cpt hKn_conv h0_Kn
    have hdiam := hdiam'.vadd (x n)
    have hK_eq : x n +ᵥ Kn = K := by simp [Kn, vadd_vadd]
    rw [hK_eq] at hdiam
    rcases hdiam with ⟨ha, hb, v, hv_ne, hv_max, hv_min, _⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : E := ‖v‖⁻¹ • v
    have hu_sph : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    rw [segment_eq_image'] at h0_seg'
    obtain ⟨t, ht_mem, ht_eq⟩ := h0_seg'
    dsimp only at ht_eq
    refine ⟨x n + a', x n + b', u, t, ha, hb, hu_sph, ht_mem, ?_, ?_, ?_⟩
    · rw [add_sub_add_left_eq_sub, add_assoc, ht_eq, add_zero]
    · intro y hy
      dsimp [u]
      rw [real_inner_smul_right, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hv_max y hy) (inv_nonneg.mpr hv_pos.le)
    · intro y hy
      dsimp [u]
      rw [real_inner_smul_right, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hv_min y hy) (inv_nonneg.mpr hv_pos.le)
  choose a b u t ha_mem hb_mem hu_sph ht_mem hseg hmax hmin using h_step
  let P : Set (E × (E × (E × ℝ))) :=
    K ×ˢ (K ×ˢ (Metric.sphere (0 : E) 1 ×ˢ Icc (0 : ℝ) 1))
  have hP_cpt : IsCompact P :=
    hK_cpt.prod (hK_cpt.prod ((isCompact_sphere (0 : E) 1).prod isCompact_Icc))
  let seq : ℕ → E × (E × (E × ℝ)) := fun n ↦ (a n, (b n, (u n, t n)))
  have hseq_mem : ∀ n : ℕ, seq n ∈ P := fun n ↦
    ⟨ha_mem n, hb_mem n, hu_sph n, ht_mem n⟩
  obtain ⟨⟨a₀, b₀, u₀, t₀⟩, ⟨ha₀_mem, hb₀_mem, hu₀_sph, ht₀_mem⟩, φ, hφ, hlim⟩ :=
    hP_cpt.tendsto_subseq hseq_mem
  have ha_lim : Tendsto (a ∘ φ) atTop (𝓝 a₀) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hb_lim : Tendsto (b ∘ φ) atTop (𝓝 b₀) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hlim)
  have hu_lim : Tendsto (u ∘ φ) atTop (𝓝 u₀) :=
    continuous_fst.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hlim))
  have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 t₀) :=
    continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hlim))
  have hx_sub : Tendsto (x ∘ φ) atTop (𝓝 x₀) := hx_lim.comp hφ.tendsto_atTop
  have hx₀_eq : a₀ + t₀ • (b₀ - a₀) = x₀ := by
    have hcomb : Tendsto (fun k : ℕ ↦ a (φ k) + t (φ k) • (b (φ k) - a (φ k)))
        atTop (𝓝 (a₀ + t₀ • (b₀ - a₀))) :=
      ha_lim.add (ht_lim.smul (hb_lim.sub ha_lim))
    have hcomb_eq : (fun k : ℕ ↦ a (φ k) + t (φ k) • (b (φ k) - a (φ k))) = x ∘ φ :=
      funext fun k ↦ hseg (φ k)
    rw [hcomb_eq] at hcomb
    exact tendsto_nhds_unique hcomb hx_sub
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_sph
  have hu₀_ne : u₀ ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  have hmax₀ : ∀ y ∈ K, ⟪y, u₀⟫ ≤ ⟪b₀, u₀⟫ := fun y hy ↦
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner hu_lim) (hb_lim.inner hu_lim)
      fun k ↦ hmax (φ k) y hy
  have hmin₀ : ∀ y ∈ K, ⟪a₀, u₀⟫ ≤ ⟪y, u₀⟫ := fun y hy ↦
    le_of_tendsto_of_tendsto' (ha_lim.inner hu_lim) (tendsto_const_nhds.inner hu_lim)
      fun k ↦ hmin (φ k) y hy
  have hplus_mem : p_int + (r / 2) • u₀ ∈ K := by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hr_pos).le, hu₀_norm, mul_one]
    exact half_lt_self hr_pos
  have hminus_mem : p_int - (r / 2) • u₀ ∈ K := by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (half_pos hr_pos).le, hu₀_norm, mul_one]
    exact half_lt_self hr_pos
  have ha₀_le : ⟪a₀, u₀⟫ ≤ ⟪p_int, u₀⟫ - r / 2 := by
    have h := hmin₀ _ hminus_mem
    rwa [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
      mul_one] at h
  have hb₀_ge : ⟪p_int, u₀⟫ + r / 2 ≤ ⟪b₀, u₀⟫ := by
    have h := hmax₀ _ hplus_mem
    rwa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
      mul_one] at h
  have hlt₀ : ⟪a₀, u₀⟫ < ⟪b₀, u₀⟫ := by linarith
  refine ⟨a₀, b₀, ⟨ha₀_mem, hb₀_mem, u₀, hu₀_ne, hmax₀, hmin₀, hlt₀⟩, ?_⟩
  rw [segment_eq_image']
  exact ⟨t₀, ht₀_mem, hx₀_eq⟩

end HammerTheorem

/-! ### Planar affine-diameter normalization and witnesses -/

section PlanarNormalization

private lemma inner_euclideanFinTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **Planar affine-diameter normalization**: for any compact convex set
`K ⊆ EuclideanSpace ℝ (Fin 2)` with nonempty interior and `0 ∈ K`, there exists a linear
equivalence `T` of `EuclideanSpace ℝ (Fin 2)` and real numbers `0 ≤ c`, `0 ≤ d` with
`0 < c + d` such that horizontal projection onto the first coordinate axis maps `T '' K` into
itself and `(T '' K) ∩ {y | y 1 = 0} = {y | y 0 ∈ Icc (-c) d ∧ y 1 = 0}`. -/
theorem exists_linearEquiv_proj_eq_inter_e2Perp {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) :
    ∃ (T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (c d : ℝ),
      0 ≤ c ∧ 0 ≤ d ∧ 0 < c + d ∧
      (∀ y ∈ T '' K, WithLp.toLp 2 ![y 0, 0] ∈ T '' K) ∧
      (T '' K) ∩ {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} =
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc (-c) d ∧ y 1 = 0} := by
  obtain ⟨a, b, ⟨ha_mem, hb_mem, u, hu_ne, hmax, hmin, hlt⟩, h0_seg⟩ :=
    exists_isAffineDiameter_mem_segment hK_cpt hK_conv hK_int h0
  rw [segment_eq_image'] at h0_seg
  obtain ⟨t, ht_mem, ht_eq⟩ := h0_seg
  let w : EuclideanSpace ℝ (Fin 2) := b - a
  let c : ℝ := t
  let d : ℝ := 1 - t
  have ha_eq : a = (-c) • w := by
    dsimp only at ht_eq
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left ht_eq
  have hb_eq : b = d • w := by
    have hba : b = a + w := (add_sub_cancel a b).symm
    rw [hba, ha_eq]
    calc
      (-c) • w + w = (-c) • w + (1 : ℝ) • w := by rw [one_smul]
      _ = (-c + 1) • w := (add_smul (-c) 1 w).symm
      _ = d • w := by congr 1; dsimp [c, d]; ring
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
  have hvu : ⟪v, u⟫ = 0 := by
    rw [inner_euclideanFinTwo]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hu0 : u 0 = 0 := by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hv0
      simpa [v] using h1
    have hu1 : u 1 = 0 := by
      have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hv0
      simpa [v] using h0'
    apply hu_ne
    ext i
    fin_cases i <;> simp [hu0, hu1]
  have hwu_pos : 0 < ⟪w, u⟫ := by
    dsimp [w]
    rw [inner_sub_left]
    exact sub_pos.mpr hlt
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ x 0 • w + x 1 • v
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun r x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hS_apply : ∀ z : EuclideanSpace ℝ (Fin 2), S z = z 0 • w + z 1 • v := fun _ ↦ rfl
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_inner : ⟪S x, u⟫ = 0 := by rw [hx, inner_zero_left]
    rw [hS_apply] at hx hx_inner
    have hx0 : x 0 = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hvu, mul_zero,
        add_zero] at hx_inner
      exact (mul_eq_zero.mp hx_inner).resolve_right hwu_pos.ne'
    have hx1 : x 1 = 0 := by
      rw [hx0, zero_smul, zero_add] at hx
      exact (smul_eq_zero.mp hx).resolve_right hv_ne
    ext i
    fin_cases i <;> simp [hx0, hx1]
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInjectiveEndo S hS_inj
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := e.symm
  have hT_symm : ∀ y : EuclideanSpace ℝ (Fin 2), T.symm y = y 0 • w + y 1 • v := fun y ↦ by
    change e y = S y
    exact congrFun (LinearEquiv.coe_ofInjectiveEndo S hS_inj) y
  have hmem_T : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ T '' K ↔ T.symm y ∈ K := fun y ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨T.symm y, hy, T.apply_symm_apply y⟩⟩
  have hy0_Icc : ∀ y ∈ T '' K, y 0 ∈ Icc (-c) d := by
    intro y hy
    have hxy : y 0 • w + y 1 • v ∈ K := by
      rw [hmem_T, hT_symm] at hy
      exact hy
    have hlo := hmin (y 0 • w + y 1 • v) hxy
    have hhi := hmax (y 0 • w + y 1 • v) hxy
    rw [ha_eq, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hvu, mul_zero, add_zero] at hlo
    rw [hb_eq, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hvu, mul_zero, add_zero] at hhi
    exact ⟨le_of_mul_le_mul_right hlo hwu_pos, le_of_mul_le_mul_right hhi hwu_pos⟩
  have hseg_mem : ∀ r ∈ Icc (-c) d, r • w ∈ K := by
    intro r hr
    have hr_seg : r • w ∈ segment ℝ a b := by
      rw [segment_eq_image']
      refine ⟨r + c, ⟨by linarith [hr.1], by dsimp [c, d] at hr ⊢; linarith [hr.2]⟩, ?_⟩
      have hdw : d • w - (-c) • w = w := by
        rw [sub_eq_add_neg, neg_smul, neg_neg, ← add_smul,
          show d + c = 1 by dsimp [c, d]; ring, one_smul]
      dsimp only
      rw [ha_eq, hb_eq, hdw, ← add_smul]
      simp
    exact hK_conv.segment_subset ha_mem hb_mem hr_seg
  refine ⟨T, c, d, ht_mem.1, sub_nonneg.mpr ht_mem.2, by dsimp [c, d]; norm_num, ?_, ?_⟩
  · intro y hy
    rw [hmem_T, hT_symm]
    simpa using hseg_mem (y 0) (hy0_Icc y hy)
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hyK, hy1⟩ ↦ ⟨hy0_Icc y hyK, hy1⟩, fun ⟨hy0, hy1⟩ ↦ ⟨?_, hy1⟩⟩
    rw [hmem_T, hT_symm, hy1, zero_smul, add_zero]
    exact hseg_mem (y 0) hy0

end PlanarNormalization

/-! ### Concrete positive and sharpness witnesses -/

section AffineDiameterWitnesses

/-- Positive witness: on the closed unit disk `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)`, the antipodal pair `((-1, 0), (1, 0))` is an affine diameter. -/
theorem isAffineDiameter_closedBall_two :
    IsAffineDiameter (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (WithLp.toLp 2 ![-1, 0]) (WithLp.toLp 2 ![1, 0]) := by
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have ha_mem : a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_euclideanFinTwo]
      norm_num [a]
    nlinarith [norm_nonneg a]
  have hb_mem : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖b‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_euclideanFinTwo]
      norm_num [b]
    nlinarith [norm_nonneg b]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hu0
    norm_num [u] at h0
  have hinner_x : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪x, u⟫ = x 0 := fun x ↦ by
    rw [inner_euclideanFinTwo]
    norm_num [u]
  have hcoord_abs : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |x 0| ≤ 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsq : x 0 ^ 2 ≤ 1 := by
      have hnorm : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_euclideanFinTwo]
        ring
      nlinarith [sq_nonneg (x 1), norm_nonneg x]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  refine ⟨ha_mem, hb_mem, u, hu_ne, ?_, ?_, ?_⟩
  · intro x hx
    rw [hinner_x, hinner_x]
    simpa [b] using (abs_le.mp (hcoord_abs x hx)).2
  · intro x hx
    rw [hinner_x, hinner_x]
    simpa [a] using (abs_le.mp (hcoord_abs x hx)).1
  · rw [hinner_x, hinner_x]
    norm_num [a, b]

/-- Sharpness witness: no singleton `{x₀}` in a real inner product space admits an affine
diameter, showing that non-degeneracy (such as nonempty interior) cannot be omitted. -/
theorem not_isAffineDiameter_singleton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ a b : E) : ¬ IsAffineDiameter ({x₀} : Set E) a b := by
  intro h
  have ha : a = x₀ := h.mem_left
  have hb : b = x₀ := h.mem_right
  exact h.ne (ha.trans hb.symm)

/-- Planar sharpness witness: the singleton `{0} ⊂ EuclideanSpace ℝ (Fin 2)` has no affine
diameter. -/
theorem not_isAffineDiameter_singleton_zero_two (a b : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsAffineDiameter ({0} : Set (EuclideanSpace ℝ (Fin 2))) a b :=
  not_isAffineDiameter_singleton 0 a b

end AffineDiameterWitnesses

end Convex
